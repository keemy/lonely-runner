module

public import LonelyRunner.Sieve.CompositeElim
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Orderly root rule: canonical-copy soundness (Lean O, fix0 OFF) — WORK IN PROGRESS

Formalizes the mathematical core of the round-8 orderly rule used by `tools/solver`
(`LR_ORDERLY=4 LR_ORDERLY_LEAF=1`, which forces `fix0` off). See `ideas/O_orderly_root_rule.md`
and `ideas/LISTS_k14_k19.md` §5. Progress log: `ideas/ORDERLY_PROGRESS.md`.

* `foldP p x` mirrors rust `fold_mod` (± representative in `[0, (p-1)/2]`), `modInvP p x`
  mirrors rust `inv` (`x^(p-2) mod p`), and `copyAt p a j` is the copy `a_j⁻¹ · a` (folded),
  i.e. rust `ratio[a_i][a_j]`.
* `copyAt_copyAt`: copies of copies are copies (orbit closure).
* `exists_orderly_canonical_of_invariant`: for ANY key into a linear order, a nonempty
  unit/sign-invariant set of `B(ℓ, p)` tuples contains a tuple whose folded level-1 residues
  contain `1` and are key-minimal among all their copies. Specialized to `isImproper` and
  `isExtImproper`. No condition modulo `ℓ` is imposed (this is exactly "fix0 off"; the round-7
  orderly + fix0 combination is the disproved one).

Trust boundary: the Rust implementation and its DFS invariants are not formalized here;
`FastSieve.lean` is untouched.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Folding and modular inverse (mirrors of the rust tables) -/

/-- Rust `fold_mod`: the representative of `±x (mod p)` in `[0, p/2]`. -/
def foldP (p x : ℕ) : ℕ := if p < 2 * (x % p) then p - x % p else x % p

/-- Rust `inv`: `x^(p-2) mod p` (Fermat inverse for prime `p`). -/
def modInvP (p x : ℕ) : ℕ := x ^ (p - 2) % p

/-- The copy `a_j⁻¹ · a` of a level-1 tuple, folded (rust `ratio[a_i][a_j]`). -/
def copyAt {n : ℕ} (p : ℕ) (a : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  fun i => foldP p (a i * modInvP p (a j))

/-- `a` is key-minimal among all its copies `copyAt p a j`. -/
def KeyMinimal {n : ℕ} {α : Type*} [LinearOrder α] (p : ℕ) (key : (Fin n → ℕ) → α)
    (a : Fin n → ℕ) : Prop :=
  ∀ j, key a ≤ key (copyAt p a j)

theorem foldP_of_mod_eq {p x y : ℕ} (h : x % p = y % p) : foldP p x = foldP p y := by
  unfold foldP; rw [h]

theorem foldP_le {p x : ℕ} (hp : p % 2 = 1) : foldP p x ≤ (p - 1) / 2 := by
  have hp0 : 0 < p := by omega
  have hlt : x % p < p := Nat.mod_lt _ hp0
  unfold foldP
  split_ifs with h <;> omega

theorem one_le_foldP {p x : ℕ} (hp0 : 0 < p) (hx : ¬ p ∣ x) : 1 ≤ foldP p x := by
  have hlt : x % p < p := Nat.mod_lt _ hp0
  have hpos : 0 < x % p := by
    rcases Nat.eq_zero_or_pos (x % p) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hx
    · exact h
  unfold foldP
  split_ifs with h <;> omega

theorem foldP_one {p : ℕ} (hp : 2 < p) : foldP p 1 = 1 := by
  unfold foldP
  rw [Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

section ZModFacts

variable {p : ℕ} [hpF : Fact p.Prime]

theorem foldP_cast (x : ℕ) :
    ((foldP p x : ℕ) : ZMod p) = (x : ZMod p) ∨ ((foldP p x : ℕ) : ZMod p) = -(x : ZMod p) := by
  have hp0 : 0 < p := hpF.out.pos
  have hlt : x % p < p := Nat.mod_lt _ hp0
  unfold foldP
  split_ifs with h
  · right
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  · left
    rw [ZMod.natCast_mod]

theorem eq_of_cast_pm {y z : ℕ} (hp : p % 2 = 1) (hy : y ≤ (p - 1) / 2) (hz : z ≤ (p - 1) / 2)
    (h : (y : ZMod p) = (z : ZMod p) ∨ (y : ZMod p) = -(z : ZMod p)) : y = z := by
  rcases h with h | h
  · rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  · have h0 : ((y + z : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases Nat.eq_zero_or_pos (y + z) with h1 | h1
    · omega
    · have := Nat.le_of_dvd h1 h0
      omega

theorem foldP_eq_foldP_of_cast {x y : ℕ} (hp : p % 2 = 1)
    (h : (x : ZMod p) = (y : ZMod p) ∨ (x : ZMod p) = -(y : ZMod p)) : foldP p x = foldP p y := by
  apply eq_of_cast_pm hp (foldP_le hp) (foldP_le hp)
  rcases foldP_cast (p := p) x with hx | hx <;> rcases foldP_cast (p := p) y with hy | hy <;>
    rcases h with h | h <;> rw [hx, hy, h] <;> simp

theorem modInvP_cast (hp2 : 2 < p) (x : ℕ) :
    ((modInvP p x : ℕ) : ZMod p) = (x : ZMod p)⁻¹ := by
  unfold modInvP
  rw [ZMod.natCast_mod, Nat.cast_pow]
  by_cases hx : (x : ZMod p) = 0
  · rw [hx, inv_zero, zero_pow (by omega)]
  · have h1 : (x : ZMod p) ^ (p - 2) * (x : ZMod p) = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    exact eq_inv_of_mul_eq_one_left h1

theorem copyAt_cast (hp2 : 2 < p) {n : ℕ} (a : Fin n → ℕ) (j i : Fin n) :
    ((copyAt p a j i : ℕ) : ZMod p) = (a i : ZMod p) * (a j : ZMod p)⁻¹ ∨
      ((copyAt p a j i : ℕ) : ZMod p) = -((a i : ZMod p) * (a j : ZMod p)⁻¹) := by
  unfold copyAt
  have h := foldP_cast (p := p) (a i * modInvP p (a j))
  push_cast at h
  rwa [modInvP_cast hp2] at h

/-- **Orbit closure:** a copy of a copy is a copy. -/
theorem copyAt_copyAt (hp2 : 2 < p) {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, (a i : ZMod p) ≠ 0) (j j' : Fin n) :
    copyAt p (copyAt p a j) j' = copyAt p a j' := by
  have hp : p % 2 = 1 := (hpF.out.eq_two_or_odd).resolve_left (by omega)
  funext i
  show foldP p (copyAt p a j i * modInvP p (copyAt p a j j')) =
    foldP p (a i * modInvP p (a j'))
  apply foldP_eq_foldP_of_cast hp
  push_cast
  rw [modInvP_cast hp2, modInvP_cast hp2]
  have hj := ha j
  have hj' := ha j'
  rcases copyAt_cast hp2 a j i with h1 | h1 <;> rcases copyAt_cast hp2 a j j' with h2 | h2 <;>
    rw [h1, h2]
  · left; field_simp
  · right; rw [inv_neg]; field_simp
  · right; field_simp
  · left; rw [inv_neg]; field_simp

theorem copyAt_self (hp2 : 2 < p) {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, (a i : ZMod p) ≠ 0) (j : Fin n) : copyAt p a j j = 1 := by
  unfold copyAt
  rw [← foldP_one hp2]
  apply foldP_of_mod_eq
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [modInvP_cast hp2, mul_inv_cancel₀ (ha j)]

end ZModFacts

/-! ### Fold normalization by sign flips -/

/-- Flipping exactly the coordinates with residue above `p/2` folds every residue. -/
theorem signFlip_fold_mod {n ell p : ℕ} {u : Fin n → ℕ} (hB : ∀ i, inB ell p (u i)) (i : Fin n) :
    signFlip ell p (fun i => decide (p < 2 * (u i % p))) u i % p = foldP p (u i) := by
  unfold signFlip foldP
  by_cases h : p < 2 * (u i % p)
  · simp only [h, decide_true, ↓reduceIte]
    exact sub_mod_prime (hB i)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Canonical-copy existence (generic key, fix0 off) -/

/-- **Canonical-copy existence.** Let `P` be a property of `B(ℓ, p)` tuples invariant under
unit scaling modulo `ℓp` and sign flips. If some tuple has `P`, then some tuple `u` has `P`,
folded level-1 residues in `[1, (p-1)/2]`, some residue equal to `1`, and residues that are
key-minimal among all their copies, for an arbitrary `key`. -/
theorem exists_orderly_canonical_of_invariant {n ell p : ℕ} [hpF : Fact p.Prime]
    {α : Type*} [LinearOrder α] (key : (Fin n → ℕ) → α)
    {P : (Fin n → ℕ) → Prop}
    (hB : ∀ u, P u → ∀ i, inB ell p (u i))
    (hscale : ∀ a u, Nat.Coprime a (ell * p) → P u → P (unitScale ell p a u))
    (hflip : ∀ flip u, P u → P (signFlip ell p flip u))
    (hn : 0 < n) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (h : ∃ u, P u) :
    ∃ u, P u ∧ (∀ i, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2) ∧ (∃ j0, u j0 % p = 1) ∧
      KeyMinimal p key (fun i => u i % p) := by
  have hpP := hpF.out
  have hp : p % 2 = 1 := (hpP.eq_two_or_odd).resolve_left (by omega)
  obtain ⟨u0, hu0⟩ := h
  have hB0 := hB u0 hu0
  have hnz0 : ∀ i, ((u0 i : ℕ) : ZMod p) ≠ 0 := fun i hz =>
    (hB0 i).2 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  obtain ⟨js, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun j => key (copyAt p u0 j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hcopj : Nat.Coprime (u0 js) p := (hpP.coprime_iff_not_dvd.mpr (hB0 js).2).symm
  obtain ⟨a, ha_cop, ha_one⟩ := exists_unit_mul_mod_eq_one (by omega) hcop hcopj
  set u1 := unitScale ell p a u0 with hu1_def
  have hu1 : P u1 := hscale a u0 ha_cop hu0
  have hB1 := hB u1 hu1
  set flip : Fin n → Bool := fun i => decide (p < 2 * (u1 i % p)) with hflip_def
  set u2 := signFlip ell p flip u1 with hu2_def
  have hu2 : P u2 := hflip flip u1 hu1
  have hres : ∀ i, u2 i % p = foldP p (u1 i) := signFlip_fold_mod hB1
  -- the folded residues of `u2` are exactly the copy of `u0` at `js`
  have ha_inv : (a : ZMod p) = ((u0 js : ℕ) : ZMod p)⁻¹ := by
    have h1 : ((a * u0 js : ℕ) : ZMod p) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ha_one, Nat.mod_eq_of_lt (by omega)]
    push_cast at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hcopy : ∀ i, u2 i % p = copyAt p u0 js i := by
    intro i
    rw [hres]
    unfold copyAt
    apply foldP_of_mod_eq
    show (a * u0 i) % (ell * p) % p = (u0 i * modInvP p (u0 js)) % p
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell), ← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [modInvP_cast hp2, ha_inv, mul_comm]
  have hv : (fun i => u2 i % p) = copyAt p u0 js := funext hcopy
  refine ⟨u2, hu2, fun i => ?_, ⟨js, ?_⟩, ?_⟩
  · rw [hres]
    exact ⟨one_le_foldP hpP.pos (hB1 i).2, foldP_le hp⟩
  · rw [hcopy, copyAt_self hp2 hnz0]
  · intro j
    show key (fun i => u2 i % p) ≤ key (copyAt p (fun i => u2 i % p) j)
    rw [hv, copyAt_copyAt hp2 hnz0]
    exact hmin j (Finset.mem_univ _)

/-- Canonical-copy existence for `isExtImproper` (fix0 off, arbitrary key). -/
theorem exists_orderly_canonical_extImproper {n ell p : ℕ} [Fact p.Prime]
    {α : Type*} [LinearOrder α] (key : (Fin n → ℕ) → α)
    (hn : 0 < n) (hell : 0 < ell) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (h : ∃ u : Fin n → ℕ, isExtImproper ell p u) :
    ∃ u : Fin n → ℕ, isExtImproper ell p u ∧ (∀ i, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2) ∧
      (∃ j0, u j0 % p = 1) ∧ KeyMinimal p key (fun i => u i % p) :=
  exists_orderly_canonical_of_invariant key (fun _ hu => hu.1)
    (fun _ _ ha hu => isExtImproper_unitScale hell (by omega) ha hu)
    (fun flip _ hu => isExtImproper_signFlip flip hu) hn hp2 hcop h

/-- Canonical-copy existence for `isImproper` (fix0 off, arbitrary key). -/
theorem exists_orderly_canonical_improper {n ell p : ℕ} [Fact p.Prime]
    {α : Type*} [LinearOrder α] (key : (Fin n → ℕ) → α)
    (hn : 0 < n) (hell : 0 < ell) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (h : ∃ u : Fin n → ℕ, isImproper ell p u) :
    ∃ u : Fin n → ℕ, isImproper ell p u ∧ (∀ i, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2) ∧
      (∃ j0, u j0 % p = 1) ∧ KeyMinimal p key (fun i => u i % p) :=
  exists_orderly_canonical_of_invariant key (fun _ hu => hu.1)
    (fun _ _ ha hu => isImproper_unitScale hell (by omega) ha hu)
    (fun flip _ hu => isImproper_signFlip flip hu) hn hp2 hcop h

/-- **Interface form.** To show `I_ext(n, ℓ, p) = ∅` it suffices to rule out ext-improper tuples
whose folded residues contain `1` and are key-minimal among their copies. This is what an
orderly search (which explores only such covers) certifies. -/
theorem no_extImproper_of_canonical_empty {n ell p : ℕ} [Fact p.Prime]
    {α : Type*} [LinearOrder α] (key : (Fin n → ℕ) → α)
    (hn : 0 < n) (hell : 0 < ell) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (H : ∀ u : Fin n → ℕ, isExtImproper ell p u → (∀ i, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2) →
      (∃ j0, u j0 % p = 1) → KeyMinimal p key (fun i => u i % p) → False) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper ell p u := by
  intro u hu
  obtain ⟨v, hv, h1, h2, h3⟩ := exists_orderly_canonical_extImproper key hn hell hp2 hcop ⟨u, hu⟩
  exact H v hv h1 h2 h3

/-- Interface form for `isImproper`. -/
theorem no_improper_of_canonical_empty {n ell p : ℕ} [Fact p.Prime]
    {α : Type*} [LinearOrder α] (key : (Fin n → ℕ) → α)
    (hn : 0 < n) (hell : 0 < ell) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (H : ∀ u : Fin n → ℕ, isImproper ell p u → (∀ i, 1 ≤ u i % p ∧ u i % p ≤ (p - 1) / 2) →
      (∃ j0, u j0 % p = 1) → KeyMinimal p key (fun i => u i % p) → False) :
    ∀ u : Fin n → ℕ, ¬ isImproper ell p u := by
  intro u hu
  obtain ⟨v, hv, h1, h2, h3⟩ := exists_orderly_canonical_improper key hn hell hp2 hcop ⟨u, hu⟩
  exact H v hv h1 h2 h3

end LonelyRunner
