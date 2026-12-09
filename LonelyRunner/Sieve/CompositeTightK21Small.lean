module

public import LonelyRunner.Sieve.CompositeTightOrbit
public import LonelyRunner.Sieve.CompositeTightK20Small
public import LonelyRunner.Sieve.CompositeTightK21
public import LonelyRunner.Sieve.PrimeGate

@[expose] public section

/-!
# Band-1 Small-Modulus Analysis for `k = 21, p = 41` (`CompositeTightK21Small`)

Provides pure-kernel Lean 4 theorems (zero `sorry`, zero `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`) completely characterizing the Band-1 prime
`p = 41` at `k = 21` (`K = 20, N = 21 = 3 · 7`):

1. **Pure-kernel Band-1 level-1 uniqueness (`isTightLift_20_41_of_not_hasLR`):**
   Every counterexample `v : Fin 20 → ℕ` with `¬ HasLR v` and `¬ 41 ∣ speedProd v`
   hits all `20 = (41 - 1) / 2` folded nonzero residue classes modulo `41` bijectively,
   hence satisfies `IsTightLift 20 41 (fun i => (v i : ℤ))` directly in pure kernel Lean
   (zero solver axiom).
2. **Pure-kernel divisibility gate (`dvd_41_of_not_hasLR_of_tightLift`):**
   Reduces `41 ∣ speedProd v` directly to a tight-lift closure at `Q = 41`.
3. **Exact obstructions to `HypTightH 20 41`:**
   * `not_diagLift_20_3_at_41` and `not_diagLift_20_7_at_41`: explicit non-diagonal
     witness-free lifts at both maximal prime-power factors `d = 3` (`G = 123`) and
     `d = 7` (`G = 287`), proving `not_hypTightH_20_41 : ¬ HypTightH 20 41`.
-/

namespace LonelyRunner.CompositeTight

open scoped BigOperators

/-! ### §1  Pure-Kernel Band-1 Level-1 Tight-Orbit Uniqueness (`k = 21, p = 41`) -/

/-- Pure-kernel Band-1 level-1 uniqueness for `k = 21, p = 41`: every counterexample
`v : Fin 20 → ℕ` with `¬ HasLR v` and `¬ 41 ∣ speedProd v` is a tight lift modulo `41`
(`IsTightLift 20 41 (fun i => (v i : ℤ))`). -/
theorem isTightLift_20_41_of_not_hasLR {v : Fin 20 → ℕ}
    (hnd : ¬ 41 ∣ speedProd v) (hce : ¬ HasLR v) :
    IsTightLift 20 41 (fun i => (v i : ℤ)) := by
  classical
  have hp41 : Nat.Prime 41 := by decide
  have hsurj := exists_band1Fold_eq_of_not_hasLR hp41 (by decide) (by decide) hnd hce
  have hf_lt : ∀ i : Fin 20, band1Fold 41 (v i) - 1 < 20 := by
    intro i
    have hpos : 0 < band1Fold 41 (v i) := by
      unfold band1Fold
      have hne : v i % 41 ≠ 0 := fun h => hnd (dvd_speedProd (Nat.dvd_of_mod_eq_zero h))
      have hlt : v i % 41 < 41 := Nat.mod_lt _ (by decide)
      omega
    have hle : band1Fold 41 (v i) ≤ 20 := by unfold band1Fold; omega
    omega
  let f : Fin 20 → Fin 20 := fun i => ⟨band1Fold 41 (v i) - 1, hf_lt i⟩
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨i, hi⟩ := hsurj (y.1 + 1) (by omega) (by omega)
    exact ⟨i, Fin.ext (by simp [f, hi])⟩
  have hf_bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  let σ : Equiv.Perm (Fin 20) := Equiv.ofBijective f hf_bij
  have hmod_sig : ∀ i : Fin 20,
      (v i : ℤ) ≡ 1 * (1 * (((σ i : ℕ) : ℤ) + 1)) [ZMOD 41] ∨
      (v i : ℤ) ≡ 1 * ((-1) * (((σ i : ℕ) : ℤ) + 1)) [ZMOD 41] := by
    intro i
    have hpos : 0 < band1Fold 41 (v i) := by
      unfold band1Fold
      have hne : v i % 41 ≠ 0 := fun h => hnd (dvd_speedProd (Nat.dvd_of_mod_eq_zero h))
      have hlt : v i % 41 < 41 := Nat.mod_lt _ (by decide)
      omega
    have hval : band1Fold 41 (v i) = (σ i).1 + 1 := by
      simp [σ, f]; omega
    have hlt_v : v i % 41 < 41 := Nat.mod_lt _ (by decide)
    by_cases hle : v i % 41 ≤ 41 - v i % 41
    · left
      have hmod : v i % 41 = (σ i).1 + 1 := by
        unfold band1Fold at hval
        rwa [min_eq_left hle] at hval
      simp only [one_mul]
      show (v i : ℤ) % ((41 : ℕ) : ℤ) = (((σ i : ℕ) : ℤ) + 1) % ((41 : ℕ) : ℤ)
      have hcast : (((σ i : ℕ) : ℤ) + 1) = (((σ i).1 + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, ← Int.natCast_emod, ← Int.natCast_emod, hmod, Nat.mod_eq_of_lt (by omega)]
    · right
      have hmod : v i % 41 = 41 - ((σ i).1 + 1) := by
        unfold band1Fold at hval
        rw [min_eq_right (le_of_not_ge hle)] at hval
        omega
      simp only [one_mul, neg_one_mul]
      refine Int.modEq_iff_dvd.mpr ⟨-((v i / 41 : ℕ) : ℤ) - 1, ?_⟩
      have hdiv : 41 * (v i / 41) + v i % 41 = v i := Nat.div_add_mod (v i) 41
      have h1 : (41 : ℤ) * ((v i / 41 : ℕ) : ℤ) + ((41 - ((σ i).1 + 1) : ℕ) : ℤ) = (v i : ℤ) := by
        exact_mod_cast (hmod ▸ hdiv)
      have h2 : ((41 - ((σ i).1 + 1) : ℕ) : ℤ) = 41 - (((σ i : ℕ) : ℤ) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      linarith
  let ε : Fin 20 → ℤ := fun i =>
    if (v i : ℤ) ≡ 1 * (1 * (((σ i : ℕ) : ℤ) + 1)) [ZMOD 41] then 1 else -1
  refine ⟨1, 1, ε, σ, by decide, fun i => by dsimp only [ε]; split_ifs <;> simp, fun i => ?_⟩
  dsimp only [ε]
  split_ifs with h
  · exact h
  · exact (hmod_sig i).resolve_left h

/-- Pure-kernel divisibility gate for `k = 21, p = 41`: any tight-lift closure at `Q = 41`
immediately forces `41 ∣ speedProd v` for every positive counterexample `v`
(zero solver axiom). -/
theorem dvd_41_of_not_hasLR_of_tightLift
    (hTL : ∀ v : Fin 20 → ℕ, speedGcd v = 1 → IsTightLift 20 41 (fun i => (v i : ℤ)) → HasLR v)
    {v : Fin 20 → ℕ} (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    41 ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by decide)
  let v' : Fin 20 → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ¬ 41 ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = g ^ 20 * speedProd v' := by
        unfold speedProd
        calc ∏ i : Fin 20, v i = ∏ i : Fin 20, (g * v' i) := by
                refine Finset.prod_congr rfl fun i _ => hv i
          _ = (∏ _ : Fin 20, g) * ∏ i : Fin 20, v' i := Finset.prod_mul_distrib
          _ = g ^ 20 * ∏ i : Fin 20, v' i := by simp
      rw [hprod]
      exact dvd_mul_of_dvd_right hp' _)
  exact hnot' (hTL v' hprim (isTightLift_20_41_of_not_hasLR hnd' hnot'))

/-! ### §2  Exact Pure-Kernel Obstructions for `k = 21, p = 41` -/

/-- Explicit non-diagonal witness-free lift for `K = 20, Q = 41, d = 3` (`G = 123`). -/
def m20_41_d3 : List ℕ := [1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Explicit non-diagonal witness-free lift for `K = 20, Q = 41, d = 7` (`G = 287`). -/
def m20_41_d7 : List ℕ := [4, 0, 4, 1, 6, 3, 4, 3, 0, 1, 0, 3, 3, 3, 0, 0, 0, 4, 0, 5]

private def liftList21 (Q : ℕ) (m : List ℕ) : List ℕ :=
  m.zipIdx.map fun (mi, i) => (i + 1) + Q * mi

private theorem check_m20_41_d3_wf :
    checkWitnessFreeList 20 123 (liftList21 41 m20_41_d3) = true := by decide

private theorem check_m20_41_d7_wf :
    checkWitnessFreeList 20 287 (liftList21 41 m20_41_d7) = true := by decide +kernel

/-- `W(20, 41, 3) ⊄ D(3)`: there exists a non-diagonal witness-free lift at `d = 3, Q = 41`. -/
theorem not_diagLift_20_3_at_41 :
    ∃ m : Fin 20 → ℤ, WitnessFreeLift 20 41 3 m ∧ ¬ DiagLift 20 3 m := by
  refine ⟨fun i => (m20_41_d3.getD i.1 0 : ℤ), ?_, ?_⟩
  · apply witnessFree_of_checkWitnessFreeList (by decide : 0 < 123) (by decide) check_m20_41_d3_wf
    intro i
    fin_cases i <;> decide
  · rintro ⟨j, hj⟩
    have h0 := hj ⟨0, by decide⟩
    have h1 := hj ⟨1, by decide⟩
    simp only [m20_41_d3, List.getD_eq_getElem?_getD] at h0 h1
    norm_num at h0 h1
    have hmul : (1 : ℤ) * 2 ≡ j * 2 [ZMOD 3] := h0.mul_right 2
    have hbad : (0 : ℤ) ≡ 2 [ZMOD 3] := h1.trans hmul.symm
    exact absurd hbad (by decide)

/-- `W(20, 41, 7) ⊄ D(7)`: there exists a non-diagonal witness-free lift at `d = 7, Q = 41`. -/
theorem not_diagLift_20_7_at_41 :
    ∃ m : Fin 20 → ℤ, WitnessFreeLift 20 41 7 m ∧ ¬ DiagLift 20 7 m := by
  refine ⟨fun i => (m20_41_d7.getD i.1 0 : ℤ), ?_, ?_⟩
  · apply witnessFree_of_checkWitnessFreeList (by decide : 0 < 287) (by decide) check_m20_41_d7_wf
    intro i
    fin_cases i <;> decide
  · rintro ⟨j, hj⟩
    have h0 := hj ⟨0, by decide⟩
    have h1 := hj ⟨1, by decide⟩
    simp only [m20_41_d7, List.getD_eq_getElem?_getD] at h0 h1
    norm_num at h0 h1
    have hmul : (4 : ℤ) * 2 ≡ j * 2 [ZMOD 7] := h0.mul_right 2
    have hbad : (0 : ℤ) ≡ 8 [ZMOD 7] := h1.trans hmul.symm
    exact absurd hbad (by decide)

/-- `HypTightH 20 41` is FALSE (blocked at both `d = 3` and `d = 7`). -/
theorem not_hypTightH_20_41 : ¬ HypTightH 20 41 := by
  intro hH
  obtain ⟨m, hwf, hnd⟩ := not_diagLift_20_3_at_41
  have hfac : (21 : ℕ).factorization 3 = 1 := by
    have h21 : 3 ^ 1 * 7 ^ 1 = 21 := by decide
    have h0 : (7 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h21, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self, h0]
  have hd := hH 3 Nat.prime_three (by decide) m (by rw [hfac]; exact hwf)
  rw [hfac] at hd
  exact hnd hd

end LonelyRunner.CompositeTight
