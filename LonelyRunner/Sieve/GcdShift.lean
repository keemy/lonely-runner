module

public import LonelyRunner.Sieve.Basic
public import Mathlib.Data.Int.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# GCD-Shift Lemma (Rosenfeld Lemma 5)

If `n ≥ 2` moving-runner cases of the conjecture hold, and a primitive `(n+1)`-tuple of
positive integer speeds has a coordinate whose complement is not coprime, then the
tuple has the lonely-runner property.
-/

namespace LonelyRunner

open scoped BigOperators

/-- There is a residue `j < q` with `j + N` divisible by `q`. -/
theorem exists_add_mod_eq_zero (N : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ j : ℕ, j < q ∧ (q : ℤ) ∣ (j : ℤ) + N := by
  let r : ℕ := N.natMod q
  let m : ℤ := N / q
  let rem : ℤ := N % q
  refine ⟨(q - r) % q, Nat.mod_lt _ hq, ?_⟩
  have hN : N = (q : ℤ) * m + rem := (Int.mul_ediv_add_emod N q).symm
  have hr : (r : ℤ) = rem :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (ne_of_gt hq)))
  by_cases h : r = 0
  · refine ⟨m, ?_⟩
    have : rem = 0 := by rw [← hr, h, Int.natCast_zero]
    simp [h]
    linarith
  · have hrlt : r < q := Int.natMod_lt (ne_of_gt hq)
    have hmod : (q - r) % q = q - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    refine ⟨m + 1, ?_⟩
    have hsub : ((q - r : ℕ) : ℤ) = (q : ℤ) - r := Nat.cast_sub (Nat.le_of_lt hrlt)
    calc ((q - r : ℕ) : ℤ) + N
        = (q : ℤ) - r + N := by rw [hsub]
      _ = (q : ℤ) - r + ((q : ℤ) * m + rem) := by rw [hN]
      _ = (q : ℤ) - r + ((q : ℤ) * m + r) := by rw [hr]
      _ = (q : ℤ) * (m + 1) := by ring

/-- Coprime multiplication hits every residue class. -/
theorem exists_mul_mod {a q r : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) (hr : r < q) :
    ∃ j : ℕ, j < q ∧ j * a % q = r := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  let u := ZMod.unitOfCoprime a hcop
  let j : ℕ := (u⁻¹ * (r : ZMod q)).val
  refine ⟨j, ZMod.val_lt _, ?_⟩
  have hcast : ((j * a : ℕ) : ZMod q) = r := by
    have hj : (j : ZMod q) = u⁻¹ * r := by
      simp [j, ZMod.natCast_val]
    rw [Nat.cast_mul, hj]
    have ha : (a : ZMod q) = u := (ZMod.coe_unitOfCoprime a hcop).symm
    rw [ha]
    calc (↑u⁻¹ : ZMod q) * r * u
        = (↑u⁻¹ : ZMod q) * u * r := mul_right_comm _ _ _
      _ = ((u⁻¹ * u : (ZMod q)ˣ) : ZMod q) * r := by rw [Units.val_mul]
      _ = ((1 : (ZMod q)ˣ) : ZMod q) * r := by rw [inv_mul_cancel]
      _ = r := by simp
  have hmod : j * a ≡ r [MOD q] := (ZMod.natCast_eq_natCast_iff (j * a) r q).mp hcast
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hmod

/-- Adding a reduced numerator does not change `distToInt`. -/
theorem distToInt_add_div_mod (x : ℝ) (a q : ℕ) (hq : 0 < q) :
    distToInt (x + a / q) = distToInt (x + (a % q : ℕ) / q) := by
  let n : ℕ := a / q
  let r : ℕ := a % q
  have hqR : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  have hdecomp : a = q * n + r := (Nat.div_add_mod a q).symm
  have hsplit : (a : ℝ) / q = n + r / q := by
    have : (a : ℝ) = (q : ℝ) * n + r := by exact_mod_cast hdecomp
    rw [this]
    field_simp [hqR]
  have heq : x + a / q = (n : ℤ) + (x + r / q) := by
    rw [hsplit]
    push_cast
    ring
  rw [heq, distToInt_intCast_add]

/-- Among any `q ≥ 2` equally spaced points `x + j/q` on the circle, one has
`distToInt ≥ 1/4`. -/
theorem exists_grid_distToInt_ge_quarter {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    ∃ j : ℕ, j < q ∧ (1 : ℝ) / 4 ≤ distToInt (x + j / q) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  let α : ℝ := (q : ℝ) * x - (q : ℝ) / 2
  let N : ℤ := round α
  have hα : |α - N| ≤ 1 / 2 := abs_sub_round α
  have hαq : (α - N) / q = x - N / q - 1 / 2 := by
    dsimp [α]
    field_simp
    ring
  have hclose : |x - N / q - 1 / 2| ≤ 1 / (2 * q) := by
    have hdiv : |α - N| / (q : ℝ) = |(α - N) / q| := by
      rw [abs_div (α - N) (q : ℝ), abs_of_pos hqR]
    have hle : |α - N| / (q : ℝ) ≤ 1 / (2 * q) := by
      have h := div_le_div_of_nonneg_right hα (le_of_lt hqR)
      have : ((1 : ℝ) / 2) / q = 1 / (2 * q) := by field_simp
      rwa [this] at h
    rwa [hdiv, hαq] at hle
  obtain ⟨j, hj, ⟨k, hk⟩⟩ := exists_add_mod_eq_zero N hq0
  let z : ℝ := x - N / q
  have hz_eq : x + (j : ℝ) / q = z + k := by
    have hkR : (j : ℝ) + N = (q : ℝ) * k := by
      have : (j : ℤ) + N = (q : ℤ) * k := hk
      exact_mod_cast this
    dsimp [z]
    field_simp
    linarith
  have hzI : 0 ≤ z ∧ z ≤ 1 := by
    have h14 : 1 / (2 * (q : ℝ)) ≤ 1 / 4 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 4)]
      nlinarith
    have := abs_le.mp (le_trans hclose h14)
    constructor <;> linarith
  have hdist : (1 : ℝ) / 2 - 1 / (2 * q) ≤ distToInt z := by
    rw [distToInt_of_mem_Icc hzI.1 hzI.2]
    have := abs_le.mp hclose
    rcases le_total z (1 / 2) with hz2 | hz2
    · rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right (by linarith)]
      linarith
  have hquart : (1 : ℝ) / 4 ≤ 1 / 2 - 1 / (2 * q) := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    field_simp
    linarith
  refine ⟨j, hj, ?_⟩
  have : distToInt (x + j / q) = distToInt z := by
    rw [hz_eq, distToInt_add_intCast]
  rw [this]
  exact le_trans hquart hdist

/-- If `q` divides every speed except `i`, and the whole tuple is primitive, then
`gcd (v i) q = 1`. -/
theorem coprime_of_primitive_gcdExcept {n : ℕ} {v : Fin n → ℕ} {i : Fin n}
    (hprim : speedGcd v = 1) :
    Nat.Coprime (v i) (gcdExcept v i) := by
  let q := gcdExcept v i
  let d := Nat.gcd (v i) q
  have hd_vi : d ∣ v i := Nat.gcd_dvd_left _ _
  have hd_q : d ∣ q := Nat.gcd_dvd_right _ _
  have hd_all : d ∣ speedGcd v := by
    apply Finset.dvd_gcd
    intro j _
    by_cases hij : j = i
    · exact hij ▸ hd_vi
    · exact hd_q.trans (gcdExcept_dvd hij)
  have : d ∣ 1 := by simpa [hprim] using hd_all
  exact Nat.dvd_one.mp this

/-- **Rosenfeld Lemma 5 / Trakulthongchai Lemma 4.**
If the conjecture holds for `n ≥ 2` moving runners and a primitive `(n+1)`-tuple has a
complement GCD `q ≥ 2`, then the tuple has the lonely-runner property. -/
theorem hasLR_of_gcdExcept {n : ℕ} (hn : 2 ≤ n)
    (H : LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)))
    {v : Fin (n + 1) → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hprim : speedGcd v = 1) {i₀ : Fin (n + 1)}
    (hg : 2 ≤ gcdExcept v i₀) : HasLR v := by
  let q : ℕ := gcdExcept v i₀
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hcop : Nat.Coprime (v i₀) q := coprime_of_primitive_gcdExcept hprim
  let w : Fin n → ℕ := fun j => v (i₀.succAbove j)
  have hw_inj : Function.Injective w := fun a b hab =>
    i₀.succAbove_right_injective (hinj hab)
  have hw_pos : ∀ j, 0 < w j := fun j => hpos _
  obtain ⟨t₀, ht₀, hd₀⟩ := H w hw_inj hw_pos
  obtain ⟨j0, hj0, hgrid⟩ := exists_grid_distToInt_ge_quarter hg ((v i₀ : ℝ) * t₀)
  obtain ⟨j, hj, hcong⟩ := exists_mul_mod hq0 hcop hj0
  have hgap_cast : (1 : ℝ) / ((n + 1 : ℕ) + 1) ≤ 1 / 4 := by
    have : (4 : ℝ) ≤ (n + 1 : ℕ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1 + 1)
    exact one_div_le_one_div_of_le (by norm_num) this
  have hgap'_cast : (1 : ℝ) / ((n + 1 : ℕ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    convert (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)) using 2
    push_cast
    ring
  refine ⟨t₀ + j / q, add_pos_of_pos_of_nonneg ht₀ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hqR)),
    fun k => ?_⟩
  rcases eq_or_ne k i₀ with hk | hki
  · rw [hk]
    have hmul : (v i₀ : ℝ) * (t₀ + j / q) = (v i₀ : ℝ) * t₀ + (j * v i₀ : ℕ) / q := by
      push_cast
      ring
    have : distToInt ((v i₀ : ℝ) * (t₀ + j / q)) =
        distToInt ((v i₀ : ℝ) * t₀ + j0 / q) := by
      rw [hmul, distToInt_add_div_mod _ _ q hq0, hcong]
    rw [this]
    exact le_trans hgap_cast hgrid
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
    have hdiv : q ∣ v (i₀.succAbove m) := gcdExcept_dvd (i₀.succAbove_ne m)
    have hinter : (v (i₀.succAbove m) : ℝ) * (t₀ + j / q) =
        (v (i₀.succAbove m) : ℝ) * t₀ + ((v (i₀.succAbove m) / q) * j : ℕ) := by
      have hvq : (v (i₀.succAbove m) : ℝ) = (q : ℝ) * (v (i₀.succAbove m) / q : ℕ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
      have hqR' : (q : ℝ) ≠ 0 := ne_of_gt hqR
      rw [hvq]
      field_simp [hqR']
      push_cast
      ring
    rw [hinter, distToInt_add_natCast]
    exact le_trans hgap'_cast (hd₀ m)

end LonelyRunner
