module

public import Mathlib
public import LonelyRunner.Sieve.Basic
public import LonelyRunner.Sieve.BaseDiv

@[expose] public section

/-!
# Staged Closure, Waste, KZ Prefix-Sum Pooling, and Rational Taylor Log Certificates

Adapts and unifies the analytical staged-closure and certificate-checking infrastructure from
David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`) to this repository's `LonelyRunner.Sieve` conventions
(`speedProd`, `HasLR`, `distToInt`), with self-contained rational flag/budget formulas:

* `lean/LRC17/LonelyRunner/Waste.lean`:
  `waste`, `waste_log` (plus `speedProd` variants `waste_speedProd`, `waste_log_speedProd`).
* `lean/LRC17/LonelyRunner/Staged.lean`:
  `staged_closure`, `staged_closure_best` (T8 non-circular staged bootstrap).
* `lean/LRC17/LonelyRunner/NearestPlane.lean` (§2–§4) & `FlagBound.lean` (§1, §4):
  `prod_ge_of_prefix_sum_ratio`, `kz_prod_ge_of_pooled`, `section_bound_R2`,
  `speedWeight`, `classWeightShare`, `lemma_X2_shape`,
  `lemma_X1_mass`, `lemma_X3_log_prod`, `lemma_X3_log_prod_of_X1`,
  `U_bound`, `U_sub_PD_strictMono`, `U_sub_PD_mono`, `heavy_class_closed_PD`.
* `lean/LRC17/LonelyRunner/Budget.lean` (rational formulas):
  self-contained `gq`, `den`, `deltaq`, `Rq`, `Rq_nonneg` matching `WeightedRounding`.
* `lean/LRC17/LonelyRunner/StagedBounds.lean`:
  `flagB`, `flagFdelta`, `flagFdelta_zero`, `flagC`, `flagK`, `flagTau`
  (`flagTau_16_4`, `flagK_16`, `flagK_17`), `checkPool`, `gammaFromPool`, `checkPool_iff`,
  `checkPool_16_4_7`, `gammaFromPool_16_4_7`, `RatLogCert`, `half_mul_log_lt_of_rat_cert`,
  `thmR_16_log_bound`, `SectionBoundHolds`, `checkCellFinal`, `checkAllCellsFinal`,
  `log_prod_lt_of_checkCellFinal`, `staged_cells_log_prod_lt`, `staged_cells_nat_log_prod_lt`
  (plus `speedProd` wrappers and pure-kernel `checkCellFinal_16_4_7`).

All numerical side-conditions are pure `ℚ` / `ℕ` checks evaluated in Lean's kernel (`by decide` /
`by decide +kernel`), with zero `sorry`, zero `native_decide`, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.Staged

open scoped BigOperators

/-! ## §0  Bridge to `LonelyRunner.speedProd` -/

/-- Definitional bridge from `LonelyRunner.speedProd` to `∏ i : Fin n, v i`. -/
theorem speedProd_eq_prod {n : ℕ} (v : Fin n → ℕ) :
    speedProd v = ∏ i : Fin n, v i := rfl

/-- Real cast of `speedProd v` as `∏ i : Fin n, (v i : ℝ)`. -/
theorem cast_speedProd_eq_prod {n : ℕ} (v : Fin n → ℕ) :
    (speedProd v : ℝ) = ∏ i : Fin n, (v i : ℝ) := by
  simp [speedProd_eq_prod, Nat.cast_prod]

/-- Positivity of `speedProd v` when all coordinates are positive. -/
theorem speedProd_pos {n : ℕ} {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) :
    0 < speedProd v :=
  Finset.prod_pos fun i _ => hv i

/-! ## §1  Waste Inequality (`Waste.lean`, T5) -/

section Waste

/-- **Waste inequality (T5).** If `P` is a finite set of primes dividing `∏ v` and
`g ≥ 1` divides every `v i` for `i ∈ M` with `1 ≤ |M|`, then `(∏ P) * g^(|M| - 1) ≤ ∏ v`. -/
theorem waste {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ∣ ∏ i, v i) (g : ℕ) (hg : 1 ≤ g)
    (M : Finset (Fin K)) (hM : ∀ i ∈ M, g ∣ v i) (hm : 1 ≤ M.card) :
    (∏ q ∈ P, q) * g ^ (M.card - 1) ≤ ∏ i, v i := by
  have hNpos : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv i
  have h1 : g ^ M.card ∣ ∏ i, v i := by
    have a : (∏ _i ∈ M, g) ∣ ∏ i ∈ M, v i := Finset.prod_dvd_prod_of_dvd _ _ hM
    rw [Finset.prod_const] at a
    exact a.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ M))
  have hsplit : (∏ q ∈ P.filter (fun q => q ∣ g), q) * ∏ q ∈ P.filter (fun q => ¬ q ∣ g), q
      = ∏ q ∈ P, q :=
    Finset.prod_filter_mul_prod_filter_not P (fun q => q ∣ g) (fun q => q)
  have h2 : (∏ q ∈ P.filter (fun q => q ∣ g), q) ∣ g :=
    Finset.prod_primes_dvd g (fun q hq => (hP q (Finset.mem_filter.mp hq).1).1.prime)
      (fun q hq => (Finset.mem_filter.mp hq).2)
  have h2' : (∏ q ∈ P.filter (fun q => q ∣ g), q) ≤ g := Nat.le_of_dvd (by omega) h2
  have h3 : (∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) ∣ ∏ i, v i :=
    Finset.prod_primes_dvd _ (fun q hq => (hP q (Finset.mem_filter.mp hq).1).1.prime)
      (fun q hq => (hP q (Finset.mem_filter.mp hq).1).2)
  have hcop : Nat.Coprime (g ^ M.card) (∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) := by
    refine Finset.prod_induction (fun q => q) (Nat.Coprime (g ^ M.card)) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right _
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact (Nat.Coprime.pow_right _
        ((Nat.Prime.coprime_iff_not_dvd (hP q hq'.1).1).mpr hq'.2)).symm
  have h4 : g ^ M.card * ∏ q ∈ P.filter (fun q => ¬ q ∣ g), q ≤ ∏ i, v i :=
    Nat.le_of_dvd hNpos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h3)
  have hpow : g ^ M.card = g * g ^ (M.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    (∏ q ∈ P, q) * g ^ (M.card - 1)
        = (∏ q ∈ P.filter (fun q => q ∣ g), q) *
            ((∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) * g ^ (M.card - 1)) := by
          rw [← hsplit]; ring
    _ ≤ g * ((∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) * g ^ (M.card - 1)) :=
          Nat.mul_le_mul_right _ h2'
    _ = g ^ M.card * ∏ q ∈ P.filter (fun q => ¬ q ∣ g), q := by
          rw [hpow]; ring
    _ ≤ ∏ i, v i := h4

/-- `speedProd` variant of `waste`. -/
theorem waste_speedProd {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ∣ speedProd v) (g : ℕ) (hg : 1 ≤ g)
    (M : Finset (Fin n)) (hM : ∀ i ∈ M, g ∣ v i) (hm : 1 ≤ M.card) :
    (∏ q ∈ P, q) * g ^ (M.card - 1) ≤ speedProd v := by
  rw [speedProd_eq_prod]
  exact waste v hv P (fun q hq => by simpa [speedProd_eq_prod] using hP q hq) g hg M hM hm

/-- Logarithmic form of `waste`: `log (∏ P) + (|M| - 1) * log g ≤ log (∏ v)`. -/
theorem waste_log {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ∣ ∏ i, v i) (g : ℕ) (hg : 1 ≤ g)
    (M : Finset (Fin K)) (hM : ∀ i ∈ M, g ∣ v i) (hm : 1 ≤ M.card) :
    Real.log ((∏ q ∈ P, q : ℕ) : ℝ) + ((M.card : ℝ) - 1) * Real.log (g : ℝ)
      ≤ Real.log ((∏ i, v i : ℕ) : ℝ) := by
  have h := waste v hv P hP g hg M hM hm
  have hPpos : 0 < ∏ q ∈ P, q := Finset.prod_pos fun q hq => (hP q hq).1.pos
  have hgpos : 0 < g := by omega
  have hPne : ((∏ q ∈ P, q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
  have hgne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
  have hle : (((∏ q ∈ P, q) * g ^ (M.card - 1) : ℕ) : ℝ) ≤ ((∏ i, v i : ℕ) : ℝ) := by
    exact_mod_cast h
  have hpos : (0 : ℝ) < (((∏ q ∈ P, q) * g ^ (M.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hPpos (pow_pos hgpos _)
  have hlog := Real.log_le_log hpos hle
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hPne (pow_ne_zero _ hgne), Real.log_pow,
    Nat.cast_sub hm, Nat.cast_one] at hlog
  exact hlog

/-- `speedProd` variant of `waste_log`. -/
theorem waste_log_speedProd {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ∣ speedProd v) (g : ℕ) (hg : 1 ≤ g)
    (M : Finset (Fin n)) (hM : ∀ i ∈ M, g ∣ v i) (hm : 1 ≤ M.card) :
    Real.log ((∏ q ∈ P, q : ℕ) : ℝ) + ((M.card : ℝ) - 1) * Real.log (g : ℝ)
      ≤ Real.log (speedProd v : ℝ) := by
  rw [speedProd_eq_prod]
  exact waste_log v hv P (fun q hq => by simpa [speedProd_eq_prod] using hP q hq) g hg M hM hm

end Waste

/-! ## §2  Staged Closure (`Staged.lean`, T8) -/

section StagedT8

/-- **Staged closure (T8).** Non-circular multi-stage bootstrap via case split on `B ≤ L`. -/
theorem staged_closure {Λ : Type*} (L B : ℝ) (Sat : (Λ → ℝ) → Prop) (F : ℕ → Λ → ℝ)
    (Bound : (Λ → ℝ) → ℝ)
    (h0 : B ≤ L → Sat (F 0))
    (hstep : ∀ t, B ≤ L → Sat (F t) → Sat (F (t + 1)))
    (hbound : ∀ G, Sat G → L < Bound G) (T : ℕ) :
    L < max B (Bound (F T)) := by
  by_cases h : B ≤ L
  · have hsat : ∀ t, Sat (F t) := by
      intro t
      induction t with
      | zero => exact h0 h
      | succ t ih => exact hstep t h ih
    exact lt_max_of_lt_right (hbound _ (hsat T))
  · exact lt_max_of_lt_left (not_le.mp h)

/-- With increasing thresholds and an antitone bound, the last stage gives the best bound. -/
theorem staged_closure_best {Λ : Type*} (B : ℝ) (F : ℕ → Λ → ℝ) (Bound : (Λ → ℝ) → ℝ)
    (hF : Monotone F) (hB : Antitone Bound) {t T : ℕ} (htT : t ≤ T) :
    max B (Bound (F T)) ≤ max B (Bound (F t)) :=
  max_le_max le_rfl (hB (hF htT))

end StagedT8

/-! ## §3  Z15 Lemma A.1 — KZ Prefix-Sum Pooling and Section Bound (Lemma R2) -/

section KZPooling

/-- Finite AM–GM inequality (`∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / |s|)^|s|`) on a nonempty
`Finset`, proved from Mathlib's weighted AM–GM `Real.geom_mean_le_arith_mean_weighted`. -/
private theorem prod_le_avg_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hs_ne : s.card ≠ 0 := hs.card_pos.ne'
  let w : ι → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hw : ∀ i ∈ s, 0 ≤ w i := fun _ _ => inv_nonneg.mpr hs_pos.le
  have hw' : ∑ i ∈ s, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted s w f hw hw' hf
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _) ham s.card
  have hlhs : (∏ i ∈ s, f i ^ w i) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi)]
    simp [w, inv_mul_cancel₀ hs_pos.ne']
  have hrhs : ∑ i ∈ s, w i * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    simp [w, ← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- Single-block product inequality via Chebyshev's sum inequality and AM–GM:
if `0 < ρ < 1`, `x, y : Fin m → ℝ` are positive, `y_{k+1} = ρ * y_k`, `x_{k+1} ≤ ρ * x_k`, and
`∑ x_k ≤ ∑ y_k`, then `∏ x_k ≤ ∏ y_k`. -/
private theorem prod_le_of_geom_ratio {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ < 1)
    (x y : Fin m → ℝ) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (hy_geom : ∀ (k : Fin m) (h : k.val + 1 < m), y ⟨k.val + 1, h⟩ = ρ * y k)
    (hx_dec : ∀ (k : Fin m) (h : k.val + 1 < m), x ⟨k.val + 1, h⟩ ≤ ρ * x k)
    (hsum : ∑ k : Fin m, x k ≤ ∑ k : Fin m, y k) :
    ∏ k : Fin m, x k ≤ ∏ k : Fin m, y k := by
  cases m with
  | zero => simp
  | succ m =>
    let M := m + 1
    let r : Fin M → ℝ := fun k => x k / y k
    have hr_pos : ∀ k : Fin M, 0 < r k := fun k => div_pos (hx k) (hy k)
    have hy_step : ∀ n : ℕ, ∀ (h : n + 1 < M), y ⟨n + 1, h⟩ ≤ y ⟨n, Nat.lt_of_succ_lt h⟩ := by
      intro n h
      have heq := hy_geom ⟨n, Nat.lt_of_succ_lt h⟩ h
      have hpos := hy ⟨n, Nat.lt_of_succ_lt h⟩
      nlinarith
    have hr_step : ∀ n : ℕ, ∀ (h : n + 1 < M), r ⟨n + 1, h⟩ ≤ r ⟨n, Nat.lt_of_succ_lt h⟩ := by
      intro n h
      let k₀ : Fin M := ⟨n, Nat.lt_of_succ_lt h⟩
      show x ⟨n + 1, h⟩ / y ⟨n + 1, h⟩ ≤ x k₀ / y k₀
      rw [hy_geom k₀ h]
      calc
        x ⟨n + 1, h⟩ / (ρ * y k₀)
            ≤ (ρ * x k₀) / (ρ * y k₀) :=
              div_le_div_of_nonneg_right (hx_dec k₀ h) (mul_pos hρ0 (hy k₀)).le
        _ = x k₀ / y k₀ := mul_div_mul_left (x k₀) (y k₀) hρ0.ne'
    have hanti_of_step : ∀ f : Fin M → ℝ,
        (∀ n : ℕ, ∀ h : n + 1 < M, f ⟨n + 1, h⟩ ≤ f ⟨n, Nat.lt_of_succ_lt h⟩) →
        ∀ i j : Fin M, i ≤ j → f j ≤ f i := by
      intro f hstep i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
      have haux : ∀ d : ℕ, ∀ h : i.val + d < M, f ⟨i.val + d, h⟩ ≤ f i := by
        intro d
        induction d with
        | zero => intro h; simp
        | succ d ih =>
          intro h
          have h1 := hstep (i.val + d) h
          have h2 := ih (Nat.lt_of_succ_lt h)
          exact h1.trans h2
      have hj_eq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
      rw [hj_eq]
      exact haux d (hd ▸ j.isLt)
    have hy_anti := hanti_of_step y hy_step
    have hr_anti := hanti_of_step r hr_step
    have hcheb_nonneg :
        0 ≤ ∑ i : Fin M, ∑ j : Fin M, (r i - r j) * (y i - y j) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      rcases le_total i j with hij | hji
      · exact mul_nonneg (sub_nonneg.mpr (hr_anti i j hij)) (sub_nonneg.mpr (hy_anti i j hij))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hr_anti j i hji)) (sub_nonpos.mpr (hy_anti j i hji))
    have hry_eq : ∀ k : Fin M, r k * y k = x k := fun k => div_mul_cancel₀ (x k) (hy k).ne'
    have hcheb_expand :
        ∑ i : Fin M, ∑ j : Fin M, (r i - r j) * (y i - y j) =
          2 * ((M : ℝ) * (∑ k : Fin M, x k) - (∑ k : Fin M, r k) * (∑ k : Fin M, y k)) := by
      have hinner : ∀ i : Fin M,
          ∑ j : Fin M, (r i - r j) * (y i - y j) =
            (M : ℝ) * (r i * y i) - r i * (∑ j : Fin M, y j) -
              y i * (∑ j : Fin M, r j) + ∑ j : Fin M, x j := by
        intro i
        have hpt : ∀ j : Fin M,
            (r i - r j) * (y i - y j) =
              r i * y i - r i * y j - y i * r j + x j := by
          intro j
          rw [← hry_eq j]
          ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hinner, hry_eq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hy_sum_pos : 0 < ∑ k : Fin M, y k :=
      Finset.sum_pos (fun k _ => hy k) ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
    have hr_sum_le : ∑ k : Fin M, r k ≤ (M : ℝ) := by
      have h1 : (∑ k : Fin M, r k) * (∑ k : Fin M, y k) ≤ (M : ℝ) * (∑ k : Fin M, x k) := by
        linarith
      have h2 : (M : ℝ) * (∑ k : Fin M, x k) ≤ (M : ℝ) * (∑ k : Fin M, y k) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M)
      exact le_of_mul_le_mul_right (h1.trans h2) hy_sum_pos
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hr_avg_le : (∑ k : Fin M, r k) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hr_sum_le
    have hr_avg_nonneg : 0 ≤ (∑ k : Fin M, r k) / (M : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ => (hr_pos k).le) hM_pos.le
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
    have hamgm := prod_le_avg_pow Finset.univ hne r (fun k _ => (hr_pos k).le)
    rw [Finset.card_univ, Fintype.card_fin] at hamgm
    have hr_prod_le : ∏ k : Fin M, r k ≤ 1 :=
      hamgm.trans ((pow_le_pow_left₀ hr_avg_nonneg hr_avg_le M).trans (by norm_num))
    calc
      ∏ k : Fin M, x k = ∏ k : Fin M, (r k * y k) :=
        Finset.prod_congr rfl fun k _ => (hry_eq k).symm
      _ = (∏ k : Fin M, r k) * (∏ k : Fin M, y k) := Finset.prod_mul_distrib
      _ ≤ 1 * (∏ k : Fin M, y k) :=
        mul_le_mul_of_nonneg_right hr_prod_le (Finset.prod_nonneg fun k _ => (hy k).le)
      _ = ∏ k : Fin M, y k := one_mul _

private theorem continuous_finset_sum_apply {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∑ i ∈ s, t i) := by
  have h : Continuous (∑ i ∈ s, fun t : Fin M → ℝ => t i) := by
    refine Finset.sum_induction (fun i (t : Fin M → ℝ) => t i) Continuous ?_ continuous_const ?_
    · intro f g hf hg
      exact hf.add hg
    · intro i _
      exact continuous_apply i
  have heq : (fun t : Fin M → ℝ => ∑ i ∈ s, t i) = ∑ i ∈ s, fun t => t i := by
    ext t; simp [Finset.sum_apply]
  rwa [heq]

private theorem continuous_finset_prod_apply {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∏ i ∈ s, t i) := by
  have h : Continuous (∏ i ∈ s, fun t : Fin M → ℝ => t i) := by
    refine Finset.prod_induction (fun i (t : Fin M → ℝ) => t i) Continuous ?_ continuous_const ?_
    · intro f g hf hg
      exact hf.mul hg
    · intro i _
      exact continuous_apply i
  have heq : (fun t : Fin M → ℝ => ∏ i ∈ s, t i) = ∏ i ∈ s, fun t => t i := by
    ext t; simp [Finset.prod_apply]
  rwa [heq]

/-- Compactness step for Z15 Lemma A.1: if some feasible `t` has `∏ t_i < ∏ d_i`, there exists a
positive feasible `tStar` with `∏ tStar_i < ∏ d_i` that globally minimizes `∏ t'_i` among all
feasible `t'`. -/
private theorem exists_min_feasible {m₀ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t d : Fin (m₀ + 1) → ℝ) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t i ≤ t ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i)
    (hlt_prod : ∏ i : Fin (m₀ + 1), t i < ∏ i : Fin (m₀ + 1), d i) :
    ∃ tStar : Fin (m₀ + 1) → ℝ,
      (∀ i, 0 < tStar i) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩) ∧
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tStar i) ∧
      (∏ i : Fin (m₀ + 1), tStar i < ∏ i : Fin (m₀ + 1), d i) ∧
      (∀ t' : Fin (m₀ + 1) → ℝ,
        (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
        (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
        ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i) := by
  let P : ℝ := ∏ i : Fin (m₀ + 1), d i
  let i0 : Fin (m₀ + 1) := ⟨0, Nat.succ_pos m₀⟩
  let L : ℝ := ρ ^ m₀ * d i0
  have hL_pos : 0 < L := mul_pos (pow_pos hρ0 m₀) (hd_pos i0)
  let U : ℝ := P / L ^ m₀
  have hfeas_lower : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∀ i : Fin (m₀ + 1), L ≤ t' i := by
    intro t' hkz' hpr' i
    have h0 : d i0 ≤ t' i0 := by
      have hp0 := hpr' i0
      have hIic0 : Finset.Iic i0 = {i0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton]
        exact ⟨fun hj => Fin.ext (Nat.eq_zero_of_le_zero hj), fun hj => hj ▸ le_rfl⟩
      simpa [hIic0] using hp0
    have hpow_i : ∀ n : ℕ, ∀ hn : n < m₀ + 1, ρ ^ n * d i0 ≤ t' ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro hn; simpa [i0] using h0
      | succ n ihn =>
        intro hn
        have hprev := ihn (Nat.lt_of_succ_lt hn)
        have hstep := hkz' ⟨n, Nat.lt_of_succ_lt hn⟩ hn
        calc
          ρ ^ (n + 1) * d i0 = ρ * (ρ ^ n * d i0) := by ring
          _ ≤ ρ * t' ⟨n, Nat.lt_of_succ_lt hn⟩ := mul_le_mul_of_nonneg_left hprev hρ0.le
          _ ≤ t' ⟨n + 1, hn⟩ := hstep
    have hpow_mono : ρ ^ m₀ ≤ ρ ^ i.val :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_of_lt_succ i.isLt)
    exact (mul_le_mul_of_nonneg_right hpow_mono (hd_pos i0).le).trans (hpow_i i.val i.isLt)
  have hfeas_upper : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ i : Fin (m₀ + 1), L ≤ t' i) → (∏ i : Fin (m₀ + 1), t' i ≤ P) →
      ∀ k : Fin (m₀ + 1), t' k ≤ U := by
    intro t' ht'L ht'P k
    have hLm_pos : 0 < L ^ m₀ := pow_pos hL_pos m₀
    rw [le_div_iff₀ hLm_pos]
    have herase : L ^ m₀ * t' k ≤ ∏ i : Fin (m₀ + 1), t' i := by
      rw [← Finset.mul_prod_erase Finset.univ t' (Finset.mem_univ k), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hL_pos.le.trans (ht'L k))
      calc
        L ^ m₀ = ∏ _i ∈ Finset.univ.erase k, L := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
          simp
        _ ≤ ∏ i ∈ Finset.univ.erase k, t' i := by
          gcongr with i _
          exact ht'L i
    linarith
  let box : Set (Fin (m₀ + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc L U
  let C1 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), {t' | ρ * t' i ≤ t' ⟨i.val + 1, h⟩}
  let C2 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ k : Fin (m₀ + 1), {t' | (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i}
  let C3 : Set (Fin (m₀ + 1) → ℝ) := {t' | ∏ i : Fin (m₀ + 1), t' i ≤ P}
  let S : Set (Fin (m₀ + 1) → ℝ) := box ∩ (C1 ∩ (C2 ∩ C3))
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hC1_closed : IsClosed C1 :=
    isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le (continuous_const.mul (continuous_apply i))
        (continuous_apply (⟨i.val + 1, h⟩ : Fin (m₀ + 1)))
  have hC2_closed : IsClosed C2 :=
    isClosed_iInter fun k =>
      isClosed_le continuous_const (continuous_finset_sum_apply (Finset.Iic k))
  have hC3_closed : IsClosed C3 :=
    isClosed_le (continuous_finset_prod_apply Finset.univ) continuous_const
  have hS_comp : IsCompact S :=
    hbox_comp.inter_right (hC1_closed.inter (hC2_closed.inter hC3_closed))
  have ht_in_S : t ∈ S := by
    have htL := hfeas_lower t ht_kz hpref
    have htU := hfeas_upper t htL hlt_prod.le
    refine ⟨fun i _ => ⟨htL i, htU i⟩, ?_, ?_, hlt_prod.le⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ht_kz
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]
      exact hpref
  have hcont_prod : ContinuousOn (fun t' : Fin (m₀ + 1) → ℝ => ∏ i : Fin (m₀ + 1), t' i) S :=
    (continuous_finset_prod_apply Finset.univ).continuousOn
  rcases hS_comp.exists_isMinOn ⟨t, ht_in_S⟩ hcont_prod with ⟨tStar, htStarS, hmin⟩
  rcases htStarS with ⟨htStar_box, htStar_C1, htStar_C2, _⟩
  have htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩ := by
    simpa [C1] using htStar_C1
  have htStar_pref : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tStar i := by
    simpa [C2] using htStar_C2
  have htStar_pos : ∀ i : Fin (m₀ + 1), 0 < tStar i :=
    fun i => hL_pos.trans_le (htStar_box i (Set.mem_univ i)).1
  have htStar_lt_P : ∏ i : Fin (m₀ + 1), tStar i < P :=
    (isMinOn_iff.mp hmin t ht_in_S).trans_lt hlt_prod
  refine ⟨tStar, htStar_pos, htStar_kz, htStar_pref, htStar_lt_P, ?_⟩
  intro t' hkz' hpr'
  by_contra hlt'
  push Not at hlt'
  have ht'P : ∏ i : Fin (m₀ + 1), t' i ≤ P := (hlt'.trans htStar_lt_P).le
  have ht'L := hfeas_lower t' hkz' hpr'
  have ht'U := hfeas_upper t' ht'L ht'P
  have ht'S : t' ∈ S := by
    refine ⟨fun i _ => ⟨ht'L i, ht'U i⟩, ?_, ?_, ht'P⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]; exact hkz'
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]; exact hpr'
  linarith [isMinOn_iff.mp hmin t' ht'S]

/-- Substep B1 of Z15 Lemma A.1: if `tStar` minimizes `∏ t'_i` among feasible sequences and every
strict prefix `k` (`k.val + 1 < m₀ + 1`) has strict slack, then the full sum is active:
`∑_i tStar_i = ∑_i d_i`. -/
private theorem full_sum_eq_of_strict_prefixes {m₀ : ℕ} {ρ : ℝ} (_hρ0 : 0 < ρ)
    (tStar d : Fin (m₀ + 1) → ℝ)
    (htStar_pos : ∀ i, 0 < tStar i) (hd_pos : ∀ i, 0 < d i)
    (htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩)
    (htStar_pref : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tStar i)
    (htStar_opt : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i)
    (hslack : ∀ k : Fin (m₀ + 1), k.val + 1 < m₀ + 1 →
      ∑ i ∈ Finset.Iic k, d i < ∑ i ∈ Finset.Iic k, tStar i) :
    ∑ i : Fin (m₀ + 1), tStar i = ∑ i : Fin (m₀ + 1), d i := by
  have hIic_last : ∀ f : Fin (m₀ + 1) → ℝ,
      ∑ i ∈ Finset.Iic ⟨m₀, Nat.lt_succ_self m₀⟩, f i = ∑ i : Fin (m₀ + 1), f i := by
    intro f
    have hset : Finset.Iic (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_of_lt_succ i.isLt
    rw [hset]
  apply le_antisymm _ (by simpa [hIic_last] using htStar_pref ⟨m₀, Nat.lt_succ_self m₀⟩)
  by_contra hgt
  push Not at hgt
  have hall_lt : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) < ∑ i ∈ Finset.Iic k, tStar i := by
    intro k
    by_cases hk : k.val + 1 < m₀ + 1
    · exact hslack k hk
    · have hk_lt := k.isLt
      have hk_last : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp; omega)
      rw [hk_last, hIic_last, hIic_last]
      exact hgt
  let i0 : Fin (m₀ + 1) := ⟨0, Nat.succ_pos m₀⟩
  have hne_univ : (Finset.univ : Finset (Fin (m₀ + 1))).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  let α : ℝ := Finset.univ.sup' hne_univ
    fun k => (∑ i ∈ Finset.Iic k, d i) / (∑ i ∈ Finset.Iic k, tStar i)
  have hsum_tStar_pos : ∀ k : Fin (m₀ + 1), 0 < ∑ i ∈ Finset.Iic k, tStar i :=
    fun k => Finset.sum_pos (fun i _ => htStar_pos i) ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  have hα_pos : 0 < α := by
    have h0_pos : 0 < (∑ i ∈ Finset.Iic i0, d i) / (∑ i ∈ Finset.Iic i0, tStar i) :=
      div_pos (Finset.sum_pos (fun i _ => hd_pos i) ⟨i0, Finset.mem_Iic.mpr le_rfl⟩)
        (hsum_tStar_pos i0)
    exact h0_pos.trans_le (Finset.le_sup'
      (fun k => (∑ i ∈ Finset.Iic k, d i) / (∑ i ∈ Finset.Iic k, tStar i))
      (Finset.mem_univ i0))
  have hα_lt_one : α < 1 := by
    rw [Finset.sup'_lt_iff]
    intro k _
    exact (div_lt_one (hsum_tStar_pos k)).mpr (hall_lt k)
  let t' : Fin (m₀ + 1) → ℝ := fun i => α * tStar i
  have ht'_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * t' i ≤ t' ⟨i.val + 1, h⟩ := by
    intro i h
    change ρ * (α * tStar i) ≤ α * tStar ⟨i.val + 1, h⟩
    calc
      ρ * (α * tStar i) = α * (ρ * tStar i) := by ring
      _ ≤ α * tStar ⟨i.val + 1, h⟩ := mul_le_mul_of_nonneg_left (htStar_kz i h) hα_pos.le
  have ht'_pref : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i := by
    intro k
    have hle_α : (∑ i ∈ Finset.Iic k, d i) / (∑ i ∈ Finset.Iic k, tStar i) ≤ α :=
      Finset.le_sup'
        (fun r => (∑ i ∈ Finset.Iic r, d i) / (∑ i ∈ Finset.Iic r, tStar i))
        (Finset.mem_univ k)
    have hmul := (div_le_iff₀ (hsum_tStar_pos k)).mp hle_α
    simpa [t', Finset.mul_sum] using hmul
  have hopt := htStar_opt t' ht'_kz ht'_pref
  have hprod_t' : ∏ i : Fin (m₀ + 1), t' i = α ^ (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
    simp only [t']
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_lt : α ^ (m₀ + 1) < 1 := pow_lt_one₀ hα_pos.le hα_lt_one (Nat.succ_ne_zero m₀)
  have hprod_pos : 0 < ∏ i : Fin (m₀ + 1), tStar i := Finset.prod_pos fun i _ => htStar_pos i
  have hlt_opt : ∏ i : Fin (m₀ + 1), t' i < ∏ i : Fin (m₀ + 1), tStar i := by
    rw [hprod_t']
    nlinarith [hpow_lt, hprod_pos]
  linarith

/-- Substep B2 of Z15 Lemma A.1: if `tStar` minimizes `∏ t'_i` among feasible sequences, every
strict prefix has strict slack, and `∑_i tStar_i = ∑_i d_i`, then every consecutive KZ inequality is
an equality: `tStar_{i+1} = ρ * tStar_i`. -/
private theorem geom_of_strict_prefixes {m₀ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (tStar d : Fin (m₀ + 1) → ℝ)
    (htStar_pos : ∀ i, 0 < tStar i)
    (htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩)
    (htStar_opt : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i)
    (hslack : ∀ k : Fin (m₀ + 1), k.val + 1 < m₀ + 1 →
      ∑ i ∈ Finset.Iic k, d i < ∑ i ∈ Finset.Iic k, tStar i)
    (hfull_eq : ∑ i : Fin (m₀ + 1), tStar i = ∑ i : Fin (m₀ + 1), d i)
    (s : Fin (m₀ + 1)) (hs : s.val + 1 < m₀ + 1) :
    tStar ⟨s.val + 1, hs⟩ = ρ * tStar s := by
  apply le_antisymm _ (htStar_kz s hs)
  by_contra hgt_s
  push Not at hgt_s
  have hIic_last : ∀ f : Fin (m₀ + 1) → ℝ,
      ∑ i ∈ Finset.Iic ⟨m₀, Nat.lt_succ_self m₀⟩, f i = ∑ i : Fin (m₀ + 1), f i := by
    intro f
    have hset : Finset.Iic (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_of_lt_succ i.isLt
    rw [hset]
  have hsR_ne : (Finset.Iic s)ᶜ.Nonempty := by
    refine ⟨⟨s.val + 1, hs⟩, ?_⟩
    simp only [Finset.mem_compl, Finset.mem_Iic]
    change ¬ (s.val + 1 ≤ s.val)
    omega
  set S₁ : ℝ := ∑ i ∈ Finset.Iic s, tStar i
  set S₂ : ℝ := ∑ i ∈ (Finset.Iic s)ᶜ, tStar i
  have hS₁_pos : 0 < S₁ :=
    Finset.sum_pos (fun i _ => htStar_pos i) ⟨s, Finset.mem_Iic.mpr le_rfl⟩
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun i _ => htStar_pos i) hsR_ne
  set gap_s : ℝ := tStar ⟨s.val + 1, hs⟩ - ρ * tStar s
  have hgap_pos : 0 < gap_s := sub_pos.mpr hgt_s
  set coeff_s : ℝ := ρ * tStar s / S₁ + tStar ⟨s.val + 1, hs⟩ / S₂
  have hcoeff_pos : 0 < coeff_s :=
    add_pos (div_pos (mul_pos hρ0 (htStar_pos s)) hS₁_pos)
      (div_pos (htStar_pos ⟨s.val + 1, hs⟩) hS₂_pos)
  let strictSet : Finset (Fin (m₀ + 1)) := Finset.univ.filter fun k => k.val + 1 < m₀ + 1
  have hstrict_ne : strictSet.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  set minSlack : ℝ := strictSet.inf' hstrict_ne
    fun k => (∑ i ∈ Finset.Iic k, tStar i) - (∑ i ∈ Finset.Iic k, d i)
  have hminSlack_pos : 0 < minSlack := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    exact sub_pos.mpr (hslack k (Finset.mem_filter.mp hk).2)
  set ε : ℝ := min (min (S₁ / 2) (S₂ / 2)) (min (gap_s / (2 * coeff_s)) (minSlack / 4))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min ?_ (by linarith))
    exact div_pos hgap_pos (by linarith)
  have hε_S₁ : ε ≤ S₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_S₂ : ε ≤ S₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_gap : ε ≤ gap_s / (2 * coeff_s) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_slack : ε ≤ minSlack / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let tu : ℝ → Fin (m₀ + 1) → ℝ := fun u i =>
    if i ≤ s then (1 + u / S₁) * tStar i else (1 - u / S₂) * tStar i
  have htu_feas : ∀ u : ℝ, |u| ≤ ε →
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * tu u i ≤ tu u ⟨i.val + 1, h⟩) ∧
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tu u i) := by
    intro u hu
    have hu1 : |u| ≤ S₁ / 2 := hu.trans hε_S₁
    have hu2 : |u| ≤ S₂ / 2 := hu.trans hε_S₂
    have hfac1 : 0 < 1 + u / S₁ := by
      have h := (abs_le.mp hu1).1
      have hdiv : -(1 / 2 : ℝ) ≤ u / S₁ := by
        rw [le_div_iff₀ hS₁_pos]; linarith
      linarith
    have hfac2 : 0 < 1 - u / S₂ := by
      have h := (abs_le.mp hu2).2
      have hdiv : u / S₂ ≤ 1 / 2 := by
        rw [div_le_iff₀ hS₂_pos]; linarith
      linarith
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases his : i.val < s.val
      · have hi_le : i ≤ s := le_of_lt his
        have hisucc_le : (⟨i.val + 1, hi⟩ : Fin (m₀ + 1)) ≤ s := his
        simp only [tu, hi_le, hisucc_le, ↓reduceIte]
        calc
          ρ * ((1 + u / S₁) * tStar i) = (1 + u / S₁) * (ρ * tStar i) := by ring
          _ ≤ (1 + u / S₁) * tStar ⟨i.val + 1, hi⟩ :=
            mul_le_mul_of_nonneg_left (htStar_kz i hi) hfac1.le
      · by_cases hieq : i = s
        · subst hieq
          have hisucc_not : ¬ ((⟨i.val + 1, hi⟩ : Fin (m₀ + 1)) ≤ i) := by
            change ¬ (i.val + 1 ≤ i.val); omega
          simp only [tu, le_rfl, hisucc_not, ↓reduceIte]
          have hu_coeff : u * coeff_s ≤ gap_s := by
            have h1 : |u| * coeff_s ≤ (gap_s / (2 * coeff_s)) * coeff_s :=
              mul_le_mul_of_nonneg_right (hu.trans hε_gap) hcoeff_pos.le
            have h2 : (gap_s / (2 * coeff_s)) * coeff_s = gap_s / 2 := by
              field_simp [hcoeff_pos.ne']
            have h3 : u * coeff_s ≤ |u| * coeff_s :=
              mul_le_mul_of_nonneg_right (le_abs_self u) hcoeff_pos.le
            linarith
          have hexp :
              (1 - u / S₂) * tStar ⟨i.val + 1, hi⟩ - ρ * ((1 + u / S₁) * tStar i) =
                gap_s - u * coeff_s := by
            simp only [gap_s, coeff_s]
            ring
          linarith
        · have hi_gt : s.val < i.val := by
            have hne : i.val ≠ s.val := fun h => hieq (Fin.ext h)
            omega
          have hi_not : ¬ (i ≤ s) := by change ¬ (i.val ≤ s.val); omega
          have hisucc_not : ¬ ((⟨i.val + 1, hi⟩ : Fin (m₀ + 1)) ≤ s) := by
            change ¬ (i.val + 1 ≤ s.val); omega
          simp only [tu, hi_not, hisucc_not, ↓reduceIte]
          calc
            ρ * ((1 - u / S₂) * tStar i) = (1 - u / S₂) * (ρ * tStar i) := by ring
            _ ≤ (1 - u / S₂) * tStar ⟨i.val + 1, hi⟩ :=
              mul_le_mul_of_nonneg_left (htStar_kz i hi) hfac2.le
    · intro k
      by_cases hk : k.val + 1 < m₀ + 1
      · have hdiff_le :
            ∑ i ∈ Finset.Iic k, |tu u i - tStar i| ≤ 2 * |u| := by
          have hsub_univ :
              ∑ i ∈ Finset.Iic k, |tu u i - tStar i| ≤
                ∑ i : Fin (m₀ + 1), |tu u i - tStar i| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
          have htot : ∑ i : Fin (m₀ + 1), |tu u i - tStar i| = 2 * |u| := by
            rw [← Finset.sum_compl_add_sum (Finset.Iic s)]
            have honL :
                ∑ i ∈ Finset.Iic s, |tu u i - tStar i| = |u| := by
              have hpt : ∀ i ∈ Finset.Iic s, |tu u i - tStar i| = (|u| / S₁) * tStar i := by
                intro i hi
                have his : i ≤ s := Finset.mem_Iic.mp hi
                have h1 : tu u i - tStar i = (u / S₁) * tStar i := by
                  simp only [tu, his, ↓reduceIte]; ring
                rw [h1, abs_mul, abs_div, abs_of_pos hS₁_pos, abs_of_pos (htStar_pos i)]
              rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
              exact div_mul_cancel₀ |u| hS₁_pos.ne'
            have honR :
                ∑ i ∈ (Finset.Iic s)ᶜ, |tu u i - tStar i| = |u| := by
              have hpt : ∀ i ∈ (Finset.Iic s)ᶜ, |tu u i - tStar i| = (|u| / S₂) * tStar i := by
                intro i hi
                have his : ¬ (i ≤ s) := by simpa using hi
                have h1 : tu u i - tStar i = -(u / S₂) * tStar i := by
                  simp only [tu, his, ↓reduceIte]; ring
                rw [h1, abs_mul, abs_neg, abs_div, abs_of_pos hS₂_pos, abs_of_pos (htStar_pos i)]
              rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
              exact div_mul_cancel₀ |u| hS₂_pos.ne'
            rw [honR, honL]
            ring
          linarith
        have hsum_diff :
            (∑ i ∈ Finset.Iic k, tStar i) - (∑ i ∈ Finset.Iic k, tu u i) ≤
              ∑ i ∈ Finset.Iic k, |tu u i - tStar i| := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_sub_comm]
          exact le_abs_self _
        have hk_mem : k ∈ strictSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hk_slack :
            minSlack ≤ (∑ i ∈ Finset.Iic k, tStar i) - (∑ i ∈ Finset.Iic k, d i) :=
          Finset.inf'_le _ hk_mem
        linarith
      · have hk_lt := k.isLt
        have hk_last : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp; omega)
        rw [hk_last, hIic_last, hIic_last, ← hfull_eq]
        apply le_of_eq
        rw [← Finset.sum_compl_add_sum (Finset.Iic s), ← Finset.sum_compl_add_sum (Finset.Iic s)]
        have honL : ∑ i ∈ Finset.Iic s, tu u i = (1 + u / S₁) * S₁ := by
          have hpt : ∀ i ∈ Finset.Iic s, tu u i = (1 + u / S₁) * tStar i := by
            intro i hi
            simp [tu, Finset.mem_Iic.mp hi]
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        have honR : ∑ i ∈ (Finset.Iic s)ᶜ, tu u i = (1 - u / S₂) * S₂ := by
          have hpt : ∀ i ∈ (Finset.Iic s)ᶜ, tu u i = (1 - u / S₂) * tStar i := by
            intro i hi
            have his : ¬ (i ≤ s) := by simpa using hi
            simp [tu, his]
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        change S₂ + S₁ = (∑ i ∈ (Finset.Iic s)ᶜ, tu u i) + (∑ i ∈ Finset.Iic s, tu u i)
        rw [honR, honL]
        field_simp [hS₁_pos.ne', hS₂_pos.ne']
        ring
  have hfeas_pos := htu_feas ε (by rw [abs_of_pos hε_pos])
  have hfeas_neg := htu_feas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hopt_pos := htStar_opt (tu ε) hfeas_pos.1 hfeas_pos.2
  have hopt_neg := htStar_opt (tu (-ε)) hfeas_neg.1 hfeas_neg.2
  have hpt_prod_le : ∀ i : Fin (m₀ + 1), tu ε i * tu (-ε) i ≤ (tStar i) ^ 2 := by
    intro i
    by_cases his : i ≤ s
    · simp only [tu, his, ↓reduceIte]
      have heq : (1 + ε / S₁) * tStar i * ((1 + (-ε) / S₁) * tStar i) =
          (tStar i) ^ 2 - (ε / S₁) ^ 2 * (tStar i) ^ 2 := by ring
      have hsq_nonneg : 0 ≤ (ε / S₁) ^ 2 * (tStar i) ^ 2 := by positivity
      linarith
    · simp only [tu, his, ↓reduceIte]
      have heq : (1 - ε / S₂) * tStar i * ((1 - (-ε) / S₂) * tStar i) =
          (tStar i) ^ 2 - (ε / S₂) ^ 2 * (tStar i) ^ 2 := by ring
      have hsq_nonneg : 0 ≤ (ε / S₂) ^ 2 * (tStar i) ^ 2 := by positivity
      linarith
  have hpt_prod_pos : ∀ i : Fin (m₀ + 1), 0 < tu ε i * tu (-ε) i := by
    intro i
    by_cases his : i ≤ s
    · simp only [tu, his, ↓reduceIte]
      have h1 : 0 < 1 + ε / S₁ := by positivity
      have h2 : 0 < 1 + (-ε) / S₁ := by
        have hdiv : ε / S₁ ≤ 1 / 2 := by
          rw [div_le_iff₀ hS₁_pos]; linarith
        rw [neg_div]
        linarith
      exact mul_pos (mul_pos h1 (htStar_pos i)) (mul_pos h2 (htStar_pos i))
    · simp only [tu, his, ↓reduceIte]
      have h1 : 0 < 1 - ε / S₂ := by
        have hdiv : ε / S₂ ≤ 1 / 2 := by
          rw [div_le_iff₀ hS₂_pos]; linarith
        linarith
      have h2 : 0 < 1 - (-ε) / S₂ := by
        have hdiv : 0 < ε / S₂ := div_pos hε_pos hS₂_pos
        rw [neg_div]
        linarith
      exact mul_pos (mul_pos h1 (htStar_pos i)) (mul_pos h2 (htStar_pos i))
  have hs_strict : tu ε s * tu (-ε) s < (tStar s) ^ 2 := by
    simp only [tu, le_rfl, ↓reduceIte]
    have heq : (1 + ε / S₁) * tStar s * ((1 + (-ε) / S₁) * tStar s) =
        (tStar s) ^ 2 - (ε / S₁) ^ 2 * (tStar s) ^ 2 := by ring
    have hsq_pos : 0 < (ε / S₁) ^ 2 * (tStar s) ^ 2 :=
      mul_pos (sq_pos_of_pos (div_pos hε_pos hS₁_pos)) (sq_pos_of_pos (htStar_pos s))
    linarith
  have hprod_mul_lt :
      (∏ i : Fin (m₀ + 1), tu ε i) * (∏ i : Fin (m₀ + 1), tu (-ε) i) <
        (∏ i : Fin (m₀ + 1), tStar i) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => tu ε i * tu (-ε) i)
          (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (fun i => (tStar i) ^ 2)
          (Finset.mem_univ s)]
    have herase_le :
        ∏ i ∈ Finset.univ.erase s, (tu ε i * tu (-ε) i) ≤
          ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 := by
      gcongr with i _
      · intro i _; exact (hpt_prod_pos i).le
      · exact hpt_prod_le i
    have herase_pos : 0 < ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
      Finset.prod_pos fun i _ => sq_pos_of_pos (htStar_pos i)
    calc
      (tu ε s * tu (-ε) s) * ∏ i ∈ Finset.univ.erase s, (tu ε i * tu (-ε) i)
          ≤ (tu ε s * tu (-ε) s) * ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
            mul_le_mul_of_nonneg_left herase_le (hpt_prod_pos s).le
      _ < (tStar s) ^ 2 * ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
        mul_lt_mul_of_pos_right hs_strict herase_pos
  have hprod_ge_sq :
      (∏ i : Fin (m₀ + 1), tStar i) ^ 2 ≤
        (∏ i : Fin (m₀ + 1), tu ε i) * (∏ i : Fin (m₀ + 1), tu (-ε) i) := by
    rw [sq]
    exact mul_le_mul hopt_pos hopt_neg
      (Finset.prod_nonneg fun i _ => (htStar_pos i).le)
      ((Finset.prod_nonneg fun i _ => (htStar_pos i).le).trans hopt_pos)
  linarith

/-- **Z15 Lemma A.1 (General ratio `0 < ρ < 1`):**
If `t, d : Fin m → ℝ` are positive with `ρ * t_i ≤ t_{i+1}`, `d_i ≤ ρ * d_{i+1}`, and
`∑_{i ≤ k} d_i ≤ ∑_{i ≤ k} t_i` for every `k : Fin m`, then `∏_i d_i ≤ ∏_i t_i`. -/
theorem prod_ge_of_prefix_sum_ratio {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t d : Fin m → ℝ) (_ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), ρ * t i ≤ t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), d i ≤ ρ * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i) :
    ∏ i : Fin m, d i ≤ ∏ i : Fin m, t i := by
  revert t d
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t d _ht_pos hd_pos ht_kz hd_inc hpref
    cases m with
    | zero => simp
    | succ m₀ =>
      by_contra hlt_prod
      push Not at hlt_prod
      rcases exists_min_feasible hρ0 hρ1 t d hd_pos ht_kz hpref hlt_prod with
        ⟨tStar, htStar_pos, htStar_kz, htStar_pref, htStar_lt_P, htStar_opt⟩
      by_cases hact : ∃ (k : Fin (m₀ + 1)), k.val + 1 < m₀ + 1 ∧
          ∑ i ∈ Finset.Iic k, tStar i = ∑ i ∈ Finset.Iic k, d i
      · rcases hact with ⟨k, hk_lt, hk_eq⟩
        let m₁ : ℕ := k.val + 1
        let m₂ : ℕ := (m₀ + 1) - m₁
        have hm₁_lt : m₁ < m₀ + 1 := hk_lt
        have hm₂_lt : m₂ < m₀ + 1 := by omega
        let t₁ : Fin m₁ → ℝ := fun i => tStar ⟨i.val, i.isLt.trans hm₁_lt⟩
        let d₁ : Fin m₁ → ℝ := fun i => d ⟨i.val, i.isLt.trans hm₁_lt⟩
        let t₂ : Fin m₂ → ℝ := fun j => tStar ⟨m₁ + j.val, by omega⟩
        let d₂ : Fin m₂ → ℝ := fun j => d ⟨m₁ + j.val, by omega⟩
        have hIic_left : ∀ (f : Fin (m₀ + 1) → ℝ) (i : Fin m₁),
            ∑ r ∈ Finset.Iic i, f ⟨r.val, r.isLt.trans hm₁_lt⟩ =
              ∑ r ∈ Finset.Iic ⟨i.val, i.isLt.trans hm₁_lt⟩, f r := by
          intro f i
          refine Finset.sum_bij (fun r _ => ⟨r.val, r.isLt.trans hm₁_lt⟩) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_Iic] at hr ⊢
            exact hr
          · intro r₁ _ r₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro r hr
            simp only [Finset.mem_Iic] at hr
            exact ⟨⟨r.val, Nat.lt_of_le_of_lt hr i.isLt⟩, Finset.mem_Iic.mpr hr, rfl⟩
          · intros; rfl
        have hpref₁ : ∀ i : Fin m₁, (∑ r ∈ Finset.Iic i, d₁ r) ≤ ∑ r ∈ Finset.Iic i, t₁ r := by
          intro i
          rw [hIic_left d i, hIic_left tStar i]
          exact htStar_pref ⟨i.val, i.isLt.trans hm₁_lt⟩
        have hIic_right : ∀ (f : Fin (m₀ + 1) → ℝ) (j : Fin m₂),
            (∑ r ∈ Finset.Iic k, f r) + ∑ r ∈ Finset.Iic j, f ⟨m₁ + r.val, by omega⟩ =
              ∑ r ∈ Finset.Iic ⟨m₁ + j.val, by omega⟩, f r := by
          intro f j
          let top : Fin (m₀ + 1) := ⟨m₁ + j.val, by omega⟩
          let sL := (Finset.Iic top).filter fun x => x ≤ k
          let sR := (Finset.Iic top).filter fun x => ¬ (x ≤ k)
          have hpart : ∑ r ∈ Finset.Iic top, f r = (∑ r ∈ sL, f r) + ∑ r ∈ sR, f r :=
            (Finset.sum_filter_add_sum_filter_not (Finset.Iic top) (fun x => x ≤ k) f).symm
          have hsL_eq : sL = Finset.Iic k := by
            ext x
            simp only [sL, top, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
            intro hxk
            change x.val ≤ m₁ + j.val
            change x.val ≤ k.val at hxk
            omega
          have hsR_sum : ∑ r ∈ Finset.Iic j, f ⟨m₁ + r.val, by omega⟩ = ∑ r ∈ sR, f r := by
            refine Finset.sum_bij (fun r _ => ⟨m₁ + r.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_Iic] at hr
              simp only [sR, top, Finset.mem_filter, Finset.mem_Iic]
              refine ⟨?_, ?_⟩
              · change m₁ + r.val ≤ m₁ + j.val
                change r.val ≤ j.val at hr
                omega
              · change ¬ (m₁ + r.val ≤ k.val)
                omega
            · intro r₁ _ r₂ _ h
              have hv : m₁ + r₁.val = m₁ + r₂.val := by simpa using congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro x hx
              simp only [sR, top, Finset.mem_filter, Finset.mem_Iic] at hx
              have hx1 : x.val ≤ m₁ + j.val := hx.1
              have hx2 : ¬ (x.val ≤ k.val) := hx.2
              refine ⟨⟨x.val - m₁, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
              simp only [Finset.mem_Iic]
              change x.val - m₁ ≤ j.val
              omega
            · intros; rfl
          rw [hpart, hsL_eq, hsR_sum]
        have hpref₂ : ∀ j : Fin m₂, (∑ r ∈ Finset.Iic j, d₂ r) ≤ ∑ r ∈ Finset.Iic j, t₂ r := by
          intro j
          have h1 := hIic_right tStar j
          have h2 := hIic_right d j
          have h3 := htStar_pref ⟨m₁ + j.val, by omega⟩
          linarith
        have hprod₁ : ∏ i : Fin m₁, d₁ i ≤ ∏ i : Fin m₁, t₁ i :=
          ih m₁ hm₁_lt t₁ d₁
            (fun i => htStar_pos _) (fun i => hd_pos _)
            (fun i hi => htStar_kz ⟨i.val, i.isLt.trans hm₁_lt⟩ (hi.trans hm₁_lt))
            (fun i hi => hd_inc ⟨i.val, i.isLt.trans hm₁_lt⟩ (hi.trans hm₁_lt))
            hpref₁
        have hprod₂ : ∏ j : Fin m₂, d₂ j ≤ ∏ j : Fin m₂, t₂ j :=
          ih m₂ hm₂_lt t₂ d₂
            (fun j => htStar_pos _) (fun j => hd_pos _)
            (fun j hj => by
              have hstep := htStar_kz ⟨m₁ + j.val, by omega⟩ (by dsimp; omega)
              simpa [t₂, Nat.add_assoc] using hstep)
            (fun j hj => by
              have hstep := hd_inc ⟨m₁ + j.val, by omega⟩ (by dsimp; omega)
              simpa [d₂, Nat.add_assoc] using hstep)
            hpref₂
        have hprod_split : ∀ f : Fin (m₀ + 1) → ℝ,
            ∏ r : Fin (m₀ + 1), f r =
              (∏ i : Fin m₁, f ⟨i.val, i.isLt.trans hm₁_lt⟩) *
                (∏ j : Fin m₂, f ⟨m₁ + j.val, by omega⟩) := by
          intro f
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Fin (m₀ + 1) => x ≤ k) f]
          congr 1
          · symm
            refine Finset.prod_bij (fun i _ => ⟨i.val, i.isLt.trans hm₁_lt⟩) ?_ ?_ ?_ ?_
            · intro i _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change i.val ≤ k.val
              omega
            · intro i₁ _ i₂ _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              change x.val ≤ k.val at hx
              exact ⟨⟨x.val, by omega⟩, Finset.mem_univ _, rfl⟩
            · intros; rfl
          · symm
            refine Finset.prod_bij (fun j _ => ⟨m₁ + j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change ¬ (m₁ + j.val ≤ k.val)
              omega
            · intro j₁ _ j₂ _ h
              have hv : m₁ + j₁.val = m₁ + j₂.val := by simpa using congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have hx_lt := x.isLt
              change ¬ (x.val ≤ k.val) at hx
              exact ⟨⟨x.val - m₁, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
            · intros; rfl
        have hP_le : ∏ r : Fin (m₀ + 1), d r ≤ ∏ r : Fin (m₀ + 1), tStar r := by
          rw [hprod_split d, hprod_split tStar]
          exact mul_le_mul hprod₁ hprod₂
            (Finset.prod_nonneg fun j _ => (hd_pos _).le)
            (Finset.prod_nonneg fun i _ => (htStar_pos _).le)
        linarith
      · have hslack : ∀ (k : Fin (m₀ + 1)), k.val + 1 < m₀ + 1 →
            ∑ i ∈ Finset.Iic k, d i < ∑ i ∈ Finset.Iic k, tStar i :=
          fun k hk => lt_of_le_of_ne (htStar_pref k) fun heq => hact ⟨k, hk, heq.symm⟩
        have hfull_eq := full_sum_eq_of_strict_prefixes hρ0 tStar d htStar_pos hd_pos
          htStar_kz htStar_pref htStar_opt hslack
        have htStar_geom : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
            tStar ⟨i.val + 1, h⟩ = ρ * tStar i :=
          fun s hs => geom_of_strict_prefixes hρ0 tStar d htStar_pos htStar_kz htStar_opt
            hslack hfull_eq s hs
        let revEquiv : Fin (m₀ + 1) ≃ Fin (m₀ + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
        let x : Fin (m₀ + 1) → ℝ := fun k => d (Fin.rev k)
        have hx_dec : ∀ (k : Fin (m₀ + 1)) (h : k.val + 1 < m₀ + 1),
            x ⟨k.val + 1, h⟩ ≤ ρ * x k := by
          intro k h
          show d (Fin.rev ⟨k.val + 1, h⟩) ≤ ρ * d (Fin.rev k)
          let jVal : ℕ := m₀ - (k.val + 1)
          have hj_lt : jVal + 1 < m₀ + 1 := by dsimp [jVal]; omega
          have hrev1 : Fin.rev (⟨k.val + 1, h⟩ : Fin (m₀ + 1)) =
              ⟨jVal, Nat.lt_of_succ_lt hj_lt⟩ := by
            ext; simp [Fin.rev, jVal]
          have hrev2 : Fin.rev k = ⟨jVal + 1, hj_lt⟩ := by
            ext; simp [Fin.rev, jVal]; omega
          rw [hrev1, hrev2]
          exact hd_inc ⟨jVal, Nat.lt_of_succ_lt hj_lt⟩ hj_lt
        have hx_sum : ∑ k : Fin (m₀ + 1), x k ≤ ∑ k : Fin (m₀ + 1), tStar k := by
          have hrev_sum : ∑ k : Fin (m₀ + 1), x k = ∑ i : Fin (m₀ + 1), d i :=
            Equiv.sum_comp revEquiv d
          rw [hrev_sum, hfull_eq]
        have hx_prod_le : ∏ k : Fin (m₀ + 1), x k ≤ ∏ k : Fin (m₀ + 1), tStar k :=
          prod_le_of_geom_ratio hρ0 hρ1 x tStar (fun k => hd_pos _) htStar_pos
            htStar_geom hx_dec hx_sum
        have hrev_prod : ∏ k : Fin (m₀ + 1), x k = ∏ i : Fin (m₀ + 1), d i :=
          Equiv.prod_comp revEquiv d
        rw [hrev_prod] at hx_prod_le
        linarith

/-- **Z15 Lemma A.1 — KZ Prefix-Sum Pooling (`kz_prod_ge_of_pooled`, `ρ = 3 / 4`):**
For positive `t, d : Fin m → ℝ` satisfying the KZ condition `4 * t_{i+1} ≥ 3 * t_i`, the pooled
increment condition `3 * d_{i+1} ≥ 4 * d_i`, and prefix dominance
`∑_{i ≤ k} d_i ≤ ∑_{i ≤ k} t_i` for every `k : Fin m`, we have `∏_i d_i ≤ ∏_i t_i`. -/
theorem kz_prod_ge_of_pooled {m : ℕ} (t d : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i) :
    ∏ i : Fin m, d i ≤ ∏ i : Fin m, t i := by
  refine prod_ge_of_prefix_sum_ratio (ρ := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    t d ht_pos hd_pos ?_ ?_ hpref
  · intro i h
    linarith [ht_kz i h]
  · intro i h
    linarith [hd_inc i h]

/-- **Section Bound — Lemma R2 (`section_bound_R2`):**
Combining `kz_prod_ge_of_pooled` (`∏ d_i ≤ ∏ t_i`) with `γ = (∏ d_i) / (∏ c_i)` and
`K_n = (∏ c_i) * τ_r` yields `γ * K_n / τ_r ≤ ∏ t_i`, and therefore turns the covolume-to-speed
inequality `(∏ v)^(2/n) ≤ twoR_sq * detAQA / (4 * n² * ∏ t_i)` into
`(∏ v)^(2/n) ≤ twoR_sq * detAQA * τ_r / (4 * n² * γ * K_n)`. -/
theorem section_bound_R2 {n m : ℕ} (hn : 0 < n) (v : Fin n → ℕ)
    (t d c : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i) (hc_pos : ∀ i, 0 < c i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i)
    {γ K_n τ_r twoR_sq detAQA : ℝ}
    (hτ_pos : 0 < τ_r) (htwoR : 0 ≤ twoR_sq) (hdet : 0 ≤ detAQA)
    (hγ : γ = (∏ i : Fin m, d i) / (∏ i : Fin m, c i))
    (hKn : K_n = (∏ i : Fin m, c i) * τ_r)
    (hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)) :
    (γ * K_n / τ_r ≤ ∏ i : Fin m, t i) ∧
      ((∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA * τ_r / (4 * (n : ℝ) ^ 2 * γ * K_n)) := by
  have hc_prod_pos : 0 < ∏ i : Fin m, c i := Finset.prod_pos fun i _ => hc_pos i
  have hd_prod_pos : 0 < ∏ i : Fin m, d i := Finset.prod_pos fun i _ => hd_pos i
  have hprod_le : ∏ i : Fin m, d i ≤ ∏ i : Fin m, t i :=
    kz_prod_ge_of_pooled t d ht_pos hd_pos ht_kz hd_inc hpref
  have hγKn_eq : γ * K_n / τ_r = ∏ i : Fin m, d i := by
    rw [hγ, hKn]
    field_simp [hc_prod_pos.ne', hτ_pos.ne']
  have hfirst : γ * K_n / τ_r ≤ ∏ i : Fin m, t i := by
    rw [hγKn_eq]
    exact hprod_le
  refine ⟨hfirst, ?_⟩
  have hγ_pos : 0 < γ := by
    rw [hγ]
    exact div_pos hd_prod_pos hc_prod_pos
  have hKn_pos : 0 < K_n := by
    rw [hKn]
    exact mul_pos hc_prod_pos hτ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom1_pos : 0 < 4 * (n : ℝ) ^ 2 * (γ * K_n / τ_r) := by positivity
  refine hcovol.trans ?_
  calc
    twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        ≤ twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * (γ * K_n / τ_r)) := by
          refine div_le_div_of_nonneg_left (mul_nonneg htwoR hdet) hdenom1_pos ?_
          exact mul_le_mul_of_nonneg_left hfirst (by positivity)
    _ = twoR_sq * detAQA * τ_r / (4 * (n : ℝ) ^ 2 * γ * K_n) := by
          field_simp [hn_pos.ne', hγ_pos.ne', hKn_pos.ne', hτ_pos.ne']

/-- `speedProd` variant of `section_bound_R2`. -/
theorem section_bound_R2_speedProd {n m : ℕ} (hn : 0 < n) (v : Fin n → ℕ)
    (t d c : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i) (hc_pos : ∀ i, 0 < c i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i)
    {γ K_n τ_r twoR_sq detAQA : ℝ}
    (hτ_pos : 0 < τ_r) (htwoR : 0 ≤ twoR_sq) (hdet : 0 ≤ detAQA)
    (hγ : γ = (∏ i : Fin m, d i) / (∏ i : Fin m, c i))
    (hKn : K_n = (∏ i : Fin m, c i) * τ_r)
    (hcovol :
      (speedProd v : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)) :
    (γ * K_n / τ_r ≤ ∏ i : Fin m, t i) ∧
      ((speedProd v : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA * τ_r / (4 * (n : ℝ) ^ 2 * γ * K_n)) := by
  rw [cast_speedProd_eq_prod] at hcovol ⊢
  exact section_bound_R2 hn v t d c ht_pos hd_pos hc_pos ht_kz hd_inc hpref
    hτ_pos htwoR hdet hγ hKn hcovol

end KZPooling

/-! ## §4  Speed-Weight Shape and Lemma X(X1)/(X2)/(X3) (`FlagBound.lean` & `NearestPlane.lean` §3) -/

section LemmaX

/-- Speed-adapted metric weight `q(u) = 1 + 2u - u²` for normalized speed `u ∈ (0, 1]`. -/
def speedWeight (u : ℝ) : ℝ := 1 + 2 * u - u ^ 2

theorem one_le_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ speedWeight u := by
  unfold speedWeight
  nlinarith

theorem speedWeight_pos_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < speedWeight u :=
  lt_of_lt_of_le zero_lt_one (one_le_speedWeight hu0 hu1)

theorem speedWeight_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 < speedWeight u ∧ speedWeight u ≤ 2 := by
  unfold speedWeight
  refine ⟨?_, ?_⟩
  · have h : 0 < u * (2 - u) := mul_pos hu0 (by linarith)
    nlinarith
  · have h : 0 ≤ (1 - u) ^ 2 := sq_nonneg (1 - u)
    nlinarith

theorem speedWeight_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 < speedWeight u :=
  lt_trans zero_lt_one (speedWeight_bounds hu0 hu1).1

theorem sq_div_speedWeight_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 / speedWeight u ≤ 1 / 2 := by
  have hq_pos : 0 < speedWeight u := speedWeight_pos_of_nonneg hu0 hu1
  rw [div_le_iff₀ hq_pos]
  unfold speedWeight
  have hfac : 0 ≤ (1 - u) * (1 + 3 * u) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem sq_le_two_mul_sq_div_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 ≤ 2 * (u ^ 2 / speedWeight u) := by
  have hq_pos : 0 < speedWeight u := speedWeight_pos_of_nonneg hu0 hu1
  have hq_le : speedWeight u ≤ 2 := by
    unfold speedWeight
    nlinarith [sq_nonneg (1 - u)]
  rw [← mul_div_assoc, le_div_iff₀ hq_pos]
  nlinarith [sq_nonneg u, hq_le]

/-- Weight share `ρ_C = (∑_{k ∈ C} u_k² / q_k) / (∑_k u_k² / q_k)` of a parallel class `C`. -/
noncomputable def classWeightShare {n : ℕ} (u : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) / ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k)

theorem classWeightShare_bounds {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n)) (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) :
    0 < classWeightShare u C ∧ classWeightShare u C < 1 := by
  have hterm_pos : ∀ k : Fin n, 0 < (u k) ^ 2 / speedWeight (u k) :=
    fun k => div_pos (sq_pos_of_pos (hu k).1) (speedWeight_pos (hu k).1 (hu k).2)
  have hX_pos : 0 < ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k) :=
    Finset.sum_pos (fun k _ => hterm_pos k) hC
  have hY_pos : 0 < ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) :=
    Finset.sum_pos (fun k _ => hterm_pos k) hCc
  have htot :
      ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k) =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
          ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  unfold classWeightShare
  rw [htot]
  refine ⟨div_pos hX_pos (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Part 1 of **Lemma X(X2)**: `∑_{k ∈ C} u_k² ≤ e * ρ_C / (1 - ρ_C)`. -/
theorem lemma_X2_sum_sq_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n))
    {e : ℕ} (he : e = n - C.card)
    {X Y ρ_C : ℝ}
    (hX : X = ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k))
    (hY : Y = ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k))
    (hρ_eq : ρ_C = X / (X + Y))
    (hρ : 0 < ρ_C ∧ ρ_C < 1) :
    ∑ k ∈ C, (u k) ^ 2 ≤ (e : ℝ) * ρ_C / (1 - ρ_C) := by
  have hterm_nonneg : ∀ k : Fin n, 0 ≤ (u k) ^ 2 / speedWeight (u k) :=
    fun k => div_nonneg (sq_nonneg (u k)) (speedWeight_pos (hu k).1 (hu k).2).le
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hXY_pos : 0 < X + Y := by
    by_contra hle
    push Not at hle
    have hX_eq0 : X = 0 := le_antisymm (by linarith) hX0
    rw [hX_eq0, zero_div] at hρ_eq
    linarith [hρ.1]
  have hrel : X * (1 - ρ_C) = Y * ρ_C := by
    rw [hρ_eq]
    field_simp [hXY_pos.ne']
    ring
  have hY_le : 2 * Y ≤ (e : ℝ) := by
    have hcard_compl : Cᶜ.card = e := by
      rw [Finset.card_compl, Fintype.card_fin, he]
    have hsum : Y ≤ ∑ _k ∈ Cᶜ, (1 / 2 : ℝ) := by
      rw [hY]
      exact Finset.sum_le_sum fun k _ => sq_div_speedWeight_le_half (hu k).1.le (hu k).2
    rw [Finset.sum_const, nsmul_eq_mul, hcard_compl] at hsum
    linarith
  have hsum_le_2X : ∑ k ∈ C, (u k) ^ 2 ≤ 2 * X := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => sq_le_two_mul_sq_div_speedWeight (hu k).1.le (hu k).2
  have h1_sub_pos : 0 < 1 - ρ_C := sub_pos.mpr hρ.2
  rw [le_div_iff₀ h1_sub_pos]
  calc
    (∑ k ∈ C, (u k) ^ 2) * (1 - ρ_C)
        ≤ (2 * X) * (1 - ρ_C) := mul_le_mul_of_nonneg_right hsum_le_2X h1_sub_pos.le
    _ = 2 * (X * (1 - ρ_C)) := by ring
    _ = (2 * Y) * ρ_C := by rw [hrel]; ring
    _ ≤ (e : ℝ) * ρ_C := mul_le_mul_of_nonneg_right hY_le hρ.1.le

/-- **Lemma X(X2) — Parallel-class shape inequality (`lemma_X2_shape`):**
bounds both `∑_{k ∈ C} u_k²` and `∏_k u_k²` in terms of `ρ_C`. -/
theorem lemma_X2_shape {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n)) (hC : 0 < C.card)
    {e : ℕ} (he : e = n - C.card)
    {X Y ρ_C : ℝ}
    (hX : X = ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k))
    (hY : Y = ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k))
    (hρ_eq : ρ_C = X / (X + Y))
    (hρ : 0 < ρ_C ∧ ρ_C < 1) :
    (∑ k ∈ C, (u k) ^ 2 ≤ (e : ℝ) * ρ_C / (1 - ρ_C)) ∧
      (∏ k : Fin n, (u k) ^ 2 ≤ ((e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C))) ^ C.card) := by
  have hpart1 := lemma_X2_sum_sq_le u hu C he hX hY hρ_eq hρ
  refine ⟨hpart1, ?_⟩
  have hsplit : (∏ k ∈ Cᶜ, (u k) ^ 2) * (∏ k ∈ C, (u k) ^ 2) = ∏ k : Fin n, (u k) ^ 2 :=
    Finset.prod_compl_mul_prod C (fun k => (u k) ^ 2)
  have hcompl_le_one : ∏ k ∈ Cᶜ, (u k) ^ 2 ≤ 1 := by
    calc
      ∏ k ∈ Cᶜ, (u k) ^ 2 ≤ ∏ _k ∈ Cᶜ, (1 : ℝ) := by
        gcongr with k _
        exact pow_le_one₀ (hu k).1.le (hu k).2
      _ = 1 := Finset.prod_const_one
  have hprod_C_nonneg : 0 ≤ ∏ k ∈ C, (u k) ^ 2 :=
    Finset.prod_nonneg fun k _ => sq_nonneg (u k)
  have hprod_le_C : ∏ k : Fin n, (u k) ^ 2 ≤ ∏ k ∈ C, (u k) ^ 2 := by
    rw [← hsplit]
    calc
      (∏ k ∈ Cᶜ, (u k) ^ 2) * (∏ k ∈ C, (u k) ^ 2)
          ≤ 1 * (∏ k ∈ C, (u k) ^ 2) :=
            mul_le_mul_of_nonneg_right hcompl_le_one hprod_C_nonneg
      _ = ∏ k ∈ C, (u k) ^ 2 := one_mul _
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC
  have hamgm := prod_le_avg_pow C hC_ne (fun k => (u k) ^ 2) (fun k _ => sq_nonneg (u k))
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC
  have havg_nonneg : 0 ≤ (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg (u k)) hcard_pos.le
  have havg_le :
      (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ) ≤
        (e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) := by
    calc
      (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ)
          ≤ ((e : ℝ) * ρ_C / (1 - ρ_C)) / (C.card : ℝ) :=
            div_le_div_of_nonneg_right hpart1 hcard_pos.le
      _ = (e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) := by
            rw [div_div, mul_comm (1 - ρ_C) (C.card : ℝ)]
  exact hprod_le_C.trans (hamgm.trans (pow_le_pow_left₀ havg_nonneg havg_le C.card))

/-- **Lemma X(X1) — Parallel-class mass bound (`lemma_X1_mass`):**
For `j ≥ 1`, `t : Fin j → ℝ` nonnegative with `∑ i, t i ≤ F` (`0 < F`, `0 < η_sq`, `0 < d`), if
`η_sq * 2^(-j) * ρ_C / d² ≤ ∏ i, t i`, then `ρ_C ≤ d² * 2^j * (F / j)^j / η_sq`. -/
theorem lemma_X1_mass {j : ℕ} (hj : 1 ≤ j) (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i)
    {F η_sq d ρ_C : ℝ} (_hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d)
    (hsum : ∑ i : Fin j, t i ≤ F)
    (hprod : η_sq * (2 : ℝ) ^ (-(j : ℤ)) * ρ_C / d ^ 2 ≤ ∏ i : Fin j, t i) :
    ρ_C ≤ d ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hne : (Finset.univ : Finset (Fin j)).Nonempty := ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  have hamgm := prod_le_avg_pow Finset.univ hne t (fun i _ => ht i)
  rw [Finset.card_univ, Fintype.card_fin] at hamgm
  have havg_nonneg : 0 ≤ (∑ i : Fin j, t i) / (j : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => ht i) hj_pos.le
  have havg_le : (∑ i : Fin j, t i) / (j : ℝ) ≤ F / (j : ℝ) :=
    div_le_div_of_nonneg_right hsum hj_pos.le
  have hprod_le : ∏ i : Fin j, t i ≤ (F / (j : ℝ)) ^ j :=
    hamgm.trans (pow_le_pow_left₀ havg_nonneg havg_le j)
  have hcomb : η_sq * (2 : ℝ) ^ (-(j : ℤ)) * ρ_C / d ^ 2 ≤ (F / (j : ℝ)) ^ j :=
    hprod.trans hprod_le
  have hzpow : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow] at hcomb
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  have h2j_pos : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hfac_pos : 0 < d ^ 2 * (2 : ℝ) ^ j / η_sq := div_pos (mul_pos hd2_pos h2j_pos) hη
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
  have hlhs :
      (d ^ 2 * (2 : ℝ) ^ j / η_sq) * (η_sq * ((2 : ℝ) ^ j)⁻¹ * ρ_C / d ^ 2) = ρ_C := by
    field_simp [hη.ne', hd2_pos.ne', h2j_pos.ne']
  have hrhs :
      (d ^ 2 * (2 : ℝ) ^ j / η_sq) * (F / (j : ℝ)) ^ j =
        d ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := by
    ring
  linarith

/-- Monotonicity of `ρ ↦ ρ / (1 - ρ)` on `[0, 1)`. -/
theorem div_one_sub_mono {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1a : 0 < 1 - a := by linarith
  rw [div_le_div_iff₀ h1a h1b]
  nlinarith

/-- Strict monotonicity of `ρ ↦ ρ / (1 - ρ)` on `[0, 1)`. -/
theorem div_one_sub_strictMono {a b : ℝ} (_ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    a / (1 - a) < b / (1 - b) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1a : 0 < 1 - a := by linarith
  rw [div_lt_div_iff₀ h1a h1b]
  nlinarith

/-- **Lemma X(X3) — Log-product bound from weight-share upper bound (`lemma_X3_log_prod`):**
Combining `lemma_X2_shape` with `classWeightShare u C ≤ ρ_hi < 1` and the cell inequality
`(∏ v_i)^(2/n) ≤ pref * (∏ u_i)^(2/n) / (4 * n² * K_n)` gives
`log (∏ v_i) ≤ (n / 2) * log (pref * ((e * ρ_hi / (k * (1 - ρ_hi))) ^ (k / n)) / (4 * n² * K_n))`. -/
theorem lemma_X3_log_prod {n k e : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (C : Finset (Fin n)) (hk_eq : C.card = k) (hk : 0 < k) (hCc : Cᶜ.Nonempty)
    (he : e = n - k)
    {ρ_hi pref K_n : ℝ}
    (hρ_le : classWeightShare u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1)
    (hpref_pos : 0 < pref) (hKn_pos : 0 < K_n)
    (hv_u :
      (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) / (4 * (n : ℝ) ^ 2 * K_n)) :
    Real.log (∏ i : Fin n, (v i : ℝ)) ≤
      ((n : ℝ) / 2) *
        Real.log
          (pref * (((e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi))) ^ ((k : ℝ) / (n : ℝ))) /
            (4 * (n : ℝ) ^ 2 * K_n)) := by
  set ρ_C : ℝ := classWeightShare u C
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨i0, hi0⟩
  have hρC_bounds : 0 < ρ_C ∧ ρ_C < 1 := classWeightShare_bounds u hu C ⟨i0, hi0⟩ hCc
  have hρ_hi_pos : 0 < ρ_hi := hρC_bounds.1.trans_le hρ_le
  have htot :
      ∑ i : Fin n, (u i) ^ 2 / speedWeight (u i) =
        (∑ i ∈ C, (u i) ^ 2 / speedWeight (u i)) +
          ∑ i ∈ Cᶜ, (u i) ^ 2 / speedWeight (u i) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  have hρ_eq :
      ρ_C =
        (∑ i ∈ C, (u i) ^ 2 / speedWeight (u i)) /
          ((∑ i ∈ C, (u i) ^ 2 / speedWeight (u i)) +
            ∑ i ∈ Cᶜ, (u i) ^ 2 / speedWeight (u i)) := by
    change classWeightShare u C = _
    unfold classWeightShare
    rw [htot]
  have he_card : e = n - C.card := by rw [hk_eq, he]
  have hshape := (lemma_X2_shape u hu C hC_pos he_card rfl rfl hρ_eq hρC_bounds).2
  rw [hk_eq] at hshape
  have he_pos : (0 : ℝ) < (e : ℝ) := by
    have hlt_n : k < n := by
      have hc_pos : 0 < Cᶜ.card := hCc.card_pos
      rw [Finset.card_compl, Fintype.card_fin, hk_eq] at hc_pos
      omega
    rw [he]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt_n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    div_one_sub_mono hρC_bounds.1.le hρ_le hρ_lt
  let base_C : ℝ := (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))
  let base_hi : ℝ := (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi))
  have hbase_C_pos : 0 < base_C :=
    div_pos (mul_pos he_pos hρC_bounds.1) (mul_pos hk_pos (sub_pos.mpr hρC_bounds.2))
  have hbase_hi_pos : 0 < base_hi :=
    div_pos (mul_pos he_pos hρ_hi_pos) (mul_pos hk_pos (sub_pos.mpr hρ_lt))
  have hbase_le : base_C ≤ base_hi := by
    have hek_pos : 0 < (e : ℝ) / (k : ℝ) := div_pos he_pos hk_pos
    have h1 : base_C = ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) := by
      simp only [base_C, div_mul_div_comm]
    have h2 : base_hi = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) := by
      simp only [base_hi, div_mul_div_comm]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hratio_mono hek_pos.le
  have hu_sq_le : ∏ i : Fin n, (u i) ^ 2 ≤ base_hi ^ k :=
    hshape.trans (pow_le_pow_left₀ hbase_C_pos.le hbase_le k)
  have hu_prod_pos : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ => (hu i).1
  have hu_sq_pos : 0 < ∏ i : Fin n, (u i) ^ 2 := Finset.prod_pos fun i _ => sq_pos_of_pos (hu i).1
  have hrpow_le := Real.rpow_le_rpow hu_sq_pos.le hu_sq_le (inv_pos.mpr hn_pos).le
  have hlhs_rpow :
      (∏ i : Fin n, (u i) ^ 2) ^ (n : ℝ)⁻¹ =
        (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [Finset.prod_pow, ← Real.rpow_natCast (∏ i : Fin n, u i) 2,
      ← Real.rpow_mul hu_prod_pos.le]
    push_cast
    rw [div_eq_mul_inv]
  have hrhs_rpow :
      (base_hi ^ k) ^ (n : ℝ)⁻¹ = base_hi ^ ((k : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast base_hi k, ← Real.rpow_mul hbase_hi_pos.le, div_eq_mul_inv]
  rw [hlhs_rpow, hrhs_rpow] at hrpow_le
  have hdenom_pos : 0 < 4 * (n : ℝ) ^ 2 * K_n := by positivity
  have hv_pow_le :
      (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (base_hi ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n) := by
    refine hv_u.trans ?_
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    exact mul_le_mul_of_nonneg_left hrpow_le hpref_pos.le
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hv_rpow_pos : 0 < (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hv_prod_pos _
  have hlog := Real.log_le_log hv_rpow_pos hv_pow_le
  rw [Real.log_rpow hv_prod_pos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hcancel :
      ((n : ℝ) / 2) * (((2 : ℝ) / (n : ℝ)) * Real.log (∏ i : Fin n, (v i : ℝ))) =
        Real.log (∏ i : Fin n, (v i : ℝ)) := by
    field_simp [hn_pos.ne']
  linarith

/-- `speedProd` variant of `lemma_X3_log_prod`. -/
theorem lemma_X3_log_prod_speedProd {n k e : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (C : Finset (Fin n)) (hk_eq : C.card = k) (hk : 0 < k) (hCc : Cᶜ.Nonempty)
    (he : e = n - k)
    {ρ_hi pref K_n : ℝ}
    (hρ_le : classWeightShare u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1)
    (hpref_pos : 0 < pref) (hKn_pos : 0 < K_n)
    (hv_u :
      (speedProd v : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) / (4 * (n : ℝ) ^ 2 * K_n)) :
    Real.log (speedProd v : ℝ) ≤
      ((n : ℝ) / 2) *
        Real.log
          (pref * (((e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi))) ^ ((k : ℝ) / (n : ℝ))) /
            (4 * (n : ℝ) ^ 2 * K_n)) := by
  rw [cast_speedProd_eq_prod] at hv_u ⊢
  exact lemma_X3_log_prod hn v hv u hu C hk_eq hk hCc he hρ_le hρ_lt hpref_pos hKn_pos hv_u

end LemmaX

/-! ## §5  Two-Threshold Waste Closure (`NearestPlane.lean` §4) -/

section HeavyClassClosure

/-- The Lemma X(X3) log-product upper-bound curve `U(d)` as a function of the parallel-class
divisor `d`, with `th2 = 2^j * (F / j)^j / η²` so `ρ_hi = d² * th2`. -/
noncomputable def U_bound (n k : ℕ) (pref K_n th2 d : ℝ) : ℝ :=
  ((n : ℝ) / 2) *
    Real.log
      (pref *
        ((((n : ℝ) - (k : ℝ)) * (d ^ 2 * th2) / ((k : ℝ) * (1 - d ^ 2 * th2))) ^
          ((k : ℝ) / (n : ℝ))) /
        (4 * (n : ℝ) ^ 2 * K_n))

/-- Chained Lemma X(X1) + (X2) + (X3) bound landing directly in `U_bound`. -/
theorem lemma_X3_log_prod_of_X1 {n j k : ℕ} (hj : 1 ≤ j)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (C : Finset (Fin n)) (hk_eq : C.card = k) (hk : 0 < k) (hkn : k < n)
    (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i)
    {F η_sq d pref K_n th2 : ℝ}
    (hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d)
    (hpref_pos : 0 < pref) (hKn_pos : 0 < K_n)
    (hth2 : th2 = (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq)
    (hd_lt : d ^ 2 * th2 < 1)
    (hsum : ∑ i : Fin j, t i ≤ F)
    (hprod : η_sq * (2 : ℝ) ^ (-(j : ℤ)) * classWeightShare u C / d ^ 2 ≤ ∏ i : Fin j, t i)
    (hv_u :
      (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) / (4 * (n : ℝ) ^ 2 * K_n)) :
    Real.log (∏ i : Fin n, (v i : ℝ)) ≤ U_bound n k pref K_n th2 d := by
  have hn : 0 < n := lt_trans hk hkn
  have hCc : Cᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hk_eq]
    omega
  have hX1 := lemma_X1_mass hj t ht hF hη hd hsum hprod
  have hρ_le : classWeightShare u C ≤ d ^ 2 * th2 := by
    rw [hth2]
    calc
      classWeightShare u C ≤ d ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := hX1
      _ = d ^ 2 * ((2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq) := by ring
  have hX3 := lemma_X3_log_prod hn v hv u hu C hk_eq hk hCc (e := n - k) rfl
    hρ_le hd_lt hpref_pos hKn_pos hv_u
  have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  rw [hsub_cast] at hX3
  exact hX3

/-- Exact algebraic decomposition of `U_bound n k pref K_n th2 d - (logNL + (k - 1) * log d)`. -/
private theorem U_sub_PD_decomp {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {pref K_n th2 logNL d : ℝ}
    (hpref : pref ≠ 0) (hKn : K_n ≠ 0) (hth2 : 0 < th2)
    (hd : 0 < d) (hd_lt : d ^ 2 * th2 < 1) :
    U_bound n k pref K_n th2 d - (logNL + ((k : ℝ) - 1) * Real.log d) =
      (((n : ℝ) / 2) * Real.log (pref / (4 * (n : ℝ) ^ 2 * K_n)) +
        ((k : ℝ) / 2) * Real.log (((n : ℝ) - (k : ℝ)) * th2 / (k : ℝ)) - logNL) +
      Real.log d - ((k : ℝ) / 2) * Real.log (1 - d ^ 2 * th2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have h1_sub_pos : 0 < 1 - d ^ 2 * th2 := sub_pos.mpr hd_lt
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  let c0 : ℝ := ((n : ℝ) - (k : ℝ)) * th2 / (k : ℝ)
  have hc0_pos : 0 < c0 := div_pos (mul_pos hnk_pos hth2) hk_pos
  let base : ℝ := ((n : ℝ) - (k : ℝ)) * (d ^ 2 * th2) / ((k : ℝ) * (1 - d ^ 2 * th2))
  have hbase_eq : base = c0 * d ^ 2 / (1 - d ^ 2 * th2) := by
    simp only [base, c0]
    field_simp [hk_pos.ne', h1_sub_pos.ne']
  have hbase_pos : 0 < base := by
    rw [hbase_eq]
    exact div_pos (mul_pos hc0_pos hd2_pos) h1_sub_pos
  have hrpow_pos : 0 < base ^ ((k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hbase_pos _
  have h4nKn_ne : 4 * (n : ℝ) ^ 2 * K_n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn_pos.ne')) hKn
  have harg_eq :
      pref * (base ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n) =
        (pref / (4 * (n : ℝ) ^ 2 * K_n)) * (base ^ ((k : ℝ) / (n : ℝ))) := by
    ring
  unfold U_bound
  change ((n : ℝ) / 2) *
      Real.log (pref * (base ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n)) -
      (logNL + ((k : ℝ) - 1) * Real.log d) = _
  rw [harg_eq, Real.log_mul (div_ne_zero hpref h4nKn_ne) hrpow_pos.ne',
    Real.log_rpow hbase_pos, hbase_eq,
    Real.log_div (mul_pos hc0_pos hd2_pos).ne' h1_sub_pos.ne',
    Real.log_mul hc0_pos.ne' hd2_pos.ne', Real.log_pow]
  dsimp only [c0]
  push_cast
  field_simp [hn_pos.ne']
  ring

/-- **Strict Monotonicity of `U(d) - PD(d)` (`U_sub_PD_strictMono`):**
For `2 ≤ k < n`, `0 < pref`, `0 < K_n`, `0 < th2`, and `0 < d₁ < d₂` with `d₂² * th2 < 1`,
`U_bound n k pref K_n th2 d₁ - (logNL + (k - 1) * log d₁) <
  U_bound n k pref K_n th2 d₂ - (logNL + (k - 1) * log d₂)`. -/
theorem U_sub_PD_strictMono {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {pref K_n th2 : ℝ} (logNL : ℝ) {d₁ d₂ : ℝ}
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂_lt : d₂ ^ 2 * th2 < 1) :
    U_bound n k pref K_n th2 d₁ - (logNL + ((k : ℝ) - 1) * Real.log d₁) <
      U_bound n k pref K_n th2 d₂ - (logNL + ((k : ℝ) - 1) * Real.log d₂) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hd₁_sq_lt : d₁ ^ 2 < d₂ ^ 2 := pow_lt_pow_left₀ hd₁₂ hd₁.le (by decide)
  have hd₁_lt : d₁ ^ 2 * th2 < 1 :=
    (mul_lt_mul_of_pos_right hd₁_sq_lt hth2).trans hd₂_lt
  rw [U_sub_PD_decomp hk2 hkn hpref.ne' hKn.ne' hth2 hd₁ hd₁_lt,
      U_sub_PD_decomp hk2 hkn hpref.ne' hKn.ne' hth2 hd₂ hd₂_lt]
  have hlog_d : Real.log d₁ < Real.log d₂ := Real.log_lt_log hd₁ hd₁₂
  have h1_sub_le : 1 - d₂ ^ 2 * th2 ≤ 1 - d₁ ^ 2 * th2 := by
    have := mul_le_mul_of_nonneg_right hd₁_sq_lt.le hth2.le
    linarith
  have hlog_sub : Real.log (1 - d₂ ^ 2 * th2) ≤ Real.log (1 - d₁ ^ 2 * th2) :=
    Real.log_le_log (sub_pos.mpr hd₂_lt) h1_sub_le
  have hk_half_nonneg : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hterm2 :
      ((k : ℝ) / 2) * Real.log (1 - d₂ ^ 2 * th2) ≤
        ((k : ℝ) / 2) * Real.log (1 - d₁ ^ 2 * th2) :=
    mul_le_mul_of_nonneg_left hlog_sub hk_half_nonneg
  linarith

/-- **Monotonicity of `U(d) - PD(d)` (`U_sub_PD_mono`):**
For `2 ≤ k < n`, `0 < pref`, `0 < K_n`, `0 < th2`, and `0 < d₁ ≤ d₂` with `d₂² * th2 < 1`,
`U_bound n k pref K_n th2 d₁ - (logNL + (k - 1) * log d₁) ≤
  U_bound n k pref K_n th2 d₂ - (logNL + (k - 1) * log d₂)`. -/
theorem U_sub_PD_mono {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {pref K_n th2 : ℝ} (logNL : ℝ) {d₁ d₂ : ℝ}
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂_lt : d₂ ^ 2 * th2 < 1) :
    U_bound n k pref K_n th2 d₁ - (logNL + ((k : ℝ) - 1) * Real.log d₁) ≤
      U_bound n k pref K_n th2 d₂ - (logNL + ((k : ℝ) - 1) * Real.log d₂) := by
  rcases eq_or_lt_of_le hd₁₂ with rfl | hlt
  · exact le_rfl
  · exact (U_sub_PD_strictMono hk2 hkn logNL hpref hKn hth2 hd₁ hlt hd₂_lt).le

/-- **Two-Threshold Waste Closure (`heavy_class_closed_PD`):**
Suppose `v : Fin n → ℕ` has positive coordinates, `log (∏ v_i) < B₀`, every prime `q ∈ P` divides
`∏ v_i` (`logNL = log (∏_{q ∈ P} q)`), and `d ≥ 1` divides all coordinates of `v` in a subset `C`
of size `k` (`2 ≤ k < n`). If `G_p > 0` satisfies `B₀ ≤ logNL + (k - 1) * log G_p`,
`G_p² * th2 < 1`, and `U_bound n k pref K_n th2 G_p ≤ B₀`, and Lemma X(X3) gives
`log (∏ v_i) ≤ U_bound n k pref K_n th2 d` whenever `d² * th2 < 1`, then `False`. -/
theorem heavy_class_closed_PD {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ∣ ∏ i, v i)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d : ℕ) (hd : 1 ≤ d) (hdiv : ∀ i ∈ C, d ∣ v i)
    {B₀ logNL G_p pref K_n th2 : ℝ}
    (hlogNL : logNL = Real.log ((∏ q ∈ P, q : ℕ) : ℝ))
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2) (hGp_pos : 0 < G_p)
    (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B₀)
    (hGp_PD : B₀ ≤ logNL + ((k : ℝ) - 1) * Real.log G_p)
    (hGp_th2 : G_p ^ 2 * th2 < 1)
    (hGp_U : U_bound n k pref K_n th2 G_p ≤ B₀)
    (hU_le : (d : ℝ) ^ 2 * th2 < 1 →
      Real.log (∏ i : Fin n, (v i : ℝ)) ≤ U_bound n k pref K_n th2 (d : ℝ)) :
    False := by
  have hm1 : 1 ≤ C.card := by omega
  have hwaste := waste_log v hv P hP d hd C hdiv hm1
  rw [hk_eq, ← hlogNL, Nat.cast_prod] at hwaste
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hcmp : G_p ≤ (d : ℝ)
  · have hlog_le : Real.log G_p ≤ Real.log (d : ℝ) := Real.log_le_log hGp_pos hcmp
    have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    have hmul_le : ((k : ℝ) - 1) * Real.log G_p ≤ ((k : ℝ) - 1) * Real.log (d : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hk1_nonneg
    linarith
  · push Not at hcmp
    have hd_sq_lt : (d : ℝ) ^ 2 < G_p ^ 2 := pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
    have hd_th2 : (d : ℝ) ^ 2 * th2 < 1 :=
      (mul_lt_mul_of_pos_right hd_sq_lt hth2).trans hGp_th2
    have hv_le_U := hU_le hd_th2
    have hstrict := U_sub_PD_strictMono hk2 hkn logNL hpref hKn hth2 hd_pos hcmp hGp_th2
    linarith

/-- `speedProd` variant of `heavy_class_closed_PD`. -/
theorem heavy_class_closed_PD_speedProd {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ∣ speedProd v)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d : ℕ) (hd : 1 ≤ d) (hdiv : ∀ i ∈ C, d ∣ v i)
    {B₀ logNL G_p pref K_n th2 : ℝ}
    (hlogNL : logNL = Real.log ((∏ q ∈ P, q : ℕ) : ℝ))
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2) (hGp_pos : 0 < G_p)
    (hprior : Real.log (speedProd v : ℝ) < B₀)
    (hGp_PD : B₀ ≤ logNL + ((k : ℝ) - 1) * Real.log G_p)
    (hGp_th2 : G_p ^ 2 * th2 < 1)
    (hGp_U : U_bound n k pref K_n th2 G_p ≤ B₀)
    (hU_le : (d : ℝ) ^ 2 * th2 < 1 →
      Real.log (speedProd v : ℝ) ≤ U_bound n k pref K_n th2 (d : ℝ)) :
    False := by
  rw [cast_speedProd_eq_prod] at hprior hU_le
  exact heavy_class_closed_PD hk2 hkn v hv P
    (fun q hq => by simpa [speedProd_eq_prod] using hP q hq)
    C hk_eq d hd hdiv hlogNL hpref hKn hth2 hGp_pos hprior hGp_PD hGp_th2 hGp_U hU_le

end HeavyClassClosure

/-! ## §6  Exact Rational Flag Constants & Threshold Formulas (`Budget.lean` + `StagedBounds.lean`) -/

section FlagConstants

/-- `g = 1 / (n + 1)` in `ℚ` (matches `Budget.gq`). -/
def gq (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

/-- Denominator `n + 1 - j - σ` of `δ` at `σ = a / 8` in `ℚ` (matches `Budget.den`). -/
def den (n j a : ℕ) : ℚ := (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / 8

/-- `δ = 1 / (n + 1 - j - σ)` in `ℚ` (matches `Budget.deltaq`). -/
def deltaq (n j a : ℕ) : ℚ := 1 / den n j a

/-- `R_δ = δ - g` in `ℚ` (matches `Budget.Rq`). -/
def Rq (n j a : ℕ) : ℚ := deltaq n j a - gq n

/-- `R_δ ≥ 0` whenever `2 < den n j a`. -/
theorem Rq_nonneg {n j a : ℕ} (h : 2 < den n j a) : 0 ≤ Rq n j a := by
  unfold Rq deltaq gq
  have hpos : (0 : ℚ) < den n j a := by linarith
  have hle : den n j a ≤ (n : ℚ) + 1 := by
    unfold den
    have h1 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    have h2 : (0 : ℚ) ≤ (a : ℚ) / 8 := by positivity
    linarith
  have h3 := one_div_le_one_div_of_le hpos hle
  linarith

/-- Baseline partial-sum threshold `B_j = (2j / ((n + 1)(n + 1 - j)))²` in `ℚ`. -/
def flagB (n j : ℕ) : ℚ :=
  (2 * (j : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (j : ℚ)))) ^ 2

/-- Strengthened partial-sum threshold `F_δ = 4 R_δ² = 4 (δ - g)²` at `σ = a / 8` in `ℚ`. -/
def flagFdelta (n j a : ℕ) : ℚ :=
  4 * (Rq n j a) ^ 2

/-- Denominator `n + 1 - j - σ` of `δ` at general shift denominator `σ = a / Q` in `ℚ`. -/
def denQ (Q n j a : ℕ) : ℚ := (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / (Q : ℚ)

/-- `δ = 1 / (n + 1 - j - σ)` at `σ = a / Q` in `ℚ`. -/
def deltaqQ (Q n j a : ℕ) : ℚ := 1 / denQ Q n j a

/-- `R_δ = δ - g` at `σ = a / Q` in `ℚ`. -/
def RqQ (Q n j a : ℕ) : ℚ := deltaqQ Q n j a - gq n

/-- Strengthened partial-sum threshold `F_δ = 4 R_δ²` at `σ = a / Q` in `ℚ`. -/
def flagFdeltaQ (Q n j a : ℕ) : ℚ :=
  4 * (RqQ Q n j a) ^ 2

/-- `RqQ ≥ 0` whenever `2 < denQ Q n j a`. -/
theorem RqQ_nonneg {Q n j a : ℕ} (hden : 2 < denQ Q n j a) : 0 ≤ RqQ Q n j a := by
  unfold RqQ deltaqQ gq
  have hpos : (0 : ℚ) < denQ Q n j a := by linarith
  have hle : denQ Q n j a ≤ (n : ℚ) + 1 := by
    unfold denQ
    have h1 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    have h2 : (0 : ℚ) ≤ (a : ℚ) / (Q : ℚ) := by positivity
    linarith
  have h3 := one_div_le_one_div_of_le hpos hle
  linarith

/-- At `Q = 8`, `flagFdeltaQ 8` coincides with `flagFdelta`. -/
theorem flagFdeltaQ_eight (n j a : ℕ) : flagFdeltaQ 8 n j a = flagFdelta n j a := by
  rfl

/-- At shift `a = 0` (`σ = 0`), `flagFdelta n j 0` coincides with `flagB n j` for `j ≤ n`. -/
theorem flagFdelta_zero_of_le {n j : ℕ} (hjn : j ≤ n) :
    flagFdelta n j 0 = flagB n j := by
  unfold flagFdelta flagB Rq deltaq den gq
  have h0 : ((0 : ℕ) : ℚ) / 8 = 0 := by norm_num
  rw [h0, sub_zero]
  have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hjn_q : (j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hjn
  have hnj : (0 : ℚ) < (n : ℚ) + 1 - (j : ℚ) := by linarith
  field_simp [hn1.ne', hnj.ne']
  ring

/-- For `1 ≤ j ≤ n`, `flagFdelta n j 0 = flagB n j`. -/
theorem flagFdelta_zero {n j : ℕ} (_hj1 : 1 ≤ j) (hjn : j ≤ n) :
    flagFdelta n j 0 = flagB n j :=
  flagFdelta_zero_of_le hjn

/-- Real cast of `flagFdelta n j a` matches `4 * (δ - 1 / (n + 1))²`. -/
theorem flagFdelta_cast_eq (n j a : ℕ) :
    ((flagFdelta n j a : ℚ) : ℝ) =
      4 * (((deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1)) ^ 2 := by
  unfold flagFdelta Rq gq
  push_cast
  ring

/-- Baseline increment `c_j = B_j - B_{j-1}` in `ℚ`. -/
def flagC (n j : ℕ) : ℚ :=
  flagB n j - flagB n (j - 1)

/-- Full flag product `K_n = ∏_{j=1}^{n-1} c_j` in `ℚ`. -/
def flagK (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 (n - 1), flagC n j

/-- Top-`r` increment product `τ_r = ∏_{j=n-r}^{n-1} c_j` in `ℚ`. -/
def flagTau (n r : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc (n - r) (n - 1), flagC n j

/-- Baseline increment positivity: `0 < (flagC n j : ℝ)` for `1 ≤ j ≤ n`. -/
theorem flagC_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (0 : ℝ) < (flagC n j : ℝ) := by
  have hq : 0 < flagC n j := by
    unfold flagC flagB
    have hj1_q : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
    have hjn_q : (j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hjn
    have hj_prev : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
    rw [hj_prev]
    have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hnj : (0 : ℚ) < (n : ℚ) + 1 - (j : ℚ) := by linarith
    have hnj_prev : (0 : ℚ) < (n : ℚ) + 1 - ((j : ℚ) - 1) := by linarith
    have hleft_nonneg :
        0 ≤ 2 * ((j : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - ((j : ℚ) - 1))) := by
      have hnum : 0 ≤ 2 * ((j : ℚ) - 1) := by linarith
      exact div_nonneg hnum (mul_pos hn1 hnj_prev).le
    have hlt :
        2 * ((j : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - ((j : ℚ) - 1))) <
          2 * (j : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (j : ℚ))) := by
      rw [div_lt_div_iff₀ (mul_pos hn1 hnj_prev) (mul_pos hn1 hnj)]
      have hdiff :
          2 * (j : ℚ) * (((n : ℚ) + 1) * ((n : ℚ) + 1 - ((j : ℚ) - 1))) -
            2 * ((j : ℚ) - 1) * (((n : ℚ) + 1) * ((n : ℚ) + 1 - (j : ℚ))) =
              2 * ((n : ℚ) + 1) * ((n : ℚ) + 1) := by ring
      have hpos_diff : 0 < 2 * ((n : ℚ) + 1) * ((n : ℚ) + 1) := by positivity
      linarith
    have hsq :
        (2 * ((j : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - ((j : ℚ) - 1)))) ^ 2 <
          (2 * (j : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (j : ℚ)))) ^ 2 :=
      pow_lt_pow_left₀ hlt hleft_nonneg (by decide)
    linarith
  exact_mod_cast hq

/-- Positivity of `(flagTau n r : ℝ)` when `1 ≤ n` and `r ≤ n - 1`. -/
theorem flagTau_pos {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) :
    (0 : ℝ) < (flagTau n r : ℝ) := by
  have hq : 0 < flagTau n r := by
    unfold flagTau
    refine Finset.prod_pos fun j hj => ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have h1 : 1 ≤ n - r := by omega
    have h2 : n - 1 ≤ n := Nat.sub_le n 1
    have hpos : (0 : ℝ) < (flagC n j : ℝ) := flagC_pos (h1.trans hj_mem.1) (hj_mem.2.trans h2)
    exact_mod_cast hpos
  exact_mod_cast hq

/-- Splitting `flagK n = (∏ j : Fin m, flagC n (j.val + 1)) * flagTau n r` when `1 ≤ n` and
`m + r = n - 1`. -/
theorem flagK_eq_prod_flagC_mul_flagTau {n m r : ℕ} (hn : 1 ≤ n) (hmr : m + r = n - 1) :
    flagK n = (∏ j : Fin m, flagC n (j.val + 1)) * flagTau n r := by
  unfold flagK flagTau
  have hsub : m ≤ n - 1 := by omega
  have hsplit_set :
      Finset.Icc 1 (n - 1) = Finset.Icc 1 m ∪ Finset.Icc (n - r) (n - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (n - r) (n - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hsplit_set, Finset.prod_union hdisj]
  congr 1
  symm
  refine Finset.prod_bij (fun j _ => j.val + 1) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_Icc]
    exact ⟨Nat.succ_pos _, j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro x hx
    rw [Finset.mem_Icc] at hx
    exact ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hx.1⟩
  · intros; rfl

/-- Exact rational verification of `τ_4(16)`. -/
theorem flagTau_16_4 : flagTau 16 4 = 19904837 / 121773618000 := by
  decide +kernel

/-- Exact rational verification of `K_{16}`. -/
theorem flagK_16 :
    flagK 16 =
      10135711517637019653643 /
        849413517394726036287015664301622449271885791232000000000 := by
  decide +kernel

/-- Exact rational verification of `K_{17}`. -/
theorem flagK_17 :
    flagK 17 =
      12284840569 / 1891874009617192087541004654473009185161216000000 := by
  decide +kernel

end FlagConstants

/-! ## §7  Exact Rational Pooling Verifier (`checkPool`, `gammaFromPool`) -/

section CheckPool

/-- Exact rational pooling verifier for Lemma R2:
checks (1) `0 < ds_i`, (2) `3 * ds_{i+1} ≥ 4 * ds_i`, and (3) `∑_{i ≤ j} ds_i ≤ Fs_j`. -/
def checkPool {m : ℕ} (Fs ds : Fin m → ℚ) : Bool :=
  decide ((∀ i : Fin m, 0 < ds i) ∧
    (∀ i : Fin m, ∀ h : i.val + 1 < m, 3 * ds ⟨i.val + 1, h⟩ ≥ 4 * ds i) ∧
    (∀ j : Fin m, (∑ i : Fin m with i ≤ j, ds i) ≤ Fs j))

/-- Pooled gain factor `γ = ∏_{j < m} (ds_j / c_{j+1})` in `ℚ`. -/
def gammaFromPool (n m : ℕ) (ds : Fin m → ℚ) : ℚ :=
  ∏ j : Fin m, (ds j / flagC n (j.val + 1))

/-- Soundness and completeness of `checkPool`: `checkPool Fs ds = true` iff the three real-cast
pooling conditions of Lemma R2 hold. -/
theorem checkPool_iff {m : ℕ} (Fs ds : Fin m → ℚ) :
    checkPool Fs ds = true ↔
      ((∀ i : Fin m, (0 : ℝ) < (ds i : ℝ)) ∧
       (∀ i : Fin m, (h : i.val + 1 < m) → 3 * (ds ⟨i.val + 1, h⟩ : ℝ) ≥ 4 * (ds i : ℝ)) ∧
       (∀ j : Fin m, (∑ i : Fin m with i ≤ j, (ds i : ℝ)) ≤ (Fs j : ℝ))) := by
  unfold checkPool
  rw [decide_eq_true_eq]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun i => ?_
    exact_mod_cast Iff.rfl
  · refine forall_congr' fun i => forall_congr' fun h => ?_
    change (4 * ds i ≤ 3 * ds ⟨i.val + 1, h⟩) ↔
      (4 * (ds i : ℝ) ≤ 3 * (ds ⟨i.val + 1, h⟩ : ℝ))
    exact_mod_cast Iff.rfl
  · refine forall_congr' fun j => ?_
    rw [← Rat.cast_sum]
    exact_mod_cast Iff.rfl

/-- Threshold vector `Fs` for the benchmark `(n, r, a) = (16, 4, 7)` (`m = 11`):
`B_j` for `1 ≤ j < 11`, and `B_{12}` at `j = 11`. -/
def poolFs_16_4_7 : Fin 11 → ℚ :=
  fun j => if j.val + 1 < 11 then flagB 16 (j.val + 1) else flagB 16 12

/-- Pooled increments `ds` for `(n, r, a) = (16, 4, 7)` (`m = 11`). -/
def poolDs_16_4_7 : Fin 11 → ℚ :=
  ![1 / 18496, 47 / 244800, 73 / 187425, 95 / 140777, 113 / 103428,
    127 / 74052, 137 / 51425, 143 / 34425, 145 / 22032, 143 / 13328, 1072 / 20825]

/-- Kernel verification of `checkPool` at `(n, r, a) = (16, 4, 7)`. -/
theorem checkPool_16_4_7 : checkPool poolFs_16_4_7 poolDs_16_4_7 = true := by
  decide +kernel

/-- Kernel verification of `γ(4, 7) = 9648 / 3425` at `n = 16`. -/
theorem gammaFromPool_16_4_7 : gammaFromPool 16 11 poolDs_16_4_7 = 9648 / 3425 := by
  decide +kernel

end CheckPool

/-! ## §8  Exact Rational Logarithmic Bound Certificate (`RatLogCert`) -/

section RatLogCertificate

/-- **Exact rational logarithmic upper-bound certificate:**
If `0 < ratio`, `0 ≤ r`, `m + r ≤ 2 * B`, and
`ratio ^ n < (2718281828 / 1000000000) ^ m * ∑_{i < t} r ^ i / i!`,
then `((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ)`. -/
theorem half_mul_log_lt_of_rat_cert (n m t : ℕ) (ratio B r : ℚ)
    (hratio : 0 < ratio) (hr : 0 ≤ r) (hmr : (m : ℚ) + r ≤ 2 * B)
    (hcert : (ratio ^ n : ℚ) <
      (2718281828 / 1000000000 : ℚ) ^ m * ∑ i ∈ Finset.range t, r ^ i / (i.factorial : ℚ)) :
    ((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ) := by
  have hratio_R : (0 : ℝ) < (ratio : ℝ) := by exact_mod_cast hratio
  have hr_R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hmr_R : (m : ℝ) + (r : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hmr
  have hcert_R : ((ratio ^ n : ℚ) : ℝ) <
      (((2718281828 / 1000000000 : ℚ) ^ m *
        ∑ i ∈ Finset.range t, r ^ i / (i.factorial : ℚ) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hcert
  push_cast at hcert_R
  have he_le : (2718281828 : ℝ) / 1000000000 ≤ Real.exp 1 := by
    have hd9 := Real.exp_one_gt_d9
    linarith
  have hpow_le : ((2718281828 : ℝ) / 1000000000) ^ m ≤ Real.exp (m : ℝ) := by
    calc
      ((2718281828 : ℝ) / 1000000000) ^ m
          ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) he_le m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have htay_le : ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.sum_le_exp_of_nonneg hr_R t
  have htay_nonneg : 0 ≤ ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg hr_R i) (Nat.cast_nonneg _)
  have hprod_le :
      ((2718281828 : ℝ) / 1000000000) ^ m *
          ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ) ≤
        Real.exp (2 * (B : ℝ)) := by
    calc
      ((2718281828 : ℝ) / 1000000000) ^ m *
          ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ)
          ≤ Real.exp (m : ℝ) * Real.exp (r : ℝ) :=
            mul_le_mul hpow_le htay_le htay_nonneg (Real.exp_nonneg (m : ℝ))
      _ = Real.exp ((m : ℝ) + (r : ℝ)) := (Real.exp_add (m : ℝ) (r : ℝ)).symm
      _ ≤ Real.exp (2 * (B : ℝ)) := Real.exp_le_exp.mpr hmr_R
  have hexp_lt : Real.exp ((n : ℝ) * Real.log (ratio : ℝ)) < Real.exp (2 * (B : ℝ)) := by
    have hexp_eq : Real.exp ((n : ℝ) * Real.log (ratio : ℝ)) = (ratio : ℝ) ^ n := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hratio_R n)]
    rw [hexp_eq]
    exact lt_of_lt_of_le hcert_R hprod_le
  have hlog_lt : (n : ℝ) * Real.log (ratio : ℝ) < 2 * (B : ℝ) :=
    Real.exp_lt_exp.mp hexp_lt
  linarith

/-- Theorem R (`n = 16`) worst-case `Φ*`:
`Φ* = C_4 · 375 · τ_4(16) · (3425 / 9648)` with `C_4 = 2.543008`. -/
def phiStar16_thmR : ℚ :=
  (2543008 / 1000000) * 375 * flagTau 16 4 * (3425 / 9648)

set_option maxRecDepth 100000 in
/-- Kernel-verified certification of the `n = 16` Theorem R logarithmic bound
`8 * log (Φ* / (1024 * K_{16})) < 564.703886`. -/
theorem thmR_16_log_bound :
    (8 : ℝ) * Real.log ((phiStar16_thmR : ℝ) / (1024 * (flagK 16 : ℝ))) <
      (564.703886 : ℝ) := by
  have hcast :
      (8 : ℝ) * Real.log ((phiStar16_thmR : ℝ) / (1024 * (flagK 16 : ℝ))) =
        ((16 : ℝ) / 2) * Real.log (((phiStar16_thmR / (1024 * flagK 16) : ℚ) : ℝ)) := by
    push_cast
    ring
  have hB : (564.703886 : ℝ) = ((564703886 / 1000000 : ℚ) : ℝ) := by norm_num
  rw [hcast, hB]
  exact half_mul_log_lt_of_rat_cert 16 1129 7
    (phiStar16_thmR / (1024 * flagK 16)) (564703886 / 1000000) (101943 / 250000)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)

/-- Rational certificate data `(m, t, r)` for `half_mul_log_lt_of_rat_cert`. -/
structure RatLogCert where
  /-- Integer part `m` of `2 * B'`. -/
  m : ℕ
  /-- Number of Taylor terms `t` for `exp r`. -/
  t : ℕ
  /-- Fractional remainder `r ≥ 0` with `m + r ≤ 2 * B'`. -/
  r : ℚ
  deriving DecidableEq, Repr

/-- Computable rational check that `cert` certifies `((n : ℝ) / 2) * log ratio < B`. -/
def checkRatLogCert (n : ℕ) (ratio B : ℚ) (cert : RatLogCert) : Bool :=
  decide (0 < ratio ∧ 0 ≤ cert.r ∧ (cert.m : ℚ) + cert.r ≤ 2 * B ∧
    (ratio ^ n : ℚ) <
      (2718281828 / 1000000000 : ℚ) ^ cert.m *
        ∑ i ∈ Finset.range cert.t, cert.r ^ i / (i.factorial : ℚ))

/-- Soundness of `checkRatLogCert`. -/
theorem half_mul_log_lt_of_checkRatLogCert {n : ℕ} {ratio B : ℚ} {cert : RatLogCert}
    (h : checkRatLogCert n ratio B cert = true) :
    ((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ) := by
  unfold checkRatLogCert at h
  rcases decide_eq_true_eq.mp h with ⟨hratio, hr, hmr, hcert⟩
  exact half_mul_log_lt_of_rat_cert n cert.m cert.t ratio B cert.r hratio hr hmr hcert

end RatLogCertificate

/-! ## §9  Multi-Stage Cell-Table Closure Theorem (`StagedBounds.lean` §4) -/

section CellTableClosure

/-- Rational cell numerator `Φ = X · τ_r / γ`. -/
def cellPhi (n r m : ℕ) (X : ℚ) (ds : Fin m → ℚ) : ℚ :=
  X * flagTau n r / gammaFromPool n m ds

/-- Rational cell log-ratio `Φ / (4 n² K_n)`. -/
def cellRatio (n r m : ℕ) (X : ℚ) (ds : Fin m → ℚ) : ℚ :=
  cellPhi n r m X ds / (4 * (n : ℚ) ^ 2 * flagK n)

/-- Complete final-stage rational check for one cell:
1. `checkPool Fs ds = true`,
2. `B' ≤ B`,
3. `checkRatLogCert n (cellRatio n r m X ds) B' cert = true`. -/
def checkCellFinal (n r m : ℕ) (X : ℚ) (Fs ds : Fin m → ℚ)
    (B' B : ℚ) (cert : RatLogCert) : Bool :=
  checkPool Fs ds && decide (B' ≤ B) && checkRatLogCert n (cellRatio n r m X ds) B' cert

/-- Batch final-stage rational check across all cells of a finite type `Cell`. -/
def checkAllCellsFinal {Cell : Type*} [Fintype Cell]
    (n S : ℕ) (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert) : Bool :=
  decide (∀ c : Cell,
    checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true)

theorem checkAllCellsFinal_iff {Cell : Type*} [Fintype Cell]
    (n S : ℕ) (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert) :
    checkAllCellsFinal n S rank m X F_stage ds B' B cert = true ↔
      ∀ c : Cell,
        checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true := by
  simp [checkAllCellsFinal]

/-- Real section-bound predicate (Lemma R2) for a vector `v : Fin n → ℕ` in a cell with
parameters `(r, m, X)` and Gram–Schmidt prefix sums `tSum : Fin m → ℝ`. Expressed directly as
an explicit proposition without assuming any external/unproven covolume axiom. -/
def SectionBoundHolds {n : ℕ} (v : Fin n → ℕ) (r m : ℕ) (X : ℚ) (tSum : Fin m → ℝ) : Prop :=
  ∀ d : Fin m → ℝ,
    (∀ i : Fin m, 0 < d i) →
    (∀ i : Fin m, (h : i.val + 1 < m) → 3 * d ⟨i.val + 1, h⟩ ≥ 4 * d i) →
    (∀ j : Fin m, (∑ i : Fin m with i ≤ j, d i) ≤ tSum j) →
    Real.log (∏ i : Fin n, (v i : ℝ)) ≤
      ((n : ℝ) / 2) *
        Real.log ((((X : ℝ) * (flagTau n r : ℝ)) /
          (∏ j : Fin m, d j / (flagC n (j.val + 1) : ℝ))) /
            (4 * (n : ℝ) ^ 2 * (flagK n : ℝ)))

/-- `speedProd` formulation of `SectionBoundHolds`, definitionally equivalent to
`SectionBoundHolds v r m X tSum`. -/
def SectionBoundHolds_speedProd {n : ℕ} (v : Fin n → ℕ) (r m : ℕ) (X : ℚ)
    (tSum : Fin m → ℝ) : Prop :=
  ∀ d : Fin m → ℝ,
    (∀ i : Fin m, 0 < d i) →
    (∀ i : Fin m, (h : i.val + 1 < m) → 3 * d ⟨i.val + 1, h⟩ ≥ 4 * d i) →
    (∀ j : Fin m, (∑ i : Fin m with i ≤ j, d i) ≤ tSum j) →
    Real.log (speedProd v : ℝ) ≤
      ((n : ℝ) / 2) *
        Real.log ((((X : ℝ) * (flagTau n r : ℝ)) /
          (∏ j : Fin m, d j / (flagC n (j.val + 1) : ℝ))) /
            (4 * (n : ℝ) ^ 2 * (flagK n : ℝ)))

theorem sectionBoundHolds_speedProd_iff {n : ℕ} (v : Fin n → ℕ) (r m : ℕ) (X : ℚ)
    (tSum : Fin m → ℝ) :
    SectionBoundHolds_speedProd v r m X tSum ↔ SectionBoundHolds v r m X tSum := by
  simp only [SectionBoundHolds_speedProd, SectionBoundHolds, cast_speedProd_eq_prod]

/-- Derives `SectionBoundHolds` unconditionally from `section_bound_R2` whenever `m + r = n - 1`,
`t` satisfies the KZ ratio `3 * t_i ≤ 4 * t_{i+1}` with prefix sums `≤ tSum`, and the covolume
bound `(∏ v)^(2/n) ≤ twoR_sq * detAQA / (4 n² ∏ t)` holds with `twoR_sq * detAQA ≤ X`. -/
theorem sectionBoundHolds_of_section_bound_R2 {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (tSum : Fin m → ℝ) (htSum : ∀ j : Fin m, tSum j ≤ ∑ i ∈ Finset.Iic j, t i)
    {X : ℚ} {twoR_sq detAQA : ℝ}
    (hX_pos : 0 < (X : ℝ)) (htwoR : 0 ≤ twoR_sq) (hdet : 0 ≤ detAQA)
    (hX_le : twoR_sq * detAQA ≤ (X : ℝ))
    (hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)) :
    SectionBoundHolds v r m X tSum := by
  intro d hd_pos hd_inc hpref_tSum
  have hn1 : 1 ≤ n := hn
  have hr : r ≤ n - 1 := by omega
  have hτ_pos : (0 : ℝ) < (flagTau n r : ℝ) := flagTau_pos hn1 hr
  have hc_pos : ∀ j : Fin m, (0 : ℝ) < (flagC n (j.val + 1) : ℝ) := fun j =>
    flagC_pos (Nat.succ_pos _) (by omega)
  have hKn_eq : (flagK n : ℝ) =
      (∏ j : Fin m, (flagC n (j.val + 1) : ℝ)) * (flagTau n r : ℝ) := by
    have hq := flagK_eq_prod_flagC_mul_flagTau hn1 hmr
    exact_mod_cast hq
  have hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i := by
    intro k
    have hset : (Finset.univ.filter fun i : Fin m => i ≤ k) = Finset.Iic k := by
      ext i; simp
    have h1 := hpref_tSum k
    rw [hset] at h1
    exact h1.trans (htSum k)
  have hd_inc' : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩ :=
    fun i h => hd_inc i h
  let γ : ℝ := (∏ j : Fin m, d j) / (∏ j : Fin m, (flagC n (j.val + 1) : ℝ))
  have hsec := (section_bound_R2 hn v t d (fun j => (flagC n (j.val + 1) : ℝ))
    ht_pos hd_pos hc_pos ht_kz hd_inc' hpref
    (γ := γ) (K_n := (flagK n : ℝ)) (τ_r := (flagTau n r : ℝ))
    hτ_pos htwoR hdet rfl hKn_eq hcovol).2
  have hc_prod_pos : 0 < ∏ j : Fin m, (flagC n (j.val + 1) : ℝ) :=
    Finset.prod_pos fun j _ => hc_pos j
  have hd_prod_pos : 0 < ∏ j : Fin m, d j := Finset.prod_pos fun j _ => hd_pos j
  have hγ_pos : 0 < γ := div_pos hd_prod_pos hc_prod_pos
  have hKn_pos : 0 < (flagK n : ℝ) := by
    rw [hKn_eq]
    exact mul_pos hc_prod_pos hτ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_prod_eq :
      (∏ j : Fin m, d j / (flagC n (j.val + 1) : ℝ)) = γ := by
    simp only [γ, Finset.prod_div_distrib]
  have hmono_X :
      twoR_sq * detAQA * (flagTau n r : ℝ) / (4 * (n : ℝ) ^ 2 * γ * (flagK n : ℝ)) ≤
        (((X : ℝ) * (flagTau n r : ℝ)) / γ) / (4 * (n : ℝ) ^ 2 * (flagK n : ℝ)) := by
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * γ * (flagK n : ℝ) := by positivity
    have hnum_le : twoR_sq * detAQA * (flagTau n r : ℝ) ≤ (X : ℝ) * (flagTau n r : ℝ) :=
      mul_le_mul_of_nonneg_right hX_le hτ_pos.le
    calc
      twoR_sq * detAQA * (flagTau n r : ℝ) / (4 * (n : ℝ) ^ 2 * γ * (flagK n : ℝ))
          ≤ (X : ℝ) * (flagTau n r : ℝ) / (4 * (n : ℝ) ^ 2 * γ * (flagK n : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = (((X : ℝ) * (flagTau n r : ℝ)) / γ) / (4 * (n : ℝ) ^ 2 * (flagK n : ℝ)) := by
            field_simp [hn_pos.ne', hγ_pos.ne', hKn_pos.ne']
  have hv_le := hsec.trans hmono_X
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hv_rpow_pos : 0 < (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hv_prod_pos _
  have hlog := Real.log_le_log hv_rpow_pos hv_le
  rw [Real.log_rpow hv_prod_pos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hcancel :
      ((n : ℝ) / 2) * (((2 : ℝ) / (n : ℝ)) * Real.log (∏ i : Fin n, (v i : ℝ))) =
        Real.log (∏ i : Fin n, (v i : ℝ)) := by
    field_simp [hn_pos.ne']
  rw [hdiv_prod_eq]
  linarith

/-- Single-cell final-stage bound: if `v` satisfies `SectionBoundHolds` and the thresholds `Fs`,
and `checkCellFinal n r m X Fs ds B' B cert = true`, then `log (∏ v) < B'` (and `< B`). -/
theorem log_prod_lt_of_checkCellFinal {n : ℕ} (v : Fin n → ℕ)
    {r m : ℕ} {X : ℚ} {tSum : Fin m → ℝ}
    {Fs ds : Fin m → ℚ} {B' B : ℚ} {cert : RatLogCert}
    (hsec : SectionBoundHolds v r m X tSum)
    (hsat : ∀ j : Fin m, (Fs j : ℝ) ≤ tSum j)
    (hchk : checkCellFinal n r m X Fs ds B' B cert = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B' : ℝ) ∧
      Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  unfold checkCellFinal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hpool, hBB⟩, hrat⟩
  rcases (checkPool_iff Fs ds).mp hpool with ⟨hds_pos, hds_kz, hds_sum⟩
  have hsum_tSum : ∀ j : Fin m, (∑ i : Fin m with i ≤ j, (ds i : ℝ)) ≤ tSum j :=
    fun j => (hds_sum j).trans (hsat j)
  have hle := hsec (fun i => (ds i : ℝ)) hds_pos hds_kz hsum_tSum
  have hratio_eq :
      ((((X : ℝ) * (flagTau n r : ℝ)) /
          (∏ j : Fin m, (ds j : ℝ) / (flagC n (j.val + 1) : ℝ))) /
            (4 * (n : ℝ) ^ 2 * (flagK n : ℝ))) =
        ((cellRatio n r m X ds : ℚ) : ℝ) := by
    unfold cellRatio cellPhi gammaFromPool
    push_cast
    rfl
  rw [hratio_eq] at hle
  have hlt_B' : ((n : ℝ) / 2) * Real.log ((cellRatio n r m X ds : ℚ) : ℝ) < (B' : ℝ) :=
    half_mul_log_lt_of_checkRatLogCert hrat
  have hB'_lt : Real.log (∏ i : Fin n, (v i : ℝ)) < (B' : ℝ) := lt_of_le_of_lt hle hlt_B'
  have hBB_R : (B' : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBB
  exact ⟨hB'_lt, lt_of_lt_of_le hB'_lt hBB_R⟩

/-- `speedProd` variant of `log_prod_lt_of_checkCellFinal`. -/
theorem log_speedProd_lt_of_checkCellFinal {n : ℕ} (v : Fin n → ℕ)
    {r m : ℕ} {X : ℚ} {tSum : Fin m → ℝ}
    {Fs ds : Fin m → ℚ} {B' B : ℚ} {cert : RatLogCert}
    (hsec : SectionBoundHolds v r m X tSum)
    (hsat : ∀ j : Fin m, (Fs j : ℝ) ≤ tSum j)
    (hchk : checkCellFinal n r m X Fs ds B' B cert = true) :
    Real.log (speedProd v : ℝ) < (B' : ℝ) ∧
      Real.log (speedProd v : ℝ) < (B : ℝ) := by
  rw [cast_speedProd_eq_prod]
  exact log_prod_lt_of_checkCellFinal v hsec hsat hchk

/-- **Multi-stage cell-table closure theorem (`staged_cells_log_prod_lt`):**
Connects `staged_closure` (T8) to a cell decomposition `Cell` to conclude
`Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ)`. -/
theorem staged_cells_log_prod_lt {Cell : Type*} {n S : ℕ}
    (v : Fin n → ℕ)
    (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert)
    (hcell : ∃ (c : Cell) (tSum : Fin (m c) → ℝ),
      SectionBoundHolds v (rank c) (m c) (X c) tSum ∧
      (∀ j : Fin (m c), (F_stage 0 c j : ℝ) ≤ tSum j) ∧
      (∀ s < S, (B : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
        (∀ j : Fin (m c), (F_stage s c j : ℝ) ≤ tSum j) →
        (∀ j : Fin (m c), (F_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal : ∀ c : Cell,
      checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  classical
  rcases hcell with ⟨c, tSum, hsec, h0_uncond, hstep_S⟩
  set L : ℝ := Real.log (∏ i : Fin n, (v i : ℝ))
  let Sat : (Fin (m c) → ℝ) → Prop := fun G => ∀ j : Fin (m c), G j ≤ tSum j
  let F : ℕ → Fin (m c) → ℝ := fun s j => (F_stage (min s S) c j : ℝ)
  let Bound : (Fin (m c) → ℝ) → ℝ :=
    fun G => if ∀ j : Fin (m c), (F_stage S c j : ℝ) ≤ G j then (B' c : ℝ) else L + 1
  have h0 : (B : ℝ) ≤ L → Sat (F 0) := by
    intro _ j
    change (F_stage (min 0 S) c j : ℝ) ≤ tSum j
    rw [Nat.zero_min]
    exact h0_uncond j
  have hstep : ∀ s : ℕ, (B : ℝ) ≤ L → Sat (F s) → Sat (F (s + 1)) := by
    intro s hBL hsat
    by_cases hs : s < S
    · have hmin1 : min s S = s := Nat.min_eq_left hs.le
      have hmin2 : min (s + 1) S = s + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hs)
      intro j
      change (F_stage (min (s + 1) S) c j : ℝ) ≤ tSum j
      rw [hmin2]
      refine hstep_S s hs hBL (fun i => ?_) j
      have hi := hsat i
      change (F_stage (min s S) c i : ℝ) ≤ tSum i at hi
      rwa [hmin1] at hi
    · have hmin_eq : min (s + 1) S = min s S := by
        have hle : S ≤ s := Nat.le_of_not_lt hs
        rw [Nat.min_eq_right hle, Nat.min_eq_right (hle.trans (Nat.le_succ s))]
      intro j
      change (F_stage (min (s + 1) S) c j : ℝ) ≤ tSum j
      rw [hmin_eq]
      exact hsat j
  have hbound : ∀ G : Fin (m c) → ℝ, Sat G → L < Bound G := by
    intro G hG
    dsimp only [Bound]
    split_ifs with hFG
    · have hsatS : ∀ j : Fin (m c), (F_stage S c j : ℝ) ≤ tSum j :=
        fun j => (hFG j).trans (hG j)
      exact (log_prod_lt_of_checkCellFinal v hsec hsatS (hfinal c)).1
    · linarith
  have hclosure := staged_closure L (B : ℝ) Sat F Bound h0 hstep hbound S
  have hFS : Bound (F S) = (B' c : ℝ) := by
    dsimp only [Bound, F]
    have htriv : ∀ j : Fin (m c), (F_stage S c j : ℝ) ≤ (F_stage (min S S) c j : ℝ) := by
      intro j
      rw [Nat.min_self]
    split_ifs
    rfl
  rw [hFS] at hclosure
  have hBB : (B' c : ℝ) ≤ (B : ℝ) := by
    have hchk := hfinal c
    unfold checkCellFinal at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact_mod_cast hchk.1.2
  rwa [max_eq_left hBB] at hclosure

/-- `speedProd` wrapper for `staged_cells_log_prod_lt`. -/
theorem staged_cells_speedProd_log_prod_lt {Cell : Type*} {n S : ℕ}
    (v : Fin n → ℕ)
    (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert)
    (hcell : ∃ (c : Cell) (tSum : Fin (m c) → ℝ),
      SectionBoundHolds v (rank c) (m c) (X c) tSum ∧
      (∀ j : Fin (m c), (F_stage 0 c j : ℝ) ≤ tSum j) ∧
      (∀ s < S, (B : ℝ) ≤ Real.log (speedProd v : ℝ) →
        (∀ j : Fin (m c), (F_stage s c j : ℝ) ≤ tSum j) →
        (∀ j : Fin (m c), (F_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal : ∀ c : Cell,
      checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true) :
    Real.log (speedProd v : ℝ) < (B : ℝ) := by
  rw [cast_speedProd_eq_prod] at hcell ⊢
  exact staged_cells_log_prod_lt v rank m X F_stage ds B' B cert hcell hfinal

/-- `ℕ`-indexed wrapper for `staged_cells_log_prod_lt` (1-indexed levels `1, …, m c`). -/
theorem staged_cells_nat_log_prod_lt {Cell : Type*} {n S : ℕ}
    (v : Fin n → ℕ)
    (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → Cell → ℕ → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert)
    (hcell : ∃ (c : Cell) (tSum : ℕ → ℝ),
      SectionBoundHolds v (rank c) (m c) (X c) (fun j => tSum (j.val + 1)) ∧
      (∀ j : Fin (m c), (F_stage 0 c (j.val + 1) : ℝ) ≤ tSum (j.val + 1)) ∧
      (∀ s < S, (B : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
        (∀ j : Fin (m c), (F_stage s c (j.val + 1) : ℝ) ≤ tSum (j.val + 1)) →
        (∀ j : Fin (m c), (F_stage (s + 1) c (j.val + 1) : ℝ) ≤ tSum (j.val + 1))))
    (hfinal : ∀ c : Cell,
      checkCellFinal n (rank c) (m c) (X c)
        (fun j => F_stage S c (j.val + 1)) (ds c) (B' c) B (cert c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  refine staged_cells_log_prod_lt v rank m X
    (fun s c j => F_stage s c (j.val + 1)) ds B' B cert ?_ hfinal
  rcases hcell with ⟨c, tSum, hsec, h0, hstep⟩
  exact ⟨c, fun j => tSum (j.val + 1), hsec, h0, hstep⟩

/-- `speedProd` + `ℕ`-indexed wrapper for `staged_cells_nat_log_prod_lt`. -/
theorem staged_cells_nat_speedProd_log_prod_lt {Cell : Type*} {n S : ℕ}
    (v : Fin n → ℕ)
    (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → Cell → ℕ → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert)
    (hcell : ∃ (c : Cell) (tSum : ℕ → ℝ),
      SectionBoundHolds v (rank c) (m c) (X c) (fun j => tSum (j.val + 1)) ∧
      (∀ j : Fin (m c), (F_stage 0 c (j.val + 1) : ℝ) ≤ tSum (j.val + 1)) ∧
      (∀ s < S, (B : ℝ) ≤ Real.log (speedProd v : ℝ) →
        (∀ j : Fin (m c), (F_stage s c (j.val + 1) : ℝ) ≤ tSum (j.val + 1)) →
        (∀ j : Fin (m c), (F_stage (s + 1) c (j.val + 1) : ℝ) ≤ tSum (j.val + 1))))
    (hfinal : ∀ c : Cell,
      checkCellFinal n (rank c) (m c) (X c)
        (fun j => F_stage S c (j.val + 1)) (ds c) (B' c) B (cert c) = true) :
    Real.log (speedProd v : ℝ) < (B : ℝ) := by
  rw [cast_speedProd_eq_prod] at hcell ⊢
  exact staged_cells_nat_log_prod_lt v rank m X F_stage ds B' B cert hcell hfinal

set_option maxRecDepth 100000 in
/-- End-to-end pure-kernel check of `checkCellFinal` on the limiting Theorem R cell `(16, 4, 7)`:
verifies `checkPool`, `Phi = (2.543008 * 375) * τ_4(16) / γ(4, 7)`, and the Taylor log-bound
certificate `< 564.703886` in a single `Bool` evaluation. -/
theorem checkCellFinal_16_4_7 :
    checkCellFinal 16 4 11 ((2543008 / 1000000) * 375)
      poolFs_16_4_7 poolDs_16_4_7
      (564703886 / 1000000) (564703886 / 1000000)
      ⟨1129, 7, 101943 / 250000⟩ = true := by
  decide +kernel

end CellTableClosure

end LonelyRunner.Staged
