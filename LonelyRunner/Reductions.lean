module

public import LonelyRunner.Basic
public import LonelyRunner.Kronecker
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# General Structural Reductions for the Lonely Runner Conjecture

This file proves general structural theorems valid for **all** `n`:
1. `exists_distToInt_ge_of_length`: any closed interval of length `≥ 2δ` (`0 < δ ≤ 1/2`)
   contains a point with `distToInt y ≥ δ`.
2. `lonelyRunnerPosReal_of_lacunary`: **Lacunary Induction Lemma** — if `v_{n} ≥ n * v_i`
   for `i < n` and the first `n` runners achieve gap `1 / (n + 1)`, then all `n + 1` runners
   achieve gap `1 / (n + 2)`.
3. `lonelyRunnerPosReal_of_posInt` and `lonelyRunnerConjecture_of_posInt`:
   **Bohman–Holzman–Kleitman Real-to-Integer Reduction** — for every `n`, if the conjecture
   holds for positive integer speeds up to `n` moving runners, then it holds for all real speeds
   (via `ℚ`-basis decomposition, linear collision projection, and `d`-dimensional Kronecker
   approximation).
-/

namespace LonelyRunner

open scoped BigOperators

/-- **Interval-Hit Lemma:** for any `δ ∈ (0, 1/2]` and any closed interval `[a, b]`
of length `b - a ≥ 2δ`, there exists `y ∈ [a, b]` with `distToInt y ≥ δ`. -/
theorem exists_distToInt_ge_of_length {a b δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlen : 2 * δ ≤ b - a) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ δ ≤ distToInt y := by
  let m : ℤ := ⌊a + δ⌋
  have hm_lo : (m : ℝ) ≤ a + δ := Int.floor_le (a + δ)
  have hm_hi : a + δ < (m : ℝ) + 1 := Int.lt_floor_add_one (a + δ)
  by_cases h : a ≤ (m : ℝ) + δ
  · refine ⟨(m : ℝ) + δ, h, by linarith, ?_⟩
    exact le_distToInt_of_mem_Icc m le_rfl (by linarith)
  · refine ⟨a, le_rfl, by linarith, ?_⟩
    exact le_distToInt_of_mem_Icc m (by linarith) (by linarith)

/-- **Lacunary Induction Lemma:** if `n` moving runners achieve gap `1 / (n + 1)` and an
`(n + 1)`-st runner has speed at least `(n + 1)` times every previous speed, then all `n + 1`
runners simultaneously achieve gap `1 / (n + 2)`. -/
theorem exists_lonely_of_lacunary {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → ℝ}
    (hv_pos : ∀ i, 0 < v i)
    (hlac : ∀ i : Fin n, ((n + 1 : ℕ) : ℝ) * v i.castSucc ≤ v (Fin.last n))
    (hprev : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ i : Fin n, (1 : ℝ) / (n + 1) ≤ distToInt (v i.castSucc * t₀)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin (n + 1), (1 : ℝ) / (n + 2) ≤ distToInt (v i * t) := by
  obtain ⟨t₀, ht₀, hdist₀⟩ := hprev
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨iₘ, _, hiₘ_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => v i.castSucc) hne
  let vmax : ℝ := v iₘ.castSucc
  have hvmax_pos : 0 < vmax := hv_pos iₘ.castSucc
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let Δ : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * vmax)
  have hΔ_pos : 0 < Δ := by positivity
  have ht_lo_pos : 0 < t₀ - Δ := by
    have h0 := hdist₀ iₘ
    have hle : distToInt (vmax * t₀) ≤ vmax * t₀ := by
      have : 0 ≤ vmax * t₀ := mul_nonneg (le_of_lt hvmax_pos) (le_of_lt ht₀)
      simpa [abs_of_nonneg this] using distToInt_le_abs (vmax * t₀)
    have hvt_ge : 1 / ((n : ℝ) + 1) ≤ vmax * t₀ := le_trans h0 hle
    have hΔ_lt : Δ < t₀ := by
      have h1 : vmax * Δ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        dsimp only [Δ]; field_simp
      have h2 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hn1_pos]
        nlinarith
      have h3 : vmax * Δ < vmax * t₀ := lt_of_lt_of_le (h1 ▸ h2) hvt_ge
      exact lt_of_mul_lt_mul_left h3 (le_of_lt hvmax_pos)
    linarith
  let vlast : ℝ := v (Fin.last n)
  have hvlast_pos : 0 < vlast := hv_pos (Fin.last n)
  have hlen : 2 * ((1 : ℝ) / ((n : ℝ) + 2)) ≤ vlast * (t₀ + Δ) - vlast * (t₀ - Δ) := by
    have hsub : vlast * (t₀ + Δ) - vlast * (t₀ - Δ) = 2 * vlast * Δ := by ring
    rw [hsub]
    have hlac_m : ((n : ℝ) + 1) * vmax ≤ vlast := by
      simpa [vmax, Nat.cast_add, Nat.cast_one] using hlac iₘ
    have hmul : 2 * (((n : ℝ) + 1) * vmax) * Δ ≤ 2 * vlast * Δ := by
      have : 0 ≤ 2 * Δ := by positivity
      nlinarith
    have heq : 2 * (((n : ℝ) + 1) * vmax) * Δ = 2 * ((1 : ℝ) / ((n : ℝ) + 2)) := by
      dsimp only [Δ]
      field_simp
    linarith
  have hδhalf : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn2_pos (by norm_num)]
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  obtain ⟨y, hy_lo, hy_hi, hy_dist⟩ :=
    exists_distToInt_ge_of_length (by positivity) hδhalf hlen
  let t : ℝ := y / vlast
  have ht_ge : t₀ - Δ ≤ t := (le_div_iff₀ hvlast_pos).mpr (by linarith)
  have ht_le : t ≤ t₀ + Δ := (div_le_iff₀ hvlast_pos).mpr (by linarith)
  refine ⟨t, lt_of_lt_of_le ht_lo_pos ht_ge, fun i => ?_⟩
  refine Fin.lastCases ?_ ?_ i
  · have hmul : v (Fin.last n) * t = y := mul_div_cancel₀ y (ne_of_gt hvlast_pos)
    rw [hmul]
    exact hy_dist
  · intro j
    have hvj_le : v j.castSucc ≤ vmax := hiₘ_max j (Finset.mem_univ j)
    have hdiff : |v j.castSucc * t - v j.castSucc * t₀| ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      have hfac : v j.castSucc * t - v j.castSucc * t₀ = v j.castSucc * (t - t₀) := by ring
      rw [hfac, abs_mul, abs_of_pos (hv_pos j.castSucc)]
      have htabs : |t - t₀| ≤ Δ := abs_le.mpr ⟨by linarith, by linarith⟩
      calc v j.castSucc * |t - t₀|
          ≤ vmax * Δ := mul_le_mul hvj_le htabs (abs_nonneg _) (le_of_lt hvmax_pos)
        _ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by dsimp only [Δ]; field_simp
    have hlip := abs_distToInt_sub_le_abs (v j.castSucc * t) (v j.castSucc * t₀)
    have htri : distToInt (v j.castSucc * t₀) - |v j.castSucc * t - v j.castSucc * t₀| ≤
        distToInt (v j.castSucc * t) := by
      linarith [(abs_le.mp hlip).1]
    have hfrac : (1 : ℝ) / ((n : ℝ) + 1) - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        (1 : ℝ) / ((n : ℝ) + 2) := by
      field_simp; ring
    have h0 := hdist₀ j
    linarith

/-- **Bohman–Holzman–Kleitman Real-to-Integer Reduction (All `n`):**
if the Lonely Runner Conjecture holds for positive integer speeds for every `m ≤ n` moving runners,
then it holds for arbitrary positive real speeds for `n` moving runners. -/
theorem lonelyRunnerPosReal_of_posInt :
    ∀ (n : ℕ), (∀ m ≤ n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) →
      LonelyRunnerPosReal n ((1 : ℝ) / (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H v hv_inj hv_pos
    classical
    cases n with
    | zero => exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
    | succ k =>
      let n : ℕ := k + 1
      let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v)
      have hfin : FiniteDimensional ℚ V :=
        Module.Finite.span_of_finite ℚ (Set.finite_range v)
      let d : ℕ := Module.finrank ℚ V
      let B : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
      let e : Fin d → ℝ := fun r => (B r : ℝ)
      have he_indep : LinearIndependent ℚ e :=
        B.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
      have hv_mem : ∀ i : Fin n, v i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
      let q : Fin n → Fin d → ℚ := fun i r => (B.repr ⟨v i, hv_mem i⟩) r
      have hv_repr : ∀ i : Fin n, v i = ∑ r : Fin d, (q i r : ℝ) * e r := by
        intro i
        have hsum := B.sum_repr ⟨v i, hv_mem i⟩
        have hval := congrArg (Subtype.val : V → ℝ) hsum
        simpa only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def, q, e] using hval.symm
      -- Common denominator clearing all rational coordinates `q i r`
      let D : ℕ := ∏ i : Fin n, ∏ r : Fin d, (q i r).den
      have hD_pos : 0 < D := by
        refine Finset.prod_pos fun i _ => Finset.prod_pos fun r _ => (q i r).pos
      have hD_dvd : ∀ i : Fin n, ∀ r : Fin d, (q i r).den ∣ D := fun i r =>
        dvd_trans (Finset.dvd_prod_of_mem (fun r' => (q i r').den) (Finset.mem_univ r))
          (Finset.dvd_prod_of_mem (fun i' => ∏ r' : Fin d, (q i' r').den) (Finset.mem_univ i))
      have hDR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
      let α : Fin d → ℝ := fun r => e r / (D : ℝ)
      let c : Fin n → Fin d → ℤ := fun i r => (q i r).num * ((D / (q i r).den : ℕ) : ℤ)
      have hc_eq : ∀ i : Fin n, ∀ r : Fin d, (c i r : ℝ) = (D : ℝ) * (q i r : ℝ) := by
        intro i r
        have hden_ne : ((q i r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i r).den_nz
        have hmul_nat : (q i r).den * (D / (q i r).den) = D :=
          Nat.mul_div_cancel' (hD_dvd i r)
        have hmul_R : ((q i r).den : ℝ) * ((D / (q i r).den : ℕ) : ℝ) = (D : ℝ) := by
          exact_mod_cast hmul_nat
        have hq_cast : (q i r : ℝ) = ((q i r).num : ℝ) / ((q i r).den : ℝ) :=
          Rat.cast_def (q i r)
        dsimp only [c]
        rw [Int.cast_mul, Int.cast_natCast, hq_cast]
        field_simp
        rw [mul_assoc, mul_comm ((D / (q i r).den : ℕ) : ℝ), hmul_R]
      have hv_eq_cα : ∀ i : Fin n, v i = ∑ r : Fin d, (c i r : ℝ) * α r := by
        intro i
        rw [hv_repr i]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [α]
        rw [hc_eq i r]
        field_simp
      have hα_indep : LinearIndependent ℚ α := by
        have hsmul : α = fun r => (((D : ℚ)⁻¹) • e r) := by
          funext r
          simp only [α, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div]
        rw [hsmul]
        have hinv_ne : (D : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))
        exact he_indep.units_smul (fun _ => Units.mk0 _ hinv_ne)
      -- Split on `d = dim_ℚ V ≤ 1` vs `d ≥ 2`
      by_cases hd : d ≤ 1
      · -- Case 1: all speeds are commensurable (`d = 1`)
        have hd_pos : 0 < d := by
          by_contra hd0
          have hdz : d = 0 := by omega
          have h0 : v 0 = 0 := by
            rw [hv_eq_cα 0]
            refine Finset.sum_eq_zero fun r _ => ?_
            exact absurd r.2 (by omega)
          exact ne_of_gt (hv_pos 0) h0
        have hd1 : d = 1 := by omega
        let r₀ : Fin d := ⟨0, hd_pos⟩
        have hv_single : ∀ i : Fin n, v i = (c i r₀ : ℝ) * α r₀ := by
          intro i
          rw [hv_eq_cα i]
          have huniv : (Finset.univ : Finset (Fin d)) = {r₀} := by
            ext r
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by omega)
          rw [huniv, Finset.sum_singleton]
        have hα0_ne : α r₀ ≠ 0 := by
          intro h0
          have := hv_single 0
          rw [h0, mul_zero] at this
          exact ne_of_gt (hv_pos 0) this
        let a₀ : ℝ := |α r₀|
        have ha₀_pos : 0 < a₀ := abs_pos.mpr hα0_ne
        let w : Fin n → ℕ := fun i => (c i r₀).natAbs
        have hv_eq_wa : ∀ i : Fin n, v i = (w i : ℝ) * a₀ := by
          intro i
          have h1 : |v i| = |(c i r₀ : ℝ) * α r₀| := congrArg abs (hv_single i)
          rw [abs_of_pos (hv_pos i), abs_mul] at h1
          have habs_int : |(c i r₀ : ℝ)| = ((c i r₀).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [habs_int] at h1
          exact h1
        have hw_inj : Function.Injective w := by
          intro i j hij
          apply hv_inj
          rw [hv_eq_wa i, hv_eq_wa j, hij]
        have hw_pos : ∀ i : Fin n, 0 < w i := by
          intro i
          by_contra h0
          have hzw : w i = 0 := by omega
          have := hv_eq_wa i
          rw [hzw, Nat.cast_zero, zero_mul] at this
          exact ne_of_gt (hv_pos i) this
        obtain ⟨s, hs_pos, hs_dist⟩ := H n le_rfl w hw_inj hw_pos
        refine ⟨s / a₀, div_pos hs_pos ha₀_pos, fun i => ?_⟩
        have hmul : v i * (s / a₀) = (w i : ℝ) * s := by
          rw [hv_eq_wa i]
          field_simp
        rw [hmul]
        exact hs_dist i
      · -- Case 2: `d ≥ 2`, project onto a positive collision of two runners + apply Kronecker
        have hd2 : 2 ≤ d := by omega
        let r₀ : Fin d := ⟨0, by omega⟩
        let r₁ : Fin d := ⟨1, by omega⟩
        have hr01 : r₀ ≠ r₁ := fun h => by
          have : (0 : ℕ) = 1 := congrArg Fin.val h
          omega
        let ratio : Fin n → ℝ := fun i => (c i r₀ : ℝ) / v i
        have hratio_not_const : ∃ i : Fin n, ratio i ≠ ratio 0 := by
          by_contra hconst
          push Not at hconst
          set C : ℝ := ratio 0
          have hcv : ∀ i : Fin n, (c i r₀ : ℝ) = C * v i := fun i => by
            have hi := hconst i
            dsimp only [ratio] at hi
            exact (div_eq_iff (ne_of_gt (hv_pos i))).mp hi
          -- Expand `B r₀` and `B r₁` as `ℚ`-linear combinations of `v`
          have hex_comb : ∀ r : Fin d, ∃ lam : Fin n → ℚ,
              (e r = ∑ i : Fin n, (lam i : ℝ) * v i) ∧
              (∀ s : Fin d, ∑ i : Fin n, lam i * q i s = if s = r then 1 else 0) := by
            intro r
            have hmem : (B r : ℝ) ∈ Submodule.span ℚ (Set.range v) := (B r).2
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
            obtain ⟨f, hf⟩ := hmem
            refine ⟨fun i => f i, ?_, ?_⟩
            · have hf' : ∑ i : Fin n, (f i : ℝ) * v i = e r := by
                have h1 : (Finsupp.linearCombination ℚ v f : ℝ) = e r := hf
                rw [Finsupp.linearCombination_apply,
                  Finsupp.sum_fintype f (fun i a => a • v i) (fun i => zero_smul ℚ (v i))] at h1
                simpa only [Rat.smul_def] using h1
              exact hf'.symm
            · intro s
              have hV_eq : ∑ i : Fin n, f i • (⟨v i, hv_mem i⟩ : V) = B r := by
                apply Subtype.ext
                simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def]
                have h1 : (Finsupp.linearCombination ℚ v f : ℝ) = e r := hf
                rw [Finsupp.linearCombination_apply,
                  Finsupp.sum_fintype f (fun i a => a • v i) (fun i => zero_smul ℚ (v i))] at h1
                simpa only [Rat.smul_def] using h1
              have hrepr := congrArg (B.coord s) hV_eq
              simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul,
                Module.Basis.repr_self, Finsupp.single_apply] at hrepr
              simpa only [q, eq_comm] using hrepr
          obtain ⟨lam0, hlam0_e, hlam0_q⟩ := hex_comb r₀
          obtain ⟨lam1, hlam1_e, hlam1_q⟩ := hex_comb r₁
          have hCe1 : C * e r₁ = 0 := by
            calc C * e r₁ = C * ∑ i : Fin n, (lam1 i : ℝ) * v i := by rw [hlam1_e]
              _ = ∑ i : Fin n, (lam1 i : ℝ) * (C * v i) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : Fin n, (lam1 i : ℝ) * (c i r₀ : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [hcv i]
              _ = (D : ℝ) * ∑ i : Fin n, (lam1 i : ℝ) * (q i r₀ : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hc_eq i r₀]; ring
              _ = (D : ℝ) * ((∑ i : Fin n, lam1 i * q i r₀ : ℚ) : ℝ) := by
                  push_cast; rfl
              _ = 0 := by
                  rw [hlam1_q r₀]
                  simp [hr01]
          have he1_ne : e r₁ ≠ 0 := he_indep.ne_zero r₁
          have hC0 : C = 0 := (mul_eq_zero.mp hCe1).resolve_right he1_ne
          have hCe0 : C * e r₀ = (D : ℝ) := by
            calc C * e r₀ = C * ∑ i : Fin n, (lam0 i : ℝ) * v i := by rw [hlam0_e]
              _ = ∑ i : Fin n, (lam0 i : ℝ) * (C * v i) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : Fin n, (lam0 i : ℝ) * (c i r₀ : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [hcv i]
              _ = (D : ℝ) * ∑ i : Fin n, (lam0 i : ℝ) * (q i r₀ : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hc_eq i r₀]; ring
              _ = (D : ℝ) * ((∑ i : Fin n, lam0 i * q i r₀ : ℚ) : ℝ) := by
                  push_cast; rfl
              _ = (D : ℝ) := by
                  rw [hlam0_q r₀]
                  simp
          rw [hC0, zero_mul] at hCe0
          linarith
        -- Pick indices minimizing and maximizing `ratio`
        have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
        obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ ratio huniv_ne
        obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ ratio huniv_ne
        have hmin_lt_max : ratio i₀ < ratio j₀ := by
          obtain ⟨i, hi⟩ := hratio_not_const
          have hle0 : ratio i₀ ≤ ratio 0 := hi₀_min 0 (Finset.mem_univ 0)
          have hge0 : ratio 0 ≤ ratio j₀ := hj₀_max 0 (Finset.mem_univ 0)
          have hlei : ratio i₀ ≤ ratio i := hi₀_min i (Finset.mem_univ i)
          have hgei : ratio i ≤ ratio j₀ := hj₀_max i (Finset.mem_univ i)
          rcases lt_or_eq_of_le (le_trans hle0 hge0) with hlt | heq
          · exact hlt
          · exfalso; apply hi; linarith
        have hij_ne : i₀ ≠ j₀ := fun h => by rw [h] at hmin_lt_max; exact lt_irrefl _ hmin_lt_max
        -- Construct real direction `u ∈ ℝ^d` collapsing `i₀` and `j₀` while keeping all `w i > 0`
        let β' : Fin d → ℝ := fun r => (if r = r₀ then 1 else 0) - ratio i₀ * α r
        let lam : ℝ := (v i₀ / v j₀ - 1) / (ratio j₀ - ratio i₀)
        let u : Fin d → ℝ := fun r => α r + lam * β' r
        let w : Fin n → ℝ := fun i => ∑ r : Fin d, (c i r : ℝ) * u r
        have hw_formula : ∀ i : Fin n, w i = v i * (1 + lam * (ratio i - ratio i₀)) := by
          intro i
          have hβ_dot : ∑ r : Fin d, (c i r : ℝ) * β' r = v i * (ratio i - ratio i₀) := by
            have h1 : ∑ r : Fin d, (c i r : ℝ) * β' r =
                (∑ r : Fin d, (c i r : ℝ) * (if r = r₀ then 1 else 0)) -
                ratio i₀ * ∑ r : Fin d, (c i r : ℝ) * α r := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by dsimp only [β']; ring
            rw [h1, ← hv_eq_cα i]
            have hsingle : ∑ r : Fin d, (c i r : ℝ) * (if r = r₀ then (1 : ℝ) else 0) = (c i r₀ : ℝ) := by
              simp
            rw [hsingle]
            dsimp only [ratio]
            have hv0 : v i ≠ 0 := ne_of_gt (hv_pos i)
            field_simp
          calc w i = (∑ r : Fin d, (c i r : ℝ) * α r) + lam * ∑ r : Fin d, (c i r : ℝ) * β' r := by
                dsimp only [w, u]
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by ring
            _ = v i + lam * (v i * (ratio i - ratio i₀)) := by rw [← hv_eq_cα i, hβ_dot]
            _ = v i * (1 + lam * (ratio i - ratio i₀)) := by ring
        have hw_coll : w i₀ = w j₀ := by
          rw [hw_formula i₀, hw_formula j₀]
          have hdiff_ne : ratio j₀ - ratio i₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmin_lt_max)
          have hvj_ne : v j₀ ≠ 0 := ne_of_gt (hv_pos j₀)
          dsimp only [lam]
          field_simp
          ring
        have hw_pos : ∀ i : Fin n, 0 < w i := by
          intro i
          rw [hw_formula i]
          refine mul_pos (hv_pos i) ?_
          have hlo : 0 ≤ ratio i - ratio i₀ := sub_nonneg.mpr (hi₀_min i (Finset.mem_univ i))
          have hhi : ratio i - ratio i₀ ≤ ratio j₀ - ratio i₀ :=
            sub_le_sub_right (hj₀_max i (Finset.mem_univ i)) _
          have hdenom_pos : 0 < ratio j₀ - ratio i₀ := sub_pos.mpr hmin_lt_max
          let τ : ℝ := (ratio i - ratio i₀) / (ratio j₀ - ratio i₀)
          have hτ0 : 0 ≤ τ := div_nonneg hlo (le_of_lt hdenom_pos)
          have hτ1 : τ ≤ 1 := (div_le_one hdenom_pos).mpr hhi
          have hcomb : 1 + lam * (ratio i - ratio i₀) = (1 - τ) * 1 + τ * (v i₀ / v j₀) := by
            dsimp only [lam, τ]
            have hne : ratio j₀ - ratio i₀ ≠ 0 := ne_of_gt hdenom_pos
            field_simp
            ring
          rw [hcomb]
          have hratio_pos : 0 < v i₀ / v j₀ := div_pos (hv_pos i₀) (hv_pos j₀)
          rcases eq_or_lt_of_le hτ0 with h0 | hpos
          · rw [← h0]; norm_num
          · have h1m : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
            have hprod : 0 < τ * (v i₀ / v j₀) := mul_pos hpos hratio_pos
            linarith
        -- Deduplicate `w`: since `w i₀ = w j₀` with `i₀ ≠ j₀`, the image has size `m < n`
        let S : Finset ℝ := Finset.univ.image w
        have hS_eq : S = (Finset.univ.erase j₀).image w := by
          ext x
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨i, rfl⟩
            by_cases hi : i = j₀
            · subst hi; exact ⟨i₀, ⟨hij_ne, trivial⟩, hw_coll⟩
            · exact ⟨i, ⟨hi, trivial⟩, rfl⟩
          · rintro ⟨i, _, rfl⟩
            exact ⟨i, rfl⟩
        have hS_card_lt : S.card < n := by
          have hle : S.card ≤ (Finset.univ.erase j₀).card := by
            rw [hS_eq]; exact Finset.card_image_le
          have herase : (Finset.univ.erase j₀).card = k := by
            simp [n]
          omega
        let emb := S.equivFin
        let w' : Fin S.card → ℝ := fun idx => (emb.symm idx).1
        have hw'_inj : Function.Injective w' := fun a b hab =>
          emb.symm.injective (Subtype.ext hab)
        have hw'_pos : ∀ idx : Fin S.card, 0 < w' idx := by
          intro idx
          have hmem : (emb.symm idx).1 ∈ S := (emb.symm idx).2
          rw [Finset.mem_image] at hmem
          obtain ⟨i, _, hi⟩ := hmem
          dsimp only [w']
          rw [← hi]
          exact hw_pos i
        -- Apply induction hypothesis to the strictly smaller system `w'` (`S.card < n`)
        obtain ⟨s, hs_pos, hs_dist⟩ :=
          ih S.card hS_card_lt (fun m hm => H m (le_trans hm (le_of_lt hS_card_lt))) w' hw'_inj hw'_pos
        have hw_dist : ∀ i : Fin n, (1 : ℝ) / ((S.card : ℝ) + 1) ≤ distToInt (w i * s) := by
          intro i
          have hmem : w i ∈ S := Finset.mem_image_of_mem w (Finset.mem_univ i)
          let idx : Fin S.card := emb ⟨w i, hmem⟩
          have hwi : w' idx = w i := by simp only [w', idx, Equiv.symm_apply_apply]
          have hdi := hs_dist idx
          rw [hwi] at hdi
          exact hdi
        -- Strict positive slack `gap = 1 / (S.card + 1) - 1 / (n + 1) > 0`
        let gap : ℝ := (1 : ℝ) / ((S.card : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1)
        have hgap_pos : 0 < gap := by
          dsimp only [gap]
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
          have h2 : (0 : ℝ) < (S.card : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
          rw [sub_pos, div_lt_div_iff₀ h1 h2]
          have hltR : (S.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hS_card_lt
          linarith
        let M : ℝ := 1 + ∑ i : Fin n, ∑ r : Fin d, |(c i r : ℝ)|
        have hM_pos : 0 < M := by
          have : 0 ≤ ∑ i : Fin n, ∑ r : Fin d, |(c i r : ℝ)| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        let ε : ℝ := gap / M
        have hε_pos : 0 < ε := div_pos hgap_pos hM_pos
        let θ : Fin d → ℝ := fun r => s * u r
        -- Apply `d`-dimensional Kronecker approximation to hit `θ` within `ε`
        obtain ⟨t, ht_pos, ht_approx⟩ := kronecker_approximation hα_indep θ hε_pos
        refine ⟨t, ht_pos, fun i => ?_⟩
        have hdiff_eq : v i * t - w i * s = ∑ r : Fin d, (c i r : ℝ) * (t * α r - θ r) := by
          rw [hv_eq_cα i]
          dsimp only [w, θ]
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        have hsum_c_lt : ∑ r : Fin d, |(c i r : ℝ)| < M := by
          have h1 : ∑ r : Fin d, |(c i r : ℝ)| ≤ ∑ i' : Fin n, ∑ r : Fin d, |(c i' r : ℝ)| :=
            Finset.single_le_sum (f := fun i' => ∑ r : Fin d, |(c i' r : ℝ)|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          dsimp only [M]
          linarith
        have hdist_diff : distToInt (v i * t - w i * s) < gap := by
          rw [hdiff_eq]
          calc distToInt (∑ r : Fin d, (c i r : ℝ) * (t * α r - θ r))
              ≤ ∑ r : Fin d, distToInt ((c i r : ℝ) * (t * α r - θ r)) := distToInt_sum_le _ _
            _ ≤ ∑ r : Fin d, |(c i r : ℝ)| * distToInt (t * α r - θ r) :=
                Finset.sum_le_sum fun r _ => distToInt_zsmul_le (c i r) (t * α r - θ r)
            _ ≤ ∑ r : Fin d, |(c i r : ℝ)| * ε :=
                Finset.sum_le_sum fun r _ =>
                  mul_le_mul_of_nonneg_left (le_of_lt (ht_approx r)) (abs_nonneg _)
            _ = (∑ r : Fin d, |(c i r : ℝ)|) * ε := (Finset.sum_mul _ _ _).symm
            _ < M * ε := mul_lt_mul_of_pos_right hsum_c_lt hε_pos
            _ = gap := mul_div_cancel₀ gap (ne_of_gt hM_pos)
        have htri := abs_distToInt_sub_le (v i * t) (w i * s)
        have hwi_ge := hw_dist i
        have hlower : distToInt (w i * s) - distToInt (v i * t - w i * s) ≤ distToInt (v i * t) := by
          linarith [(abs_le.mp htri).1]
        have hn_cast : ((k + 1 : ℕ) : ℝ) = (n : ℝ) := rfl
        rw [hn_cast]
        dsimp only [gap] at hdist_diff
        linarith

/-- **Full Conjecture Reduction to Positive Integer Speeds:**
if `LonelyRunnerPosInt m (1 / (m + 1))` holds for every `m ≤ n`, then the full real-speed
`LonelyRunnerConjecture (n + 1)` holds. -/
theorem lonelyRunnerConjecture_of_posInt (n : ℕ)
    (H : ∀ m ≤ n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) :
    LonelyRunnerConjecture (n + 1) := by
  rw [lonelyRunnerConjecture_succ_iff]
  apply lonelyRunnerGap_of_posReal
  intro m hm
  have hmono : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
    linarith
  exact (lonelyRunnerPosReal_of_posInt m (fun j hj => H j (le_trans hj hm))).mono hmono

end LonelyRunner
