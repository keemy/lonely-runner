module

public import LonelyRunner.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# Kronecker's Simultaneous Approximation Theorem (Full `d`-Dimensional Version)

This file proves the continuous `d`-dimensional **Kronecker Approximation Theorem**:
if `α : Fin d → ℝ` is `ℚ`-linearly independent, then for any target `θ : Fin d → ℝ` and `ε > 0`,
there exists a positive real time `t > 0` such that `distToInt (t * α r - θ r) < ε` for all `r`.

The proof combines Mathlib's multivariate trigonometric polynomial density
(`UnitAddTorus.span_mFourier_closure_eq_top`) with purely algebraic finite geometric sums
(both on a spatial grid `(Fin N)^d` and along a discrete arithmetic progression `t_n = n * h`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem distToInt_periodic : Function.Periodic distToInt 1 := fun x => by
  simpa using distToInt_add_intCast x 1

/-- `distToInt` descended to the unit circle `UnitAddCircle = ℝ ⧸ ℤ`. -/
noncomputable def distToIntCircle : UnitAddCircle → ℝ :=
  distToInt_periodic.lift

@[simp]
theorem distToIntCircle_coe (x : ℝ) : distToIntCircle (x : UnitAddCircle) = distToInt x :=
  distToInt_periodic.lift_coe x

theorem continuous_distToIntCircle : Continuous distToIntCircle := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  change Continuous (fun x : ℝ => distToIntCircle (x : UnitAddCircle))
  simpa only [distToIntCircle_coe] using continuous_distToInt

private theorem exp_two_pi_I_mul_eq_one_iff (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1 ↔ ∃ k : ℤ, x = k := by
  rw [Complex.exp_eq_one_iff]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by
      rw [hk]; ring
    have hxC : (x : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI hmul
    exact Complex.ofReal_injective (by simpa using hxC)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private theorem mFourier_coe_apply {d : ℕ} (m : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier m (fun r => (x r : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ r : Fin d, (m r : ℝ) * x r : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem gridAvg_mFourier {d : ℕ} (m : Fin d → ℤ) {N : ℕ} (hN : 0 < N)
    (hm : ∀ r : Fin d, (m r).natAbs < N) :
    ((1 : ℂ) / ((N : ℂ) ^ d)) *
      ∑ k : Fin d → Fin N,
        UnitAddTorus.mFourier m (fun r => (((k r).1 : ℝ) / (N : ℝ) : UnitAddCircle)) =
      if m = 0 then 1 else 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hprod :
      ∑ k : Fin d → Fin N,
        UnitAddTorus.mFourier m (fun r => (((k r).1 : ℝ) / (N : ℝ) : UnitAddCircle)) =
      ∏ r : Fin d, ∑ j : Fin N,
        AddCircle.fourier (m r) (((j.1 : ℝ) / (N : ℝ) : UnitAddCircle)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    exact (Fintype.prod_sum fun r (j : Fin N) =>
      AddCircle.fourier (m r) (((j.1 : ℝ) / (N : ℝ) : UnitAddCircle))).symm
  rw [hprod]
  split_ifs with h0
  · subst h0
    simp only [Pi.zero_apply, AddCircle.fourier_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.prod_const]
    field_simp
  · have hex : ∃ r : Fin d, m r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    have hzero : ∑ j : Fin N,
        AddCircle.fourier (m r₀) (((j.1 : ℝ) / (N : ℝ) : UnitAddCircle)) = 0 := by
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((m r₀ : ℝ) / (N : ℝ) : ℝ) : ℂ))
      have hterm : ∀ j : Fin N,
          AddCircle.fourier (m r₀) (((j.1 : ℝ) / (N : ℝ) : UnitAddCircle)) = ζ ^ j.1 := by
        intro j
        rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have hsum_eq : ∑ j : Fin N,
          AddCircle.fourier (m r₀) (((j.1 : ℝ) / (N : ℝ) : UnitAddCircle)) =
          ∑ j ∈ Finset.range N, ζ ^ j := by
        simp_rw [hterm]
        rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) N]
      rw [hsum_eq]
      have hζ_ne : ζ ≠ 1 := by
        intro heq
        obtain ⟨k, hk⟩ := (exp_two_pi_I_mul_eq_one_iff _).mp heq
        have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hmul : (m r₀ : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff (ne_of_gt hNR)).mp hk
        have hmulZ : m r₀ = k * (N : ℤ) := by exact_mod_cast hmul
        have hk0 : k ≠ 0 := by
          intro h0k
          rw [h0k, zero_mul] at hmulZ
          exact hr₀ hmulZ
        have hge : N ≤ (m r₀).natAbs := by
          rw [hmulZ, Int.natAbs_mul, Int.natAbs_natCast]
          have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
          exact Nat.le_mul_of_pos_left N hk1
        exact absurd (hm r₀) (not_lt.mpr hge)
      rw [geom_sum_eq hζ_ne]
      have hζN : ζ ^ N = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_natCast_mul]
        have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((m r₀ : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I * ((m r₀ : ℝ) : ℂ) := by
          push_cast
          field_simp
        rw [harg]
        exact (exp_two_pi_I_mul_eq_one_iff (m r₀ : ℝ)).mpr ⟨m r₀, rfl⟩
      rw [hζN, sub_self, zero_div]
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hzero, mul_zero]

private theorem timeAvg_geom_bound {x : ℝ} (hx0 : 0 < |x|) (hx_le : |x| ≤ 1 / 2) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
    ζ ≠ 1 ∧ ∀ M : ℕ, 0 < M →
      ‖((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, ζ ^ (n.1 + 1)‖ ≤
        2 / ((M : ℝ) * ‖ζ - 1‖) := by
  intro ζ
  have hζ_ne : ζ ≠ 1 := by
    intro heq
    obtain ⟨k, rfl⟩ := (exp_two_pi_I_mul_eq_one_iff x).mp heq
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero] at hx0
      exact lt_irrefl 0 hx0
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hk1R : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk1
    linarith
  refine ⟨hζ_ne, fun M hM => ?_⟩
  have hnorm_ζ : ‖ζ‖ = 1 := norm_exp_two_pi_I_mul x
  have hsum : ∑ n : Fin M, ζ ^ (n.1 + 1) = ζ * ((ζ ^ M - 1) / (ζ - 1)) := by
    have h1 : ∑ n : Fin M, ζ ^ (n.1 + 1) = ζ * ∑ n ∈ Finset.range M, ζ ^ n := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun n => ζ * ζ ^ n) M]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_succ']
    rw [h1, geom_sum_eq hζ_ne]
  rw [hsum, norm_mul, norm_mul, norm_div, norm_div, norm_one, Complex.norm_natCast,
    hnorm_ζ, one_mul]
  have hnum : ‖ζ ^ M - 1‖ ≤ 2 := by
    calc ‖ζ ^ M - 1‖ ≤ ‖ζ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hnorm_ζ, one_pow]; norm_num
  have hden_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  calc (1 / (M : ℝ)) * (‖ζ ^ M - 1‖ / ‖ζ - 1‖)
      = ‖ζ ^ M - 1‖ / ((M : ℝ) * ‖ζ - 1‖) := by ring
    _ ≤ 2 / ((M : ℝ) * ‖ζ - 1‖) := div_le_div_of_nonneg_right hnum (by positivity)

private theorem oneD_bump_gridAvg_ge (θ₀ : ℝ) {η : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / 4)
    {N : ℕ} (hN_ge : 8 / η ≤ (N : ℝ)) :
    η ^ 2 / 16 ≤ ((1 : ℝ) / (N : ℝ)) *
      ∑ j : Fin N, max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ₀)) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < 8 / η := by positivity
    linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp hNR_pos
  have h8le : 8 ≤ η * (N : ℝ) := by
    have := (div_le_iff₀ hη0).mp hN_ge
    linarith
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = Nat.floor (η * (N : ℝ) / 4) := ⟨_, rfl⟩
  have hL_ge2 : 2 ≤ L := hL_def ▸ Nat.le_floor (by norm_num; linarith)
  have hL_le : (L : ℝ) ≤ η * (N : ℝ) / 4 := hL_def ▸ Nat.floor_le (by positivity)
  have hL_lt_N : L < N := by
    have hlt : (L : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hL_ge_real : η * (N : ℝ) / 8 ≤ (L : ℝ) := by
    have hlt1 : η * (N : ℝ) / 4 < (L : ℝ) + 1 := hL_def ▸ Nat.lt_floor_add_one _
    linarith
  obtain ⟨j₀, hj₀_def⟩ : ∃ j₀ : ℕ, j₀ = Nat.floor ((N : ℝ) * Int.fract θ₀) := ⟨_, rfl⟩
  have hj₀_lo : (j₀ : ℝ) ≤ (N : ℝ) * Int.fract θ₀ :=
    hj₀_def ▸ Nat.floor_le (mul_nonneg (le_of_lt hNR_pos) (Int.fract_nonneg θ₀))
  have hj₀_hi : (N : ℝ) * Int.fract θ₀ < (j₀ : ℝ) + 1 := hj₀_def ▸ Nat.lt_floor_add_one _
  let emb : Fin L → Fin N := fun s => ⟨(j₀ + s.1) % N, Nat.mod_lt _ hN_pos⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have hmod : (j₀ + a.1) % N = (j₀ + b.1) % N := congrArg Fin.val hab
    have haN : a.1 < N := lt_trans a.2 hL_lt_N
    have hbN : b.1 < N := lt_trans b.2 hL_lt_N
    have hmod_ab : a.1 % N = b.1 % N := Nat.ModEq.add_left_cancel' j₀ hmod
    rw [Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hbN] at hmod_ab
    exact Fin.ext hmod_ab
  let g : Fin N → ℝ := fun j => max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ₀))
  have hg_nonneg : ∀ j : Fin N, 0 ≤ g j := fun _ => le_max_left _ _
  have hval_ge : ∀ s : Fin L, η / 2 ≤ g (emb s) := by
    intro s
    refine le_trans ?_ (le_max_right _ _)
    have hdiv_mod : (((emb s).1 : ℝ) / (N : ℝ)) =
        ((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - (((j₀ + s.1) / N : ℕ) : ℝ) := by
      have hdivmod : N * ((j₀ + s.1) / N) + (j₀ + s.1) % N = j₀ + s.1 :=
        Nat.div_add_mod (j₀ + s.1) N
      have hR : (N : ℝ) * (((j₀ + s.1) / N : ℕ) : ℝ) + (((j₀ + s.1) % N : ℕ) : ℝ) =
          ((j₀ + s.1 : ℕ) : ℝ) := by exact_mod_cast hdivmod
      dsimp only [emb]
      field_simp
      linarith
    have hdist_eq : distToInt (((emb s).1 : ℝ) / (N : ℝ) - θ₀) =
        distToInt (((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - Int.fract θ₀) := by
      have hsub : (((emb s).1 : ℝ) / (N : ℝ) - θ₀) =
          (((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - Int.fract θ₀) -
          ((((j₀ + s.1) / N : ℕ) : ℤ) + ⌊θ₀⌋ : ℤ) := by
        rw [hdiv_mod]
        simp only [Int.fract, Int.cast_add, Int.cast_natCast]
        ring
      rw [hsub, distToInt_sub_intCast]
    rw [hdist_eq]
    have hdist_le : distToInt (((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - Int.fract θ₀) ≤
        |((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - Int.fract θ₀| := distToInt_le_abs _
    have hs_lt : (s.1 : ℝ) < (L : ℝ) := Nat.cast_lt.mpr s.2
    have habs_lt : |((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - Int.fract θ₀| ≤ η / 2 := by
      have hnum_abs : |((j₀ + s.1 : ℕ) : ℝ) - (N : ℝ) * Int.fract θ₀| ≤ η * (N : ℝ) / 2 := by
        rw [abs_le]
        push_cast
        constructor <;> linarith
      have hEq : ((j₀ + s.1 : ℕ) : ℝ) / (N : ℝ) - Int.fract θ₀ =
          (((j₀ + s.1 : ℕ) : ℝ) - (N : ℝ) * Int.fract θ₀) / (N : ℝ) := by
        field_simp
      rw [hEq, abs_div, abs_of_pos hNR_pos, div_le_iff₀ hNR_pos]
      linarith
    linarith
  have hsum_ge : (L : ℝ) * (η / 2) ≤ ∑ j : Fin N, g j := by
    calc (L : ℝ) * (η / 2)
        = ∑ _s : Fin L, (η / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ s : Fin L, g (emb s) := Finset.sum_le_sum fun s _ => hval_ge s
      _ = ∑ j ∈ Finset.univ.image emb, g j :=
            (Finset.sum_image (fun a _ b _ h => hemb_inj h)).symm
      _ ≤ ∑ j ∈ Finset.univ, g j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => hg_nonneg j)
  have hmul : η ^ 2 / 16 * (N : ℝ) ≤ (L : ℝ) * (η / 2) := by
    calc η ^ 2 / 16 * (N : ℝ) = (η * (N : ℝ) / 8) * (η / 2) := by ring
      _ ≤ (L : ℝ) * (η / 2) := mul_le_mul_of_nonneg_right hL_ge_real (by linarith)
  have hdiv : η ^ 2 / 16 ≤ ((1 : ℝ) / (N : ℝ)) * ((L : ℝ) * (η / 2)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hNR_pos]
    exact hmul
  exact le_trans hdiv (mul_le_mul_of_nonneg_left hsum_ge (by positivity))

/-- **Kronecker's Simultaneous Approximation Theorem (`d`-dimensional continuous version):**
if `α : Fin d → ℝ` is linearly independent over `ℚ`, then for any `θ : Fin d → ℝ` and `ε > 0`,
there exists `t > 0` such that `distToInt (t * α r - θ r) < ε` for all `r : Fin d`. -/
theorem kronecker_approximation {d : ℕ} {α : Fin d → ℝ}
    (hα : LinearIndependent ℚ α) (θ : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ r : Fin d, distToInt (t * α r - θ r) < ε := by
  classical
  by_contra hno
  push Not at hno
  set η : ℝ := min ε (1 / 4)
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
  -- Continuous non-negative bump function on `UnitAddTorus (Fin d)` vanishing on `{t • α | t > 0}`
  let bumpReal : UnitAddTorus (Fin d) → ℝ := fun x =>
    ∏ r : Fin d, max (0 : ℝ) (η - distToIntCircle (x r - (θ r : UnitAddCircle)))
  have hbump_cont : Continuous bumpReal := by
    have hterm : ∀ r : Fin d, Continuous (fun x : UnitAddTorus (Fin d) =>
        max (0 : ℝ) (η - distToIntCircle (x r - (θ r : UnitAddCircle)))) := fun r =>
      continuous_const.max (continuous_const.sub
        (continuous_distToIntCircle.comp ((continuous_apply r).sub continuous_const)))
    dsimp only [bumpReal]
    fun_prop
  let f : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x => (bumpReal x : ℂ), Complex.continuous_ofReal.comp hbump_cont⟩
  have hf_zero : ∀ t : ℝ, 0 < t → f (fun r => (t * α r : UnitAddCircle)) = 0 := by
    intro t ht
    obtain ⟨r₀, hr₀⟩ := hno t ht
    have hfac : max (0 : ℝ)
        (η - distToIntCircle ((t * α r₀ : UnitAddCircle) - (θ r₀ : UnitAddCircle))) = 0 := by
      have hsub : (t * α r₀ : UnitAddCircle) - (θ r₀ : UnitAddCircle) =
          ((t * α r₀ - θ r₀ : ℝ) : UnitAddCircle) :=
        (QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) (t * α r₀) (θ r₀)).symm
      rw [hsub, distToIntCircle_coe]
      exact max_eq_left (by linarith)
    change ((∏ r : Fin d, max (0 : ℝ)
      (η - distToIntCircle ((t * α r : UnitAddCircle) - (θ r : UnitAddCircle))) : ℝ) : ℂ) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hfac, Complex.ofReal_zero]
  -- Positive lower bound `δ` on the spatial grid average of `f`
  set δ : ℝ := (η ^ 2 / 16) ^ d
  have hδ_pos : 0 < δ := pow_pos (by positivity) d
  -- Approximate `f` uniformly within `δ / 3` by a trigonometric polynomial `P`
  have hmem_top : f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  have hmem_closure : f ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) : Set _) :=
    hmem_top
  rw [Metric.mem_closure_iff] at hmem_closure
  obtain ⟨P, hP_span, hdist_fP⟩ := hmem_closure (δ / 3) (by positivity)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, hcP⟩ := hP_span
  let F : Finset (Fin d → ℤ) := insert 0 c.support
  have hP_eq : ∀ x : UnitAddTorus (Fin d),
      P x = ∑ m ∈ F, c m * UnitAddTorus.mFourier m x := by
    intro x
    have h1 : P x = (Finsupp.linearCombination ℂ (UnitAddTorus.mFourier (d := Fin d)) c) x :=
      congrArg (fun g : C(UnitAddTorus (Fin d), ℂ) => g x) hcP.symm
    rw [h1, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_subset (Finset.subset_insert 0 c.support) fun m _ hm => by
      rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
  have hPf_norm : ∀ x : UnitAddTorus (Fin d), ‖P x - f x‖ < δ / 3 := by
    intro x
    calc ‖P x - f x‖ = ‖(P - f) x‖ := rfl
      _ ≤ ‖P - f‖ := ContinuousMap.norm_coe_le_norm (P - f) x
      _ = dist P f := (dist_eq_norm P f).symm
      _ = dist f P := dist_comm P f
      _ < δ / 3 := hdist_fP
  -- Step 1: Spatial grid average shows `‖c 0‖ > 2δ / 3`
  let N : ℕ := max (Nat.ceil (8 / η)) (1 + ∑ m ∈ F, ∑ r : Fin d, (m r).natAbs)
  have hN_ge_eta : 8 / η ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _))
  have hN_pos : 0 < N := by
    have : 1 ≤ N := le_trans (Nat.le_add_right 1 _) (le_max_right _ _)
    omega
  have hN_gt_m : ∀ m ∈ F, ∀ r : Fin d, (m r).natAbs < N := by
    intro m hm r
    have h1 : (m r).natAbs ≤ ∑ r' : Fin d, (m r').natAbs :=
      Finset.single_le_sum (f := fun r' : Fin d => (m r').natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have h2 : ∑ r' : Fin d, (m r').natAbs ≤ ∑ m' ∈ F, ∑ r' : Fin d, (m' r').natAbs :=
      Finset.single_le_sum (f := fun m' => ∑ r' : Fin d, (m' r').natAbs)
        (fun _ _ => Nat.zero_le _) hm
    have h3 : 1 + ∑ m' ∈ F, ∑ r' : Fin d, (m' r').natAbs ≤ N := le_max_right _ _
    omega
  let gridPt : (Fin d → Fin N) → UnitAddTorus (Fin d) :=
    fun k r => (((k r).1 : ℝ) / (N : ℝ) : UnitAddCircle)
  have hgridP : ((1 : ℂ) / ((N : ℂ) ^ d)) * ∑ k : Fin d → Fin N, P (gridPt k) = c 0 := by
    simp_rw [hP_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ m ∈ F,
        ((1 : ℂ) / ((N : ℂ) ^ d)) * ∑ k : Fin d → Fin N, c m * UnitAddTorus.mFourier m (gridPt k) =
        if m = 0 then c 0 else 0 := by
      intro m hm
      rw [← Finset.mul_sum]
      have hcomm : ((1 : ℂ) / ((N : ℂ) ^ d)) * (c m * ∑ k : Fin d → Fin N, UnitAddTorus.mFourier m (gridPt k)) =
          c m * (((1 : ℂ) / ((N : ℂ) ^ d)) * ∑ k : Fin d → Fin N, UnitAddTorus.mFourier m (gridPt k)) := by
        ring
      rw [hcomm, gridAvg_mFourier m hN_pos (hN_gt_m m hm)]
      split_ifs with h0
      · subst h0; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' F (0 : Fin d → ℤ)]
    simp [F]
  have hgridf_ge : δ ≤ ((1 : ℝ) / ((N : ℝ) ^ d)) * ∑ k : Fin d → Fin N, bumpReal (gridPt k) := by
    have hprod : ∑ k : Fin d → Fin N, bumpReal (gridPt k) =
        ∏ r : Fin d, ∑ j : Fin N,
          max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ r)) := by
      have heq : ∀ k : Fin d → Fin N, bumpReal (gridPt k) =
          ∏ r : Fin d, max (0 : ℝ) (η - distToInt (((k r).1 : ℝ) / (N : ℝ) - θ r)) := by
        intro k
        refine Finset.prod_congr rfl fun r _ => ?_
        have hsub : ((((k r).1 : ℝ) / (N : ℝ) : UnitAddCircle) - (θ r : UnitAddCircle)) =
            ((((k r).1 : ℝ) / (N : ℝ) - θ r : ℝ) : UnitAddCircle) :=
          (QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) _ _).symm
        rw [hsub, distToIntCircle_coe]
      simp_rw [heq]
      exact (Fintype.prod_sum fun r (j : Fin N) =>
        max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ r))).symm
    rw [hprod]
    have hdiv_prod : ((1 : ℝ) / ((N : ℝ) ^ d)) *
        ∏ r : Fin d, ∑ j : Fin N, max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ r)) =
        ∏ r : Fin d, (((1 : ℝ) / (N : ℝ)) *
          ∑ j : Fin N, max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ r))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow]
    rw [hdiv_prod]
    have hprod_le : ∀ (s : Finset (Fin d)),
        ∏ _r ∈ s, (η ^ 2 / 16) ≤ ∏ r ∈ s, (((1 : ℝ) / (N : ℝ)) *
          ∑ j : Fin N, max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ r))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine mul_le_mul (oneD_bump_gridAvg_ge (θ a) hη0 hη_le_quarter hN_ge_eta) ih ?_ ?_
        · exact Finset.prod_nonneg fun _ _ => by positivity
        · exact le_trans (by positivity) (oneD_bump_gridAvg_ge (θ a) hη0 hη_le_quarter hN_ge_eta)
    calc δ = ∏ _r : Fin d, (η ^ 2 / 16) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ r : Fin d, (((1 : ℝ) / (N : ℝ)) *
            ∑ j : Fin N, max (0 : ℝ) (η - distToInt ((j.1 : ℝ) / (N : ℝ) - θ r))) :=
          hprod_le Finset.univ
  have hc0_gt : 2 * δ / 3 < ‖c 0‖ := by
    let avgf : ℝ := ((1 : ℝ) / ((N : ℝ) ^ d)) * ∑ k : Fin d → Fin N, bumpReal (gridPt k)
    have hdiff_eq : c 0 - (avgf : ℂ) =
        ((1 : ℂ) / ((N : ℂ) ^ d)) * ∑ k : Fin d → Fin N, (P (gridPt k) - f (gridPt k)) := by
      rw [← hgridP, Finset.sum_sub_distrib, mul_sub]
      congr 1
      dsimp only [avgf, f]
      push_cast
      rfl
    have hcard_grid : Fintype.card (Fin d → Fin N) = N ^ d := by
      simp [Fintype.card_fin]
    have hNR_pow_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN_pos) d
    have hdiff_lt : ‖c 0 - (avgf : ℂ)‖ < δ / 3 := by
      rw [hdiff_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have hsum_lt : ‖∑ k : Fin d → Fin N, (P (gridPt k) - f (gridPt k))‖ <
          ((N : ℝ) ^ d) * (δ / 3) := by
        calc ‖∑ k : Fin d → Fin N, (P (gridPt k) - f (gridPt k))‖
            ≤ ∑ k : Fin d → Fin N, ‖P (gridPt k) - f (gridPt k)‖ := norm_sum_le _ _
          _ < ∑ _k : Fin d → Fin N, (δ / 3) := by
              refine Finset.sum_lt_sum_of_nonempty ?_ (fun k _ => hPf_norm (gridPt k))
              have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
              exact Finset.univ_nonempty
          _ = ((N : ℝ) ^ d) * (δ / 3) := by
              rw [Finset.sum_const, Finset.card_univ, hcard_grid, nsmul_eq_mul, Nat.cast_pow]
      calc (1 / (N : ℝ) ^ d) * ‖∑ k : Fin d → Fin N, (P (gridPt k) - f (gridPt k))‖
          < (1 / (N : ℝ) ^ d) * (((N : ℝ) ^ d) * (δ / 3)) :=
            mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = δ / 3 := by field_simp
    have havgf_norm : ‖(avgf : ℂ)‖ = avgf := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (le_of_lt hδ_pos) hgridf_ge)]
    have htri : ‖(avgf : ℂ)‖ ≤ ‖c 0‖ + ‖c 0 - (avgf : ℂ)‖ := by
      have : (avgf : ℂ) = c 0 - (c 0 - (avgf : ℂ)) := by ring
      calc ‖(avgf : ℂ)‖ = ‖c 0 - (c 0 - (avgf : ℂ))‖ := by rw [← this]
        _ ≤ ‖c 0‖ + ‖c 0 - (avgf : ℂ)‖ := norm_sub_le _ _
    rw [havgf_norm] at htri
    linarith
  -- Step 2: Discrete time average along `t_n = (n + 1) * h` shows `‖c 0‖ ≤ 2δ / 3`
  let ω : (Fin d → ℤ) → ℝ := fun m => ∑ r : Fin d, (m r : ℝ) * α r
  have hω_ne : ∀ m : Fin d → ℤ, m ≠ 0 → ω m ≠ 0 := by
    intro m hm h0
    have hcomb : ∑ r : Fin d, ((m r : ℚ) • α r) = 0 := by
      simpa only [Rat.smul_def, Rat.cast_intCast] using h0
    have hzero := linearIndependent_iff'.mp hα Finset.univ (fun r => (m r : ℚ)) hcomb
    apply hm
    funext r
    exact Int.cast_eq_zero.mp (hzero r (Finset.mem_univ r))
  let h : ℝ := 1 / (2 * (1 + ∑ m ∈ F, |ω m|))
  have hh_pos : 0 < h := by
    have : 0 ≤ ∑ m ∈ F, |ω m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hhω_le : ∀ m ∈ F, |h * ω m| ≤ 1 / 2 := by
    intro m hm
    rw [abs_mul, abs_of_pos hh_pos]
    have hle : |ω m| ≤ ∑ m' ∈ F, |ω m'| :=
      Finset.single_le_sum (f := fun m' => |ω m'|) (fun _ _ => abs_nonneg _) hm
    have hden_pos : 0 < 2 * (1 + ∑ m' ∈ F, |ω m'|) := by
      have : 0 ≤ ∑ m' ∈ F, |ω m'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    dsimp only [h]
    rw [one_div_mul_eq_div, div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  let Fnz : Finset (Fin d → ℤ) := F.erase 0
  let ζ : (Fin d → ℤ) → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * ((h * ω m : ℝ) : ℂ))
  have hζ_prop : ∀ m ∈ Fnz, ζ m ≠ 1 ∧ ∀ M : ℕ, 0 < M →
      ‖((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, (ζ m) ^ (n.1 + 1)‖ ≤
        2 / ((M : ℝ) * ‖ζ m - 1‖) := by
    intro m hm
    have hmF : m ∈ F := Finset.mem_of_mem_erase hm
    have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
    have hpos : 0 < |h * ω m| := by
      rw [abs_pos]
      exact mul_ne_zero (ne_of_gt hh_pos) (hω_ne m hm0)
    exact timeAvg_geom_bound hpos (hhω_le m hmF)
  let B : ℝ := ∑ m ∈ Fnz, ‖c m‖ * (2 / ‖ζ m - 1‖)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun m _ => by positivity
  let M : ℕ := max 1 (Nat.ceil (3 * B / δ) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hBM_lt : B / (M : ℝ) < δ / 3 := by
    have h1 : 3 * B / δ + 1 ≤ (M : ℝ) := by
      have hceil : 3 * B / δ ≤ (Nat.ceil (3 * B / δ) : ℝ) := Nat.le_ceil _
      have hleM : ((Nat.ceil (3 * B / δ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      push_cast at hleM
      linarith
    have hgt : 3 * B / δ < (M : ℝ) := by linarith
    rw [div_lt_iff₀ hMR_pos]
    have h2 : 3 * B < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  let timePt : Fin M → UnitAddTorus (Fin d) :=
    fun n r => ((((n.1 + 1 : ℕ) : ℝ) * h * α r) : UnitAddCircle)
  have htimeP_norm : ‖((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n)‖ < δ / 3 := by
    have hP_lt : ∀ n : Fin M, ‖P (timePt n)‖ < δ / 3 := by
      intro n
      have htn_pos : 0 < ((n.1 + 1 : ℕ) : ℝ) * h := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hh_pos
      have hf0 : f (timePt n) = 0 := hf_zero (((n.1 + 1 : ℕ) : ℝ) * h) htn_pos
      simpa [hf0] using hPf_norm (timePt n)
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_lt : ‖∑ n : Fin M, P (timePt n)‖ < (M : ℝ) * (δ / 3) := by
      calc ‖∑ n : Fin M, P (timePt n)‖
          ≤ ∑ n : Fin M, ‖P (timePt n)‖ := norm_sum_le _ _
        _ < ∑ _n : Fin M, (δ / 3) := by
            refine Finset.sum_lt_sum_of_nonempty ?_ (fun n _ => hP_lt n)
            have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
            exact Finset.univ_nonempty
        _ = (M : ℝ) * (δ / 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (1 / (M : ℝ)) * ‖∑ n : Fin M, P (timePt n)‖
        < (1 / (M : ℝ)) * ((M : ℝ) * (δ / 3)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = δ / 3 := by field_simp
  have htimeP_decomp :
      ((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n) - c 0 =
      ∑ m ∈ Fnz, c m * (((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, (ζ m) ^ (n.1 + 1)) := by
    simp_rw [hP_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    have h0F : (0 : Fin d → ℤ) ∈ F := Finset.mem_insert_self _ _
    rw [← Finset.add_sum_erase _ _ h0F]
    have h0term : ((1 : ℂ) / (M : ℂ)) *
        ∑ n : Fin M, c 0 * UnitAddTorus.mFourier (0 : Fin d → ℤ) (timePt n) = c 0 := by
      have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
      simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h0term, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    have hpow : ∀ n : Fin M, UnitAddTorus.mFourier m (timePt n) = (ζ m) ^ (n.1 + 1) := by
      intro n
      dsimp only [timePt, ζ]
      rw [mFourier_coe_apply, ← Complex.exp_natCast_mul]
      congr 1
      have hsum_eq : ∑ r : Fin d, (m r : ℝ) * (((n.1 + 1 : ℕ) : ℝ) * h * α r) =
          ((n.1 + 1 : ℕ) : ℝ) * (h * ω m) := by
        dsimp only [ω]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hsum_eq]
      push_cast
      ring
    simp_rw [hpow]
    ring
  have hrem_lt : ‖((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n) - c 0‖ < δ / 3 := by
    rw [htimeP_decomp]
    calc ‖∑ m ∈ Fnz, c m * (((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, (ζ m) ^ (n.1 + 1))‖
        ≤ ∑ m ∈ Fnz, ‖c m * (((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, (ζ m) ^ (n.1 + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Fnz, ‖c m‖ * (2 / ((M : ℝ) * ‖ζ m - 1‖)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hζ_prop m hm).2 M hM_pos) (norm_nonneg _)
      _ = B / (M : ℝ) := by
          dsimp only [B]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      _ < δ / 3 := hBM_lt
  have hc0_lt : ‖c 0‖ < 2 * δ / 3 := by
    have htri : ‖c 0‖ ≤ ‖((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n)‖ +
        ‖((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n) - c 0‖ := by
      have : c 0 = (((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n)) -
          (((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n) - c 0) := by ring
      calc ‖c 0‖ = ‖(((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n)) -
            (((1 : ℂ) / (M : ℂ)) * ∑ n : Fin M, P (timePt n) - c 0)‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    linarith
  linarith

end LonelyRunner
