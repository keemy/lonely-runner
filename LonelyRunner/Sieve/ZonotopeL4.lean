module

public import LonelyRunner.Sieve.DualCap
public import LonelyRunner.Sieve.ProductBound
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Uniform 2D HKZ Voronoi + DualCap + Polynomial-Invariant Martingale `L₄` Flag Bounds

This module proves dimension-uniform, unconditional improvements to the weighted-ellipsoid
lattice flag bound (`ProductBound.weighted_flag_bound`) for the Lonely Runner Conjecture,
using strictly standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`.

## Main Components
1. **Full HKZ Basis & Dual-Relation Cap (`exists_hkz_basis_full`, `dual_last_gs_le_one_third`):**
   strengthens `exists_kz_basis` to export the exact 2D shortest-first inequality
   `t_j ≤ t_{j+1} + (μ_{j+1,j} - r)² t_j` with `|μ_{j+1,j} - r| ≤ 1/2`, and connects
   `DualCap.dual_td_le_one_third` to `t_{d-1} ≤ 1/3` for every primitive counterexample and
   diagonal weights `q_i ≥ 1` (e.g. `shapeQ`).
2. **2D HKZ Voronoi Covering (`voronoi2_parallelogram`, `voronoi2_hkz_linear_bound`,
   `babai_voronoi2_round`):**
   a 4-line circumcenter covering identity yields `4 R₂² ≤ (8/3) t_r - (2/3) t_{r-1}`
   whenever `t_r ≤ t_{r-1}`, giving the unconditional linear prefix inequality
   `E_{r-2} + (8/3) t_r - (2/3) t_{r-1} > B_r` for every `r ≥ 1`.
3. **Uniform `DualCap + 2D HKZ Voronoi` Flag Bound (`flagCDual`, `flagKDual`,
   `prod_gt_of_strict_prefix_ratio_v2_and_last_cap`, `weighted_flag_bound_dual_v2`):**
   reduces minimization under `t_{d-1} ≤ 1/3` and 2D HKZ Voronoi directly to
   `ProductBound.prod_gt_of_strict_prefix_and_ratio`, improving `log B(n)` unconditionally
   for all `n ≥ 6` (`+1.805` nats at `n = 12`, `+2.512` at `n = 17`, `+2.647` at `n = 18`)
   with zero `H₀` recertification.
4. **Polynomial-Invariant Martingale `L₄` Randomized Babai (`quartic_two_point_bound`,
   `exists_int_shift_supermartingale_l4`, `exists_int_shift_l4_std`, `exists_int_shift_l4_voronoi2`):**
   zero-MeasureTheory finite-sum quartic supermartingale (`c₂ = 33/20, c₄ = 189/1250`) making both
   diagonal corrections strictly negative (`B_top = 23/10`, `B_oth = 1101/1250`).
5. **`Q`-Weighted Hölder, `v_S^⊥` Bessel, Water-Filling Dual & Abel Summation
   (`exists_shift_pow4_le_weighted_l4`, `bessel_orth_vS`, `phi4_waterfilling_bound`,
   `slopeH_bound`, `abel_sum_nondecreasing`, `exists_hkz_flag_with_l4`):**
   master uniform extraction theorem isolating all lattice/HKZ/`L₄` geometry into 8 inequalities.
6. **Kernel-Fast `QPair` Certificates (`weighted_flag_bound_dual_v2_six_to_twentyone`,
   `ellipsoid_speed_product_bound_dual_v2`, `weighted_flag_bound_l4_of_cert`,
   `weighted_flag_bound_l4_seventeen_unit/M108`, `weighted_flag_bound_l4_eighteen_unit/M108`):**
   100% pure-kernel `decide` verification (zero `native_decide`, zero `sorry`) giving
   unconditional `DualCap + 2D-Voronoi` improvements for ALL `6 ≤ n ≤ 21` plus certified
   `L₄ + 2D-Voronoi + DualCap` bounds for `k = 18` (`+7.125` nats unit / `+4.384` at `M₄ = 27/25`)
   and `k = 19` (`+8.572` nats unit / `+5.366` at `M₄ = 27/25`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Distinct Counterexample Speeds, Full HKZ Basis, and Dual Cap -/

section HKZAndDualCap

/-- Any counterexample `v : Fin n → ℕ` to `HasLR` is injective, assuming `LonelyRunnerPosInt m`
for all `m < n`. -/
theorem counterexample_injective {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    Function.Injective v := by
  intro i j hvij
  by_contra hij
  let S : Finset ℕ := Finset.univ.image v
  have hS_sub : S ⊆ (Finset.univ.erase j).image v := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    by_cases haj : a = j
    · subst haj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, hvij⟩
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ _⟩, rfl⟩
  have hS_card_lt : S.card < n := by
    calc S.card ≤ ((Finset.univ.erase j).image v).card := Finset.card_le_card hS_sub
      _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin n)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      _ = n := by simp
  let e : Fin S.card ≃ S := S.equivFin.symm
  let v' : Fin S.card → ℕ := fun k => (e k).1
  have hv'_inj : Function.Injective v' := fun a b h => e.injective (Subtype.ext h)
  have hv'_pos : ∀ k, 0 < v' k := fun k => by
    rcases Finset.mem_image.mp (e k).2 with ⟨a, _, ha⟩
    dsimp only [v']; rw [← ha]; exact hv_pos a
  obtain ⟨t, ht_pos, ht_gap⟩ := hprev S.card hS_card_lt v' hv'_inj hv'_pos
  apply hce
  refine ⟨t, ht_pos, fun idx => ?_⟩
  have hmono : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((S.card : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hlt : (S.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hS_card_lt
    linarith
  have hmem : v idx ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ idx)
  let k : Fin S.card := e.symm ⟨v idx, hmem⟩
  have hvk : v' k = v idx := by dsimp only [v', k]; simp
  exact le_trans hmono (hvk ▸ ht_gap k)

/-- **Full HKZ Basis Existence:** strengthens `exists_kz_basis` to export both the Lovász
inequality `t_{j+1} ≥ (3/4) t_j` and the exact 2D shortest-first reduction property
`∃ r : ℤ, |gsCoeff b (j+1) j - r| ≤ 1/2 ∧ t_j ≤ t_{j+1} + (gsCoeff b (j+1) j - r)² * t_j`. -/
theorem exists_hkz_basis_full :
    ∀ {d n : ℕ} (e : Fin d → Fin n → ℝ), LinearIndependent ℝ e →
      ∃ T : Matrix (Fin d) (Fin d) ℤ, |T.det| = 1 ∧
        ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
          let b : Fin d → Fin n → ℝ := fun l => ∑ k, (T k l : ℝ) • e k
          ∃ r : ℤ,
            |gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)| ≤ 1 / 2 ∧
            normSq (gramSchmidt b j) ≤
              normSq (gramSchmidt b ⟨j.1 + 1, hj⟩) +
                (gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)) ^ 2 * normSq (gramSchmidt b j) := by
  intro d
  induction d with
  | zero =>
    intro n e _
    exact ⟨1, by simp, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro n e he
    obtain ⟨x₀, hx₀_ne, hx₀_min⟩ := exists_shortest_lattice_vec he
    have hx₀_prim : Finset.univ.gcd (fun k : Fin (m + 1) => (x₀ k).natAbs) = 1 := by
      set g := Finset.univ.gcd (fun k : Fin (m + 1) => (x₀ k).natAbs)
      have hg_pos : 0 < g := by
        by_contra h0
        have hgz : g = 0 := by omega
        apply hx₀_ne
        funext k
        have hdvd : (0 : ℕ) ∣ (x₀ k).natAbs := hgz ▸ Finset.gcd_dvd (Finset.mem_univ k)
        exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hdvd)
      by_contra hne1
      have hg2 : 2 ≤ g := by omega
      let x₁ : Fin (m + 1) → ℤ := fun k => x₀ k / (g : ℤ)
      have hgx₁ : ∀ k, (g : ℤ) * x₁ k = x₀ k := fun k =>
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ k)))
      have hx₁_ne : x₁ ≠ 0 := by
        intro h0
        apply hx₀_ne
        funext k
        rw [← hgx₁ k, h0, Pi.zero_apply, mul_zero]
      have hvec : (∑ k, (x₀ k : ℝ) • e k) = (g : ℝ) • (∑ k, (x₁ k : ℝ) • e k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hgx₁ k]
        push_cast
        rw [mul_smul]
      have hle := hx₀_min x₁ hx₁_ne
      rw [hvec, normSq_smul] at hle
      have hpos : 0 < normSq (∑ k, (x₁ k : ℝ) • e k) := by
        apply normSq_pos
        intro h0
        apply hx₁_ne
        funext k
        have hk := Fintype.linearIndependent_iff.mp he (fun j => (x₁ j : ℝ)) h0 k
        exact Int.cast_eq_zero.mp hk
      have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
      have hg2R : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      nlinarith
    obtain ⟨U, hU_det, hU_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos m) x₀ hx₀_prim
    let f : Fin (m + 1) → Fin n → ℝ := fun l => ∑ k, (U k l : ℝ) • e k
    have hf_li : LinearIndependent ℝ f := linearIndependent_mul_unimodular he hU_det
    have hf0_ne : normSq (f 0) ≠ 0 := ne_of_gt (normSq_pos (hf_li.ne_zero 0))
    let α : Fin m → ℝ := fun l => dotVec (f l.succ) (f 0) / normSq (f 0)
    let e' : Fin m → Fin n → ℝ := fun l => f l.succ - α l • f 0
    have he'_orth : ∀ l : Fin m, dotVec (e' l) (f 0) = 0 := by
      intro l
      dsimp only [e', α]
      rw [dotVec_sub_left, dotVec_smul_left]
      change dotVec (f l.succ) (f 0) - dotVec (f l.succ) (f 0) / normSq (f 0) * normSq (f 0) = 0
      rw [div_mul_cancel₀ _ hf0_ne, sub_self]
    have he'_li : LinearIndependent ℝ e' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcomb : (-(∑ l : Fin m, c l * α l)) • f 0 + ∑ l : Fin m, c l • f l.succ = 0 := by
        have h1 : (∑ l : Fin m, c l • e' l) =
            (∑ l : Fin m, c l • f l.succ) - (∑ l : Fin m, c l * α l) • f 0 := by
          dsimp only [e']
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
        rw [hc] at h1
        rw [neg_smul, neg_add_eq_zero]
        exact (sub_eq_zero.mp h1.symm).symm
      let c_full : Fin (m + 1) → ℝ := Fin.cons (-(∑ l : Fin m, c l * α l)) c
      have hfull : ∑ i : Fin (m + 1), c_full i • f i = 0 := by
        rw [Fin.sum_univ_succ]
        simpa [c_full] using hcomb
      intro l
      simpa [c_full] using Fintype.linearIndependent_iff.mp hf_li c_full hfull l.succ
    obtain ⟨T', hT'_det, hT'_hkz⟩ := ih e' he'_li
    let e_idx : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finOneSumEquiv m
    let T_block : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T')
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U * T_block
    have hT_block_det : T_block.det = T'.det := by
      dsimp only [T_block]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have hT_det : |T.det| = 1 := by
      dsimp only [T]
      rw [Matrix.det_mul, abs_mul, hU_det, hT_block_det, hT'_det, mul_one]
    let b : Fin (m + 1) → Fin n → ℝ := fun l => ∑ k, (T k l : ℝ) • e k
    let b' : Fin m → Fin n → ℝ := fun j => ∑ l, (T' l j : ℝ) • e' l
    have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he hT_det
    have hb0 : b 0 = f 0 := by
      have hT_col0 : ∀ k : Fin (m + 1), T k 0 = U k 0 := by
        intro k
        dsimp only [T]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h00 : T_block 0 0 = 1 := by
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have : e_idx.symm 0 = Sum.inl 0 := rfl
          rw [this]; simp
        have hs0 : ∀ l : Fin m, T_block l.succ 0 = 0 := by
          intro l
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm l.succ = Sum.inr l := rfl
          have h2 : e_idx.symm 0 = Sum.inl 0 := rfl
          rw [h1, h2]; simp
        simp [h00, hs0]
      dsimp only [b, f]
      exact Finset.sum_congr rfl fun k _ => by rw [hT_col0 k]
    have hb_succ : ∀ j : Fin m, b j.succ = ∑ l : Fin m, (T' l j : ℝ) • f l.succ := by
      intro j
      have hT_col : ∀ k : Fin (m + 1), T k j.succ = ∑ l : Fin m, U k l.succ * T' l j := by
        intro k
        dsimp only [T]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h0j : T_block 0 j.succ = 0 := by
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
          have h2 : e_idx.symm j.succ = Sum.inr j := rfl
          rw [h1, h2]; simp
        have hlj : ∀ l : Fin m, T_block l.succ j.succ = T' l j := by
          intro l
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm l.succ = Sum.inr l := rfl
          have h2 : e_idx.symm j.succ = Sum.inr j := rfl
          rw [h1, h2]; simp
        simp [h0j, hlj]
      dsimp only [b, f]
      simp_rw [hT_col, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, mul_smul]
    have hb_decomp : ∀ j : Fin m, ∃ c : ℝ, b j.succ = b' j + c • b 0 := by
      intro j
      refine ⟨∑ l : Fin m, (T' l j : ℝ) * α l, ?_⟩
      rw [hb_succ j, hb0]
      dsimp only [b', e']
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
      abel
    have hb'_orth0 : ∀ j : Fin m, dotVec (b' j) (b 0) = 0 := by
      intro j
      rw [hb0]
      dsimp only [b']
      rw [dotVec_sum_left]
      exact Finset.sum_eq_zero fun l _ => by rw [dotVec_smul_left, he'_orth l, mul_zero]
    have hgs_succ := gramSchmidt_cons_orthog hb_li b' hb_decomp hb'_orth0
    have hgs'_orth0 : ∀ j : Fin m, dotVec (gramSchmidt b' j) (b 0) = 0 := by
      intro j
      obtain ⟨μ, _, _, hgs⟩ := gramSchmidt_mem_span b' j
      rw [hgs, dotVec_sum_left]
      exact Finset.sum_eq_zero fun l _ => by rw [dotVec_smul_left, hb'_orth0 l, mul_zero]
    refine ⟨T, hT_det, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · intro hj
      dsimp only
      have hm1 : 0 < m := by omega
      let i0 : Fin m := ⟨0, hm1⟩
      have hidx1 : (⟨(0 : Fin (m + 1)).1 + 1, hj⟩ : Fin (m + 1)) = i0.succ := rfl
      rw [hidx1, gramSchmidt_zero, hgs_succ i0]
      have hgs0 : gramSchmidt b' i0 = b' i0 := by
        rw [gramSchmidt_eq]
        have hz : (∑ l : Fin m, if l.1 < i0.1 then gsCoeff b' i0 l • gramSchmidt b' l else 0) = 0 :=
          Finset.sum_eq_zero fun l _ => by simp [i0]
        rw [hz, sub_zero]
      rw [hgs0]
      obtain ⟨c₀, hc₀⟩ := hb_decomp i0
      have hcoeff0 : gsCoeff b i0.succ 0 = c₀ := by
        dsimp only [gsCoeff]
        rw [gramSchmidt_zero, hc₀, dotVec_add_left, hb'_orth0 i0, zero_add, dotVec_smul_left]
        have hb0_ne : normSq (b 0) ≠ 0 := by rw [hb0]; exact hf0_ne
        change c₀ * normSq (b 0) / normSq (b 0) = c₀
        exact mul_div_cancel_right₀ c₀ hb0_ne
      rw [hcoeff0]
      let r : ℤ := ⌊c₀ + 1 / 2⌋
      have hrem : |c₀ - (r : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]
        have h1 : (r : ℝ) ≤ c₀ + 1 / 2 := Int.floor_le _
        have h2 : c₀ + 1 / 2 < (r : ℝ) + 1 := Int.lt_floor_add_one _
        constructor <;> linarith
      let xw : Fin (m + 1) → ℤ := fun k => T k i0.succ - r * T k 0
      have hxw_ne : xw ≠ 0 := by
        intro h0
        have hcomb : b i0.succ - (r : ℝ) • b 0 = 0 := by
          dsimp only [b]
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk : T k i0.succ - r * T k 0 = 0 := congrFun h0 k
          have hkR : (T k i0.succ : ℝ) - (r : ℝ) * (T k 0 : ℝ) = 0 := by exact_mod_cast hk
          rw [← mul_smul, ← sub_smul, hkR, zero_smul]
        let coeff : Fin (m + 1) → ℝ := fun l =>
          if l = i0.succ then 1 else if l = 0 then -(r : ℝ) else 0
        have hlin : ∑ l : Fin (m + 1), coeff l • b l = 0 := by
          rw [Fin.sum_univ_succ]
          have hne0 : (0 : Fin (m + 1)) ≠ i0.succ := (Fin.succ_ne_zero i0).symm
          have hfirst : coeff 0 • b 0 = -(r : ℝ) • b 0 := by simp [coeff, hne0]
          have hrest : ∑ l : Fin m, coeff l.succ • b l.succ = b i0.succ := by
            rw [Finset.sum_eq_single i0]
            · simp [coeff]
            · intro l _ hli
              have h1 : l.succ ≠ i0.succ := fun h => hli (Fin.succ_injective _ h)
              have h2 : l.succ ≠ 0 := Fin.succ_ne_zero l
              simp [coeff, h1, h2]
            · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
          rw [hfirst, hrest, neg_smul, add_comm, ← sub_eq_add_neg]
          exact hcomb
        have h10 := Fintype.linearIndependent_iff.mp hb_li coeff hlin i0.succ
        simp [coeff] at h10
      have hxw_vec : ∑ k, (xw k : ℝ) • e k = b' i0 + (c₀ - (r : ℝ)) • b 0 := by
        have h1 : ∑ k, (xw k : ℝ) • e k = b i0.succ - (r : ℝ) • b 0 := by
          dsimp only [xw, b]
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast
          rw [sub_smul, mul_smul]
        rw [h1, hc₀, sub_smul]
        abel
      have hx0_vec : ∑ k, (x₀ k : ℝ) • e k = b 0 := by
        rw [hb0]
        dsimp only [f]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h0 : U k 0 = x₀ k := hU_col0 k
        rw [h0]
      have hmin := hx₀_min xw hxw_ne
      rw [hx0_vec, hxw_vec, normSq_add, dotVec_smul_right, hb'_orth0 i0, mul_zero, mul_zero,
        add_zero, normSq_smul] at hmin
      exact ⟨r, hrem, hmin⟩
    · intro l hj
      dsimp only
      have hl : l.1 + 1 < m := by simp at hj; omega
      have hidx : (⟨l.succ.1 + 1, hj⟩ : Fin (m + 1)) = (⟨l.1 + 1, hl⟩ : Fin m).succ := by
        ext; simp
      rw [hidx, hgs_succ l, hgs_succ ⟨l.1 + 1, hl⟩]
      have hcoeff_eq : gsCoeff b (⟨l.1 + 1, hl⟩ : Fin m).succ l.succ =
          gsCoeff b' ⟨l.1 + 1, hl⟩ l := by
        dsimp only [gsCoeff]
        rw [hgs_succ l]
        obtain ⟨c₁, hc₁⟩ := hb_decomp ⟨l.1 + 1, hl⟩
        rw [hc₁, dotVec_add_left, dotVec_smul_left, dotVec_comm (b 0), hgs'_orth0 l,
          mul_zero, add_zero]
      rw [hcoeff_eq]
      exact hT'_hkz l hl

/-- Lovász `(3/4) t_j ≤ t_{j+1}` follows immediately from the full HKZ inequality. -/
theorem lovasz_of_hkz_step {t0 t1 μ : ℝ} (ht0 : 0 ≤ t0)
    (hμ : |μ| ≤ 1 / 2) (hhkz : t0 ≤ t1 + μ ^ 2 * t0) :
    (3 : ℝ) / 4 * t0 ≤ t1 := by
  have hsq : μ ^ 2 ≤ 1 / 4 := by
    have h := sq_le_sq' (by linarith [abs_nonneg μ]) hμ
    rw [sq_abs] at h; linarith
  nlinarith

/-- **Dual-Relation Cap on the Last Gram–Schmidt Length:** for any unimodular `Zmat ∈ GL_{d+1}(ℤ)`
whose column `0` is a distinct positive speed vector `v`, and diagonal weights `q_i ≥ 1`,
the last Gram–Schmidt squared length of the `Q^{-1/2}`-scaled projected basis satisfies
`t_{d-1} ≤ 1/3`. -/
theorem dual_last_gs_le_one_third {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {q : Fin (d + 1) → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    {Zmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hZdet : |Zmat.det| = 1)
    (hZcol0 : ∀ i, Zmat i 0 = (v i : ℤ))
    {b : Fin d → Fin (d + 1) → ℝ}
    (hZ_decomp : ∀ j : Fin d, ∃ α : ℝ,
      (fun i => (Real.sqrt (q i))⁻¹ * (Zmat i j.succ : ℝ)) =
        b j + α • (fun i => (Real.sqrt (q i))⁻¹ * (v i : ℝ)))
    (hb_orth0 : ∀ j : Fin d,
      dotVec (b j) (fun i => (Real.sqrt (q i))⁻¹ * (v i : ℝ)) = 0)
    (hZcolS_li : LinearIndependent ℝ (fun j i => (Real.sqrt (q i))⁻¹ * (Zmat i j : ℝ))) :
    normSq (gramSchmidt b ⟨d - 1, by omega⟩) ≤ (1 / 3 : ℝ) := by
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  let rQ : Fin (d + 1) → ℝ := fun i => Real.sqrt (q i)
  let s : Fin (d + 1) → ℝ := fun i => (rQ i)⁻¹
  have hrQ_pos : ∀ i, 0 < rQ i := fun i => Real.sqrt_pos.mpr (hq_pos i)
  have hrQ_mul_s : ∀ i, rQ i * s i = 1 := fun i => mul_inv_cancel₀ (ne_of_gt (hrQ_pos i))
  have hs_mul_rQ : ∀ i, s i * rQ i = 1 := fun i => inv_mul_cancel₀ (ne_of_gt (hrQ_pos i))
  have hrQ_sq : ∀ i, (rQ i) ^ 2 = q i := fun i => Real.sq_sqrt (le_of_lt (hq_pos i))
  let ZcolS : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => s i * (Zmat i j : ℝ)
  have hZcolS0 : ZcolS 0 = (fun i => s i * (v i : ℝ)) := by
    funext i; dsimp only [ZcolS]; rw [hZcol0 i]; simp
  have hgs_succ := gramSchmidt_cons_orthog (b := ZcolS) hZcolS_li b
    (fun j => by rw [hZcolS0]; exact hZ_decomp j)
    (fun j => by rw [hZcolS0]; exact hb_orth0 j)
  -- Exact integer inverse `Zinv = Zmat.det • Zmat.adjugate`
  let Zinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := Zmat.det • Zmat.adjugate
  have hdet_sq : Zmat.det * Zmat.det = 1 := by
    have h1 : Zmat.det = 1 ∨ Zmat.det = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hZdet
    rcases h1 with h | h <;> simp [h]
  have hZinv_mul : Zinv * Zmat = 1 := by
    dsimp only [Zinv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
  have hZmat_mul_inv : Zmat * Zinv = 1 := by
    dsimp only [Zinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
  let ilast : Fin (d + 1) := Fin.last d
  let h : Fin (d + 1) → ℤ := fun i => Zinv ilast i
  have hmul_entry : ∀ m : Fin (d + 1),
      ∑ i : Fin (d + 1), h i * Zmat i m = if ilast = m then 1 else 0 := by
    intro m
    have he := congrFun (congrFun hZinv_mul ilast) m
    simpa [Matrix.mul_apply, Matrix.one_apply, h] using he
  have hdot_v : ∑ i : Fin (d + 1), h i * (v i : ℤ) = 0 := by
    have h0 := hmul_entry 0
    have hne : ilast ≠ 0 := by
      intro heq
      have := congrArg Fin.val heq
      simp [ilast] at this
      omega
    simp only [hne, ↓reduceIte] at h0
    refine (Finset.sum_congr rfl fun i _ => by rw [hZcol0 i]).symm.trans h0
  have hh_ne : ∃ i, h i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hmul_entry ilast
    simp only [↓reduceIte] at h1
    have h0 : ∑ i : Fin (d + 1), h i * Zmat i ilast = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hall i]
    omega
  have hsq3 : 3 ≤ ∑ i : Fin (d + 1), h i * h i :=
    integer_relation_sq_ge_three hv_inj hv_pos hdot_v hh_ne
  -- Dual real vector `w i = √(q i) * h i` satisfies `w · ZcolS m = δ_{last, m}`
  let w : Fin (d + 1) → ℝ := fun i => rQ i * (h i : ℝ)
  have hw_normSq : normSq w = ∑ i : Fin (d + 1), q i * (h i : ℝ) ^ 2 := by
    unfold normSq dotVec
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    calc rQ i * (h i : ℝ) * (rQ i * (h i : ℝ)) = (rQ i) ^ 2 * (h i : ℝ) ^ 2 := by ring
      _ = q i * (h i : ℝ) ^ 2 := by rw [hrQ_sq i]
  have hw_dot_col : ∀ m : Fin (d + 1), dotVec w (ZcolS m) = if ilast = m then 1 else 0 := by
    intro m
    unfold dotVec
    have h1 : (∑ i : Fin (d + 1), w i * ZcolS m i) =
        ∑ i : Fin (d + 1), (h i : ℝ) * (Zmat i m : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w, ZcolS]
      calc rQ i * (h i : ℝ) * (s i * (Zmat i m : ℝ)) =
            (rQ i * s i) * ((h i : ℝ) * (Zmat i m : ℝ)) := by ring
        _ = (h i : ℝ) * (Zmat i m : ℝ) := by rw [hrQ_mul_s i, one_mul]
    rw [h1]
    have hcast : ((∑ i : Fin (d + 1), h i * Zmat i m : ℤ) : ℝ) =
        ∑ i : Fin (d + 1), (h i : ℝ) * (Zmat i m : ℝ) := by simp [Int.cast_sum, Int.cast_mul]
    rw [← hcast, hmul_entry m]
    split_ifs <;> simp
  have hw_dot_gs_lt : ∀ m : Fin (d + 1), m.1 < d → dotVec w (gramSchmidt ZcolS m) = 0 := by
    intro m hm
    obtain ⟨μ, _, hμhi, hgs⟩ := gramSchmidt_mem_span ZcolS m
    rw [hgs, dotVec_sum_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotVec_smul_right]
    by_cases hk : k = ilast
    · subst hk
      have hgt : m.1 < ilast.1 := by simpa [ilast] using hm
      rw [hμhi ilast hgt, zero_mul]
    · have hne : ilast ≠ k := Ne.symm hk
      rw [hw_dot_col k, ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero]
  have hw_dot_last : dotVec w (gramSchmidt ZcolS ilast) = 1 := by
    rw [gramSchmidt_eq, dotVec_sub_right, hw_dot_col ilast, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
      dotVec_sum_right]
    have hz : (∑ j : Fin (d + 1),
        dotVec w (if j.1 < ilast.1 then gsCoeff ZcolS ilast j • gramSchmidt ZcolS j else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [dotVec_smul_right, hw_dot_gs_lt j (by simpa [ilast] using hj), mul_zero]
      · exact dotVec_zero_right w
    rw [hz, sub_zero]
  -- Expand `w` in `ZcolS` via `Zmat * Zinv = 1`, hence in `gramSchmidt ZcolS`
  let cZ : Fin (d + 1) → ℝ := fun m => ∑ j : Fin (d + 1), (Zinv m j : ℝ) * (rQ j * w j)
  have hw_eq_sum_col : w = ∑ m : Fin (d + 1), cZ m • ZcolS m := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cZ, ZcolS]
    have h1 : (∑ m : Fin (d + 1), (∑ j : Fin (d + 1), (Zinv m j : ℝ) * (rQ j * w j)) *
        (s i * (Zmat i m : ℝ))) =
        s i * ∑ j : Fin (d + 1), (∑ m : Fin (d + 1), (Zmat i m : ℝ) * (Zinv m j : ℝ)) *
          (rQ j * w j) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [h1]
    have hdelta : ∀ j : Fin (d + 1),
        (∑ m : Fin (d + 1), (Zmat i m : ℝ) * (Zinv m j : ℝ)) = if i = j then 1 else 0 := by
      intro j
      have he := congrFun (congrFun hZmat_mul_inv i) j
      have hcast : ((∑ m : Fin (d + 1), Zmat i m * Zinv m j : ℤ) : ℝ) =
          ∑ m : Fin (d + 1), (Zmat i m : ℝ) * (Zinv m j : ℝ) := by
        simp [Int.cast_sum, Int.cast_mul]
      rw [← hcast]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (Int.cast (R := ℝ)) he
    simp_rw [hdelta]
    have hsum_i : (∑ j : Fin (d + 1), (if i = j then (1 : ℝ) else 0) * (rQ j * w j)) = rQ i * w i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_i, ← mul_assoc, hs_mul_rQ i, one_mul]
  let dGS : Fin (d + 1) → ℝ := fun k =>
    cZ k + ∑ m : Fin (d + 1), if k.1 < m.1 then cZ m * gsCoeff ZcolS m k else 0
  have hw_eq_sum_gs : w = ∑ k : Fin (d + 1), dGS k • gramSchmidt ZcolS k := by
    rw [hw_eq_sum_col]
    have h1 : (∑ m : Fin (d + 1), cZ m • ZcolS m) =
        (∑ m : Fin (d + 1), cZ m • gramSchmidt ZcolS m) +
        (∑ m : Fin (d + 1), ∑ k : Fin (d + 1),
          if k.1 < m.1 then (cZ m * gsCoeff ZcolS m k) • gramSchmidt ZcolS k else 0) := by
      have hterm : ∀ m : Fin (d + 1), cZ m • ZcolS m =
          cZ m • gramSchmidt ZcolS m +
            ∑ k : Fin (d + 1),
              if k.1 < m.1 then (cZ m * gsCoeff ZcolS m k) • gramSchmidt ZcolS k else 0 := by
        intro m
        conv_lhs => rw [eq_sum_gramSchmidt ZcolS m]
        rw [smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [mul_smul]
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [h1, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [dGS]
    rw [add_smul]
    congr 1
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have hdGS_eq : ∀ k : Fin (d + 1),
      dGS k * normSq (gramSchmidt ZcolS k) = dotVec w (gramSchmidt ZcolS k) := by
    intro k
    conv_rhs => rw [hw_eq_sum_gs]
    rw [dotVec_sum_left, Finset.sum_eq_single k]
    · rw [dotVec_smul_left]; rfl
    · intro j _ hjk
      rw [dotVec_smul_left, gramSchmidt_orthog hZcolS_li hjk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hdGS_lt : ∀ k : Fin (d + 1), k ≠ ilast → dGS k = 0 := by
    intro k hk
    have hlt : k.1 < d := by
      have hne : k.1 ≠ d := fun h => hk (Fin.ext (by simpa [ilast] using h))
      omega
    have h0 := hdGS_eq k
    rw [hw_dot_gs_lt k hlt] at h0
    have hpos := gramSchmidt_normSq_pos hZcolS_li k
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
  have hw_parallel : w = dGS ilast • gramSchmidt ZcolS ilast := by
    rw [hw_eq_sum_gs, Finset.sum_eq_single ilast]
    · intro k _ hk; simp [hdGS_lt k hk]
    · intro h'; exact absurd (Finset.mem_univ ilast) h'
  have hprod_eq1 : normSq w * normSq (gramSchmidt ZcolS ilast) = 1 := by
    have hlast := hdGS_eq ilast
    rw [hw_dot_last] at hlast
    have hwn : normSq w = (dGS ilast) ^ 2 * normSq (gramSchmidt ZcolS ilast) := by
      conv_lhs => rw [hw_parallel, normSq_smul]
    rw [hwn]
    calc (dGS ilast) ^ 2 * normSq (gramSchmidt ZcolS ilast) * normSq (gramSchmidt ZcolS ilast)
        = (dGS ilast * normSq (gramSchmidt ZcolS ilast)) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hlast]
      _ = 1 := one_pow 2
  have hge3 : (3 : ℝ) ≤ ∑ i : Fin (d + 1), q i * (h i : ℝ) ^ 2 :=
    weighted_dual_sq_ge_three q h hq_ge1 hsq3
  have hw_pos : (0 : ℝ) < ∑ i : Fin (d + 1), q i * (h i : ℝ) ^ 2 := by linarith
  have hgs_eq : gramSchmidt b ⟨d - 1, by omega⟩ = gramSchmidt ZcolS ilast := by
    have hidx : (⟨d - 1, by omega⟩ : Fin d).succ = ilast := by
      ext; simp [ilast]; omega
    rw [← hidx, hgs_succ ⟨d - 1, by omega⟩]
  rw [hgs_eq]
  have hinv_le : (∑ i : Fin (d + 1), q i * (h i : ℝ) ^ 2)⁻¹ ≤ (1 / 3 : ℝ) :=
    dual_td_le_one_third q h hq_ge1 hsq3
  have hgs_eq_inv : normSq (gramSchmidt ZcolS ilast) =
      (∑ i : Fin (d + 1), q i * (h i : ℝ) ^ 2)⁻¹ := by
    rw [← hw_normSq]
    have hne : normSq w ≠ 0 := by rw [hw_normSq]; exact ne_of_gt hw_pos
    exact eq_inv_of_mul_eq_one_right hprod_eq1
  rw [hgs_eq_inv]
  exact hinv_le

end HKZAndDualCap

/-! ### Section 2: 2D HKZ Voronoi Covering (`voronoi2_parallelogram` & `babai_voronoi2_round`) -/

section Voronoi2

/-- Exact 4-line circumcenter covering lemma on the unit triangle `{(x, y) : x, y ≥ 0, x + y ≤ 1}`
in an arbitrary 2D lattice spanned by `u = g₀` (`‖g₀‖² = t₀`) and `v = g₁ + μ g₀` (`g₁ ⊥ g₀`,
`‖g₁‖² = t₁`). -/
theorem voronoi2_unit_triangle {t0 t1 μ x y : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ∃ δ0 δ1 : ℤ,
      (x + μ * y - (δ0 : ℝ) - (δ1 : ℝ) * μ) ^ 2 * t0 + (y - (δ1 : ℝ)) ^ 2 * t1 ≤
        ((t1 - μ * (1 - μ) * t0) ^ 2 + t0 * t1) / (4 * t1) := by
  let R2 : ℝ := ((t1 - μ * (1 - μ) * t0) ^ 2 + t0 * t1) / (4 * t1)
  let A0 : ℝ := (x + μ * y) ^ 2 * t0 + y ^ 2 * t1
  let A1 : ℝ := (x + μ * y - 1) ^ 2 * t0 + y ^ 2 * t1
  let A2 : ℝ := (x + μ * y - μ) ^ 2 * t0 + (y - 1) ^ 2 * t1
  have h4t1 : 0 < 4 * t1 := by linarith
  have hid :
      4 * t1 * ((1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2)) =
        -((2 * (x + μ * y) - 1) ^ 2 * (t0 * t1) +
          (2 * y * t1 - (t1 - μ * (1 - μ) * t0)) ^ 2) := by
    have h4R : 4 * t1 * R2 = (t1 - μ * (1 - μ) * t0) ^ 2 + t0 * t1 := by
      dsimp only [R2]
      exact mul_div_cancel₀ _ (ne_of_gt h4t1)
    dsimp only [A0, A1, A2]
    linear_combination -(1 - x - y + x + y) * h4R
  have hrhs_le :
      4 * t1 * ((1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2)) ≤ 0 := by
    rw [hid]
    have h1 : 0 ≤ (2 * (x + μ * y) - 1) ^ 2 * (t0 * t1) := by positivity
    have h2 : 0 ≤ (2 * y * t1 - (t1 - μ * (1 - μ) * t0)) ^ 2 := sq_nonneg _
    linarith
  have hcomb_le : (1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2) ≤ 0 := by
    nlinarith
  by_contra hall
  push Not at hall
  have h0 : R2 < A0 := by simpa [A0, R2] using hall 0 0
  have h1 : R2 < A1 := by simpa [A1, R2] using hall 1 0
  have h2 : R2 < A2 := by simpa [A2, R2] using hall 0 1
  have hpos_sum : 0 < (1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2) := by
    have hm : 0 < min (A0 - R2) (min (A1 - R2) (A2 - R2)) :=
      lt_min (sub_pos.mpr h0) (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
    set m := min (A0 - R2) (min (A1 - R2) (A2 - R2))
    have hm0 : m ≤ A0 - R2 := min_le_left _ _
    have hm1 : m ≤ A1 - R2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm2 : m ≤ A2 - R2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1xy : 0 ≤ 1 - x - y := by linarith
    have hsum_ge : m ≤ (1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2) := by
      nlinarith
    linarith
  linarith

/-- Full 2D lattice Voronoi covering for arbitrary coordinates `(a0, a1)` and arbitrary `μ ∈ ℝ`
(reducing to `|μ| ≥ 0` and splitting the unit parallelogram into two congruent triangles). -/
theorem voronoi2_parallelogram {t0 t1 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (a0 a1 : ℝ) :
    ∃ k0 k1 : ℤ,
      (a0 - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * t0 + (a1 - (k1 : ℝ)) ^ 2 * t1 ≤
        ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / (4 * t1) := by
  -- Helper for `μ' ≥ 0`
  have hnonneg : ∀ (μ' b0 b1 : ℝ), 0 ≤ μ' →
      ∃ k0 k1 : ℤ,
        (b0 - (k0 : ℝ) - (k1 : ℝ) * μ') ^ 2 * t0 + (b1 - (k1 : ℝ)) ^ 2 * t1 ≤
          ((t1 - μ' * (1 - μ') * t0) ^ 2 + t0 * t1) / (4 * t1) := by
    intro μ' b0 b1 _
    let j1 : ℤ := ⌊b1⌋
    let y : ℝ := b1 - (j1 : ℝ)
    have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le b1)
    have hy1 : y < 1 := by have := Int.lt_floor_add_one b1; dsimp only [y]; linarith
    let c0 : ℝ := b0 - (j1 : ℝ) * μ' - y * μ'
    let j0 : ℤ := ⌊c0⌋
    let x : ℝ := c0 - (j0 : ℝ)
    have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le c0)
    have hx1 : x < 1 := by have := Int.lt_floor_add_one c0; dsimp only [x]; linarith
    have hx_id : x + μ' * y = b0 - (j0 : ℝ) - (j1 : ℝ) * μ' := by
      dsimp only [x, c0]; ring
    by_cases hxy : x + y ≤ 1
    · obtain ⟨δ0, δ1, hδ⟩ := voronoi2_unit_triangle (μ := μ') ht0 ht1 hx0 hy0 hxy
      refine ⟨j0 + δ0, j1 + δ1, ?_⟩
      have hA : b0 - ((j0 + δ0 : ℤ) : ℝ) - ((j1 + δ1 : ℤ) : ℝ) * μ' =
          x + μ' * y - (δ0 : ℝ) - (δ1 : ℝ) * μ' := by push_cast; linarith
      have hB : b1 - ((j1 + δ1 : ℤ) : ℝ) = y - (δ1 : ℝ) := by push_cast; dsimp only [y]; ring
      rw [hA, hB]
      exact hδ
    · let x' : ℝ := 1 - x
      let y' : ℝ := 1 - y
      have hx'0 : 0 ≤ x' := by dsimp only [x']; linarith
      have hy'0 : 0 ≤ y' := by dsimp only [y']; linarith
      have hxy' : x' + y' ≤ 1 := by dsimp only [x', y']; linarith
      obtain ⟨δ0, δ1, hδ⟩ := voronoi2_unit_triangle (μ := μ') ht0 ht1 hx'0 hy'0 hxy'
      refine ⟨j0 + (1 - δ0), j1 + (1 - δ1), ?_⟩
      have hA : b0 - ((j0 + (1 - δ0) : ℤ) : ℝ) - ((j1 + (1 - δ1) : ℤ) : ℝ) * μ' =
          -(x' + μ' * y' - (δ0 : ℝ) - (δ1 : ℝ) * μ') := by
        push_cast; dsimp only [x', y']; linarith
      have hB : b1 - ((j1 + (1 - δ1) : ℤ) : ℝ) = -(y' - (δ1 : ℝ)) := by
        push_cast; dsimp only [y', y]; ring
      rw [hA, hB, neg_sq, neg_sq]
      exact hδ
  by_cases hμ : 0 ≤ μ
  · rw [abs_of_nonneg hμ]
    exact hnonneg μ a0 a1 hμ
  · have hμ' : 0 ≤ -μ := by linarith
    rw [abs_of_neg (lt_of_not_ge hμ)]
    obtain ⟨k0, k1, hk⟩ := hnonneg (-μ) (-a0) a1 hμ'
    refine ⟨-k0, k1, ?_⟩
    have hA : a0 - ((-k0 : ℤ) : ℝ) - (k1 : ℝ) * μ = -((-a0) - (k0 : ℝ) - (k1 : ℝ) * (-μ)) := by
      push_cast; ring
    rw [hA, neg_sq]
    exact hk

/-- **Linear HKZ 2D Voronoi Bound (3-line miracle identity):**
whenever `t1 ≤ t0`, `|μ| ≤ 1/2`, and `t0 ≤ t1 + μ² * t0`, the 2D Voronoi squared covering radius
satisfies `R₂² ≤ (1/4) * ((8/3) t1 - (2/3) t0)`. -/
theorem voronoi2_hkz_linear_bound {t0 t1 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hle : t1 ≤ t0) (hμ : |μ| ≤ 1 / 2) (hhkz : t0 ≤ t1 + μ ^ 2 * t0) :
    ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / (4 * t1) ≤
      (1 / 4 : ℝ) * ((8 / 3 : ℝ) * t1 - (2 / 3 : ℝ) * t0) := by
  have hlov : (3 : ℝ) / 4 * t0 ≤ t1 := lovasz_of_hkz_step (le_of_lt ht0) hμ hhkz
  set a := |μ|
  have ha0 : 0 ≤ a := abs_nonneg μ
  have ha_sq : a ^ 2 = μ ^ 2 := sq_abs μ
  have hs_ge : a ^ 2 ≤ a * (1 - a) := by nlinarith
  have hs_le : a * (1 - a) ≤ 1 / 4 := by nlinarith
  have hdiff_nn : 0 ≤ t1 - a * (1 - a) * t0 := by nlinarith
  have hdiff_le : t1 - a * (1 - a) * t0 ≤ 2 * t1 - t0 := by nlinarith
  have hsq_le : (t1 - a * (1 - a) * t0) ^ 2 ≤ (2 * t1 - t0) ^ 2 := by nlinarith
  have hmiracle : 3 * ((2 * t1 - t0) ^ 2 + t0 * t1) ≤ t1 * (8 * t1 - 2 * t0) := by
    have hid : t1 * (8 * t1 - 2 * t0) - 3 * ((2 * t1 - t0) ^ 2 + t0 * t1) =
        (t0 - t1) * (4 * t1 - 3 * t0) := by ring
    have hprod_nn : 0 ≤ (t0 - t1) * (4 * t1 - 3 * t0) := by nlinarith
    linarith
  rw [div_le_iff₀ (by linarith : 0 < 4 * t1)]
  nlinarith

/-- **Combined Babai + 2D HKZ Voronoi Rounding:** for any linearly independent basis `b`
satisfying the HKZ reduction condition at step `(r - 1, r)`, every target `a : Fin (r + 1) → ℝ`
admits integer shifts `k : Fin (r + 1) → ℤ` whose residual squared norm is bounded unconditionally
by `(1/4) * (∑_{j < r - 1} t_j + (8/3) t_r - (2/3) t_{r-1})`. -/
theorem babai_voronoi2_round {n d : ℕ} {b : Fin d → Fin n → ℝ} (hb : LinearIndependent ℝ b)
    (r : ℕ) (hr1 : 1 ≤ r) (hrd : r < d)
    (hhkz : ∃ m : ℤ,
      |gsCoeff b ⟨r, hrd⟩ ⟨r - 1, by omega⟩ - (m : ℝ)| ≤ 1 / 2 ∧
      normSq (gramSchmidt b ⟨r - 1, by omega⟩) ≤
        normSq (gramSchmidt b ⟨r, hrd⟩) +
          (gsCoeff b ⟨r, hrd⟩ ⟨r - 1, by omega⟩ - (m : ℝ)) ^ 2 *
            normSq (gramSchmidt b ⟨r - 1, by omega⟩))
    (a : Fin (r + 1) → ℝ) :
    ∃ k : Fin (r + 1) → ℤ,
      normSq (∑ j : Fin (r + 1), (a j - (k j : ℝ)) • b ⟨j.1, by omega⟩) ≤
        (1 / 4 : ℝ) *
          ((∑ j : Fin (r - 1), normSq (gramSchmidt b ⟨j.1, by omega⟩)) +
            (8 / 3 : ℝ) * normSq (gramSchmidt b ⟨r, hrd⟩) -
            (2 / 3 : ℝ) * normSq (gramSchmidt b ⟨r - 1, by omega⟩)) := by
  let i0 : Fin d := ⟨r - 1, by omega⟩
  let i1 : Fin d := ⟨r, hrd⟩
  let t0 : ℝ := normSq (gramSchmidt b i0)
  let t1 : ℝ := normSq (gramSchmidt b i1)
  have ht0 : 0 < t0 := gramSchmidt_normSq_pos hb i0
  have ht1 : 0 < t1 := gramSchmidt_normSq_pos hb i1
  by_cases hle : t1 ≤ t0
  · -- Zig-zag `t_r ≤ t_{r-1}`: round `(b_{r-1}, b_r)` via 2D HKZ Voronoi and `0..r-2` via Babai
    obtain ⟨m, hm_abs, hm_hkz⟩ := hhkz
    let μ0 : ℝ := gsCoeff b i1 i0
    let μ : ℝ := μ0 - (m : ℝ)
    -- Express `b i0` and `b i1` in terms of `gramSchmidt b i0`, `gramSchmidt b i1`, and `b_0..b_{r-2}`
    obtain ⟨c0, hc0_last, hc0_hi, hgs0⟩ := gramSchmidt_mem_span b i0
    obtain ⟨c1, hc1_last, hc1_hi, hgs1⟩ := gramSchmidt_mem_span b i1
    -- Show `c1 i0 = -μ0` by taking dot product of `hgs1` with `gramSchmidt b i0`
    have hc1_i0 : c1 i0 = -μ0 := by
      have horth : dotVec (gramSchmidt b i1) (gramSchmidt b i0) = 0 :=
        gramSchmidt_orthog hb (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
      rw [hgs1, dotVec_sum_left] at horth
      have hdot_lt : ∀ j : Fin d, j.1 < r - 1 → dotVec (b j) (gramSchmidt b i0) = 0 := by
        intro j hj
        rw [eq_sum_gramSchmidt b j, dotVec_add_left, dotVec_sum_left]
        have h1 : dotVec (gramSchmidt b j) (gramSchmidt b i0) = 0 :=
          gramSchmidt_orthog hb (by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega)
        have h2 : (∑ l : Fin d,
            dotVec (if l.1 < j.1 then gsCoeff b j l • gramSchmidt b l else 0)
              (gramSchmidt b i0)) = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          split_ifs with hl
          · rw [dotVec_smul_left, gramSchmidt_orthog hb (by
              intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega), mul_zero]
          · exact dotVec_zero_left _
        rw [h1, h2, add_zero]
      have hdot_i0 : dotVec (b i0) (gramSchmidt b i0) = t0 := by
        rw [eq_sum_gramSchmidt b i0, dotVec_add_left, dotVec_sum_left]
        have hz : (∑ l : Fin d,
            dotVec (if l.1 < i0.1 then gsCoeff b i0 l • gramSchmidt b l else 0)
              (gramSchmidt b i0)) = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          split_ifs with hl
          · rw [dotVec_smul_left, gramSchmidt_orthog hb (by
              intro h; have := congrArg Fin.val h; omega), mul_zero]
          · exact dotVec_zero_left _
        rw [hz, add_zero]; rfl
      have hsum_eval : (∑ j : Fin d, dotVec (c1 j • b j) (gramSchmidt b i0)) =
          c1 i0 * t0 + dotVec (b i1) (gramSchmidt b i0) := by
        have hsplit : (∑ j : Fin d, dotVec (c1 j • b j) (gramSchmidt b i0)) =
            (∑ j : Fin d, if j = i0 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) +
            (∑ j : Fin d, if j = i1 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj0 : j = i0
          · have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            subst hj0; simp [hi01]
          · by_cases hj1 : j = i1
            · have hi10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
              subst hj1; simp [hi10]
            · simp only [hj0, hj1, ↓reduceIte, add_zero]
              rw [dotVec_smul_left]
              by_cases hlt : j.1 < r - 1
              · rw [hdot_lt j hlt, mul_zero]
              · have hgt : i1.1 < j.1 := by
                  have hne0 : j.1 ≠ r - 1 := fun h => hj0 (Fin.ext (by simpa [i0] using h))
                  have hne1 : j.1 ≠ r := fun h => hj1 (Fin.ext (by simpa [i1] using h))
                  dsimp [i1]; omega
                rw [hc1_hi j hgt, zero_mul]
        rw [hsplit]
        have hA : (∑ j : Fin d, if j = i0 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) =
            c1 i0 * t0 := by
          rw [Finset.sum_eq_single i0]
          · simp [dotVec_smul_left, hdot_i0]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ i0) h'
        have hB : (∑ j : Fin d, if j = i1 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) =
            dotVec (b i1) (gramSchmidt b i0) := by
          rw [Finset.sum_eq_single i1]
          · simp [hc1_last]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ i1) h'
        rw [hA, hB]
      rw [hsum_eval] at horth
      dsimp only [μ0, gsCoeff]
      have ht0_ne : t0 ≠ 0 := ne_of_gt ht0
      have hdot_eq : dotVec (b i1) (gramSchmidt b i0) = -(c1 i0 * t0) := by linarith
      rw [hdot_eq]
      change c1 i0 = -(-(c1 i0 * t0) / t0)
      field_simp [ht0_ne]
    -- Write `b i0` and `b i1` explicitly as GS + linear combination of `b_0..b_{r-2}`
    have hbi0 : b i0 = gramSchmidt b i0 -
        ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      have hpart : (∑ j : Fin d, c0 j • b j) =
          b i0 + ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        have h1 : (∑ j : Fin d, c0 j • b j) =
            (∑ j : Fin d, if j = i0 then c0 j • b j else 0) +
            (∑ j : Fin d, if j.1 < r - 1 then c0 j • b j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases lt_trichotomy j.1 (r - 1) with hlt | heq | hgt
          · have hne : j ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
            simp [hlt, hne]
          · have heq' : j = i0 := Fin.ext (by simpa [i0] using heq)
            simp [heq', i0]
          · have hne : j ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
            have hnlt : ¬ j.1 < r - 1 := by omega
            have h0 : c0 j = 0 := hc0_hi j (by simpa [i0] using hgt)
            simp [hne, hnlt, h0]
        rw [h1]
        have hA : (∑ j : Fin d, if j = i0 then c0 j • b j else 0) = b i0 := by
          rw [Finset.sum_eq_single i0]
          · simp [hc0_last]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ i0) h'
        have hB : (∑ j : Fin d, if j.1 < r - 1 then c0 j • b j else 0) =
            ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin d))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hA, hB]
      rw [hgs0, hpart]; abel
    have hbi1 : b i1 = gramSchmidt b i1 + μ0 • gramSchmidt b i0 -
        ∑ j : Fin (r - 1), (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩ := by
      have hpart : (∑ j : Fin d, c1 j • b j) =
          b i1 - μ0 • b i0 + ∑ j : Fin (r - 1), c1 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        have h1 : (∑ j : Fin d, c1 j • b j) =
            (∑ j : Fin d, if j = i1 then c1 j • b j else 0) +
            (∑ j : Fin d, if j = i0 then c1 j • b j else 0) +
            (∑ j : Fin d, if j.1 < r - 1 then c1 j • b j else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj1 : j = i1
          · have hi10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hnlt : ¬ i1.1 < r - 1 := by dsimp [i1]; omega
            subst hj1; simp [hi10, hnlt]
          · by_cases hj0 : j = i0
            · have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
              have hnlt : ¬ i0.1 < r - 1 := by dsimp [i0]; omega
              subst hj0; simp [hi01, hnlt]
            · by_cases hlt : j.1 < r - 1
              · simp [hj1, hj0, hlt]
              · have hgt : i1.1 < j.1 := by
                  have hne0 : j.1 ≠ r - 1 := fun h => hj0 (Fin.ext (by simpa [i0] using h))
                  have hne1 : j.1 ≠ r := fun h => hj1 (Fin.ext (by simpa [i1] using h))
                  dsimp [i1]; omega
                simp [hj1, hj0, hlt, hc1_hi j hgt]
        rw [h1]
        have hA : (∑ j : Fin d, if j = i1 then c1 j • b j else 0) = b i1 := by
          rw [Finset.sum_eq_single i1]
          · simp [hc1_last]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ i1) h'
        have hB : (∑ j : Fin d, if j = i0 then c1 j • b j else 0) = -(μ0 • b i0) := by
          rw [Finset.sum_eq_single i0]
          · simp [hc1_i0, neg_smul]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ i0) h'
        have hC : (∑ j : Fin d, if j.1 < r - 1 then c1 j • b j else 0) =
            ∑ j : Fin (r - 1), c1 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin d))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hA, hB, hC, sub_eq_add_neg]
      have hbi1_raw : b i1 = gramSchmidt b i1 + μ0 • b i0 -
          ∑ j : Fin (r - 1), c1 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        rw [hgs1, hpart]; abel
      rw [hbi1_raw, hbi0, smul_sub, Finset.smul_sum]
      simp_rw [add_smul, Finset.sum_add_distrib, mul_smul]
      abel
    -- Apply 2D Voronoi to `(a0', a1', μ)` where `a0' = a_{r-1} + μ0 * a_r`, `a1' = a_r`
    let f0 : Fin (r + 1) := ⟨r - 1, by omega⟩
    let f1 : Fin (r + 1) := ⟨r, by omega⟩
    let a0' : ℝ := a f0 + μ0 * a f1
    let a1' : ℝ := a f1
    obtain ⟨q0, q1, hq⟩ := voronoi2_parallelogram ht0 ht1 (μ := μ) a0' a1'
    have hq_lin := le_trans hq (voronoi2_hkz_linear_bound ht0 ht1 hle hm_abs hm_hkz)
    let k0Z : ℤ := q0 - m * q1
    let k1Z : ℤ := q1
    let θ0 : ℝ := (a f0 - (k0Z : ℝ)) + μ0 * (a f1 - (k1Z : ℝ))
    let θ1 : ℝ := a f1 - (k1Z : ℝ)
    have hθ0_eq : θ0 = a0' - (q0 : ℝ) - (q1 : ℝ) * μ := by
      dsimp only [θ0, a0', k0Z, k1Z, μ]; push_cast; ring
    have hθ1_eq : θ1 = a1' - (q1 : ℝ) := rfl
    have h2d_le : θ0 ^ 2 * t0 + θ1 ^ 2 * t1 ≤ (1 / 4 : ℝ) * ((8 / 3 : ℝ) * t1 - (2 / 3 : ℝ) * t0) := by
      rw [hθ0_eq, hθ1_eq]; exact hq_lin
    -- Round the remaining `r - 1` coordinates via `babai_round`
    let a_rem : Fin (r - 1) → ℝ := fun j =>
      a ⟨j.1, by omega⟩ - (a f0 - (k0Z : ℝ)) * c0 ⟨j.1, by omega⟩ -
        (a f1 - (k1Z : ℝ)) * (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩)
    obtain ⟨k_rem, θ_rem, hθ_rem, hbabai_rem⟩ := babai_round b (r - 1) (by omega) a_rem
    let k_all : Fin (r + 1) → ℤ := fun j =>
      if h : j.1 < r - 1 then k_rem ⟨j.1, h⟩ else if j.1 = r - 1 then k0Z else k1Z
    refine ⟨k_all, ?_⟩
    -- Rewrite the full sum into orthogonal Gram–Schmidt components
    have hsum_split : (∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) =
        (∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) +
        (a f0 - (k0Z : ℝ)) • b i0 + (a f1 - (k1Z : ℝ)) • b i1 := by
      have h1 : (∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) =
          (∑ j : Fin (r + 1), if j.1 < r - 1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) +
          (∑ j : Fin (r + 1), if j = f0 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) +
          (∑ j : Fin (r + 1), if j = f1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : j.1 < r - 1
        · have hn0 : j ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0] at this; omega
          have hn1 : j ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f1] at this; omega
          simp [hlt, hn0, hn1]
        · by_cases h0 : j = f0
          · have hf01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
            have hnf0 : ¬ f0.1 < r - 1 := by dsimp [f0]; omega
            subst h0; simp [hf01, hnf0]
          · have h1' : j = f1 := Fin.ext (by
              have hne0 : j.1 ≠ r - 1 := fun h => h0 (Fin.ext (by simpa [f0] using h))
              dsimp [f1]; omega)
            have hf10 : f1 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
            have hnf1 : ¬ f1.1 < r - 1 := by dsimp [f1]; omega
            subst h1'; simp [hf10, hnf1]
      rw [h1]
      have hA : (∑ j : Fin (r + 1), if j.1 < r - 1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) =
          ∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩ := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin (r + 1)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by simp [k_all, j.2])).symm
      have hB : (∑ j : Fin (r + 1), if j = f0 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) =
          (a f0 - (k0Z : ℝ)) • b i0 := by
        rw [Finset.sum_eq_single f0]
        · simp [k_all, f0, i0]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f0) h'
      have hC : (∑ j : Fin (r + 1), if j = f1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) =
          (a f1 - (k1Z : ℝ)) • b i1 := by
        rw [Finset.sum_eq_single f1]
        · have hne : ¬ r < r - 1 := by omega
          have hne2 : r ≠ r - 1 := by omega
          simp [k_all, f1, i1, hne, hne2]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f1) h'
      rw [hA, hB, hC]
    have hvec_gs : (∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) =
        (∑ j : Fin (r - 1), θ_rem j • gramSchmidt b ⟨j.1, by omega⟩) +
        θ0 • gramSchmidt b i0 + θ1 • gramSchmidt b i1 := by
      rw [hsum_split, hbi0, hbi1]
      have hcomb_rem :
          (∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) -
          (a f0 - (k0Z : ℝ)) • (∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩) -
          (a f1 - (k1Z : ℝ)) •
            (∑ j : Fin (r - 1), (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩) =
          ∑ j : Fin (r - 1), (a_rem j - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩ := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [a_rem]
        rw [smul_smul, smul_smul, ← sub_smul, ← sub_smul]
        congr 1; ring
      have hstep :
          (∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) +
          (a f0 - (k0Z : ℝ)) • (gramSchmidt b i0 -
            ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩) +
          (a f1 - (k1Z : ℝ)) • (gramSchmidt b i1 + μ0 • gramSchmidt b i0 -
            ∑ j : Fin (r - 1), (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩) =
          (∑ j : Fin (r - 1), (a_rem j - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) +
          θ0 • gramSchmidt b i0 + θ1 • gramSchmidt b i1 := by
        rw [← hcomb_rem]
        dsimp only [θ0, θ1]
        rw [smul_sub, smul_sub, smul_add, add_smul, mul_smul, smul_smul, mul_comm (a f1 - (k1Z : ℝ)) μ0, ← smul_smul]
        abel
      rw [hstep, hbabai_rem]
    rw [hvec_gs]
    let v_rem : Fin n → ℝ := ∑ j : Fin (r - 1), θ_rem j • gramSchmidt b ⟨j.1, by omega⟩
    have hv_orth0 : dotVec v_rem (gramSchmidt b i0) = 0 := by
      dsimp only [v_rem]; rw [dotVec_sum_left]
      exact Finset.sum_eq_zero fun j _ => by
        rw [dotVec_smul_left, gramSchmidt_orthog hb (by
          intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega), mul_zero]
    have hv_orth1 : dotVec v_rem (gramSchmidt b i1) = 0 := by
      dsimp only [v_rem]; rw [dotVec_sum_left]
      exact Finset.sum_eq_zero fun j _ => by
        rw [dotVec_smul_left, gramSchmidt_orthog hb (by
          intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega), mul_zero]
    have h01_orth : dotVec (gramSchmidt b i0) (gramSchmidt b i1) = 0 :=
      gramSchmidt_orthog hb (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
    have hnorm_split :
        normSq (v_rem + θ0 • gramSchmidt b i0 + θ1 • gramSchmidt b i1) =
          normSq v_rem + θ0 ^ 2 * t0 + θ1 ^ 2 * t1 := by
      rw [normSq_add, normSq_add, dotVec_add_left, dotVec_smul_right, dotVec_smul_right,
        dotVec_smul_left, dotVec_smul_right, hv_orth0, hv_orth1, h01_orth, normSq_smul, normSq_smul]
      dsimp only [t0, t1]; ring
    rw [hnorm_split]
    have hv_norm : normSq v_rem ≤
        (1 / 4 : ℝ) * ∑ j : Fin (r - 1), normSq (gramSchmidt b ⟨j.1, by omega⟩) := by
      dsimp only [v_rem]
      rw [normSq_sum_orthog]
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [normSq_smul]
        have hsq : (θ_rem j) ^ 2 ≤ 1 / 4 := by
          have h := sq_le_sq' (by linarith [abs_nonneg (θ_rem j), hθ_rem j]) (hθ_rem j)
          rw [sq_abs] at h; linarith
        exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
      · intro j₁ _ j₂ _ hne
        rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb (by
          intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h)), mul_zero, mul_zero]
    linarith
  · -- Non-zig-zag `t_r > t_{r-1}`: standard Babai suffices since `t_{r-1} + t_r ≤ (8/3) t_r - (2/3) t_{r-1}`!
    obtain ⟨k, θ, hθ_le, hbabai⟩ := babai_round b (r + 1) (by omega) a
    refine ⟨k, ?_⟩
    rw [hbabai, normSq_sum_orthog]
    · have h1 : (∑ j : Fin (r + 1), normSq (θ j • gramSchmidt b ⟨j.1, by omega⟩)) ≤
          (1 / 4 : ℝ) * ∑ j : Fin (r + 1), normSq (gramSchmidt b ⟨j.1, by omega⟩) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [normSq_smul]
        have hsq : (θ j) ^ 2 ≤ 1 / 4 := by
          have h := sq_le_sq' (by linarith [abs_nonneg (θ j), hθ_le j]) (hθ_le j)
          rw [sq_abs] at h; linarith
        exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
      have hsum_eq : (∑ j : Fin (r + 1), normSq (gramSchmidt b ⟨j.1, by omega⟩)) =
          (∑ j : Fin (r - 1), normSq (gramSchmidt b ⟨j.1, by omega⟩)) + t0 + t1 := by
        let f0 : Fin (r + 1) := ⟨r - 1, by omega⟩
        let f1 : Fin (r + 1) := ⟨r, by omega⟩
        have hpart : (∑ j : Fin (r + 1), normSq (gramSchmidt b ⟨j.1, by omega⟩)) =
            (∑ j : Fin (r + 1), if j.1 < r - 1 then normSq (gramSchmidt b ⟨j.1, by omega⟩) else 0) +
            (∑ j : Fin (r + 1), if j = f0 then normSq (gramSchmidt b ⟨j.1, by omega⟩) else 0) +
            (∑ j : Fin (r + 1), if j = f1 then normSq (gramSchmidt b ⟨j.1, by omega⟩) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : j.1 < r - 1
          · have hn0 : j ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0] at this; omega
            have hn1 : j ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f1] at this; omega
            simp [hlt, hn0, hn1]
          · by_cases h0 : j = f0
            · have hf01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
              have hnf0 : ¬ f0.1 < r - 1 := by dsimp [f0]; omega
              subst h0; simp [hf01, hnf0]
            · have h1' : j = f1 := Fin.ext (by
                have hne0 : j.1 ≠ r - 1 := fun h => h0 (Fin.ext (by simpa [f0] using h))
                dsimp [f1]; omega)
              have hf10 : f1 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
              have hnf1 : ¬ f1.1 < r - 1 := by dsimp [f1]; omega
              subst h1'; simp [hf10, hnf1]
        rw [hpart]
        have hA : (∑ j : Fin (r + 1), if j.1 < r - 1 then normSq (gramSchmidt b ⟨j.1, by omega⟩) else 0) =
            ∑ j : Fin (r - 1), normSq (gramSchmidt b ⟨j.1, by omega⟩) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin (r + 1)))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        have hB : (∑ j : Fin (r + 1), if j = f0 then normSq (gramSchmidt b ⟨j.1, by omega⟩) else 0) = t0 := by
          rw [Finset.sum_eq_single f0]
          · simp [f0, i0, t0]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ f0) h'
        have hC : (∑ j : Fin (r + 1), if j = f1 then normSq (gramSchmidt b ⟨j.1, by omega⟩) else 0) = t1 := by
          rw [Finset.sum_eq_single f1]
          · simp [f1, i1, t1]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ f1) h'
        rw [hA, hB, hC]
      rw [hsum_eq] at h1
      dsimp only [t0, t1] at hle h1 ⊢
      linarith
    · intro j₁ _ j₂ _ hne
      rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb (by
        intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h)), mul_zero, mul_zero]

end Voronoi2

/-! ### Section 3: Uniform `DualCap + 2D HKZ Voronoi` Product Minimization & Flag Bound -/

section DualCapFlagBound

/-- Marginal prefix weights for the `DualCap + 2D HKZ Voronoi` flag bound:
keeps `flagC n r` for `r < n - 3`, replaces the last two weights `(c_{d-2}, c_{d-1})` by
`(flagB n (n - 1) - 1/3 - flagB n (n - 3), 1/3)` whenever `flagC n (n - 2) > 1/3`. -/
def flagCDual (n r : ℕ) : ℚ :=
  if r = n - 2 then (1 / 3 : ℚ)
  else if r = n - 3 then flagB n (n - 1) - (1 / 3 : ℚ) - flagB n (n - 3)
  else flagC n r

/-- Exact `DualCap + 2D HKZ Voronoi` flag constant `K_n^{dual} = ∏_{r=0}^{n-2} flagCDual n r`. -/
def flagKDual (n : ℕ) : ℚ :=
  ∏ r : Fin (n - 1), flagCDual n r.1

/-- **25-Line Exact Reduction of `DualCap + 2D HKZ Voronoi` Product Minimization**
to `ProductBound.prod_gt_of_strict_prefix_and_ratio`!
Works for ANY prefix sequence `c` (Euclidean `flagC` OR any `L₄`-boosted `c'`),
for ALL `d ≥ 3` (`n ≥ 4`) satisfying the closed-form rational inequalities below
(which hold for every `n = 6..21` with `U = 1/3`). -/
theorem prod_gt_of_strict_prefix_ratio_v2_and_last_cap {d : ℕ} (hd : 3 ≤ d)
    {c t : Fin d → ℝ} {U : ℝ}
    (hU_pos : 0 < U)
    (hc_pos : ∀ i : Fin d, 0 < c i)
    (hc_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (4 : ℝ) / 3 * c i ≤ c ⟨i.1 + 1, hi⟩)
    (ht_pos : ∀ i : Fin d, 0 < t i)
    (ht_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (3 : ℝ) / 4 * t i ≤ t ⟨i.1 + 1, hi⟩)
    (hpref : ∀ r : Fin d, prefSum c r.1 < prefSum t r.1)
    (ht_cap : t ⟨d - 1, by omega⟩ ≤ U)
    (hv2_last : prefSum c (d - 1) <
      prefSum t (d - 3) + (8 / 3 : ℝ) * t ⟨d - 1, by omega⟩ -
        (2 / 3 : ℝ) * t ⟨d - 2, by omega⟩)
    (hU_lt_last : U < c ⟨d - 1, by omega⟩)
    (hS_bound :
      let S := c ⟨d - 2, by omega⟩ + c ⟨d - 1, by omega⟩
      let c3 := c ⟨d - 3, by omega⟩
      (4 / 3 : ℝ) * (S - U) ≤ U ∨
        (S - U ≤ U ∧ S < 2 * U ∧
         (4 / 3 : ℝ) * (c3 + 2 * U - S) ≤ (6 / 7 : ℝ) * (S - U) ∧
         c3 * (S - U) * U ≤ (c3 + 2 * U - S) * (48 / 49 : ℝ) * (S - U) ^ 2)) :
    (∏ i : Fin d, if i.1 < d - 2 then c i else 1) *
        (c ⟨d - 2, by omega⟩ + c ⟨d - 1, by omega⟩ - U) * U <
      ∏ i : Fin d, t i := by
  let S : ℝ := c ⟨d - 2, by omega⟩ + c ⟨d - 1, by omega⟩
  let c3 : ℝ := c ⟨d - 3, by omega⟩
  have hSU_pos : 0 < S - U := by
    have := hc_pos ⟨d - 2, by omega⟩; dsimp only [S]; linarith
  have hpref_split_d1 : ∀ f : Fin d → ℝ,
      prefSum f (d - 1) = prefSum f (d - 2) + f ⟨d - 1, by omega⟩ := fun f => by
    have h := prefSum_succ f (r := d - 2) (by omega)
    have heq : d - 2 + 1 = d - 1 := by omega
    simpa [heq] using h
  have hpref_split_d2 : ∀ f : Fin d → ℝ,
      prefSum f (d - 2) = prefSum f (d - 3) + f ⟨d - 2, by omega⟩ := fun f => by
    have h := prefSum_succ f (r := d - 3) (by omega)
    have heq : d - 3 + 1 = d - 2 := by omega
    simpa [heq] using h
  have hpref_c_S : prefSum c (d - 1) = prefSum c (d - 3) + S := by
    rw [hpref_split_d1 c, hpref_split_d2 c]; dsimp only [S]; ring
  have hpref_t_S : prefSum t (d - 1) =
      prefSum t (d - 3) + t ⟨d - 2, by omega⟩ + t ⟨d - 1, by omega⟩ := by
    rw [hpref_split_d1 t, hpref_split_d2 t]
  -- Helper: split product `∏_{i : Fin d} f i` into `i < d - 2`, `d - 2`, `d - 1`
  have hprod_split2 : ∀ f : Fin d → ℝ,
      (∏ i : Fin d, f i) =
        (∏ i : Fin d, if i.1 < d - 2 then f i else 1) *
          f ⟨d - 2, by omega⟩ * f ⟨d - 1, by omega⟩ := fun f => by
    let f2 : Fin d := ⟨d - 2, by omega⟩
    let f1 : Fin d := ⟨d - 1, by omega⟩
    have h1 : (∏ i : Fin d, f i) =
        (∏ i : Fin d, if i.1 < d - 2 then f i else 1) *
        (∏ i : Fin d, if i = f2 then f i else 1) *
        (∏ i : Fin d, if i = f1 then f i else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hlt : i.1 < d - 2
      · have hn2 : i ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f2] at this; omega
        have hn1 : i ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f1] at this; omega
        simp [hlt, hn2, hn1]
      · by_cases h2 : i = f2
        · have hf21 : f2 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f2, f1] at this; omega
          have hnf2 : ¬ f2.1 < d - 2 := by dsimp [f2]; omega
          subst h2; simp [hf21, hnf2]
        · have h1' : i = f1 := Fin.ext (by
            have hne2 : i.1 ≠ d - 2 := fun h => h2 (Fin.ext (by simpa [f2] using h))
            dsimp [f1]; omega)
          have hf12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f2, f1] at this; omega
          have hnf1 : ¬ f1.1 < d - 2 := by dsimp [f1]; omega
          subst h1'; simp [hf12, hnf1]
    rw [h1]
    have hB : (∏ i : Fin d, if i = f2 then f i else 1) = f f2 := by
      rw [Finset.prod_eq_single f2]
      · simp
      · intro i _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ f2) h'
    have hC : (∏ i : Fin d, if i = f1 then f i else 1) = f f1 := by
      rw [Finset.prod_eq_single f1]
      · simp
      · intro i _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ f1) h'
    rw [hB, hC]
  -- Case split on `hS_bound`
  rcases hS_bound with h_easy | ⟨hSU_le_U, hS_lt_2U, h_rat_ab, h_prod_abe⟩
  · -- Easy case `(4/3)(S - U) ≤ U` (e.g. `n = 6..11`): single call to `prod_gt` on `c*`!
    let cstar : Fin d → ℝ := fun i =>
      if i.1 < d - 2 then c i else if i.1 = d - 2 then S - U else U
    have hcs_pos : ∀ i : Fin d, 0 < cstar i := fun i => by
      dsimp only [cstar]; split_ifs
      · exact hc_pos i
      · exact hSU_pos
      · exact hU_pos
    have hcs_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (4 : ℝ) / 3 * cstar i ≤ cstar ⟨i.1 + 1, hi⟩ := by
      intro i hi
      dsimp only [cstar]
      split_ifs with h0 h1 h2 h3 h4 h5
      all_goals try (exfalso; omega)
      · exact hc_ratio i hi
      · have hr := hc_ratio i hi
        have heq : (⟨i.1 + 1, hi⟩ : Fin d) = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at hr
        dsimp only [S]; linarith
      · exact h_easy
    have hcs_pref : ∀ r : Fin d, prefSum cstar r.1 < prefSum t r.1 := by
      intro r
      by_cases hlt : r.1 < d - 2
      · have heq : prefSum cstar r.1 = prefSum c r.1 := by
          unfold prefSum; refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · have : j.1 < d - 2 := by omega
            simp [cstar, this]
          · rfl
        rw [heq]; exact hpref r
      · by_cases h2 : r.1 = d - 2
        · rw [h2, hpref_split_d2 cstar]
          have heq : prefSum cstar (d - 3) = prefSum c (d - 3) := by
            unfold prefSum; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · have : j.1 < d - 2 := by omega
              simp [cstar, this]
            · rfl
          have hcs2 : cstar ⟨d - 2, by omega⟩ = S - U := by simp [cstar]
          rw [heq, hcs2]
          have hd1 := hpref ⟨d - 1, by omega⟩
          rw [hpref_c_S, hpref_split_d1 t] at hd1
          linarith
        · have h1 : r.1 = d - 1 := by omega
          rw [h1, hpref_split_d1 cstar, hpref_split_d2 cstar]
          have heq : prefSum cstar (d - 3) = prefSum c (d - 3) := by
            unfold prefSum; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · have : j.1 < d - 2 := by omega
              simp [cstar, this]
            · rfl
          have hcs2 : cstar ⟨d - 2, by omega⟩ = S - U := by simp [cstar]
          have hcs1 : cstar ⟨d - 1, by omega⟩ = U := by
            have hne1 : ¬ d - 1 < d - 2 := by omega
            have hne2 : d - 1 ≠ d - 2 := by omega
            simp [cstar, hne1, hne2]
          rw [heq, hcs2, hcs1]
          have hd1 := hpref ⟨d - 1, by omega⟩
          rw [hpref_c_S] at hd1
          linarith
    have hgt := prod_gt_of_strict_prefix_and_ratio (by omega) hcs_pos hcs_ratio ht_pos ht_ratio hcs_pref
    rw [hprod_split2 cstar] at hgt
    have hprod_eq : (∏ i : Fin d, if i.1 < d - 2 then cstar i else 1) =
        ∏ i : Fin d, if i.1 < d - 2 then c i else 1 :=
      Finset.prod_congr rfl fun i _ => by split_ifs with h <;> simp [cstar, h]
    have hcs2 : cstar ⟨d - 2, by omega⟩ = S - U := by simp [cstar]
    have hcs1 : cstar ⟨d - 1, by omega⟩ = U := by
      have hne1 : ¬ d - 1 < d - 2 := by omega
      have hne2 : d - 1 ≠ d - 2 := by omega
      simp [cstar, hne1, hne2]
    rw [hprod_eq, hcs2, hcs1] at hgt
    exact hgt
  · -- General case `n ≥ 12`: split on `S - U ≤ t_{d-1}` vs `t_{d-1} < S - U`!
    let tlast : ℝ := t ⟨d - 1, by omega⟩
    by_cases hge : S - U ≤ tlast
    · -- Branch 1: `S - U ≤ t_{d-1} ≤ U` → apply `prod_gt` on `Fin (d - 1)` and multiply by `t_{d-1}`!
      let c1 : Fin (d - 1) → ℝ := fun i =>
        if i.1 < d - 2 then c ⟨i.1, by omega⟩ else S - tlast
      let t1 : Fin (d - 1) → ℝ := fun i => t ⟨i.1, by omega⟩
      have hc1_pos : ∀ i : Fin (d - 1), 0 < c1 i := fun i => by
        dsimp only [c1]; split_ifs
        · exact hc_pos _
        · linarith
      have hc1_ratio : ∀ i : Fin (d - 1), ∀ hi : i.1 + 1 < d - 1,
          (4 : ℝ) / 3 * c1 i ≤ c1 ⟨i.1 + 1, hi⟩ := by
        intro i hi
        dsimp only [c1]
        have hi_d : i.1 < d := by omega
        have hi1_d : i.1 + 1 < d := by omega
        by_cases hlt : i.1 + 1 < d - 2
        · have h0 : i.1 < d - 2 := by omega
          simp only [h0, hlt, ↓reduceIte]
          have hr := hc_ratio ⟨i.1, hi_d⟩ hi1_d
          simpa using hr
        · have h0 : i.1 < d - 2 := by omega
          have heq : i.1 + 1 = d - 2 := by omega
          simp only [h0, hlt, ↓reduceIte]
          have hr := hc_ratio ⟨i.1, hi_d⟩ hi1_d
          have hidx : (⟨(⟨i.1, hi_d⟩ : Fin d).1 + 1, hi1_d⟩ : Fin d) = ⟨d - 2, by omega⟩ :=
            Fin.ext heq
          rw [hidx] at hr
          dsimp only [S, tlast] at ht_cap ⊢; linarith
      have ht1_pos : ∀ i : Fin (d - 1), 0 < t1 i := fun i => ht_pos _
      have ht1_ratio : ∀ i : Fin (d - 1), ∀ hi : i.1 + 1 < d - 1,
          (3 : ℝ) / 4 * t1 i ≤ t1 ⟨i.1 + 1, hi⟩ := fun i hi => by
        have hi_d : i.1 < d := by omega
        have hi1_d : i.1 + 1 < d := by omega
        have hr := ht_ratio ⟨i.1, hi_d⟩ hi1_d
        simpa [t1] using hr
      have hpref_sub : ∀ (f : Fin d → ℝ) (m : ℕ), m < d - 1 →
          prefSum (fun i : Fin (d - 1) => f ⟨i.1, by omega⟩) m = prefSum f m := by
        intro f m hm
        unfold prefSum
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun (i : Fin (d - 1)) _ => (⟨i.1, by omega⟩ : Fin d))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
          (fun _ _ => rfl)
      have hc1_pref : ∀ r : Fin (d - 1), prefSum c1 r.1 < prefSum t1 r.1 := by
        intro r
        rw [hpref_sub t r.1 r.2]
        by_cases hlt : r.1 < d - 2
        · have heq : prefSum c1 r.1 = prefSum c r.1 := by
            rw [← hpref_sub c r.1 r.2]
            unfold prefSum; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · have : j.1 < d - 2 := by omega
              simp [c1, this]
            · rfl
          rw [heq]; exact hpref ⟨r.1, by omega⟩
        · have hr2 : r.1 = d - 2 := by omega
          rw [hr2]
          have hsp : prefSum c1 (d - 2) = prefSum c1 (d - 3) + c1 ⟨d - 2, by omega⟩ := by
            have h := prefSum_succ c1 (r := d - 3) (by omega)
            have heq : d - 3 + 1 = d - 2 := by omega
            simpa [heq] using h
          rw [hsp]
          have heq : prefSum c1 (d - 3) = prefSum c (d - 3) := by
            rw [← hpref_sub c (d - 3) (by omega)]
            unfold prefSum; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · have : j.1 < d - 2 := by omega
              simp [c1, this]
            · rfl
          have hc1_last : c1 ⟨d - 2, by omega⟩ = S - tlast := by simp [c1]
          rw [heq, hc1_last]
          have hd1 := hpref ⟨d - 1, by omega⟩
          rw [hpref_c_S, hpref_split_d1 t] at hd1
          dsimp only [tlast]; linarith
      have hgt1 := prod_gt_of_strict_prefix_and_ratio (by omega) hc1_pos hc1_ratio ht1_pos ht1_ratio hc1_pref
      have hprod_t : (∏ i : Fin d, t i) = (∏ i : Fin (d - 1), t1 i) * tlast := by
        have h1 : (∏ i : Fin d, t i) =
            (∏ i : Fin d, if i.1 < d - 1 then t i else 1) *
            (∏ i : Fin d, if i = ⟨d - 1, by omega⟩ then t i else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hlt : i.1 < d - 1
          · have hne : i ≠ ⟨d - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hlt, hne]
          · have heq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [heq]
        rw [h1]
        have hA : (∏ i : Fin d, if i.1 < d - 1 then t i else 1) = ∏ i : Fin (d - 1), t1 i := by
          rw [← Finset.prod_filter]
          refine (Finset.prod_bij (fun (i : Fin (d - 1)) _ => (⟨i.1, by omega⟩ : Fin d))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        have hB : (∏ i : Fin d, if i = ⟨d - 1, by omega⟩ then t i else 1) = tlast := by
          rw [Finset.prod_eq_single ⟨d - 1, by omega⟩]
          · simp [tlast]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hA, hB]
      have hprod_c1 : (∏ i : Fin (d - 1), c1 i) =
          (∏ i : Fin d, if i.1 < d - 2 then c i else 1) * (S - tlast) := by
        have h1 : (∏ i : Fin (d - 1), c1 i) =
            (∏ i : Fin (d - 1), if i.1 < d - 2 then c1 i else 1) *
            (∏ i : Fin (d - 1), if i = ⟨d - 2, by omega⟩ then c1 i else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hlt : i.1 < d - 2
          · have hne : i ≠ ⟨d - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hlt, hne]
          · have heq : i = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [heq]
        rw [h1]
        have hA : (∏ i : Fin (d - 1), if i.1 < d - 2 then c1 i else 1) =
            ∏ i : Fin d, if i.1 < d - 2 then c i else 1 := by
          rw [← Finset.prod_filter, ← Finset.prod_filter]
          refine Finset.prod_bij (fun (i : Fin (d - 1)) _ => (⟨i.1, by omega⟩ : Fin d))
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
            (fun i hi => by simp [c1, (Finset.mem_filter.mp hi).2])
        have hB : (∏ i : Fin (d - 1), if i = ⟨d - 2, by omega⟩ then c1 i else 1) = S - tlast := by
          rw [Finset.prod_eq_single ⟨d - 2, by omega⟩]
          · simp [c1]
          · intro j _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hA, hB]
      rw [hprod_c1] at hgt1
      have htlast_pos : 0 < tlast := ht_pos ⟨d - 1, by omega⟩
      have hmul := mul_lt_mul_of_pos_right hgt1 htlast_pos
      rw [← hprod_t] at hmul
      have hquad : (S - U) * U ≤ (S - tlast) * tlast := by
        have hid : (S - tlast) * tlast - (S - U) * U = (U - tlast) * (tlast - (S - U)) := by ring
        have hnn : 0 ≤ (U - tlast) * (tlast - (S - U)) := by
          dsimp only [tlast] at ht_cap hge ⊢; nlinarith
        linarith
      have hpref_prod_nn : 0 ≤ ∏ i : Fin d, if i.1 < d - 2 then c i else 1 :=
        Finset.prod_nonneg fun i _ => by split_ifs; exact le_of_lt (hc_pos i); exact zero_le_one
      calc (∏ i : Fin d, if i.1 < d - 2 then c i else 1) * (S - U) * U
          = (∏ i : Fin d, if i.1 < d - 2 then c i else 1) * ((S - U) * U) := by ring
        _ ≤ (∏ i : Fin d, if i.1 < d - 2 then c i else 1) * ((S - tlast) * tlast) :=
            mul_le_mul_of_nonneg_left hquad hpref_prod_nn
        _ = (∏ i : Fin d, if i.1 < d - 2 then c i else 1) * (S - tlast) * tlast := by ring
        _ < ∏ i : Fin d, t i := hmul
    · -- Branch 2: `t_{d-1} < S - U` → 2D Voronoi forces `E_{d-3} > B_{d-1} - 2 t_{d-1} > B_{d-1} - 2(S - U)`!
      have htlast_lt : tlast < S - U := lt_of_not_ge hge
      -- Combine Euclidean `E_{d-3} + t_{d-2} + t_{d-1} > B_{d-1}` and 2D Voronoi `E_{d-3} + (8/3) t_{d-1} - (2/3) t_{d-2} > B_{d-1}`
      -- into `E_{d-3} > B_{d-1} - 2 t_{d-1}`:
      have hE3_gt : prefSum c (d - 1) - 2 * tlast < prefSum t (d - 3) := by
        have h1 := hpref ⟨d - 1, by omega⟩
        rw [hpref_t_S] at h1
        dsimp only [tlast] at hv2_last ⊢
        linarith
      let aV : ℝ := c3 + 2 * U - S
      let bV : ℝ := (6 / 7 : ℝ) * (S - U)
      let eV : ℝ := (8 / 7 : ℝ) * (S - U)
      have haV_pos : 0 < aV := by
        have := hc_pos ⟨d - 3, by omega⟩; dsimp only [aV, c3]; linarith
      have hbV_pos : 0 < bV := by dsimp only [bV]; linarith
      have heV_pos : 0 < eV := by dsimp only [eV]; linarith
      let c2 : Fin d → ℝ := fun i =>
        if i.1 < d - 3 then c i
        else if i.1 = d - 3 then aV
        else if i.1 = d - 2 then bV
        else eV
      have hc2_pos : ∀ i : Fin d, 0 < c2 i := fun i => by
        dsimp only [c2]; split_ifs
        · exact hc_pos i
        · exact haV_pos
        · exact hbV_pos
        · exact heV_pos
      have hc2_ratio : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (4 : ℝ) / 3 * c2 i ≤ c2 ⟨i.1 + 1, hi⟩ := by
        intro i hi
        dsimp only [c2]
        split_ifs
        all_goals try (exfalso; omega)
        · exact hc_ratio i hi
        · have hr := hc_ratio i hi
          have hidx : (⟨i.1 + 1, hi⟩ : Fin d) = ⟨d - 3, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hr
          dsimp only [aV, c3]; linarith
        · exact h_rat_ab
        · dsimp only [bV, eV]; linarith
      have hc2_pref : ∀ r : Fin d, prefSum c2 r.1 < prefSum t r.1 := by
        intro r
        by_cases hlt : r.1 < d - 3
        · have heq : prefSum c2 r.1 = prefSum c r.1 := by
            unfold prefSum; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · have : j.1 < d - 3 := by omega
              simp [c2, this]
            · rfl
          rw [heq]; exact hpref r
        · have hsum_lt3 : ∀ f : Fin d → ℝ,
              prefSum f (d - 3) = (∑ j : Fin d, if j.1 < d - 3 then f j else 0) + f ⟨d - 3, by omega⟩ := by
            intro f
            unfold prefSum
            have h1 : (∑ j : Fin d, if j.1 ≤ d - 3 then f j else 0) =
                (∑ j : Fin d, if j.1 < d - 3 then f j else 0) +
                (∑ j : Fin d, if j = ⟨d - 3, by omega⟩ then f j else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases h : j.1 < d - 3
              · have hle : j.1 ≤ d - 3 := by omega
                have hne : j ≠ ⟨d - 3, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
                simp [h, hle, hne]
              · by_cases heq : j = ⟨d - 3, by omega⟩
                · rw [heq]; simp
                · have hle : ¬ j.1 ≤ d - 3 := by
                    have hne : j.1 ≠ d - 3 := fun e => heq (Fin.ext e)
                    omega
                  simp [h, hle, heq]
            rw [h1]
            congr 1
            rw [Finset.sum_eq_single ⟨d - 3, by omega⟩]
            · simp
            · intro j _ hne; simp [hne]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          have hbase_eq : (∑ j : Fin d, if j.1 < d - 3 then c2 j else 0) =
              ∑ j : Fin d, if j.1 < d - 3 then c j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs with h <;> simp [c2, h]
          have hc2_3 : c2 ⟨d - 3, by omega⟩ = aV := by simp [c2]
          have hc2_2 : c2 ⟨d - 2, by omega⟩ = bV := by
            have h1 : ¬ d - 2 < d - 3 := by omega
            have h2 : d - 2 ≠ d - 3 := by omega
            simp [c2, h1, h2]
          have hc2_1 : c2 ⟨d - 1, by omega⟩ = eV := by
            have h1 : ¬ d - 1 < d - 3 := by omega
            have h2 : d - 1 ≠ d - 3 := by omega
            have h3 : d - 1 ≠ d - 2 := by omega
            simp [c2, h1, h2, h3]
          have hpref3_c2 : prefSum c2 (d - 3) = prefSum c (d - 3) + (2 * U - S) := by
            rw [hsum_lt3 c2, hsum_lt3 c, hbase_eq, hc2_3]
            dsimp only [aV, c3]; ring
          by_cases h3 : r.1 = d - 3
          · rw [h3, hpref3_c2]
            rw [hpref_c_S] at hE3_gt
            linarith
          · by_cases h2 : r.1 = d - 2
            · rw [h2, hpref_split_d2 c2, hpref3_c2, hc2_2]
              have hd1 := hpref ⟨d - 1, by omega⟩
              rw [hpref_c_S, hpref_split_d1 t] at hd1
              dsimp only [bV, tlast] at htlast_lt ⊢
              linarith
            · have h1 : r.1 = d - 1 := by omega
              rw [h1, hpref_split_d1 c2, hpref_split_d2 c2, hpref3_c2, hc2_2, hc2_1]
              have hd1 := hpref ⟨d - 1, by omega⟩
              rw [hpref_c_S] at hd1
              dsimp only [bV, eV]; linarith
      have hgt2 := prod_gt_of_strict_prefix_and_ratio (by omega) hc2_pos hc2_ratio ht_pos ht_ratio hc2_pref
      -- Split `∏ c2` into `i < d - 3`, `d - 3`, `d - 2`, `d - 1`
      have hprod_split3 : ∀ f : Fin d → ℝ,
          (∏ i : Fin d, if i.1 < d - 2 then f i else 1) =
            (∏ i : Fin d, if i.1 < d - 3 then f i else 1) * f ⟨d - 3, by omega⟩ := fun f => by
        have h1 : (∏ i : Fin d, if i.1 < d - 2 then f i else 1) =
            (∏ i : Fin d, if i.1 < d - 3 then f i else 1) *
            (∏ i : Fin d, if i = ⟨d - 3, by omega⟩ then f i else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hlt3 : i.1 < d - 3
          · have hlt2 : i.1 < d - 2 := by omega
            have hne : i ≠ ⟨d - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hlt3, hlt2, hne]
          · by_cases heq : i = ⟨d - 3, by omega⟩
            · rw [heq]; simp [show d - 3 < d - 2 by omega]
            · have hlt2 : ¬ i.1 < d - 2 := by
                have hne : i.1 ≠ d - 3 := fun h => heq (Fin.ext h)
                omega
              simp [hlt3, hlt2, heq]
        rw [h1]
        congr 1
        rw [Finset.prod_eq_single ⟨d - 3, by omega⟩]
        · simp
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hprod_split2 c2, hprod_split3 c2] at hgt2
      have hbase_prod : (∏ i : Fin d, if i.1 < d - 3 then c2 i else 1) =
          ∏ i : Fin d, if i.1 < d - 3 then c i else 1 :=
        Finset.prod_congr rfl fun i _ => by split_ifs with h <;> simp [c2, h]
      have hc2_3 : c2 ⟨d - 3, by omega⟩ = aV := by simp [c2]
      have hc2_2 : c2 ⟨d - 2, by omega⟩ = bV := by
        have h1 : ¬ d - 2 < d - 3 := by omega
        have h2 : d - 2 ≠ d - 3 := by omega
        simp [c2, h1, h2]
      have hc2_1 : c2 ⟨d - 1, by omega⟩ = eV := by
        have h1 : ¬ d - 1 < d - 3 := by omega
        have h2 : d - 1 ≠ d - 3 := by omega
        have h3 : d - 1 ≠ d - 2 := by omega
        simp [c2, h1, h2, h3]
      rw [hbase_prod, hc2_3, hc2_2, hc2_1] at hgt2
      rw [hprod_split3 c]
      have hbase_nn : 0 ≤ ∏ i : Fin d, if i.1 < d - 3 then c i else 1 :=
        Finset.prod_nonneg fun i _ => by split_ifs; exact le_of_lt (hc_pos i); exact zero_le_one
      have habe_eq : aV * bV * eV = (c3 + 2 * U - S) * (48 / 49 : ℝ) * (S - U) ^ 2 := by
        dsimp only [aV, bV, eV]; ring
      calc (∏ i : Fin d, if i.1 < d - 3 then c i else 1) * c ⟨d - 3, by omega⟩ * (S - U) * U
          = (∏ i : Fin d, if i.1 < d - 3 then c i else 1) * (c3 * (S - U) * U) := by
              dsimp only [c3]; ring
        _ ≤ (∏ i : Fin d, if i.1 < d - 3 then c i else 1) * (aV * bV * eV) := by
              rw [habe_eq]; exact mul_le_mul_of_nonneg_left h_prod_abe hbase_nn
        _ = (∏ i : Fin d, if i.1 < d - 3 then c i else 1) * aV * bV * eV := by ring
        _ < ∏ i : Fin d, t i := hgt2

/-- **Main Uniform `DualCap + 2D HKZ Voronoi` Flag Covolume Theorem:**
for any `n ≥ 4` and any diagonal weights `q_i ≥ 1` satisfying the pairwise Helly condition
`q_i v_j² + q_j v_i² ≤ (v_i + v_j)²` (`i ≠ j`), assuming `LonelyRunnerPosInt m (1 / (m + 1))`
for all `m < n`, any primitive positive counterexample `v : Fin n → ℕ` satisfies
`(∏ i, q i) * (∑ i, (v i : ℝ)² / q i) * flagKDual n < 1`.

Requires ONLY rational conditions on `flagC n`, checked instantaneously by `norm_num` / `decide`
for all `n = 6..21` (`+1.805` nats at `n = 12`, `+2.237` at `n = 15`, `+2.512` at `n = 17`,
`+2.647` at `n = 18` — 100% unconditional over `C1` with zero `H₀` recertification!). -/
theorem weighted_flag_bound_dual_v2 {n : ℕ} (hn : 4 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hc_ratio : ∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1))
    (hU_lt : (1 / 3 : ℚ) < flagC n (n - 2))
    (hS_bound :
      let S : ℚ := flagC n (n - 3) + flagC n (n - 2)
      let c3 : ℚ := flagC n (n - 4)
      (4 / 3 : ℚ) * (S - 1 / 3) ≤ 1 / 3 ∨
        (S - 1 / 3 ≤ 1 / 3 ∧ S < 2 / 3 ∧
         (4 / 3 : ℚ) * (c3 + 2 / 3 - S) ≤ (6 / 7 : ℚ) * (S - 1 / 3) ∧
         c3 * (S - 1 / 3) * (1 / 3) ≤ (c3 + 2 / 3 - S) * (48 / 49 : ℚ) * (S - 1 / 3) ^ 2))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKDual n : ℝ) < 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd3 : 3 ≤ d := by omega
  have hv_inj : Function.Injective v := counterexample_injective hprev hv_pos hce
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  have hce_all : ∀ τ : ℝ, ∃ i : Fin (d + 1),
      distToInt ((v i : ℝ) * τ) < (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) := by
    intro τ
    by_contra hall
    push Not at hall
    apply hce
    exact exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨τ, hall⟩
  let vZ : Fin (d + 1) → ℤ := fun i => (v i : ℤ)
  let vR : Fin (d + 1) → ℝ := fun i => (v i : ℝ)
  let rQ : Fin (d + 1) → ℝ := fun i => Real.sqrt (q i)
  have hrQ_pos : ∀ i, 0 < rQ i := fun i => Real.sqrt_pos.mpr (hq_pos i)
  have hrQ_sq : ∀ i, (rQ i) ^ 2 = q i := fun i => Real.sq_sqrt (le_of_lt (hq_pos i))
  let s : Fin (d + 1) → ℝ := fun i => (rQ i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i => inv_pos.mpr (hrQ_pos i)
  have hs_sq : ∀ i, (s i) ^ 2 = (q i)⁻¹ := fun i => by dsimp only [s]; rw [inv_pow, hrQ_sq i]
  have hrQ_mul_s : ∀ i, rQ i * s i = 1 := fun i => mul_inv_cancel₀ (ne_of_gt (hrQ_pos i))
  let vS : Fin (d + 1) → ℝ := fun i => s i * vR i
  have hvS_ne : vS ≠ 0 := by
    intro h0
    have h0' : vS 0 = 0 := congrFun h0 0
    have hposR : (0 : ℝ) < vS 0 := mul_pos (hs_pos 0) (Nat.cast_pos.mpr (hv_pos 0))
    linarith
  have hvS_norm_pos : 0 < normSq vS := normSq_pos hvS_ne
  have hvS_norm_eq : normSq vS = ∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i := by
    unfold normSq dotVec
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [vS, vR]
    have h1 : (s i * (v i : ℝ)) * (s i * (v i : ℝ)) = (s i) ^ 2 * (v i : ℝ) ^ 2 := by ring
    rw [h1, hs_sq i, div_eq_inv_mul]
  have hvZ_prim : Finset.univ.gcd (fun i : Fin (d + 1) => (vZ i).natAbs) = 1 := by
    simpa [vZ, speedGcd] using hprim
  obtain ⟨W, hW_det, hW_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos d) vZ hvZ_prim
  let projVS : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun u => u - (dotVec u vS / normSq vS) • vS
  have hprojVS_orth : ∀ u, dotVec (projVS u) vS = 0 := fun u => by
    dsimp only [projVS]
    rw [dotVec_sub_left, dotVec_smul_left]
    change dotVec u vS - dotVec u vS / normSq vS * normSq vS = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hvS_norm_pos), sub_self]
  let zR : Fin d → Fin (d + 1) → ℝ := fun j i => (W i j.succ : ℝ)
  let zS : Fin d → Fin (d + 1) → ℝ := fun j i => s i * zR j i
  let e : Fin d → Fin (d + 1) → ℝ := fun j => projVS (zS j)
  let WR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * W.map Int.cast
  have hWR_det_ne : WR.det ≠ 0 := by
    dsimp only [WR]
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hmap : (W.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (W.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap]
    refine mul_ne_zero (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i)) ?_
    intro h0
    have hW0 : W.det = 0 := Int.cast_eq_zero.mp h0
    rw [hW0, abs_zero] at hW_det; omega
  have hWR_col_li : LinearIndependent ℝ (fun j i => WR i j) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hWR_det_ne
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c0 : ℝ := -(∑ j : Fin d, c j * (dotVec (zS j) vS / normSq vS))
    let cfull : Fin (d + 1) → ℝ := Fin.cons c0 c
    have hlin : ∑ j : Fin (d + 1), cfull j • (fun i => WR i j) = 0 := by
      rw [Fin.sum_univ_succ]
      have hcol0_eq : (fun i => WR i 0) = vS := by
        funext i; dsimp only [WR, vS, vR]; rw [Matrix.diagonal_mul]
        change s i * (W i ⟨0, Nat.succ_pos d⟩ : ℝ) = s i * (v i : ℝ)
        rw [hW_col0 i]; simp [vZ]
      have hcolS_eq : ∀ j : Fin d, (fun i => WR i j.succ) = zS j := fun j => by
        funext i; dsimp only [WR, zS, zR]; rw [Matrix.diagonal_mul]; rfl
      simp only [cfull, Fin.cons_zero, Fin.cons_succ]
      rw [hcol0_eq]
      have hsumS : (∑ j : Fin d, c j • (fun i => WR i j.succ)) = ∑ j : Fin d, c j • zS j :=
        Finset.sum_congr rfl fun j _ => by rw [hcolS_eq j]
      rw [hsumS]
      have h1 : (∑ j : Fin d, c j • e j) = (∑ j : Fin d, c j • zS j) + c0 • vS := by
        dsimp only [e, projVS, c0]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul, neg_smul]
        abel
      rw [add_comm (c0 • vS), ← h1]; exact hc
    intro j
    simpa [cfull] using Fintype.linearIndependent_iff.mp hWR_col_li cfull hlin j.succ
  -- Full HKZ basis `T ∈ GL_d(ℤ)`
  obtain ⟨T, hT_det, hT_hkz⟩ := exists_hkz_basis_full e he_li
  let b : Fin d → Fin (d + 1) → ℝ := fun j => ∑ k : Fin d, (T k j : ℝ) • e k
  have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he_li hT_det
  let e_idx : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finOneSumEquiv d
  let T_block : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T)
  let Zmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := W * T_block
  have hT_block_det : T_block.det = T.det := by
    dsimp only [T_block]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hZmat_det : |Zmat.det| = 1 := by
    dsimp only [Zmat]; rw [Matrix.det_mul, abs_mul, hW_det, hT_block_det, hT_det, mul_one]
  let Zcol : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => (Zmat i j : ℝ)
  let ZcolS : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => s i * Zcol j i
  have hZmat_col0 : ∀ i, Zmat i 0 = (v i : ℤ) := by
    intro i
    dsimp only [Zmat]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h00 : T_block 0 0 = 1 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have : e_idx.symm 0 = Sum.inl 0 := rfl; rw [this]; simp
    have hs0 : ∀ k : Fin d, T_block k.succ 0 = 0 := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm 0 = Sum.inl 0 := rfl
      rw [h1, h2]; simp
    have hW0 : W i 0 = vZ i := hW_col0 i
    simp [h00, hs0, hW0, vZ]
  have hZcol0 : Zcol 0 = vR := by funext i; dsimp only [Zcol, vR]; rw [hZmat_col0 i]; simp
  have hZcolS0 : ZcolS 0 = vS := by funext i; dsimp only [ZcolS, vS]; rw [hZcol0]
  have hZcol_succ : ∀ j : Fin d, Zcol j.succ = ∑ k : Fin d, (T k j : ℝ) • zR k := by
    intro j; funext i; dsimp only [Zcol, Zmat]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0j : T_block 0 j.succ = 0 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl
      rw [h1, h2]; simp
    have hkj : ∀ k : Fin d, T_block k.succ j.succ = T k j := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl
      rw [h1, h2]; simp
    simp only [h0j, mul_zero, zero_add, hkj, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, zR]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hZcolS_succ : ∀ j : Fin d, ZcolS j.succ = ∑ k : Fin d, (T k j : ℝ) • zS k := by
    intro j; funext i; dsimp only [ZcolS, zS]; rw [hZcol_succ j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hZ_decomp : ∀ j : Fin d, ∃ α : ℝ, ZcolS j.succ = b j + α • ZcolS 0 := by
    intro j
    refine ⟨∑ k : Fin d, (T k j : ℝ) * (dotVec (zS k) vS / normSq vS), ?_⟩
    rw [hZcolS_succ j, hZcolS0]
    dsimp only [b, e, projVS]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
    abel
  have hb_orth0 : ∀ j : Fin d, dotVec (b j) (ZcolS 0) = 0 := by
    intro j; rw [hZcolS0]; dsimp only [b, e]; rw [dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, hprojVS_orth _, mul_zero]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * Zmat.map Int.cast
  have hM_col : (fun j i => M i j) = ZcolS := by
    funext j i; dsimp only [M, ZcolS, Zcol]; rw [Matrix.diagonal_mul]; rfl
  have hM_det_sq : (M.det) ^ 2 = ∏ i : Fin (d + 1), (q i)⁻¹ := by
    dsimp only [M]; rw [Matrix.det_mul, Matrix.det_diagonal, mul_pow]
    have hmap : (Zmat.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (Zmat.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det Zmat).symm
    rw [hmap, mul_comm, ← sq_abs (Zmat.det : ℝ)]
    have habs : |(Zmat.det : ℝ)| = 1 := by exact_mod_cast hZmat_det
    rw [habs, one_pow, one_mul, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => hs_sq i
  have hZcolS_li : LinearIndependent ℝ ZcolS := by
    rw [← hM_col]; apply Matrix.linearIndependent_cols_of_det_ne_zero (A := M)
    intro h0; rw [h0, zero_pow (by norm_num)] at hM_det_sq
    have hpos : 0 < ∏ i : Fin (d + 1), (q i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hq_pos i)
    linarith
  -- Covolume identity & DualCap `t_{d-1} ≤ 1/3`
  let t : Fin d → ℝ := fun j => normSq (gramSchmidt b j)
  have ht_pos : ∀ j : Fin d, 0 < t j := gramSchmidt_normSq_pos hb_li
  have ht_ratio : ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩ := by
    intro j hj
    obtain ⟨r, hr_abs, hr_hkz⟩ := hT_hkz j hj
    exact lovasz_of_hkz_step (le_of_lt (ht_pos j)) hr_abs hr_hkz
  have ht_cap : t ⟨d - 1, by omega⟩ ≤ (1 / 3 : ℝ) :=
    dual_last_gs_le_one_third (by omega) hv_pos hv_inj hq_ge1 hZmat_det hZmat_col0
      (fun j => by simpa [ZcolS, s, rQ, vR, hZcolS0] using hZ_decomp j)
      (fun j => by simpa [ZcolS, s, rQ, vR, hZcolS0] using hb_orth0 j)
      (by simpa [ZcolS, s, rQ] using hZcolS_li)
  have hgs_Z_succ := gramSchmidt_cons_orthog hZcolS_li b hZ_decomp hb_orth0
  have hdet_id : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin d, t j) = 1 := by
    have h1 : (M.det) ^ 2 = ∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j) := by
      have h := gramSchmidt_det_sq M (by rw [hM_col]; exact hZcolS_li)
      simpa [hM_col] using h
    rw [hM_det_sq] at h1
    have h2 : (∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j)) =
        (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * ∏ j : Fin d, t j := by
      rw [Fin.prod_univ_succ, gramSchmidt_zero, hZcolS0, hvS_norm_eq]
      congr 1; refine Finset.prod_congr rfl fun j _ => by rw [hgs_Z_succ j]
    have hprod_inv : (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ne_of_gt (hq_pos i))
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)
        = (∏ i : Fin (d + 1), q i) * ((∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)) := by ring
      _ = (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) := by rw [← h2, ← h1]
      _ = 1 := hprod_inv
  -- Common separation helper: for any `r : Fin d`, get target `a : Fin (r.1 + 1) → ℝ` such that
  -- ANY integer rounding `kZ : Fin (r.1 + 1) → ℤ` gives `flagB (d + 1) (r.1 + 1) < 4 * normSq evecS`!
  have hsep_norm : ∀ r : Fin d, ∃ a : Fin (r.1 + 1) → ℝ,
      ∀ kZ : Fin (r.1 + 1) → ℤ,
        (flagB (d + 1) (r.1 + 1) : ℝ) <
          4 * normSq (∑ l : Fin (r.1 + 1), (a l - (kZ l : ℝ)) • b ⟨l.1, by omega⟩) := by
    intro r
    let qdim : ℕ := r.1 + 2
    have hq_le : qdim ≤ d + 1 := by omega
    let colQ : Fin qdim → Fin (d + 1) → ℚ := fun m i => (Zmat i ⟨m.1, by omega⟩ : ℚ)
    let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Zmat.map Int.cast
    have hMQ_det_ne : MQ.det ≠ 0 := by
      have hmap : MQ.det = (Zmat.det : ℚ) := ((Int.castRingHom ℚ).map_det Zmat).symm
      rw [hmap]; intro h0
      have hZ0 : Zmat.det = 0 := Int.cast_eq_zero.mp h0
      rw [hZ0, abs_zero] at hZmat_det; omega
    have hcolQ_li : LinearIndependent ℚ colQ := by
      have hfull := Matrix.linearIndependent_cols_of_det_ne_zero hMQ_det_ne
      let emb : Fin qdim ↪ Fin (d + 1) := ⟨fun m => ⟨m.1, by omega⟩, fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      exact hfull.comp emb emb.injective
    let Vr : Submodule ℚ (Fin (d + 1) → ℚ) := Submodule.span ℚ (Set.range colQ)
    have hVr_dim : Module.finrank ℚ Vr = qdim := by
      rw [finrank_span_eq_card hcolQ_li, Fintype.card_fin]
    have hVr_novan : ∀ i : Fin (d + 1), ∃ y ∈ Vr, y i ≠ 0 := by
      intro i
      refine ⟨colQ 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
      have h0 : colQ 0 i = (v i : ℚ) := by
        dsimp only [colQ]; change (Zmat i 0 : ℚ) = (v i : ℚ); rw [hZmat_col0 i]; simp
      rw [h0]; exact Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos i))
    have hprev_r : ∀ m ≤ (d + 1) + 1 - qdim, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) :=
      fun m hm => hprev m (by omega)
    obtain ⟨k, c, yQ, hyQ_mem, hyQ_dist⟩ :=
      exists_separated_on_rational_subspace (by omega) hq_le hprev_r Vr hVr_dim hVr_novan
    have hrep : ∀ j : Fin k, ∃ coeff : Fin qdim → ℚ, yQ j = ∑ m : Fin qdim, coeff m • colQ m := by
      intro j
      obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hyQ_mem j)
      refine ⟨fun m => f m, ?_⟩
      rw [← hf]; exact Finsupp.sum_fintype f (fun m a => a • colQ m) (fun m => zero_smul ℚ (colQ m))
    let coeffQ : Fin k → Fin qdim → ℚ := fun j => Classical.choose (hrep j)
    have hcoeffQ_eq : ∀ j : Fin k, yQ j = ∑ m : Fin qdim, coeffQ j m • colQ m :=
      fun j => Classical.choose_spec (hrep j)
    let a : Fin qdim → ℝ := fun m => ∑ j : Fin k, c j * (coeffQ j m : ℝ)
    have hs_eq : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        a 0 * vR i + ∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i := by
      intro i
      have h1 : (∑ j : Fin k, c j * (yQ j i : ℝ)) = ∑ m : Fin qdim, a m * (colQ m i : ℝ) := by
        have hterm : ∀ j : Fin k, c j * (yQ j i : ℝ) =
            ∑ m : Fin qdim, (c j * (coeffQ j m : ℝ)) * (colQ m i : ℝ) := by
          intro j; rw [hcoeffQ_eq j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
      rw [h1]
      change (∑ m : Fin ((r.1 + 1) + 1), a m * (colQ m i : ℝ)) = _
      rw [Fin.sum_univ_succ]
      have hcol0 : (colQ 0 i : ℝ) = vR i := by
        have h0 : Zcol 0 i = vR i := congrFun hZcol0 i
        simpa [colQ, Zcol] using h0
      rw [hcol0]; congr 1
    refine ⟨fun l => a l.succ, fun kZ => ?_⟩
    let evecS : Fin (d + 1) → ℝ := ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
    let evec : Fin (d + 1) → ℝ := fun i => rQ i * evecS i
    have hevec_wsq : (∑ i : Fin (d + 1), (evec i) ^ 2 / q i) = normSq evecS := by
      unfold normSq dotVec
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [evec]; rw [mul_pow, hrQ_sq i, mul_div_cancel_left₀ _ (ne_of_gt (hq_pos i)), sq]
    obtain ⟨cshift, hcshift⟩ := exists_shift_abs_le_of_weighted_normSq (Nat.succ_pos d)
      (v := vR) (q := q) (e := evec) (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hpw
    let α : Fin d → ℝ := fun l => Classical.choose (hZ_decomp l)
    have hα_eq : ∀ l : Fin d, ZcolS l.succ = b l + α l • vS := fun l => by
      rw [← hZcolS0]; exact Classical.choose_spec (hZ_decomp l)
    have hZ_unscaled : ∀ l : Fin d, ∀ i : Fin (d + 1),
        Zcol l.succ i = rQ i * b l i + α l * vR i := by
      intro l i
      have h1 := congrFun (hα_eq l) i
      dsimp only [ZcolS, vS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg (fun x => rQ i * x) h1
      have hL : rQ i * (s i * Zcol l.succ i) = Zcol l.succ i := by
        rw [← mul_assoc, hrQ_mul_s i, one_mul]
      have hR : rQ i * (b l i + α l * (s i * vR i)) = rQ i * b l i + α l * vR i := by
        calc rQ i * (b l i + α l * (s i * vR i))
            = rQ i * b l i + α l * ((rQ i * s i) * vR i) := by ring
          _ = rQ i * b l i + α l * vR i := by rw [hrQ_mul_s i, one_mul]
      linarith
    let τ₀ : ℝ := a 0 + ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩
    let τ : ℝ := τ₀ - cshift
    let mZ : Fin (d + 1) → ℤ := fun i =>
      ∑ l : Fin (r.1 + 1), kZ l * Zmat i ⟨l.1 + 1, by omega⟩
    have hsplit_s : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        (mZ i : ℝ) + ((v i : ℝ) * τ + (evec i + cshift * vR i)) := by
      intro i; rw [hs_eq i]
      have hmZ_cast : (mZ i : ℝ) = ∑ l : Fin (r.1 + 1), (kZ l : ℝ) * Zcol ⟨l.1 + 1, by omega⟩ i := by
        dsimp only [mZ, Zcol]; push_cast; rfl
      have hdiff_sum : (∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i) -
          (mZ i : ℝ) =
          evec i + (∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩) * vR i := by
        rw [hmZ_cast, ← Finset.sum_sub_distrib, Finset.sum_mul]
        dsimp only [evec, evecS]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hZl : Zcol ⟨l.1 + 1, by omega⟩ i =
            rQ i * b ⟨l.1, by omega⟩ i + α ⟨l.1, by omega⟩ * vR i := by
          simpa [Fin.succ] using hZ_unscaled ⟨l.1, by omega⟩ i
        rw [hZl]; ring
      dsimp only [τ, τ₀, vR] at hdiff_sum ⊢; linarith
    obtain ⟨i₀, hi₀_lt⟩ := hce_all τ
    have hdist_s : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
        distToInt (∑ j : Fin k, c j * (yQ j i₀ : ℝ)) := hyQ_dist i₀
    rw [hsplit_s i₀, distToInt_intCast_add] at hdist_s
    have htri : distToInt ((v i₀ : ℝ) * τ + (evec i₀ + cshift * vR i₀)) ≤
        distToInt ((v i₀ : ℝ) * τ) + |evec i₀ + cshift * vR i₀| :=
      le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
    have hgap_sub : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
        (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < |evec i₀ + cshift * vR i₀| := by linarith
    have hlhs_eq : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
        (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) =
        ((r.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) := by
      have hsub_nat : (d + 1) + 2 - qdim = (d + 1 + 1) - (r.1 + 1) := by dsimp only [qdim]; omega
      rw [hsub_nat]
      have hcast_sub : (((d + 1 + 1) - (r.1 + 1) : ℕ) : ℝ) =
          (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast_sub]
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]; ring
    rw [hlhs_eq] at hgap_sub
    have hgap_pos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) := by
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      positivity
    have hbound_i0 := hcshift i₀
    rw [hevec_wsq] at hbound_i0
    have hlt_sqrt : ((r.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) <
        Real.sqrt (normSq evecS) := lt_of_lt_of_le hgap_sub hbound_i0
    have hsq_lt : (2 * (((r.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 <
        (2 * Real.sqrt (normSq evecS)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (normSq evecS)]
    have hflagB_eq : (flagB (d + 1) (r.1 + 1) : ℝ) =
        (2 * (((r.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 := by
      exact flagB_eq_two_mul_gap (d + 1) (r.1 + 1)
    have h4sq : (2 * Real.sqrt (normSq evecS)) ^ 2 = 4 * normSq evecS := by
      rw [mul_pow, Real.sq_sqrt (normSq_nonneg _)]; norm_num
    rw [hflagB_eq, ← h4sq]
    exact hsq_lt
  -- Step 5a: Euclidean prefix inequalities via `babai_round`
  have hpref_strict : ∀ r : Fin d,
      prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) r.1 < prefSum t r.1 := by
    intro r
    have hpref_c : prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) r.1 =
        (flagB (d + 1) (r.1 + 1) : ℝ) := by
      have h := prefSum_flagC (d + 1) ⟨r.1, by omega⟩; simpa using h
    rw [hpref_c]
    obtain ⟨a, ha⟩ := hsep_norm r
    obtain ⟨kZ, θ, hθ_le, hbabai⟩ := babai_round b (r.1 + 1) (by omega) a
    have hlt := ha kZ
    have hnorm : normSq (∑ l : Fin (r.1 + 1), (a l - (kZ l : ℝ)) • b ⟨l.1, by omega⟩) ≤
        (1 / 4 : ℝ) * prefSum t r.1 := by
      rw [hbabai, normSq_sum_orthog]
      · have h1 : (∑ l : Fin (r.1 + 1), normSq (θ l • gramSchmidt b ⟨l.1, by omega⟩)) ≤
            ∑ l : Fin (r.1 + 1), (1 / 4 : ℝ) * t ⟨l.1, by omega⟩ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [normSq_smul]
          have hsq : (θ l) ^ 2 ≤ 1 / 4 := by
            have h := sq_le_sq' (by linarith [abs_nonneg (θ l), hθ_le l]) (hθ_le l)
            rw [sq_abs] at h; linarith
          exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
        rw [← Finset.mul_sum] at h1
        have hpref_t : ∑ l : Fin (r.1 + 1), t ⟨l.1, by omega⟩ = prefSum t r.1 := by
          unfold prefSum; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (l : Fin (r.1 + 1)) _ => (⟨l.1, by omega⟩ : Fin d))
            (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rwa [hpref_t] at h1
      · intro i _ j _ hij
        rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb_li (by
          intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)), mul_zero, mul_zero]
    linarith
  -- Step 5b: Unconditional 2D HKZ Voronoi inequality at the last step `r = d - 1`
  have hv2_last :
      prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) (d - 1) <
        prefSum t (d - 3) + (8 / 3 : ℝ) * t ⟨d - 1, by omega⟩ -
          (2 / 3 : ℝ) * t ⟨d - 2, by omega⟩ := by
    have hpref_c : prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) (d - 1) =
        (flagB (d + 1) d : ℝ) := by
      have h := prefSum_flagC (d + 1) ⟨d - 1, by omega⟩
      have heq : d - 1 + 1 = d := by omega
      simpa [heq] using h
    rw [hpref_c]
    obtain ⟨a, ha⟩ := hsep_norm ⟨d - 1, by omega⟩
    have hhkz_last : ∃ m : ℤ,
        |gsCoeff b ⟨d - 1, by omega⟩ ⟨d - 1 - 1, by omega⟩ - (m : ℝ)| ≤ 1 / 2 ∧
        normSq (gramSchmidt b ⟨d - 1 - 1, by omega⟩) ≤
          normSq (gramSchmidt b ⟨d - 1, by omega⟩) +
            (gsCoeff b ⟨d - 1, by omega⟩ ⟨d - 1 - 1, by omega⟩ - (m : ℝ)) ^ 2 *
              normSq (gramSchmidt b ⟨d - 1 - 1, by omega⟩) := by
      have h := hT_hkz ⟨d - 2, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨(⟨d - 2, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx0 : (⟨d - 2, by omega⟩ : Fin d) = ⟨d - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [b, hidx1, hidx0] using h
    obtain ⟨kZ, hkZ⟩ := babai_voronoi2_round hb_li (d - 1) (by omega) (by omega) hhkz_last a
    have hlt := ha kZ
    have hsum_eq : (∑ j : Fin (d - 1 - 1), normSq (gramSchmidt b ⟨j.1, by omega⟩)) =
        prefSum t (d - 3) := by
      unfold prefSum; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : Fin (d - 1 - 1)) _ => (⟨j.1, by omega⟩ : Fin d))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hidx2 : (⟨d - 1 - 1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hflag_eq : (flagB (d + 1) (d - 1 + 1) : ℝ) = (flagB (d + 1) d : ℝ) := by
      congr 2; omega
    rw [hflag_eq] at hlt
    rw [hsum_eq, hidx2] at hkZ
    dsimp only [t]
    linarith
  -- Step 6: Apply `prod_gt_of_strict_prefix_ratio_v2_and_last_cap` and conclude!
  have hc_posR : ∀ i : Fin d, 0 < (flagC (d + 1) i.1 : ℝ) := fun i => by
    have h := Rat.cast_lt (K := ℝ).mpr (hc_pos ⟨i.1, by omega⟩)
    simpa using h
  have hc_ratR : ∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      (4 : ℝ) / 3 * (flagC (d + 1) i.1 : ℝ) ≤ (flagC (d + 1) (i.1 + 1) : ℝ) := fun i hi => by
    have h := Rat.cast_le (K := ℝ).mpr (hc_ratio ⟨i.1, by omega⟩ (by simpa using hi))
    push_cast at h; linarith
  have hU_ltR : (1 / 3 : ℝ) < (flagC (d + 1) (d - 1) : ℝ) := by
    have h : (1 / 3 : ℚ) < flagC (d + 1) (d + 1 - 2) := hU_lt
    have heq : d + 1 - 2 = d - 1 := by omega
    rw [heq] at h
    have hR := Rat.cast_lt (K := ℝ).mpr h
    push_cast at hR; linarith
  have hS_boundR :
      let S := (flagC (d + 1) (d - 2) : ℝ) + (flagC (d + 1) (d - 1) : ℝ)
      let c3 := (flagC (d + 1) (d - 3) : ℝ)
      (4 / 3 : ℝ) * (S - 1 / 3) ≤ 1 / 3 ∨
        (S - 1 / 3 ≤ 1 / 3 ∧ S < 2 * (1 / 3 : ℝ) ∧
         (4 / 3 : ℝ) * (c3 + 2 * (1 / 3 : ℝ) - S) ≤ (6 / 7 : ℝ) * (S - 1 / 3) ∧
         c3 * (S - 1 / 3) * (1 / 3) ≤ (c3 + 2 * (1 / 3 : ℝ) - S) * (48 / 49 : ℝ) * (S - 1 / 3) ^ 2) := by
    have heq1 : d + 1 - 2 = d - 1 := by omega
    have heq2 : d + 1 - 3 = d - 2 := by omega
    have heq3 : d + 1 - 4 = d - 3 := by omega
    dsimp only at hS_bound ⊢
    rw [heq1, heq2, heq3] at hS_bound
    rcases hS_bound with h1 | ⟨h1, h2, h3, h4⟩
    · left
      have hR := Rat.cast_le (K := ℝ).mpr h1
      push_cast at hR; linarith
    · right
      have h1R := Rat.cast_le (K := ℝ).mpr h1
      have h2R := Rat.cast_lt (K := ℝ).mpr h2
      have h3R := Rat.cast_le (K := ℝ).mpr h3
      have h4R := Rat.cast_le (K := ℝ).mpr h4
      push_cast at h1R h2R h3R h4R
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hprod_gt := prod_gt_of_strict_prefix_ratio_v2_and_last_cap hd3 (U := 1 / 3) (by norm_num)
    hc_posR hc_ratR ht_pos ht_ratio hpref_strict ht_cap hv2_last hU_ltR hS_boundR
  -- Identify LHS with `(flagKDual (d + 1) : ℝ)`
  have hflagKDual_eq : (flagKDual (d + 1) : ℝ) =
      (∏ i : Fin d, if i.1 < d - 2 then (flagC (d + 1) i.1 : ℝ) else 1) *
        ((flagC (d + 1) (d - 2) : ℝ) + (flagC (d + 1) (d - 1) : ℝ) - 1 / 3) * (1 / 3) := by
    dsimp only [flagKDual]
    have hcast : ((∏ r : Fin (d + 1 - 1), flagCDual (d + 1) r.1 : ℚ) : ℝ) =
        ∏ r : Fin d, (flagCDual (d + 1) r.1 : ℝ) := by simp
    rw [hcast]
    have hsplit : (∏ i : Fin d, (flagCDual (d + 1) i.1 : ℝ)) =
        (∏ i : Fin d, if i.1 < d - 2 then (flagCDual (d + 1) i.1 : ℝ) else 1) *
          (flagCDual (d + 1) (d - 2) : ℝ) * (flagCDual (d + 1) (d - 1) : ℝ) := by
      let f2 : Fin d := ⟨d - 2, by omega⟩
      let f1 : Fin d := ⟨d - 1, by omega⟩
      have h1 : (∏ i : Fin d, (flagCDual (d + 1) i.1 : ℝ)) =
          (∏ i : Fin d, if i.1 < d - 2 then (flagCDual (d + 1) i.1 : ℝ) else 1) *
          (∏ i : Fin d, if i = f2 then (flagCDual (d + 1) i.1 : ℝ) else 1) *
          (∏ i : Fin d, if i = f1 then (flagCDual (d + 1) i.1 : ℝ) else 1) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hlt : i.1 < d - 2
        · have hn2 : i ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f2] at this; omega
          have hn1 : i ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f1] at this; omega
          simp [hlt, hn2, hn1]
        · by_cases h2 : i = f2
          · have hf21 : f2 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f2, f1] at this; omega
            have hnf2 : ¬ f2.1 < d - 2 := by dsimp [f2]; omega
            subst h2; simp [hf21, hnf2]
          · have h1' : i = f1 := Fin.ext (by
              have hne2 : i.1 ≠ d - 2 := fun h => h2 (Fin.ext (by simpa [f2] using h))
              dsimp [f1]; omega)
            have hf12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f2, f1] at this; omega
            have hnf1 : ¬ f1.1 < d - 2 := by dsimp [f1]; omega
            subst h1'; simp [hf12, hnf1]
      rw [h1]
      have hB : (∏ i : Fin d, if i = f2 then (flagCDual (d + 1) i.1 : ℝ) else 1) =
          (flagCDual (d + 1) (d - 2) : ℝ) := by
        rw [Finset.prod_eq_single f2]
        · simp [f2]
        · intro i _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f2) h'
      have hC : (∏ i : Fin d, if i = f1 then (flagCDual (d + 1) i.1 : ℝ) else 1) =
          (flagCDual (d + 1) (d - 1) : ℝ) := by
        rw [Finset.prod_eq_single f1]
        · simp [f1]
        · intro i _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f1) h'
      rw [hB, hC]
    rw [hsplit]
    have hA : (∏ i : Fin d, if i.1 < d - 2 then (flagCDual (d + 1) i.1 : ℝ) else 1) =
        ∏ i : Fin d, if i.1 < d - 2 then (flagC (d + 1) i.1 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h
      · unfold flagCDual
        have heq1 : d + 1 - 2 = d - 1 := by omega
        have heq2 : d + 1 - 3 = d - 2 := by omega
        have hne1 : i.1 ≠ d - 1 := by omega
        have hne2 : i.1 ≠ d - 2 := by omega
        rw [heq1, heq2, ite_eq_right_iff.mpr (fun h0 => (hne1 h0).elim),
          ite_eq_right_iff.mpr (fun h0 => (hne2 h0).elim)]
      · rfl
    have hB : (flagCDual (d + 1) (d - 2) : ℝ) =
        (flagC (d + 1) (d - 2) : ℝ) + (flagC (d + 1) (d - 1) : ℝ) - 1 / 3 := by
      unfold flagCDual flagC
      have heq1 : d + 1 - 2 = d - 1 := by omega
      have heq2 : d + 1 - 3 = d - 2 := by omega
      have hne1 : d - 2 ≠ d - 1 := by omega
      have hB_eq1 : d + 1 - 1 = d - 1 + 1 := by omega
      have hB_eq3 : d - 2 + 1 = d - 1 := by omega
      rw [heq1, heq2, ite_eq_right_iff.mpr (fun h0 => (hne1 h0).elim),
        ite_eq_left_iff.mpr (fun h0 => (h0 rfl).elim), hB_eq1, hB_eq3]
      push_cast; ring
    have hC : (flagCDual (d + 1) (d - 1) : ℝ) = 1 / 3 := by
      unfold flagCDual
      have heq1 : d + 1 - 2 = d - 1 := by omega
      rw [heq1, ite_eq_left_iff.mpr (fun h0 => (h0 rfl).elim)]
      push_cast; ring
    rw [hA, hB, hC]
  rw [← hflagKDual_eq] at hprod_gt
  have hfac_pos : 0 < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) :=
    mul_pos (Finset.prod_pos fun i _ => hq_pos i) (by rw [← hvS_norm_eq]; exact hvS_norm_pos)
  calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (flagKDual (d + 1) : ℝ)
      < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j) :=
        mul_lt_mul_of_pos_left hprod_gt hfac_pos
    _ = 1 := hdet_id

end DualCapFlagBound

/-! ### Section 4: Polynomial-Invariant Martingale `L₄` Randomized Babai -/

section MartingaleL4

/-- Two-point variance bound: for `p ∈ [0, 1]`, `(1 - p)(M + p a)² + p(M + (p - 1)a)² ≤ M² + (1/4)a²`. -/
theorem quad_two_point_bound {M a p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    (1 - p) * (M + p * a) ^ 2 + p * (M + (p - 1) * a) ^ 2 ≤ M ^ 2 + (1 / 4 : ℝ) * a ^ 2 := by
  have hid :
      (M ^ 2 + (1 / 4 : ℝ) * a ^ 2) -
        ((1 - p) * (M + p * a) ^ 2 + p * (M + (p - 1) * a) ^ 2) =
      (1 / 2 - p) ^ 2 * a ^ 2 := by ring
  have hnn : 0 ≤ (1 / 2 - p) ^ 2 * a ^ 2 := by positivity
  linarith

/-- **Core Quartic Supermartingale Lemma (`c₂ = 33/20, c₄ = 189/1250`):**
for all `M, a ∈ ℝ` and all `p ∈ [0, 1]`,
`(1 - p)(M + p a)⁴ + p(M + (p - 1)a)⁴ ≤ M⁴ + (33/20) M² a² + (189/1250) a⁴`.
This makes BOTH diagonal `L₄` corrections strictly negative (`B_top = 23/10`, `B_oth = 1101/1250`). -/
theorem quartic_two_point_bound {M a p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * (M + p * a) ^ 4 + p * (M + (p - 1) * a) ^ 4 ≤
      M ^ 4 + (33 / 20 : ℝ) * M ^ 2 * a ^ 2 + (189 / 1250 : ℝ) * a ^ 4 := by
  let s : ℝ := p * (1 - p)
  let t : ℝ := 2 * p - 1
  have hs0 : 0 ≤ s := mul_nonneg hp0 (by linarith)
  have hs14 : s ≤ 1 / 4 := by
    have : 1 / 4 - s = (p - 1 / 2) ^ 2 := by dsimp only [s]; ring
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hA_pos : 0 < (33 / 20 : ℝ) - 6 * s := by linarith
  have hP_nn : 0 ≤ (6237 / 6250 : ℝ) - (6393 / 625 : ℝ) * s + (139 / 5 : ℝ) * s ^ 2 - 8 * s ^ 3 := by
    have hPid :
        (6237 / 6250 : ℝ) - (6393 / 625 : ℝ) * s + (139 / 5 : ℝ) * s ^ 2 - 8 * s ^ 3 =
        (s - 403 / 2000) ^ 2 * (3072 / 125 - 8 * s) + (73 / 500000) * s + 309 / 3906250 := by ring
    rw [hPid]
    have h1 : 0 ≤ (s - 403 / 2000) ^ 2 * (3072 / 125 - 8 * s) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hid :
      4 * ((33 / 20 : ℝ) - 6 * s) *
        ((M ^ 4 + (33 / 20 : ℝ) * M ^ 2 * a ^ 2 + (189 / 1250 : ℝ) * a ^ 4) -
          ((1 - p) * (M + p * a) ^ 4 + p * (M + (p - 1) * a) ^ 4)) =
      a ^ 2 * ((2 * ((33 / 20 : ℝ) - 6 * s) * M - 4 * s * t * a) ^ 2 +
        a ^ 2 * ((6237 / 6250 : ℝ) - (6393 / 625 : ℝ) * s + (139 / 5 : ℝ) * s ^ 2 - 8 * s ^ 3)) := by
    dsimp only [s, t]; ring
  have hrhs_nn :
      0 ≤ 4 * ((33 / 20 : ℝ) - 6 * s) *
        ((M ^ 4 + (33 / 20 : ℝ) * M ^ 2 * a ^ 2 + (189 / 1250 : ℝ) * a ^ 4) -
          ((1 - p) * (M + p * a) ^ 4 + p * (M + (p - 1) * a) ^ 4)) := by
    rw [hid]
    exact mul_nonneg (sq_nonneg a)
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg a) hP_nn))
  nlinarith

/-- Polynomial supermartingale potential `Φ_m(M)` for remaining Gram–Schmidt steps `0, …, m - 1`. -/
noncomputable def l4Potential {n d : ℕ} (b : Fin d → Fin n → ℝ) (A : Fin n → ℝ) (m : ℕ) (hm : m ≤ d)
    (M : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, A i *
    ((M i) ^ 4 +
      (33 / 20 : ℝ) * (M i) ^ 2 * (∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) +
      (33 / 160 : ℝ) * (∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) ^ 2 -
      (1101 / 20000 : ℝ) * (∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4))

/-- **Finite-Sum Randomized Babai `L₄` Supermartingale Theorem (zero MeasureTheory!):**
for ANY basis `b`, nonnegative coordinate weights `A`, initial offset `M`, and target `a : Fin m → ℝ`,
there exist integers `k : Fin m → ℤ` achieving weighted 4th moment `≤ l4Potential b A m hm M`. -/
theorem exists_int_shift_supermartingale_l4 {n d : ℕ} (b : Fin d → Fin n → ℝ)
    (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i) :
    ∀ (m : ℕ) (hm : m ≤ d) (M : Fin n → ℝ) (a : Fin m → ℝ),
      ∃ k : Fin m → ℤ,
        ∑ i : Fin n, A i * (M i + (∑ j : Fin m, (a j - (k j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 ≤
          l4Potential b A m hm M := by
  intro m
  induction m with
  | zero =>
    intro hm M _
    refine ⟨Fin.elim0, ?_⟩
    simp [l4Potential]
  | succ m ih =>
    intro hm M a
    let ilast : Fin d := ⟨m, by omega⟩
    let g : Fin n → ℝ := gramSchmidt b ilast
    obtain ⟨μ, hμlast, hμhi, hgs_last⟩ := gramSchmidt_mem_span b ilast
    -- Write `b ilast = g - ∑_{j : Fin m} μ_j • b_j` (exact same decomposition as `babai_round`)
    have hblast : b ilast = g - ∑ j : Fin m, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      have hlt_sum : (∑ j : Fin d, if j.1 < m then μ j • b j else 0) =
          ∑ j : Fin m, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin m) _ => (⟨j.1, by omega⟩ : Fin d))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      have hsplit : (∑ j : Fin d, μ j • b j) =
          b ilast + ∑ j : Fin m, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        have hpart : (∑ j : Fin d, μ j • b j) =
            (∑ j : Fin d, if j = ilast then μ j • b j else 0) +
            (∑ j : Fin d, if j.1 < m then μ j • b j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases lt_trichotomy j.1 m with hlt | heq | hgt
          · have hne : j ≠ ilast := fun h => by have := congrArg Fin.val h; dsimp [ilast] at this; omega
            simp [hlt, hne]
          · have heq' : j = ilast := Fin.ext heq
            simp [heq', ilast]
          · have hne : j ≠ ilast := fun h => by have := congrArg Fin.val h; dsimp [ilast] at this; omega
            have hnlt : ¬ j.1 < m := by omega
            have h0 : μ j = 0 := hμhi j (by simpa [ilast] using hgt)
            simp [hne, hnlt, h0]
        rw [hpart, hlt_sum]
        congr 1
        simp [hμlast]
      dsimp only [g]; rw [hgs_last, hsplit]; abel
    let k0 : ℤ := ⌊a (Fin.last m)⌋
    let p : ℝ := a (Fin.last m) - (k0 : ℝ)
    have hp0 : 0 ≤ p := sub_nonneg.mpr (Int.floor_le _)
    have hp1 : p ≤ 1 := by have := Int.lt_floor_add_one (a (Fin.last m)); dsimp only [p]; linarith
    let M0 : Fin n → ℝ := M + p • g
    let M1 : Fin n → ℝ := M + (p - 1) • g
    let a0 : Fin m → ℝ := fun j => a j.castSucc - p * μ ⟨j.1, by omega⟩
    let a1 : Fin m → ℝ := fun j => a j.castSucc - (p - 1) * μ ⟨j.1, by omega⟩
    -- Key supermartingale convex combination: `(1 - p) Φ_m(M0) + p Φ_m(M1) ≤ Φ_{m+1}(M)`
    have hstep_pot :
        (1 - p) * l4Potential b A m (by omega) M0 + p * l4Potential b A m (by omega) M1 ≤
          l4Potential b A (m + 1) hm M := by
      unfold l4Potential
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      let S : ℝ := ∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2
      let Q : ℝ := ∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4
      have hS_succ : (∑ j : Fin (m + 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) = S + (g i) ^ 2 := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hQ_succ : (∑ j : Fin (m + 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4) = Q + (g i) ^ 4 := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hS_succ, hQ_succ]
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h4 := quartic_two_point_bound (M := M i) (a := g i) hp0 hp1
      have h2 := quad_two_point_bound (M := M i) (a := g i) hp0 hp1
      have hM0i : M0 i = M i + p * g i := rfl
      have hM1i : M1 i = M i + (p - 1) * g i := rfl
      rw [hM0i, hM1i]
      have hcomb :
          (1 - p) * ((M i + p * g i) ^ 4 + (33 / 20 : ℝ) * (M i + p * g i) ^ 2 * S +
              (33 / 160 : ℝ) * S ^ 2 - (1101 / 20000 : ℝ) * Q) +
          p * ((M i + (p - 1) * g i) ^ 4 + (33 / 20 : ℝ) * (M i + (p - 1) * g i) ^ 2 * S +
              (33 / 160 : ℝ) * S ^ 2 - (1101 / 20000 : ℝ) * Q) ≤
          (M i) ^ 4 + (33 / 20 : ℝ) * (M i) ^ 2 * (S + (g i) ^ 2) +
              (33 / 160 : ℝ) * (S + (g i) ^ 2) ^ 2 - (1101 / 20000 : ℝ) * (Q + (g i) ^ 4) := by
        have h2S : (33 / 20 : ℝ) * S * ((1 - p) * (M i + p * g i) ^ 2 + p * (M i + (p - 1) * g i) ^ 2) ≤
            (33 / 20 : ℝ) * S * ((M i) ^ 2 + (1 / 4 : ℝ) * (g i) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        linarith
      have hAi : 0 ≤ A i := hA i
      nlinarith
    -- Pick the cheaper branch of `{M0, M1}`!
    by_cases hbranch : l4Potential b A m (by omega) M0 ≤ l4Potential b A m (by omega) M1
    · obtain ⟨k', hk'⟩ := ih (by omega) M0 a0
      let ks : Fin (m + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) k' k0
      refine ⟨ks, ?_⟩
      have hpot_le : l4Potential b A m (by omega) M0 ≤ l4Potential b A (m + 1) hm M := by nlinarith
      have heq_vec : ∀ i : Fin n,
          M i + (∑ j : Fin (m + 1), (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) i =
          M0 i + (∑ j : Fin m, (a0 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) i := by
        intro i
        have hvec :
            M + (∑ j : Fin (m + 1), (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) =
            M0 + (∑ j : Fin m, (a0 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (a (Fin.last m) - (ks (Fin.last m) : ℝ)) •
              b ⟨(Fin.last m).1, by omega⟩ = p • b ilast := by
            simp [ks, Fin.snoc_last, p, ilast]
          have hcast : (∑ j : Fin m, (a j.castSucc - (ks j.castSucc : ℝ)) •
              b ⟨j.castSucc.1, by omega⟩) =
              ∑ j : Fin m, (a j.castSucc - (k' j : ℝ)) • b ⟨j.1, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => by simp [ks, Fin.snoc_castSucc]
          rw [hlast, hcast, hblast, smul_sub, Finset.smul_sum]
          have hsub : (∑ j : Fin m, (a j.castSucc - (k' j : ℝ)) • b ⟨j.1, by omega⟩) -
              (∑ j : Fin m, p • (μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩)) =
              ∑ j : Fin m, (a0 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [a0]; rw [smul_smul, ← sub_smul]; congr 1; ring
          rw [← hsub]; dsimp only [M0]; abel
        exact congrFun hvec i
      have hsum_eq :
          (∑ i : Fin n, A i * (M i + (∑ j : Fin (m + 1),
            (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4) =
          ∑ i : Fin n, A i * (M0 i + (∑ j : Fin m, (a0 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 :=
        Finset.sum_congr rfl fun i _ => by rw [heq_vec i]
      rw [hsum_eq]; exact le_trans hk' hpot_le
    · obtain ⟨k', hk'⟩ := ih (by omega) M1 a1
      let ks : Fin (m + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) k' (k0 + 1)
      refine ⟨ks, ?_⟩
      have hpot_le : l4Potential b A m (by omega) M1 ≤ l4Potential b A (m + 1) hm M := by nlinarith
      have heq_vec : ∀ i : Fin n,
          M i + (∑ j : Fin (m + 1), (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) i =
          M1 i + (∑ j : Fin m, (a1 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) i := by
        intro i
        have hvec :
            M + (∑ j : Fin (m + 1), (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) =
            M1 + (∑ j : Fin m, (a1 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (a (Fin.last m) - (ks (Fin.last m) : ℝ)) •
              b ⟨(Fin.last m).1, by omega⟩ = (p - 1) • b ilast := by
            simp only [ks, Fin.snoc_last, Int.cast_add, Int.cast_one]
            congr 1; dsimp only [p]; ring
          have hcast : (∑ j : Fin m, (a j.castSucc - (ks j.castSucc : ℝ)) •
              b ⟨j.castSucc.1, by omega⟩) =
              ∑ j : Fin m, (a j.castSucc - (k' j : ℝ)) • b ⟨j.1, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => by simp [ks, Fin.snoc_castSucc]
          rw [hlast, hcast, hblast, smul_sub, Finset.smul_sum]
          have hsub : (∑ j : Fin m, (a j.castSucc - (k' j : ℝ)) • b ⟨j.1, by omega⟩) -
              (∑ j : Fin m, (p - 1) • (μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩)) =
              ∑ j : Fin m, (a1 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [a1]; rw [smul_smul, ← sub_smul]; congr 1; ring
          rw [← hsub]; dsimp only [M1]; abel
        exact congrFun hvec i
      have hsum_eq :
          (∑ i : Fin n, A i * (M i + (∑ j : Fin (m + 1),
            (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4) =
          ∑ i : Fin n, A i * (M1 i + (∑ j : Fin m, (a1 j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 :=
        Finset.sum_congr rfl fun i _ => by rw [heq_vec i]
      rw [hsum_eq]; exact le_trans hk' hpot_le

/-- **Algebraic Scaling Identity for `16 * l4Potential`:**
for any top offset `w : Fin n → ℝ`, setting `u_top i = 4 * (w i)²`:
`16 * l4Potential b A m hm w = ∑ A_i [(33/10)(S_i + u_top i)² - (23/10)(u_top i)² - (1101/1250) ∑_{j<m} g_{j,i}⁴]`. -/
theorem sixteen_mul_l4Potential {n d : ℕ} (b : Fin d → Fin n → ℝ) (A : Fin n → ℝ)
    (m : ℕ) (hm : m ≤ d) (w : Fin n → ℝ) :
    16 * l4Potential b A m hm w =
      ∑ i : Fin n, A i *
        ((33 / 10 : ℝ) *
            ((∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + 4 * (w i) ^ 2) ^ 2 -
          (23 / 10 : ℝ) * (4 * (w i) ^ 2) ^ 2 -
          (1101 / 1250 : ℝ) * (∑ j : Fin m, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4)) := by
  unfold l4Potential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Standard Deterministic-Top + Martingale-Tail `L₄` Rounding:**
rounds `b_r` deterministically (`|θ_r| ≤ 1/2`) and `b_{r-1}..b_0` via `exists_int_shift_supermartingale_l4`. -/
theorem exists_int_shift_l4_std {n d : ℕ} (b : Fin d → Fin n → ℝ)
    (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i) (r : ℕ) (hrd : r < d) (a : Fin (r + 1) → ℝ) :
    ∃ k : Fin (r + 1) → ℤ,
      16 * ∑ i : Fin n, A i * ((∑ j : Fin (r + 1), (a j - (k j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 ≤
        ∑ i : Fin n, A i *
          ((33 / 10 : ℝ) * (∑ j : Fin (r + 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) ^ 2 -
            (23 / 10 : ℝ) * (gramSchmidt b ⟨r, hrd⟩ i) ^ 4 -
            (1101 / 1250 : ℝ) * (∑ j : Fin r, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4)) := by
  let ilast : Fin d := ⟨r, hrd⟩
  let g : Fin n → ℝ := gramSchmidt b ilast
  obtain ⟨μ, hμlast, hμhi, hgs_last⟩ := gramSchmidt_mem_span b ilast
  have hblast : b ilast = g - ∑ j : Fin r, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
    have hlt_sum : (∑ j : Fin d, if j.1 < r then μ j • b j else 0) =
        ∑ j : Fin r, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun (j : Fin r) _ => (⟨j.1, by omega⟩ : Fin d))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    have hsplit : (∑ j : Fin d, μ j • b j) =
        b ilast + ∑ j : Fin r, μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      have hpart : (∑ j : Fin d, μ j • b j) =
          (∑ j : Fin d, if j = ilast then μ j • b j else 0) +
          (∑ j : Fin d, if j.1 < r then μ j • b j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy j.1 r with hlt | heq | hgt
        · have hne : j ≠ ilast := fun h => by have := congrArg Fin.val h; dsimp [ilast] at this; omega
          simp [hlt, hne]
        · have heq' : j = ilast := Fin.ext heq
          simp [heq', ilast]
        · have hne : j ≠ ilast := fun h => by have := congrArg Fin.val h; dsimp [ilast] at this; omega
          have hnlt : ¬ j.1 < r := by omega
          have h0 : μ j = 0 := hμhi j (by simpa [ilast] using hgt)
          simp [hne, hnlt, h0]
      rw [hpart, hlt_sum]; congr 1; simp [hμlast]
    dsimp only [g]; rw [hgs_last, hsplit]; abel
  let klast : ℤ := ⌊a (Fin.last r) + 1 / 2⌋
  let θlast : ℝ := a (Fin.last r) - (klast : ℝ)
  have hθ_abs : |θlast| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 := Int.floor_le (a (Fin.last r) + 1 / 2)
    have h2 := Int.lt_floor_add_one (a (Fin.last r) + 1 / 2)
    dsimp only [θlast, klast]; constructor <;> linarith
  have hθ_sq : θlast ^ 2 ≤ 1 / 4 := by
    have h := sq_le_sq' (by linarith [abs_nonneg θlast]) hθ_abs
    rw [sq_abs] at h; linarith
  let M : Fin n → ℝ := θlast • g
  let a' : Fin r → ℝ := fun j => a j.castSucc - θlast * μ ⟨j.1, by omega⟩
  obtain ⟨k', hk'⟩ := exists_int_shift_supermartingale_l4 b A hA r (by omega) M a'
  let ks : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) k' klast
  refine ⟨ks, ?_⟩
  have hvec : (∑ j : Fin (r + 1), (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) =
      M + ∑ j : Fin r, (a' j - (k' j : ℝ)) • b ⟨j.1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (a (Fin.last r) - (ks (Fin.last r) : ℝ)) •
        b ⟨(Fin.last r).1, by omega⟩ = θlast • b ilast := by
      simp [ks, Fin.snoc_last, θlast, ilast]
    have hcast : (∑ j : Fin r, (a j.castSucc - (ks j.castSucc : ℝ)) •
        b ⟨j.castSucc.1, by omega⟩) =
        ∑ j : Fin r, (a j.castSucc - (k' j : ℝ)) • b ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ => by simp [ks, Fin.snoc_castSucc]
    rw [hlast, hcast, hblast, smul_sub, Finset.smul_sum]
    have hsub : (∑ j : Fin r, (a j.castSucc - (k' j : ℝ)) • b ⟨j.1, by omega⟩) -
        (∑ j : Fin r, θlast • (μ ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩)) =
        ∑ j : Fin r, (a' j - (k' j : ℝ)) • b ⟨j.1, by omega⟩ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a']; rw [smul_smul, ← sub_smul]; congr 1; ring
    rw [← hsub]; dsimp only [M]; abel
  have hsum_eq :
      (∑ i : Fin n, A i * ((∑ j : Fin (r + 1),
        (a j - (ks j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4) =
      ∑ i : Fin n, A i * (M i + (∑ j : Fin r, (a' j - (k' j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 :=
    Finset.sum_congr rfl fun i _ => by rw [congrFun hvec i]; rfl
  rw [hsum_eq]
  have h16 := mul_le_mul_of_nonneg_left hk' (by norm_num : (0 : ℝ) ≤ 16)
  rw [sixteen_mul_l4Potential] at h16
  refine le_trans h16 (Finset.sum_le_sum fun i _ => ?_)
  have hS_succ : (∑ j : Fin (r + 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) =
      (∑ j : Fin r, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + (g i) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; rfl
  rw [hS_succ]
  have hS_nn : 0 ≤ ∑ j : Fin r, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4M_le : 4 * (M i) ^ 2 ≤ (g i) ^ 2 := by
    have hMi : (M i) ^ 2 = θlast ^ 2 * (g i) ^ 2 := by dsimp only [M, Pi.smul_apply, smul_eq_mul]; ring
    rw [hMi]; nlinarith [sq_nonneg (g i)]
  have h4M_nn : 0 ≤ 4 * (M i) ^ 2 := by positivity
  -- Since `f(u) = (33/10)(S + u)² - (23/10) u² = (33/10) S² + (33/5) S u + u²` is strictly increasing for `u ≥ 0`:
  have hmono :
      (33 / 10 : ℝ) * ((∑ j : Fin r, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + 4 * (M i) ^ 2) ^ 2 -
        (23 / 10 : ℝ) * (4 * (M i) ^ 2) ^ 2 ≤
      (33 / 10 : ℝ) * ((∑ j : Fin r, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + (g i) ^ 2) ^ 2 -
        (23 / 10 : ℝ) * (g i) ^ 4 := by
    set S := ∑ j : Fin r, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2
    set u := 4 * (M i) ^ 2
    set v := (g i) ^ 2
    have hdiff :
        ((33 / 10 : ℝ) * (S + v) ^ 2 - (23 / 10 : ℝ) * v ^ 2) -
        ((33 / 10 : ℝ) * (S + u) ^ 2 - (23 / 10 : ℝ) * u ^ 2) =
        (v - u) * ((33 / 5 : ℝ) * S + (v + u)) := by ring
    have hv4 : v ^ 2 = (g i) ^ 4 := by dsimp only [v]; ring
    rw [← hv4]
    have hnn : 0 ≤ (v - u) * ((33 / 5 : ℝ) * S + (v + u)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hAi : 0 ≤ A i := hA i
  nlinarith

/-- **2D HKZ Voronoi Top + Martingale-Tail `L₄` Rounding:**
when `1 ≤ r` and `t_r ≤ t_{r-1}`, rounds `(b_{r-1}, b_r)` via 2D HKZ Voronoi into a single
orthogonal vector `w ∈ span(g_{r-1}, g_r)` with `4 normSq w ≤ (8/3) t_r - (2/3) t_{r-1}`
and rounds `b_{r-2}..b_0` via `exists_int_shift_supermartingale_l4`. -/
theorem exists_int_shift_l4_voronoi2 {n d : ℕ} {b : Fin d → Fin n → ℝ} (hb : LinearIndependent ℝ b)
    (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i)
    (r : ℕ) (hr1 : 1 ≤ r) (hrd : r < d)
    (hle : normSq (gramSchmidt b ⟨r, hrd⟩) ≤ normSq (gramSchmidt b ⟨r - 1, by omega⟩))
    (hhkz : ∃ m : ℤ,
      |gsCoeff b ⟨r, hrd⟩ ⟨r - 1, by omega⟩ - (m : ℝ)| ≤ 1 / 2 ∧
      normSq (gramSchmidt b ⟨r - 1, by omega⟩) ≤
        normSq (gramSchmidt b ⟨r, hrd⟩) +
          (gsCoeff b ⟨r, hrd⟩ ⟨r - 1, by omega⟩ - (m : ℝ)) ^ 2 *
            normSq (gramSchmidt b ⟨r - 1, by omega⟩))
    (a : Fin (r + 1) → ℝ) :
    ∃ (k : Fin (r + 1) → ℤ) (w : Fin n → ℝ),
      (∃ α β : ℝ, w = α • gramSchmidt b ⟨r - 1, by omega⟩ + β • gramSchmidt b ⟨r, hrd⟩) ∧
      4 * normSq w ≤ (8 / 3 : ℝ) * normSq (gramSchmidt b ⟨r, hrd⟩) -
        (2 / 3 : ℝ) * normSq (gramSchmidt b ⟨r - 1, by omega⟩) ∧
      16 * ∑ i : Fin n, A i * ((∑ j : Fin (r + 1), (a j - (k j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 ≤
        ∑ i : Fin n, A i *
          ((33 / 10 : ℝ) *
              ((∑ j : Fin (r - 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + 4 * (w i) ^ 2) ^ 2 -
            (23 / 10 : ℝ) * (4 * (w i) ^ 2) ^ 2 -
            (1101 / 1250 : ℝ) * (∑ j : Fin (r - 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4)) := by
  let i0 : Fin d := ⟨r - 1, by omega⟩
  let i1 : Fin d := ⟨r, hrd⟩
  let t0 : ℝ := normSq (gramSchmidt b i0)
  let t1 : ℝ := normSq (gramSchmidt b i1)
  have ht0 : 0 < t0 := gramSchmidt_normSq_pos hb i0
  have ht1 : 0 < t1 := gramSchmidt_normSq_pos hb i1
  obtain ⟨m, hm_abs, hm_hkz⟩ := hhkz
  let μ0 : ℝ := gsCoeff b i1 i0
  let μ : ℝ := μ0 - (m : ℝ)
  obtain ⟨c0, hc0_last, hc0_hi, hgs0⟩ := gramSchmidt_mem_span b i0
  obtain ⟨c1, hc1_last, hc1_hi, hgs1⟩ := gramSchmidt_mem_span b i1
  have hc1_i0 : c1 i0 = -μ0 := by
    have horth : dotVec (gramSchmidt b i1) (gramSchmidt b i0) = 0 :=
      gramSchmidt_orthog hb (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
    rw [hgs1, dotVec_sum_left] at horth
    have hdot_lt : ∀ j : Fin d, j.1 < r - 1 → dotVec (b j) (gramSchmidt b i0) = 0 := by
      intro j hj
      rw [eq_sum_gramSchmidt b j, dotVec_add_left, dotVec_sum_left]
      have h1 : dotVec (gramSchmidt b j) (gramSchmidt b i0) = 0 :=
        gramSchmidt_orthog hb (by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega)
      have h2 : (∑ l : Fin d,
          dotVec (if l.1 < j.1 then gsCoeff b j l • gramSchmidt b l else 0) (gramSchmidt b i0)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs with hl
        · rw [dotVec_smul_left, gramSchmidt_orthog hb (by
            intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega), mul_zero]
        · exact dotVec_zero_left _
      rw [h1, h2, add_zero]
    have hdot_i0 : dotVec (b i0) (gramSchmidt b i0) = t0 := by
      rw [eq_sum_gramSchmidt b i0, dotVec_add_left, dotVec_sum_left]
      have hz : (∑ l : Fin d,
          dotVec (if l.1 < i0.1 then gsCoeff b i0 l • gramSchmidt b l else 0) (gramSchmidt b i0)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs with hl
        · rw [dotVec_smul_left, gramSchmidt_orthog hb (by
            intro h; have := congrArg Fin.val h; omega), mul_zero]
        · exact dotVec_zero_left _
      rw [hz, add_zero]; rfl
    have hsum_eval : (∑ j : Fin d, dotVec (c1 j • b j) (gramSchmidt b i0)) =
        c1 i0 * t0 + dotVec (b i1) (gramSchmidt b i0) := by
      have hsplit : (∑ j : Fin d, dotVec (c1 j • b j) (gramSchmidt b i0)) =
          (∑ j : Fin d, if j = i0 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) +
          (∑ j : Fin d, if j = i1 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj0 : j = i0
        · have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
          subst hj0; simp [hi01]
        · by_cases hj1 : j = i1
          · have hi10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            subst hj1; simp [hi10]
          · simp only [hj0, hj1, ↓reduceIte, add_zero]
            rw [dotVec_smul_left]
            by_cases hlt : j.1 < r - 1
            · rw [hdot_lt j hlt, mul_zero]
            · have hgt : i1.1 < j.1 := by
                have hne0 : j.1 ≠ r - 1 := fun h => hj0 (Fin.ext (by simpa [i0] using h))
                have hne1 : j.1 ≠ r := fun h => hj1 (Fin.ext (by simpa [i1] using h))
                dsimp [i1]; omega
              rw [hc1_hi j hgt, zero_mul]
      rw [hsplit]
      have hA : (∑ j : Fin d, if j = i0 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) = c1 i0 * t0 := by
        rw [Finset.sum_eq_single i0]
        · simp [dotVec_smul_left, hdot_i0]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ i0) h'
      have hB : (∑ j : Fin d, if j = i1 then dotVec (c1 j • b j) (gramSchmidt b i0) else 0) =
          dotVec (b i1) (gramSchmidt b i0) := by
        rw [Finset.sum_eq_single i1]
        · simp [hc1_last]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ i1) h'
      rw [hA, hB]
    rw [hsum_eval] at horth
    dsimp only [μ0, gsCoeff]
    have ht0_ne : t0 ≠ 0 := ne_of_gt ht0
    have hdot_eq : dotVec (b i1) (gramSchmidt b i0) = -(c1 i0 * t0) := by linarith
    rw [hdot_eq]
    change c1 i0 = -(-(c1 i0 * t0) / t0)
    field_simp [ht0_ne]
  have hbi0 : b i0 = gramSchmidt b i0 - ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
    have hpart : (∑ j : Fin d, c0 j • b j) =
        b i0 + ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      have h1 : (∑ j : Fin d, c0 j • b j) =
          (∑ j : Fin d, if j = i0 then c0 j • b j else 0) +
          (∑ j : Fin d, if j.1 < r - 1 then c0 j • b j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy j.1 (r - 1) with hlt | heq | hgt
        · have hne : j ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
          simp [hlt, hne]
        · have heq' : j = i0 := Fin.ext (by simpa [i0] using heq)
          simp [heq', i0]
        · have hne : j ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
          have hnlt : ¬ j.1 < r - 1 := by omega
          have h0 : c0 j = 0 := hc0_hi j (by simpa [i0] using hgt)
          simp [hne, hnlt, h0]
      rw [h1]
      have hA : (∑ j : Fin d, if j = i0 then c0 j • b j else 0) = b i0 := by
        rw [Finset.sum_eq_single i0]
        · simp [hc0_last]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ i0) h'
      have hB : (∑ j : Fin d, if j.1 < r - 1 then c0 j • b j else 0) =
          ∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin d))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hA, hB]
    rw [hgs0, hpart]; abel
  have hbi1 : b i1 = gramSchmidt b i1 + μ0 • gramSchmidt b i0 -
      ∑ j : Fin (r - 1), (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩ := by
    have hpart : (∑ j : Fin d, c1 j • b j) =
        b i1 - μ0 • b i0 + ∑ j : Fin (r - 1), c1 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      have h1 : (∑ j : Fin d, c1 j • b j) =
          (∑ j : Fin d, if j = i1 then c1 j • b j else 0) +
          (∑ j : Fin d, if j = i0 then c1 j • b j else 0) +
          (∑ j : Fin d, if j.1 < r - 1 then c1 j • b j else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj1 : j = i1
        · have hi10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
          have hnlt : ¬ i1.1 < r - 1 := by dsimp [i1]; omega
          subst hj1; simp [hi10, hnlt]
        · by_cases hj0 : j = i0
          · have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hnlt : ¬ i0.1 < r - 1 := by dsimp [i0]; omega
            subst hj0; simp [hi01, hnlt]
          · by_cases hlt : j.1 < r - 1
            · simp [hj1, hj0, hlt]
            · have hgt : i1.1 < j.1 := by
                have hne0 : j.1 ≠ r - 1 := fun h => hj0 (Fin.ext (by simpa [i0] using h))
                have hne1 : j.1 ≠ r := fun h => hj1 (Fin.ext (by simpa [i1] using h))
                dsimp [i1]; omega
              simp [hj1, hj0, hlt, hc1_hi j hgt]
      rw [h1]
      have hA : (∑ j : Fin d, if j = i1 then c1 j • b j else 0) = b i1 := by
        rw [Finset.sum_eq_single i1]
        · simp [hc1_last]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ i1) h'
      have hB : (∑ j : Fin d, if j = i0 then c1 j • b j else 0) = -(μ0 • b i0) := by
        rw [Finset.sum_eq_single i0]
        · simp [hc1_i0, neg_smul]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ i0) h'
      have hC : (∑ j : Fin d, if j.1 < r - 1 then c1 j • b j else 0) =
          ∑ j : Fin (r - 1), c1 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin d))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hA, hB, hC, sub_eq_add_neg]
    have hbi1_raw : b i1 = gramSchmidt b i1 + μ0 • b i0 -
        ∑ j : Fin (r - 1), c1 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩ := by
      rw [hgs1, hpart]; abel
    rw [hbi1_raw, hbi0, smul_sub, Finset.smul_sum]
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul]
    abel
  let f0 : Fin (r + 1) := ⟨r - 1, by omega⟩
  let f1 : Fin (r + 1) := ⟨r, by omega⟩
  let a0' : ℝ := a f0 + μ0 * a f1
  let a1' : ℝ := a f1
  obtain ⟨q0, q1, hq⟩ := voronoi2_parallelogram ht0 ht1 (μ := μ) a0' a1'
  have hq_lin := le_trans hq (voronoi2_hkz_linear_bound ht0 ht1 hle hm_abs hm_hkz)
  let k0Z : ℤ := q0 - m * q1
  let k1Z : ℤ := q1
  let θ0 : ℝ := (a f0 - (k0Z : ℝ)) + μ0 * (a f1 - (k1Z : ℝ))
  let θ1 : ℝ := a f1 - (k1Z : ℝ)
  have hθ0_eq : θ0 = a0' - (q0 : ℝ) - (q1 : ℝ) * μ := by
    dsimp only [θ0, a0', k0Z, k1Z, μ]; push_cast; ring
  have hθ1_eq : θ1 = a1' - (q1 : ℝ) := rfl
  let w : Fin n → ℝ := θ0 • gramSchmidt b i0 + θ1 • gramSchmidt b i1
  have hw_norm : normSq w = θ0 ^ 2 * t0 + θ1 ^ 2 * t1 := by
    dsimp only [w]
    rw [normSq_add, dotVec_smul_left, dotVec_smul_right,
      gramSchmidt_orthog hb (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega),
      mul_zero, mul_zero, mul_zero, add_zero, normSq_smul, normSq_smul]
  have hw_4norm : 4 * normSq w ≤ (8 / 3 : ℝ) * t1 - (2 / 3 : ℝ) * t0 := by
    rw [hw_norm, hθ0_eq, hθ1_eq]; linarith
  let a_rem : Fin (r - 1) → ℝ := fun j =>
    a ⟨j.1, by omega⟩ - (a f0 - (k0Z : ℝ)) * c0 ⟨j.1, by omega⟩ -
      (a f1 - (k1Z : ℝ)) * (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩)
  obtain ⟨k_rem, hk_rem⟩ := exists_int_shift_supermartingale_l4 b A hA (r - 1) (by omega) w a_rem
  let k_all : Fin (r + 1) → ℤ := fun j =>
    if h : j.1 < r - 1 then k_rem ⟨j.1, h⟩ else if j.1 = r - 1 then k0Z else k1Z
  refine ⟨k_all, w, ⟨θ0, θ1, rfl⟩, hw_4norm, ?_⟩
  have hsum_split : (∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) =
      w + ∑ j : Fin (r - 1), (a_rem j - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩ := by
    have h1 : (∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) =
        (∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) +
        (a f0 - (k0Z : ℝ)) • b i0 + (a f1 - (k1Z : ℝ)) • b i1 := by
      have hp : (∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) =
          (∑ j : Fin (r + 1), if j.1 < r - 1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) +
          (∑ j : Fin (r + 1), if j = f0 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) +
          (∑ j : Fin (r + 1), if j = f1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : j.1 < r - 1
        · have hn0 : j ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0] at this; omega
          have hn1 : j ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f1] at this; omega
          simp [hlt, hn0, hn1]
        · by_cases h0 : j = f0
          · have hf01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
            have hnf0 : ¬ f0.1 < r - 1 := by dsimp [f0]; omega
            subst h0; simp [hf01, hnf0]
          · have h1' : j = f1 := Fin.ext (by
              have hne0 : j.1 ≠ r - 1 := fun h => h0 (Fin.ext (by simpa [f0] using h))
              dsimp [f1]; omega)
            have hf10 : f1 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
            have hnf1 : ¬ f1.1 < r - 1 := by dsimp [f1]; omega
            subst h1'; simp [hf10, hnf1]
      rw [hp]
      have hA' : (∑ j : Fin (r + 1), if j.1 < r - 1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) =
          ∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩ := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : Fin (r - 1)) _ => (⟨j.1, by omega⟩ : Fin (r + 1)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by simp [k_all, j.2])).symm
      have hB' : (∑ j : Fin (r + 1), if j = f0 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) =
          (a f0 - (k0Z : ℝ)) • b i0 := by
        rw [Finset.sum_eq_single f0]
        · simp [k_all, f0, i0]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f0) h'
      have hC' : (∑ j : Fin (r + 1), if j = f1 then (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩ else 0) =
          (a f1 - (k1Z : ℝ)) • b i1 := by
        rw [Finset.sum_eq_single f1]
        · have hne : ¬ r < r - 1 := by omega
          have hne2 : r ≠ r - 1 := by omega
          simp [k_all, f1, i1, hne, hne2]
        · intro j _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f1) h'
      rw [hA', hB', hC']
    rw [h1, hbi0, hbi1]
    have hcomb_rem :
        (∑ j : Fin (r - 1), (a ⟨j.1, by omega⟩ - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) -
        (a f0 - (k0Z : ℝ)) • (∑ j : Fin (r - 1), c0 ⟨j.1, by omega⟩ • b ⟨j.1, by omega⟩) -
        (a f1 - (k1Z : ℝ)) •
          (∑ j : Fin (r - 1), (c1 ⟨j.1, by omega⟩ + μ0 * c0 ⟨j.1, by omega⟩) • b ⟨j.1, by omega⟩) =
        ∑ j : Fin (r - 1), (a_rem j - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩ := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a_rem]; rw [smul_smul, smul_smul, ← sub_smul, ← sub_smul]; congr 1; ring
    rw [← hcomb_rem]
    dsimp only [w, θ0, θ1]
    rw [smul_sub, smul_sub, smul_add, add_smul, mul_smul, smul_smul, mul_comm (a f1 - (k1Z : ℝ)) μ0, ← smul_smul]
    abel
  have hsum_eq :
      (∑ i : Fin n, A i * ((∑ j : Fin (r + 1), (a j - (k_all j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4) =
      ∑ i : Fin n, A i * (w i + (∑ j : Fin (r - 1), (a_rem j - (k_rem j : ℝ)) • b ⟨j.1, by omega⟩) i) ^ 4 :=
    Finset.sum_congr rfl fun i _ => by rw [congrFun hsum_split i]; rfl
  rw [hsum_eq]
  have h16 := mul_le_mul_of_nonneg_left hk_rem (by norm_num : (0 : ℝ) ≤ 16)
  rwa [sixteen_mul_l4Potential] at h16

end MartingaleL4

/-! ### Section 5: `Q`-Weighted Hölder, `v_S^⊥` Bessel, Water-Filling Dual, and Abel Summation -/

section HolderWaterFilling

/-- Elementary 2-term Hölder inequality `(a³ u + b³ v)⁴ ≤ (a⁴ + b⁴)³ (u⁴ + v⁴)`
proved in 3 lines by iterating Cauchy–Schwarz (zero `rpow` / `Lp` imports!). -/
theorem holder4_two_term {a b u v : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hu : 0 ≤ u) (_hv : 0 ≤ v) :
    (a ^ 3 * u + b ^ 3 * v) ^ 4 ≤ (a ^ 4 + b ^ 4) ^ 3 * (u ^ 4 + v ^ 4) := by
  have h1 : (a ^ 3 * u + b ^ 3 * v) ^ 2 ≤ (a ^ 4 + b ^ 4) * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) := by
    have hid :
        (a ^ 4 + b ^ 4) * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) - (a ^ 3 * u + b ^ 3 * v) ^ 2 =
        (a ^ 2 * (b * v) - b ^ 2 * (a * u)) ^ 2 := by ring
    linarith [sq_nonneg (a ^ 2 * (b * v) - b ^ 2 * (a * u))]
  have h2 : (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) ^ 2 ≤ (a ^ 4 + b ^ 4) * (u ^ 4 + v ^ 4) := by
    have hid :
        (a ^ 4 + b ^ 4) * (u ^ 4 + v ^ 4) - (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) ^ 2 =
        (a ^ 2 * v ^ 2 - b ^ 2 * u ^ 2) ^ 2 := by ring
    linarith [sq_nonneg (a ^ 2 * v ^ 2 - b ^ 2 * u ^ 2)]
  have hsq : ((a ^ 3 * u + b ^ 3 * v) ^ 2) ^ 2 ≤
      ((a ^ 4 + b ^ 4) * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have hnn : 0 ≤ (a ^ 4 + b ^ 4) ^ 2 := sq_nonneg _
  have hmul : (a ^ 4 + b ^ 4) ^ 2 * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) ^ 2 ≤
      (a ^ 4 + b ^ 4) ^ 2 * ((a ^ 4 + b ^ 4) * (u ^ 4 + v ^ 4)) :=
    mul_le_mul_of_nonneg_left h2 hnn
  have hpow4 : (a ^ 3 * u + b ^ 3 * v) ^ 4 = ((a ^ 3 * u + b ^ 3 * v) ^ 2) ^ 2 := by ring
  have hmul2 : ((a ^ 4 + b ^ 4) * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2)) ^ 2 =
      (a ^ 4 + b ^ 4) ^ 2 * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) ^ 2 := by ring
  have hrhs : (a ^ 4 + b ^ 4) ^ 2 * ((a ^ 4 + b ^ 4) * (u ^ 4 + v ^ 4)) =
      (a ^ 4 + b ^ 4) ^ 3 * (u ^ 4 + v ^ 4) := by ring
  linarith

/-- **`Q`-Weighted `L₄` Helly Shift Bound:**
if `M4 > 0` satisfies the pairwise 4-norm inequality
`(v_i √(q_j) x + v_j √(q_i) y)⁴ ≤ M4 (v_i + v_j)⁴ (x⁴ / p_j + y⁴ / p_i)` for all `i ≠ j` and `x, y ≥ 0`,
then every `eS : Fin n → ℝ` (unscaled `e_i = √(q_i) eS_i`) admits a shift `c ∈ ℝ` with
`∀ k, |e_k + c v_k|⁴ ≤ ∑_i (M4 / p_i) eS_i⁴`. -/
theorem exists_shift_pow4_le_weighted_l4 {n : ℕ} (hn : 0 < n)
    {v q p eS : Fin n → ℝ} {M4 : ℝ}
    (hv : ∀ i, 0 < v i) (_hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i) (hM4 : 0 < M4)
    (hpair4 : ∀ i j : Fin n, i ≠ j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (v i * Real.sqrt (q j) * x + v j * Real.sqrt (q i) * y) ^ 4 ≤
        M4 * (v i + v j) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i)) :
    ∃ c : ℝ, ∀ k : Fin n,
      |Real.sqrt (q k) * eS k + c * v k| ^ 4 ≤ ∑ i : Fin n, (M4 / p i) * (eS i) ^ 4 := by
  let S4 : ℝ := ∑ i : Fin n, (M4 / p i) * (eS i) ^ 4
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (le_of_lt hM4) (le_of_lt (hp i))) (by positivity)
  let ε : ℝ := Real.sqrt (Real.sqrt S4)
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hε4 : ε ^ 4 = S4 := by
    have hsq : ε ^ 2 = Real.sqrt S4 := Real.sq_sqrt (Real.sqrt_nonneg S4)
    calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
      _ = (Real.sqrt S4) ^ 2 := by rw [hsq]
      _ = S4 := Real.sq_sqrt hS4_nn
  let e : Fin n → ℝ := fun i => Real.sqrt (q i) * eS i
  have hpw : ∀ i j : Fin n, |v i * e j - v j * e i| ≤ ε * (v i + v j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [sub_self, abs_zero]
      exact mul_nonneg hε_nn (by linarith [hv i])
    · have htri : |v i * e j - v j * e i| ≤
          v i * Real.sqrt (q j) * |eS j| + v j * Real.sqrt (q i) * |eS i| := by
        have h1 : |v i * e j - v j * e i| ≤ |v i * e j| + |v j * e i| := abs_sub _ _
        have h2 : |v i * e j| = v i * Real.sqrt (q j) * |eS j| := by
          dsimp only [e]
          rw [abs_mul, abs_mul, abs_of_pos (hv i), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        have h3 : |v j * e i| = v j * Real.sqrt (q i) * |eS i| := by
          dsimp only [e]
          rw [abs_mul, abs_mul, abs_of_pos (hv j), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        linarith
      have h4 := hpair4 i j hij |eS j| |eS i| (abs_nonneg _) (abs_nonneg _)
      have habs4_j : |eS j| ^ 4 = (eS j) ^ 4 := by
        calc |eS j| ^ 4 = (|eS j| ^ 2) ^ 2 := by ring
          _ = ((eS j) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (eS j) ^ 4 := by ring
      have habs4_i : |eS i| ^ 4 = (eS i) ^ 4 := by
        calc |eS i| ^ 4 = (|eS i| ^ 2) ^ 2 := by ring
          _ = ((eS i) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (eS i) ^ 4 := by ring
      rw [habs4_j, habs4_i] at h4
      have hsum_ge : M4 * ((eS j) ^ 4 / p j + (eS i) ^ 4 / p i) ≤ S4 := by
        have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (f := fun k => (M4 / p k) * (eS k) ^ 4)
          (fun k _ _ => mul_nonneg (div_nonneg (le_of_lt hM4) (le_of_lt (hp k))) (by positivity))
        rw [Finset.sum_pair hij] at hle
        have heq : (M4 / p i) * (eS i) ^ 4 + (M4 / p j) * (eS j) ^ 4 =
            M4 * ((eS j) ^ 4 / p j + (eS i) ^ 4 / p i) := by ring
        linarith
      have hpow4_le : |v i * e j - v j * e i| ^ 4 ≤ (ε * (v i + v j)) ^ 4 := by
        have htri4 : |v i * e j - v j * e i| ^ 4 ≤
            (v i * Real.sqrt (q j) * |eS j| + v j * Real.sqrt (q i) * |eS i|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 4
        have hmul4 : M4 * (v i + v j) ^ 4 * ((eS j) ^ 4 / p j + (eS i) ^ 4 / p i) =
            (v i + v j) ^ 4 * (M4 * ((eS j) ^ 4 / p j + (eS i) ^ 4 / p i)) := by ring
        have hS4_mul : (v i + v j) ^ 4 * (M4 * ((eS j) ^ 4 / p j + (eS i) ^ 4 / p i)) ≤
            (v i + v j) ^ 4 * S4 := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        have hrhs : (ε * (v i + v j)) ^ 4 = (v i + v j) ^ 4 * S4 := by
          rw [mul_pow, hε4, mul_comm]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
        (mul_nonneg hε_nn (by linarith [hv i, hv j])) hpow4_le
  obtain ⟨c, hc⟩ := exists_shift_of_pairwise hn hv hε_nn hpw
  refine ⟨c, fun k => ?_⟩
  have hk := pow_le_pow_left₀ (abs_nonneg _) (hc k) 4
  rwa [hε4] at hk

/-- **Bessel's Inequality in `v_S^⊥`:**
for any pairwise orthogonal family `u : Fin m → Fin n → ℝ` with every `u_k ≠ 0` and `u_k ⊥ vS` (`vS ≠ 0`),
every coordinate `i : Fin n` satisfies `∑_k (u_{k, i})² / normSq (u_k) ≤ 1 - (vS i)² / normSq vS`. -/
theorem bessel_orth_vS {n m : ℕ} {vS : Fin n → ℝ} (hvS : 0 < normSq vS)
    {u : Fin m → Fin n → ℝ} (hu_pos : ∀ k, 0 < normSq (u k))
    (hu_orth_v : ∀ k, dotVec (u k) vS = 0)
    (hu_orth : ∀ k₁ k₂, k₁ ≠ k₂ → dotVec (u k₁) (u k₂) = 0) (i : Fin n) :
    ∑ k : Fin m, (u k i) ^ 2 / normSq (u k) ≤ 1 - (vS i) ^ 2 / normSq vS := by
  let ei : Fin n → ℝ := fun j => if j = i then 1 else 0
  let proj : Fin n → ℝ :=
    (vS i / normSq vS) • vS + ∑ k : Fin m, (u k i / normSq (u k)) • u k
  have hei_norm : normSq ei = 1 := by
    unfold normSq dotVec
    rw [Finset.sum_eq_single i]
    · simp [ei]
    · intro j _ hji; simp [ei, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hei_dot : ∀ w : Fin n → ℝ, dotVec ei w = w i := fun w => by
    unfold dotVec
    rw [Finset.sum_eq_single i]
    · simp [ei]
    · intro j _ hji; simp [ei, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_orth_v : dotVec (∑ k : Fin m, (u k i / normSq (u k)) • u k) vS = 0 := by
    rw [dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, hu_orth_v k, mul_zero]
  have hproj_norm : normSq proj = (vS i) ^ 2 / normSq vS + ∑ k : Fin m, (u k i) ^ 2 / normSq (u k) := by
    dsimp only [proj]
    rw [normSq_add, dotVec_smul_left, dotVec_comm vS, hsum_orth_v, mul_zero, mul_zero, add_zero,
      normSq_smul, normSq_sum_orthog]
    · congr 1
      · have hne : normSq vS ≠ 0 := ne_of_gt hvS
        field_simp [hne]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [normSq_smul]
        have hne : normSq (u k) ≠ 0 := ne_of_gt (hu_pos k)
        field_simp [hne]
    · intro k₁ _ k₂ _ hne
      rw [dotVec_smul_left, dotVec_smul_right, hu_orth k₁ k₂ hne, mul_zero, mul_zero]
  have hei_proj : dotVec ei proj = (vS i) ^ 2 / normSq vS + ∑ k : Fin m, (u k i) ^ 2 / normSq (u k) := by
    rw [hei_dot]
    dsimp only [proj]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => by ring
  have hdiff_nn : 0 ≤ normSq (ei - proj) := normSq_nonneg _
  rw [normSq_sub, hei_norm, hei_proj, hproj_norm] at hdiff_nn
  linarith

/-- **8-Line Coordinatewise Water-Filling Dual Theorem (no simplex `sup` needed!):**
given `A_c, lam, mu > 0`, `B_k > 0`, `t_k > 0`, `p_i > 0`, and nonnegative matrix `u_{k, i} ≥ 0`
satisfying column sums `∑_i u_{k,i} ≤ t_k` and Bessel row bounds `∑_k u_{k,i} / t_k ≤ p_i`:
if `∑_k (max 0 (mu - lam / t_k))² / (4 B_k) ≤ mu - A_c`, then
`∑_i (1 / p_i) [A_c (∑_k u_{k,i})² - ∑_k B_k u_{k,i}²] ≤ lam * ∑_k t_k`. -/
theorem phi4_waterfilling_bound {n m : ℕ}
    {Ac lam mu : ℝ} (hlam : 0 < lam)
    {B t : Fin m → ℝ} (hB : ∀ k, 0 < B k) (_ht : ∀ k, 0 < t k)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {u : Fin m → Fin n → ℝ} (hu : ∀ k i, 0 ≤ u k i)
    (hcol : ∀ k, ∑ i : Fin n, u k i ≤ t k)
    (hrow : ∀ i, ∑ k : Fin m, u k i / t k ≤ p i)
    (hdual : ∑ k : Fin m, (max 0 (mu - lam / t k)) ^ 2 / (4 * B k) ≤ mu - Ac) :
    ∑ i : Fin n, (1 / p i) * (Ac * (∑ k : Fin m, u k i) ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2) ≤
      lam * ∑ k : Fin m, t k := by
  have hcoord : ∀ i : Fin n,
      (1 / p i) * (Ac * (∑ k : Fin m, u k i) ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2) ≤
        lam * ∑ k : Fin m, u k i := by
    intro i
    let S : ℝ := ∑ k : Fin m, u k i
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => hu k i
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hu0 : ∀ k, u k i = 0 := fun k => by
        have hle := Finset.single_le_sum (f := fun j => u j i) (fun j _ => hu j i) (Finset.mem_univ k)
        linarith [hu k i]
      have h0 : ∑ k : Fin m, B k * (u k i) ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by simp [hu0 k]
      change (1 / p i) * (Ac * S ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2) ≤ lam * S
      rw [← hS0, h0]; simp
    · let x : Fin m → ℝ := fun k => u k i / S
      have hx_nn : ∀ k, 0 ≤ x k := fun k => div_nonneg (hu k i) (le_of_lt hS_pos)
      have hx_sum : ∑ k : Fin m, x k = 1 := by
        dsimp only [x]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]; exact mul_inv_cancel₀ (ne_of_gt hS_pos)
      have hquad : ∀ k : Fin m,
          (mu - lam / t k) * x k - (max 0 (mu - lam / t k)) ^ 2 / (4 * B k) ≤ B k * (x k) ^ 2 := by
        intro k
        let d : ℝ := max 0 (mu - lam / t k)
        have hd_ge : mu - lam / t k ≤ d := le_max_right _ _
        have hsq : 0 ≤ B k * (x k - d / (2 * B k)) ^ 2 := mul_nonneg (le_of_lt (hB k)) (sq_nonneg _)
        have hBk_ne : B k ≠ 0 := ne_of_gt (hB k)
        have hexp : B k * (x k - d / (2 * B k)) ^ 2 = B k * (x k) ^ 2 - d * x k + d ^ 2 / (4 * B k) := by
          field_simp [hBk_ne]; ring
        have hdx : (mu - lam / t k) * x k ≤ d * x k := mul_le_mul_of_nonneg_right hd_ge (hx_nn k)
        linarith
      have hsum_q := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hquad k
      rw [Finset.sum_sub_distrib] at hsum_q
      have hlin : (∑ k : Fin m, (mu - lam / t k) * x k) = mu - lam * ∑ k : Fin m, x k / t k := by
        have h1 : ∀ k, (mu - lam / t k) * x k = mu * x k - lam * (x k / t k) := fun k => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum, mul_one]
      rw [hlin] at hsum_q
      have hAc_le : Ac - ∑ k : Fin m, B k * (x k) ^ 2 ≤ lam * ∑ k : Fin m, x k / t k := by linarith
      have hmul_S2 : Ac * S ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2 ≤
          lam * S * ∑ k : Fin m, u k i / t k := by
        have hLHS : (Ac - ∑ k : Fin m, B k * (x k) ^ 2) * S ^ 2 =
            Ac * S ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2 := by
          rw [sub_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [x]; have hSne : S ≠ 0 := ne_of_gt hS_pos; field_simp [hSne]
        have hRHS : (lam * ∑ k : Fin m, x k / t k) * S ^ 2 =
            lam * S * ∑ k : Fin m, u k i / t k := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [x]; have hSne : S ≠ 0 := ne_of_gt hS_pos; field_simp [hSne]
        have h := mul_le_mul_of_nonneg_right hAc_le (sq_nonneg S)
        linarith
      have hp_pos : 0 < p i := hp i
      have hdiv : (1 / p i) * (Ac * S ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2) ≤
          (1 / p i) * (lam * S * ∑ k : Fin m, u k i / t k) :=
        mul_le_mul_of_nonneg_left hmul_S2 (by positivity)
      have hbess : (1 / p i) * (lam * S * ∑ k : Fin m, u k i / t k) ≤ lam * S := by
        have h1 : lam * S * ∑ k : Fin m, u k i / t k ≤ lam * S * p i :=
          mul_le_mul_of_nonneg_left (hrow i) (by positivity)
        have h2 : (1 / p i) * (lam * S * p i) = lam * S := by
          have hpne : p i ≠ 0 := ne_of_gt hp_pos; field_simp [hpne]
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / p i by positivity)]
      exact le_trans hdiv hbess
  calc ∑ i : Fin n, (1 / p i) * (Ac * (∑ k : Fin m, u k i) ^ 2 - ∑ k : Fin m, B k * (u k i) ^ 2)
      ≤ ∑ i : Fin n, lam * ∑ k : Fin m, u k i := Finset.sum_le_sum fun i _ => hcoord i
    _ = lam * ∑ k : Fin m, ∑ i : Fin n, u k i := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ lam * ∑ k : Fin m, t k := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => hcol k) (le_of_lt hlam)

/-- Piecewise slope upper bound for `(max 0 (mu - lam / t))² / t` on `t ∈ (0, u]`. -/
noncomputable def slopeH (mu lam u : ℝ) : ℝ :=
  if mu * u ≤ lam then 0
  else if mu * u ≤ 3 * lam then (mu - lam / u) ^ 2 / u
  else 4 * mu ^ 3 / (27 * lam)

/-- **Exact Linear Upper Bound on `(max 0 (mu - lam / t))²`:**
for all `0 < lam`, `0 < mu`, `0 < t ≤ u`, `(max 0 (mu - lam / t))² ≤ slopeH mu lam u * t`. -/
theorem slopeH_bound {mu lam u t : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) (ht : 0 < t) (htu : t ≤ u) :
    (max 0 (mu - lam / t)) ^ 2 ≤ slopeH mu lam u * t := by
  have hu : 0 < u := lt_of_lt_of_le ht htu
  -- Case 0: `mu * t ≤ lam` ⇒ LHS = 0 ≤ slopeH * t
  have hslope_nn : 0 ≤ slopeH mu lam u := by
    unfold slopeH; split_ifs <;> positivity
  by_cases hzero : mu * t ≤ lam
  · have hle0 : mu - lam / t ≤ 0 := by
      have : mu ≤ lam / t := (le_div_iff₀ ht).mpr hzero
      linarith
    rw [max_eq_left hle0, zero_pow (by norm_num)]
    exact mul_nonneg hslope_nn (le_of_lt ht)
  · have hpos_diff : 0 < mu - lam / t := by
      have : lam / t < mu := (div_lt_iff₀ ht).mpr (lt_of_not_ge hzero)
      linarith
    rw [max_eq_right (le_of_lt hpos_diff)]
    unfold slopeH
    split_ifs with h1 h2
    · -- Impossible since `mu * t > lam` and `t ≤ u`
      exfalso; nlinarith
    · -- `lam < mu * t ≤ mu * u ≤ 3 * lam`: use exact concavity identity!
      let x : ℝ := mu * t / lam
      let y : ℝ := mu * u / lam
      have hx1 : 1 ≤ x := by dsimp only [x]; rw [one_le_div hlam]; linarith
      have hxy : x ≤ y := by dsimp only [x, y]; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hlam)
      have hy3 : y ≤ 3 := by dsimp only [y]; rw [div_le_iff₀ hlam]; linarith
      have hbr_nn : 0 ≤ -x ^ 2 * y ^ 2 + 2 * x * y * (x + y) - (x ^ 2 + x * y + y ^ 2) := by
        by_cases hx3 : x = 3
        · have hy3' : y = 3 := by linarith
          rw [hx3, hy3']; norm_num
        · have h3x : 0 < 3 - x := lt_of_le_of_ne (by linarith) (fun h => hx3 (by linarith))
          have hid : (3 - x) * (-x ^ 2 * y ^ 2 + 2 * x * y * (x + y) - (x ^ 2 + x * y + y ^ 2)) =
              (3 - y) * (x ^ 2 * (x - 1) * (3 - x)) + (y - x) * ((3 - x) * (4 * x - 3)) +
              (3 - x) * (x - 1) ^ 2 * (y - x) * (3 - y) := by ring
          have h1' : 0 ≤ (3 - y) * (x ^ 2 * (x - 1) * (3 - x)) := by
            have : 0 ≤ 3 - y := by linarith
            have : 0 ≤ x - 1 := by linarith
            positivity
          have h2' : 0 ≤ (y - x) * ((3 - x) * (4 * x - 3)) := by
            have : 0 ≤ y - x := by linarith
            have : 0 ≤ 4 * x - 3 := by linarith
            positivity
          have h3' : 0 ≤ (3 - x) * (x - 1) ^ 2 * (y - x) * (3 - y) := by
            have : 0 ≤ y - x := by linarith
            have : 0 ≤ 3 - y := by linarith
            positivity
          nlinarith
      have hdiff_id :
          (mu - lam / u) ^ 2 / u * t - (mu - lam / t) ^ 2 =
            (mu ^ 2 * (y - x) * (-x ^ 2 * y ^ 2 + 2 * x * y * (x + y) - (x ^ 2 + x * y + y ^ 2))) /
              (x ^ 2 * y ^ 3) := by
        have ht_ne : t ≠ 0 := ne_of_gt ht
        have hu_ne : u ≠ 0 := ne_of_gt hu
        have hmu_ne : mu ≠ 0 := ne_of_gt hmu
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam
        dsimp only [x, y]
        field_simp [ht_ne, hu_ne, hmu_ne, hlam_ne]
        ring
      have hden_pos : 0 < x ^ 2 * y ^ 3 := by
        have hx0 : 0 < x := by linarith
        have hy0 : 0 < y := by linarith
        positivity
      have hnum_nn : 0 ≤ mu ^ 2 * (y - x) * (-x ^ 2 * y ^ 2 + 2 * x * y * (x + y) - (x ^ 2 + x * y + y ^ 2)) :=
        mul_nonneg (mul_nonneg (sq_nonneg mu) (by linarith)) hbr_nn
      have hge0 : 0 ≤ (mu - lam / u) ^ 2 / u * t - (mu - lam / t) ^ 2 := by
        rw [hdiff_id]; exact div_nonneg hnum_nn (le_of_lt hden_pos)
      linarith
    · -- Global AM-GM bound `(mu - lam / t)² ≤ (4 mu³ / (27 lam)) * t`
      have hdiff :
          4 * mu ^ 3 / (27 * lam) * t - (mu - lam / t) ^ 2 =
            (mu * t - 3 * lam) ^ 2 * (4 * mu * t - 3 * lam) / (27 * lam * t ^ 2) := by
        have ht_ne : t ≠ 0 := ne_of_gt ht
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam
        field_simp [ht_ne, hlam_ne]; ring
      have hnn : 0 ≤ (mu * t - 3 * lam) ^ 2 * (4 * mu * t - 3 * lam) / (27 * lam * t ^ 2) := by
        have hpos4 : 0 < 4 * mu * t - 3 * lam := by
          have : lam < mu * t := lt_of_not_ge hzero
          linarith
        positivity
      linarith

/-- **Abel Summation (Summation by Parts) for Nondecreasing Slopes:**
if `s : Fin m → ℝ` is nondecreasing (`s_0 ≤ s_1 ≤ … ≤ s_{m-1}`) and `B_k ≤ ∑_{j ≤ k} t_j` for all `k < m - 1`,
then `∑_{k < m} s_k t_k ≤ s_{m-1} (∑_{k < m} t_k) - ∑_{k < m - 1} (s_{k+1} - s_k) B_k`. -/
theorem abel_sum_nondecreasing :
    ∀ (m : ℕ) (hm : 1 ≤ m) (s t B : Fin m → ℝ),
      (∀ k : Fin m, ∀ hk : k.1 + 1 < m, s k ≤ s ⟨k.1 + 1, hk⟩) →
      (∀ k : Fin m, k.1 + 1 < m → B k ≤ ∑ j : Fin m, if j.1 ≤ k.1 then t j else 0) →
      ∑ k : Fin m, s k * t k ≤
        s ⟨m - 1, by omega⟩ * (∑ k : Fin m, t k) -
          ∑ k : Fin (m - 1), (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩) * B ⟨k.1, by omega⟩ := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
    intro _ s t B hs_mono hB
    cases n with
    | zero =>
      simp
    | succ k =>
      let m' : ℕ := k + 1
      let s' : Fin m' → ℝ := fun j => s j.castSucc
      let t' : Fin m' → ℝ := fun j => t j.castSucc
      let B' : Fin m' → ℝ := fun j => B j.castSucc
      have hs'_mono : ∀ j : Fin m', ∀ hj : j.1 + 1 < m', s' j ≤ s' ⟨j.1 + 1, hj⟩ := fun j hj =>
        hs_mono j.castSucc (by dsimp; omega)
      have hB' : ∀ j : Fin m', j.1 + 1 < m' → B' j ≤ ∑ l : Fin m', if l.1 ≤ j.1 then t' l else 0 := by
        intro j hj
        have h := hB j.castSucc (by dsimp; omega)
        have hsum_eq : (∑ l : Fin (m' + 1), if l.1 ≤ j.castSucc.1 then t l else 0) =
            ∑ l : Fin m', if l.1 ≤ j.1 then t' l else 0 := by
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ (Fin.last m').1 ≤ j.castSucc.1 := by change ¬ m' ≤ j.1; omega
          simp only [hlast, ↓reduceIte, add_zero]
          rfl
        rwa [hsum_eq] at h
      have hih := ih (by omega) s' t' B' hs'_mono hB'
      rw [Fin.sum_univ_castSucc]
      have hsum_t : (∑ j : Fin (m' + 1), t j) = (∑ j : Fin m', t' j) + t (Fin.last m') :=
        Fin.sum_univ_castSucc t
      have hsum_B : (∑ j : Fin m', (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩) =
          (∑ j : Fin (m' - 1), (s' ⟨j.1 + 1, by omega⟩ - s' ⟨j.1, by omega⟩) * B' ⟨j.1, by omega⟩) +
            (s ⟨m', by omega⟩ - s ⟨m' - 1, by omega⟩) * B ⟨m' - 1, by omega⟩ := by
        have h1 : (∑ j : Fin ((m' - 1) + 1), (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩) =
            (∑ j : Fin (m' - 1), (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩) +
              (s ⟨(m' - 1) + 1, by omega⟩ - s ⟨m' - 1, by omega⟩) * B ⟨m' - 1, by omega⟩ :=
          Fin.sum_univ_castSucc _
        have hcast : (∑ j : Fin m', (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩) =
            ∑ j : Fin ((m' - 1) + 1), (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩ := by
          refine Finset.sum_bij (fun (j : Fin m') _ => (⟨j.1, by omega⟩ : Fin ((m' - 1) + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hcast, h1]
        refine congrArg₂ (· + ·) rfl ?_
        have hidx : (⟨(m' - 1) + 1, by omega⟩ : Fin (m' + 1)) = ⟨m', by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
      have hB_last := hB ⟨m' - 1, by omega⟩ (by dsimp; omega)
      have hsum_t'_eq : (∑ j : Fin (m' + 1), if j.1 ≤ m' - 1 then t j else 0) = ∑ j : Fin m', t' j := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ (Fin.last m').1 ≤ m' - 1 := by change ¬ m' ≤ m' - 1; omega
        simp only [hlast, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hle : j.castSucc.1 ≤ m' - 1 := by change j.1 ≤ m' - 1; omega
        simp only [hle, ↓reduceIte]; rfl
      rw [hsum_t'_eq] at hB_last
      have hs_diff_nn : 0 ≤ s ⟨m', by omega⟩ - s ⟨m' - 1, by omega⟩ := by
        have h := hs_mono ⟨m' - 1, by omega⟩ (by dsimp; omega)
        have heq : (⟨(⟨m' - 1, by omega⟩ : Fin (m' + 1)).1 + 1, by dsimp; omega⟩ : Fin (m' + 1)) =
            ⟨m', by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at h; linarith
      have hmul_B : (s ⟨m', by omega⟩ - s ⟨m' - 1, by omega⟩) * B ⟨m' - 1, by omega⟩ ≤
          (s ⟨m', by omega⟩ - s ⟨m' - 1, by omega⟩) * (∑ j : Fin m', t' j) :=
        mul_le_mul_of_nonneg_left hB_last hs_diff_nn
      have hidx_last : (⟨k + 1 + 1 - 1, by omega⟩ : Fin (m' + 1)) = Fin.last m' := Fin.ext (by simp [m'])
      have hidx_m' : (⟨m', by omega⟩ : Fin (m' + 1)) = Fin.last m' := Fin.ext (by simp)
      have hgoal_B : (∑ j : Fin (k + 1 + 1 - 1), (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩) =
          ∑ j : Fin m', (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩) * B ⟨j.1, by omega⟩ := rfl
      rw [hidx_m'] at hmul_B
      rw [hsum_t, hgoal_B, hsum_B, hidx_last, hidx_m']
      have hs'_last : s' ⟨m' - 1, by omega⟩ = s ⟨m' - 1, by omega⟩ := rfl
      rw [hs'_last] at hih
      linarith

/-- **Master Uniform HKZ + DualCap + 2D-Voronoi + `L₄` Water-Filling Flag Extraction:**
for ANY `n ≥ 4`, ANY primitive positive counterexample `v`, ANY diagonal weights `q_i ≥ 1`
satisfying the pairwise Helly condition, and ANY `M4 > 0` satisfying the pairwise `Q`-weighted
`L₄` Hölder bound against `p_i = 1 - (v_i² / q_i) / (∑ v_k² / q_k)`, there exists a Gram–Schmidt
squared-length profile `t : Fin (n - 1) → ℝ` satisfying:
1. Exact covolume `(∏ q_i)(∑ v_i² / q_i)(∏ t_j) = 1`,
2. Positivity `t_j > 0`, Lovász `t_{j+1} ≥ (3/4) t_j`, and DualCap `t_{n-2} ≤ 1/3`,
3. Euclidean prefix `prefSum t r > flagB n (r + 1)` and unconditional 2D HKZ Voronoi
   `(∑_{j < r-1} t_j) + (8/3) t_r - (2/3) t_{r-1} > flagB n (r + 1)`,
4. Standard `L₄` water-filling certificate at EVERY `r`,
5. 2D-Voronoi `L₄` water-filling certificate at EVERY `r ≥ 1` with `t_r ≤ t_{r-1}`! -/
theorem exists_hkz_flag_with_l4 {n : ℕ} (hn : 4 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    {M4 : ℝ} (hM4 : 0 < M4)
    (hpair4 :
      let normV := ∑ k : Fin n, (v k : ℝ) ^ 2 / q k
      let p : Fin n → ℝ := fun i => 1 - ((v i : ℝ) ^ 2 / q i) / normV
      ∀ i j : Fin n, i ≠ j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        ((v i : ℝ) * Real.sqrt (q j) * x + (v j : ℝ) * Real.sqrt (q i) * y) ^ 4 ≤
          M4 * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i)) :
    ∃ t : Fin (n - 1) → ℝ,
      (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (∏ j : Fin (n - 1), t j) = 1 ∧
      (∀ j : Fin (n - 1), 0 < t j) ∧
      (∀ j : Fin (n - 1), ∀ hj : j.1 + 1 < n - 1, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩) ∧
      t ⟨n - 2, by omega⟩ ≤ (1 / 3 : ℝ) ∧
      (∀ r : Fin (n - 1), (flagB n (r.1 + 1) : ℝ) < prefSum t r.1) ∧
      (∀ r : Fin (n - 1), 1 ≤ r.1 →
        (flagB n (r.1 + 1) : ℝ) <
          (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) +
            (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩) ∧
      (∀ r : Fin (n - 1), ∀ lam mu : ℝ, 0 < lam →
        (max 0 (mu - lam / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) +
          (∑ k : Fin r.1, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
            mu - (33 / 10 : ℝ) →
        (flagB n (r.1 + 1) : ℝ) ^ 2 < M4 * prefSum t r.1 * lam) ∧
      (∀ r : Fin (n - 1), 1 ≤ r.1 → t r ≤ t ⟨r.1 - 1, by omega⟩ → ∀ lam mu : ℝ, 0 < lam →
        let V2 : ℝ := (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩
        let Eprev : ℝ := ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩
        (max 0 (mu - lam / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) +
          (∑ k : Fin (r.1 - 1), (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
            mu - (33 / 10 : ℝ) →
        (flagB n (r.1 + 1) : ℝ) ^ 2 < M4 * (Eprev + V2) * lam) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd3 : 3 ≤ d := by omega
  have hv_inj : Function.Injective v := counterexample_injective hprev hv_pos hce
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  have hce_all : ∀ τ : ℝ, ∃ i : Fin (d + 1),
      distToInt ((v i : ℝ) * τ) < (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) := by
    intro τ; by_contra hall; push Not at hall; apply hce
    exact exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨τ, hall⟩
  let vZ : Fin (d + 1) → ℤ := fun i => (v i : ℤ)
  let vR : Fin (d + 1) → ℝ := fun i => (v i : ℝ)
  let rQ : Fin (d + 1) → ℝ := fun i => Real.sqrt (q i)
  have hrQ_pos : ∀ i, 0 < rQ i := fun i => Real.sqrt_pos.mpr (hq_pos i)
  have hrQ_sq : ∀ i, (rQ i) ^ 2 = q i := fun i => Real.sq_sqrt (le_of_lt (hq_pos i))
  let s : Fin (d + 1) → ℝ := fun i => (rQ i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i => inv_pos.mpr (hrQ_pos i)
  have hs_sq : ∀ i, (s i) ^ 2 = (q i)⁻¹ := fun i => by dsimp only [s]; rw [inv_pow, hrQ_sq i]
  have hrQ_mul_s : ∀ i, rQ i * s i = 1 := fun i => mul_inv_cancel₀ (ne_of_gt (hrQ_pos i))
  let vS : Fin (d + 1) → ℝ := fun i => s i * vR i
  have hvS_ne : vS ≠ 0 := by
    intro h0; have h0' : vS 0 = 0 := congrFun h0 0
    have hposR : (0 : ℝ) < vS 0 := mul_pos (hs_pos 0) (Nat.cast_pos.mpr (hv_pos 0)); linarith
  have hvS_norm_pos : 0 < normSq vS := normSq_pos hvS_ne
  have hvS_norm_eq : normSq vS = ∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i := by
    unfold normSq dotVec
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [vS, vR]
    have h1 : (s i * (v i : ℝ)) * (s i * (v i : ℝ)) = (s i) ^ 2 * (v i : ℝ) ^ 2 := by ring
    rw [h1, hs_sq i, div_eq_inv_mul]
  let p : Fin (d + 1) → ℝ := fun i => 1 - ((v i : ℝ) ^ 2 / q i) / normSq vS
  have hp_pos : ∀ i : Fin (d + 1), 0 < p i := by
    intro i
    have hother : ∃ j : Fin (d + 1), j ≠ i := by
      by_cases hi : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨j, hji⟩ := hother
    have hsub : ({i, j} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun k => (v k : ℝ) ^ 2 / q k)
      (fun k _ _ => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos k)))
    rw [Finset.sum_pair hji.symm, ← hvS_norm_eq] at hge
    have hj_pos : 0 < (v j : ℝ) ^ 2 / q j := div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (hv_pos j))) (hq_pos j)
    have hlt : (v i : ℝ) ^ 2 / q i < normSq vS := by linarith
    dsimp only [p]; rw [sub_pos, div_lt_one hvS_norm_pos]; exact hlt
  have hp_eq_vS : ∀ i : Fin (d + 1), p i = 1 - (vS i) ^ 2 / normSq vS := fun i => by
    dsimp only [p, vS, vR]
    have h1 : (s i * (v i : ℝ)) ^ 2 = (v i : ℝ) ^ 2 / q i := by
      rw [mul_pow, hs_sq i, div_eq_inv_mul]
    rw [h1]
  have hvZ_prim : Finset.univ.gcd (fun i : Fin (d + 1) => (vZ i).natAbs) = 1 := by
    simpa [vZ, speedGcd] using hprim
  obtain ⟨W, hW_det, hW_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos d) vZ hvZ_prim
  let projVS : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun u => u - (dotVec u vS / normSq vS) • vS
  have hprojVS_orth : ∀ u, dotVec (projVS u) vS = 0 := fun u => by
    dsimp only [projVS]; rw [dotVec_sub_left, dotVec_smul_left]
    change dotVec u vS - dotVec u vS / normSq vS * normSq vS = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hvS_norm_pos), sub_self]
  let zR : Fin d → Fin (d + 1) → ℝ := fun j i => (W i j.succ : ℝ)
  let zS : Fin d → Fin (d + 1) → ℝ := fun j i => s i * zR j i
  let e : Fin d → Fin (d + 1) → ℝ := fun j => projVS (zS j)
  let WR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * W.map Int.cast
  have hWR_det_ne : WR.det ≠ 0 := by
    dsimp only [WR]; rw [Matrix.det_mul, Matrix.det_diagonal]
    have hmap : (W.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (W.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap]
    refine mul_ne_zero (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i)) ?_
    intro h0; have hW0 : W.det = 0 := Int.cast_eq_zero.mp h0; rw [hW0, abs_zero] at hW_det; omega
  have hWR_col_li : LinearIndependent ℝ (fun j i => WR i j) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hWR_det_ne
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let c0 : ℝ := -(∑ j : Fin d, c j * (dotVec (zS j) vS / normSq vS))
    let cfull : Fin (d + 1) → ℝ := Fin.cons c0 c
    have hlin : ∑ j : Fin (d + 1), cfull j • (fun i => WR i j) = 0 := by
      rw [Fin.sum_univ_succ]
      have hcol0_eq : (fun i => WR i 0) = vS := by
        funext i; dsimp only [WR, vS, vR]; rw [Matrix.diagonal_mul]
        change s i * (W i ⟨0, Nat.succ_pos d⟩ : ℝ) = s i * (v i : ℝ)
        rw [hW_col0 i]; simp [vZ]
      have hcolS_eq : ∀ j : Fin d, (fun i => WR i j.succ) = zS j := fun j => by
        funext i; dsimp only [WR, zS, zR]; rw [Matrix.diagonal_mul]; rfl
      simp only [cfull, Fin.cons_zero, Fin.cons_succ]; rw [hcol0_eq]
      have hsumS : (∑ j : Fin d, c j • (fun i => WR i j.succ)) = ∑ j : Fin d, c j • zS j :=
        Finset.sum_congr rfl fun j _ => by rw [hcolS_eq j]
      rw [hsumS]
      have h1 : (∑ j : Fin d, c j • e j) = (∑ j : Fin d, c j • zS j) + c0 • vS := by
        dsimp only [e, projVS, c0]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul, neg_smul]; abel
      rw [add_comm (c0 • vS), ← h1]; exact hc
    intro j; simpa [cfull] using Fintype.linearIndependent_iff.mp hWR_col_li cfull hlin j.succ
  obtain ⟨T, hT_det, hT_hkz⟩ := exists_hkz_basis_full e he_li
  let b : Fin d → Fin (d + 1) → ℝ := fun j => ∑ k : Fin d, (T k j : ℝ) • e k
  have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he_li hT_det
  let e_idx : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finOneSumEquiv d
  let T_block : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T)
  let Zmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := W * T_block
  have hT_block_det : T_block.det = T.det := by
    dsimp only [T_block]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hZmat_det : |Zmat.det| = 1 := by
    dsimp only [Zmat]; rw [Matrix.det_mul, abs_mul, hW_det, hT_block_det, hT_det, mul_one]
  let Zcol : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => (Zmat i j : ℝ)
  let ZcolS : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => s i * Zcol j i
  have hZmat_col0 : ∀ i, Zmat i 0 = (v i : ℤ) := by
    intro i; dsimp only [Zmat]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h00 : T_block 0 0 = 1 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have : e_idx.symm 0 = Sum.inl 0 := rfl; rw [this]; simp
    have hs0 : ∀ k : Fin d, T_block k.succ 0 = 0 := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm 0 = Sum.inl 0 := rfl; rw [h1, h2]; simp
    have hW0 : W i 0 = vZ i := hW_col0 i; simp [h00, hs0, hW0, vZ]
  have hZcol0 : Zcol 0 = vR := by funext i; dsimp only [Zcol, vR]; rw [hZmat_col0 i]; simp
  have hZcolS0 : ZcolS 0 = vS := by funext i; dsimp only [ZcolS, vS]; rw [hZcol0]
  have hZcol_succ : ∀ j : Fin d, Zcol j.succ = ∑ k : Fin d, (T k j : ℝ) • zR k := by
    intro j; funext i; dsimp only [Zcol, Zmat]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0j : T_block 0 j.succ = 0 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl; rw [h1, h2]; simp
    have hkj : ∀ k : Fin d, T_block k.succ j.succ = T k j := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl; rw [h1, h2]; simp
    simp only [h0j, mul_zero, zero_add, hkj, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, zR]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hZcolS_succ : ∀ j : Fin d, ZcolS j.succ = ∑ k : Fin d, (T k j : ℝ) • zS k := by
    intro j; funext i; dsimp only [ZcolS, zS]; rw [hZcol_succ j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hZ_decomp : ∀ j : Fin d, ∃ α : ℝ, ZcolS j.succ = b j + α • ZcolS 0 := by
    intro j; refine ⟨∑ k : Fin d, (T k j : ℝ) * (dotVec (zS k) vS / normSq vS), ?_⟩
    rw [hZcolS_succ j, hZcolS0]; dsimp only [b, e, projVS]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]; abel
  have hb_orth0 : ∀ j : Fin d, dotVec (b j) (ZcolS 0) = 0 := by
    intro j; rw [hZcolS0]; dsimp only [b, e]; rw [dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, hprojVS_orth _, mul_zero]
  have hgs_orth_vS : ∀ j : Fin d, dotVec (gramSchmidt b j) vS = 0 := by
    intro j; obtain ⟨μ, _, _, hgs⟩ := gramSchmidt_mem_span b j
    rw [hgs, dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, ← hZcolS0, hb_orth0 k, mul_zero]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * Zmat.map Int.cast
  have hM_col : (fun j i => M i j) = ZcolS := by
    funext j i; dsimp only [M, ZcolS, Zcol]; rw [Matrix.diagonal_mul]; rfl
  have hM_det_sq : (M.det) ^ 2 = ∏ i : Fin (d + 1), (q i)⁻¹ := by
    dsimp only [M]; rw [Matrix.det_mul, Matrix.det_diagonal, mul_pow]
    have hmap : (Zmat.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (Zmat.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det Zmat).symm
    rw [hmap, mul_comm, ← sq_abs (Zmat.det : ℝ)]
    have habs : |(Zmat.det : ℝ)| = 1 := by exact_mod_cast hZmat_det
    rw [habs, one_pow, one_mul, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => hs_sq i
  have hZcolS_li : LinearIndependent ℝ ZcolS := by
    rw [← hM_col]; apply Matrix.linearIndependent_cols_of_det_ne_zero (A := M)
    intro h0; rw [h0, zero_pow (by norm_num)] at hM_det_sq
    have hpos : 0 < ∏ i : Fin (d + 1), (q i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hq_pos i)
    linarith
  let t : Fin d → ℝ := fun j => normSq (gramSchmidt b j)
  have ht_pos : ∀ j : Fin d, 0 < t j := gramSchmidt_normSq_pos hb_li
  have ht_ratio : ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩ := by
    intro j hj; obtain ⟨r, hr_abs, hr_hkz⟩ := hT_hkz j hj
    exact lovasz_of_hkz_step (le_of_lt (ht_pos j)) hr_abs hr_hkz
  have ht_cap : t ⟨d - 1, by omega⟩ ≤ (1 / 3 : ℝ) :=
    dual_last_gs_le_one_third (by omega) hv_pos hv_inj hq_ge1 hZmat_det hZmat_col0
      (fun j => by simpa [ZcolS, s, rQ, vR, hZcolS0] using hZ_decomp j)
      (fun j => by simpa [ZcolS, s, rQ, vR, hZcolS0] using hb_orth0 j)
      (by simpa [ZcolS, s, rQ] using hZcolS_li)
  have hgs_Z_succ := gramSchmidt_cons_orthog hZcolS_li b hZ_decomp hb_orth0
  have hdet_id : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin d, t j) = 1 := by
    have h1 : (M.det) ^ 2 = ∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j) := by
      have h := gramSchmidt_det_sq M (by rw [hM_col]; exact hZcolS_li); simpa [hM_col] using h
    rw [hM_det_sq] at h1
    have h2 : (∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j)) =
        (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * ∏ j : Fin d, t j := by
      rw [Fin.prod_univ_succ, gramSchmidt_zero, hZcolS0, hvS_norm_eq]
      congr 1; refine Finset.prod_congr rfl fun j _ => by rw [hgs_Z_succ j]
    have hprod_inv : (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ne_of_gt (hq_pos i))
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)
        = (∏ i : Fin (d + 1), q i) * ((∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)) := by ring
      _ = (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) := by rw [← h2, ← h1]
      _ = 1 := hprod_inv
  -- Universal separation witness at each prefix `r : Fin d`:
  -- produces `a : Fin (r.1 + 1) → ℝ` such that ANY shift `kZ` gives BOTH:
  --   (a) Euclidean `flagB (d+1) (r+1) < 4 * normSq evecS`
  --   (b) `L₄` `(flagB (d+1) (r+1))² < 16 * ∑_i (M4 / p_i) (evecS_i)⁴`!
  have hsep : ∀ r : Fin d, ∃ a : Fin (r.1 + 1) → ℝ,
      ∀ kZ : Fin (r.1 + 1) → ℤ,
        let evecS := ∑ l : Fin (r.1 + 1), (a l - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
        (flagB (d + 1) (r.1 + 1) : ℝ) < 4 * normSq evecS ∧
        (flagB (d + 1) (r.1 + 1) : ℝ) ^ 2 < 16 * ∑ i : Fin (d + 1), (M4 / p i) * (evecS i) ^ 4 := by
    intro r
    let qdim : ℕ := r.1 + 2
    have hq_le : qdim ≤ d + 1 := by omega
    let colQ : Fin qdim → Fin (d + 1) → ℚ := fun m i => (Zmat i ⟨m.1, by omega⟩ : ℚ)
    let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Zmat.map Int.cast
    have hMQ_det_ne : MQ.det ≠ 0 := by
      have hmap : MQ.det = (Zmat.det : ℚ) := ((Int.castRingHom ℚ).map_det Zmat).symm
      rw [hmap]; intro h0
      have hZ0 : Zmat.det = 0 := Int.cast_eq_zero.mp h0
      rw [hZ0, abs_zero] at hZmat_det; omega
    have hcolQ_li : LinearIndependent ℚ colQ := by
      have hfull := Matrix.linearIndependent_cols_of_det_ne_zero hMQ_det_ne
      let emb : Fin qdim ↪ Fin (d + 1) := ⟨fun m => ⟨m.1, by omega⟩, fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      exact hfull.comp emb emb.injective
    let Vr : Submodule ℚ (Fin (d + 1) → ℚ) := Submodule.span ℚ (Set.range colQ)
    have hVr_dim : Module.finrank ℚ Vr = qdim := by
      rw [finrank_span_eq_card hcolQ_li, Fintype.card_fin]
    have hVr_novan : ∀ i : Fin (d + 1), ∃ y ∈ Vr, y i ≠ 0 := by
      intro i; refine ⟨colQ 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
      have h0 : colQ 0 i = (v i : ℚ) := by
        dsimp only [colQ]; change (Zmat i 0 : ℚ) = (v i : ℚ); rw [hZmat_col0 i]; simp
      rw [h0]; exact Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos i))
    have hprev_r : ∀ m ≤ (d + 1) + 1 - qdim, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) :=
      fun m hm => hprev m (by omega)
    obtain ⟨k, c, yQ, hyQ_mem, hyQ_dist⟩ :=
      exists_separated_on_rational_subspace (by omega) hq_le hprev_r Vr hVr_dim hVr_novan
    have hrep : ∀ j : Fin k, ∃ coeff : Fin qdim → ℚ, yQ j = ∑ m : Fin qdim, coeff m • colQ m := by
      intro j; obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hyQ_mem j)
      refine ⟨fun m => f m, ?_⟩
      rw [← hf]; exact Finsupp.sum_fintype f (fun m a => a • colQ m) (fun m => zero_smul ℚ (colQ m))
    let coeffQ : Fin k → Fin qdim → ℚ := fun j => Classical.choose (hrep j)
    have hcoeffQ_eq : ∀ j : Fin k, yQ j = ∑ m : Fin qdim, coeffQ j m • colQ m :=
      fun j => Classical.choose_spec (hrep j)
    let a : Fin qdim → ℝ := fun m => ∑ j : Fin k, c j * (coeffQ j m : ℝ)
    have hs_eq : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        a 0 * vR i + ∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i := by
      intro i
      have h1 : (∑ j : Fin k, c j * (yQ j i : ℝ)) = ∑ m : Fin qdim, a m * (colQ m i : ℝ) := by
        have hterm : ∀ j : Fin k, c j * (yQ j i : ℝ) =
            ∑ m : Fin qdim, (c j * (coeffQ j m : ℝ)) * (colQ m i : ℝ) := by
          intro j; rw [hcoeffQ_eq j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
      rw [h1]
      change (∑ m : Fin ((r.1 + 1) + 1), a m * (colQ m i : ℝ)) = _
      rw [Fin.sum_univ_succ]
      have hcol0 : (colQ 0 i : ℝ) = vR i := by
        have h0 : Zcol 0 i = vR i := congrFun hZcol0 i; simpa [colQ, Zcol] using h0
      rw [hcol0]; congr 1
    let α : Fin d → ℝ := fun l => Classical.choose (hZ_decomp l)
    have hα_eq : ∀ l : Fin d, ZcolS l.succ = b l + α l • vS := fun l => by
      rw [← hZcolS0]; exact Classical.choose_spec (hZ_decomp l)
    have hZ_unscaled : ∀ l : Fin d, ∀ i : Fin (d + 1),
        Zcol l.succ i = rQ i * b l i + α l * vR i := by
      intro l i
      have h1 := congrFun (hα_eq l) i
      dsimp only [ZcolS, vS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg (fun x => rQ i * x) h1
      have hL : rQ i * (s i * Zcol l.succ i) = Zcol l.succ i := by
        rw [← mul_assoc, hrQ_mul_s i, one_mul]
      have hR : rQ i * (b l i + α l * (s i * vR i)) = rQ i * b l i + α l * vR i := by
        calc rQ i * (b l i + α l * (s i * vR i))
            = rQ i * b l i + α l * ((rQ i * s i) * vR i) := by ring
          _ = rQ i * b l i + α l * vR i := by rw [hrQ_mul_s i, one_mul]
      linarith
    -- Helper: for ANY `kZ` and ANY shift `cshift`, `∃ i₀, gap < |rQ i₀ * evecS i₀ + cshift * vR i₀|`!
    let gap : ℝ := ((r.1 + 1 : ℕ) : ℝ) /
      ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ)))
    have hgap_pos : 0 < gap := by
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
        have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      dsimp only [gap]; positivity
    have hflagB_eq : (flagB (d + 1) (r.1 + 1) : ℝ) = (2 * gap) ^ 2 :=
      flagB_eq_two_mul_gap (d + 1) (r.1 + 1)
    have hgap_any_shift : ∀ (kZ : Fin (r.1 + 1) → ℤ) (cshift : ℝ),
        ∃ i₀ : Fin (d + 1),
          gap < |rQ i₀ * (∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩) i₀ +
            cshift * vR i₀| := by
      intro kZ cshift
      let evecS : Fin (d + 1) → ℝ := ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
      let evec : Fin (d + 1) → ℝ := fun i => rQ i * evecS i
      let τ₀ : ℝ := a 0 + ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩
      let τ : ℝ := τ₀ - cshift
      let mZ : Fin (d + 1) → ℤ := fun i => ∑ l : Fin (r.1 + 1), kZ l * Zmat i ⟨l.1 + 1, by omega⟩
      have hsplit_s : ∀ i : Fin (d + 1),
          (∑ j : Fin k, c j * (yQ j i : ℝ)) =
          (mZ i : ℝ) + ((v i : ℝ) * τ + (evec i + cshift * vR i)) := by
        intro i; rw [hs_eq i]
        have hmZ_cast : (mZ i : ℝ) = ∑ l : Fin (r.1 + 1), (kZ l : ℝ) * Zcol ⟨l.1 + 1, by omega⟩ i := by
          dsimp only [mZ, Zcol]; push_cast; rfl
        have hdiff_sum : (∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i) -
            (mZ i : ℝ) =
            evec i + (∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩) * vR i := by
          rw [hmZ_cast, ← Finset.sum_sub_distrib, Finset.sum_mul]
          dsimp only [evec, evecS]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hZl : Zcol ⟨l.1 + 1, by omega⟩ i =
              rQ i * b ⟨l.1, by omega⟩ i + α ⟨l.1, by omega⟩ * vR i := by
            simpa [Fin.succ] using hZ_unscaled ⟨l.1, by omega⟩ i
          rw [hZl]; ring
        dsimp only [τ, τ₀, vR] at hdiff_sum ⊢; linarith
      obtain ⟨i₀, hi₀_lt⟩ := hce_all τ
      have hdist_s : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
          distToInt (∑ j : Fin k, c j * (yQ j i₀ : ℝ)) := hyQ_dist i₀
      rw [hsplit_s i₀, distToInt_intCast_add] at hdist_s
      have htri : distToInt ((v i₀ : ℝ) * τ + (evec i₀ + cshift * vR i₀)) ≤
          distToInt ((v i₀ : ℝ) * τ) + |evec i₀ + cshift * vR i₀| :=
        le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
      have hlhs_eq : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
          (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) = gap := by
        have hsub_nat : (d + 1) + 2 - qdim = (d + 1 + 1) - (r.1 + 1) := by dsimp only [qdim]; omega
        rw [hsub_nat]
        have hcast_sub : (((d + 1 + 1) - (r.1 + 1) : ℕ) : ℝ) =
            (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast_sub]
        have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
        have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
          have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
          push_cast at this ⊢; linarith
        dsimp only [gap]; field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]; ring
      exact ⟨i₀, by dsimp only [evec, evecS] at htri; linarith⟩
    refine ⟨fun l => a l.succ, fun kZ => ?_⟩
    dsimp only
    let evecS : Fin (d + 1) → ℝ := ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
    let evec : Fin (d + 1) → ℝ := fun i => rQ i * evecS i
    constructor
    · -- Euclidean bound
      have hevec_wsq : (∑ i : Fin (d + 1), (evec i) ^ 2 / q i) = normSq evecS := by
        unfold normSq dotVec
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [evec]; rw [mul_pow, hrQ_sq i, mul_div_cancel_left₀ _ (ne_of_gt (hq_pos i)), sq]
      obtain ⟨cshift, hcshift⟩ := exists_shift_abs_le_of_weighted_normSq (Nat.succ_pos d)
        (v := vR) (q := q) (e := evec) (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hpw
      obtain ⟨i₀, hi₀⟩ := hgap_any_shift kZ cshift
      have hb0 := hcshift i₀; rw [hevec_wsq] at hb0
      have hlt_sqrt : gap < Real.sqrt (normSq evecS) := lt_of_lt_of_le hi₀ hb0
      have h4sq : (2 * Real.sqrt (normSq evecS)) ^ 2 = 4 * normSq evecS := by
        rw [mul_pow, Real.sq_sqrt (normSq_nonneg _)]; norm_num
      rw [hflagB_eq, ← h4sq]; nlinarith [Real.sqrt_nonneg (normSq evecS)]
    · -- `Q`-weighted `L₄` bound!
      have hpair4' : ∀ i j : Fin (d + 1), i ≠ j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          (vR i * Real.sqrt (q j) * x + vR j * Real.sqrt (q i) * y) ^ 4 ≤
            M4 * (vR i + vR j) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i) := by
        intro i j hij x y hx hy
        simpa [vR, p, hvS_norm_eq] using hpair4 i j hij x y hx hy
      obtain ⟨cshift, hcshift⟩ := exists_shift_pow4_le_weighted_l4 (Nat.succ_pos d)
        (v := vR) (q := q) (p := p) (eS := evecS)
        (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hp_pos hM4 hpair4'
      obtain ⟨i₀, hi₀⟩ := hgap_any_shift kZ cshift
      have hpow4 : gap ^ 4 < |rQ i₀ * evecS i₀ + cshift * vR i₀| ^ 4 :=
        pow_lt_pow_left₀ hi₀ (le_of_lt hgap_pos) (by norm_num : 4 ≠ 0)
      have hlt_sum : gap ^ 4 < ∑ i : Fin (d + 1), (M4 / p i) * (evecS i) ^ 4 :=
        lt_of_lt_of_le hpow4 (hcshift i₀)
      rw [hflagB_eq]
      have h16g : ((2 * gap) ^ 2) ^ 2 = 16 * gap ^ 4 := by ring
      rw [h16g]; linarith
  -- Assemble all 8 properties of `t`!
  refine ⟨t, hdet_id, ht_pos, ht_ratio, ht_cap, ?_, ?_, ?_, ?_⟩
  · -- (5) Euclidean prefix
    intro r
    obtain ⟨a, ha⟩ := hsep r
    obtain ⟨kZ, θ, hθ_le, hbabai⟩ := babai_round b (r.1 + 1) (by omega) a
    have hlt := (ha kZ).1
    have hnorm : normSq (∑ l : Fin (r.1 + 1), (a l - (kZ l : ℝ)) • b ⟨l.1, by omega⟩) ≤
        (1 / 4 : ℝ) * prefSum t r.1 := by
      rw [hbabai, normSq_sum_orthog]
      · have h1 : (∑ l : Fin (r.1 + 1), normSq (θ l • gramSchmidt b ⟨l.1, by omega⟩)) ≤
            ∑ l : Fin (r.1 + 1), (1 / 4 : ℝ) * t ⟨l.1, by omega⟩ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [normSq_smul]
          have hsq : (θ l) ^ 2 ≤ 1 / 4 := by
            have h := sq_le_sq' (by linarith [abs_nonneg (θ l), hθ_le l]) (hθ_le l)
            rw [sq_abs] at h; linarith
          exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
        rw [← Finset.mul_sum] at h1
        have hpref_t : ∑ l : Fin (r.1 + 1), t ⟨l.1, by omega⟩ = prefSum t r.1 := by
          unfold prefSum; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (l : Fin (r.1 + 1)) _ => (⟨l.1, by omega⟩ : Fin d))
            (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rwa [hpref_t] at h1
      · intro i _ j _ hij
        rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb_li (by
          intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)), mul_zero, mul_zero]
    linarith
  · -- (6) Unconditional 2D HKZ Voronoi prefix for every `r ≥ 1`
    intro r hr1
    obtain ⟨a, ha⟩ := hsep r
    have hhkz_r : ∃ m : ℤ,
        |gsCoeff b ⟨r.1, r.2⟩ ⟨r.1 - 1, by omega⟩ - (m : ℝ)| ≤ 1 / 2 ∧
        normSq (gramSchmidt b ⟨r.1 - 1, by omega⟩) ≤
          normSq (gramSchmidt b ⟨r.1, r.2⟩) +
            (gsCoeff b ⟨r.1, r.2⟩ ⟨r.1 - 1, by omega⟩ - (m : ℝ)) ^ 2 *
              normSq (gramSchmidt b ⟨r.1 - 1, by omega⟩) := by
      have h := hT_hkz ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨(⟨r.1 - 1, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) = ⟨r.1, r.2⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [b, hidx1] using h
    obtain ⟨kZ, hkZ⟩ := babai_voronoi2_round hb_li r.1 hr1 r.2 hhkz_r a
    have hlt := (ha kZ).1
    have hr_eq : (⟨r.1, r.2⟩ : Fin d) = r := Fin.eta r r.2
    rw [hr_eq] at hkZ
    dsimp only [t]; linarith
  · -- (7) Standard `L₄` water-filling certificate at every `r`
    intro r lam mu hlam hdual
    obtain ⟨a, ha⟩ := hsep r
    let A : Fin (d + 1) → ℝ := fun i => M4 / p i
    have hA : ∀ i, 0 ≤ A i := fun i => div_nonneg (le_of_lt hM4) (le_of_lt (hp_pos i))
    obtain ⟨kZ, hkZ⟩ := exists_int_shift_l4_std b A hA r.1 r.2 a
    have hlt := (ha kZ).2
    -- Apply `phi4_waterfilling_bound` to `u_{k, i} = (gramSchmidt b k i)²` (`k : Fin (r.1 + 1)`)!
    let Bw : Fin (r.1 + 1) → ℝ := fun k => if k.1 = r.1 then (23 / 10 : ℝ) else (1101 / 1250 : ℝ)
    let tw : Fin (r.1 + 1) → ℝ := fun k => t ⟨k.1, by omega⟩
    let uw : Fin (r.1 + 1) → Fin (d + 1) → ℝ := fun k i => (gramSchmidt b ⟨k.1, by omega⟩ i) ^ 2
    have hBw_pos : ∀ k, 0 < Bw k := fun k => by dsimp only [Bw]; split_ifs <;> norm_num
    have htw_pos : ∀ k, 0 < tw k := fun k => ht_pos _
    have huw_nn : ∀ k i, 0 ≤ uw k i := fun k i => sq_nonneg _
    have hcol : ∀ k, ∑ i : Fin (d + 1), uw k i ≤ tw k := fun k => by
      have heq : ∑ i : Fin (d + 1), uw k i = tw k := by
        dsimp only [uw, tw, t, normSq, dotVec]
        refine Finset.sum_congr rfl fun i _ => sq _
      exact le_of_eq heq
    have hrow : ∀ i, ∑ k : Fin (r.1 + 1), uw k i / tw k ≤ p i := fun i => by
      rw [hp_eq_vS i]
      exact bessel_orth_vS hvS_norm_pos
        (u := fun k : Fin (r.1 + 1) => gramSchmidt b ⟨k.1, by omega⟩)
        (fun k => ht_pos _)
        (fun k => hgs_orth_vS _)
        (fun k₁ k₂ hne => gramSchmidt_orthog hb_li (by
          intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h))) i
    have hdual' : ∑ k : Fin (r.1 + 1), (max 0 (mu - lam / tw k)) ^ 2 / (4 * Bw k) ≤ mu - (33 / 10 : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (max 0 (mu - lam / tw (Fin.last r.1))) ^ 2 / (4 * Bw (Fin.last r.1)) =
          (max 0 (mu - lam / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) := by
        simp [tw, Bw, Fin.last]
      have hcast : (∑ k : Fin r.1, (max 0 (mu - lam / tw k.castSucc)) ^ 2 / (4 * Bw k.castSucc)) =
          ∑ k : Fin r.1, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : k.1 ≠ r.1 := by omega
        simp [tw, Bw, hne]
      rw [hlast, hcast, add_comm]; exact hdual
    have hwf := phi4_waterfilling_bound (Ac := 33 / 10) hlam hBw_pos htw_pos hp_pos huw_nn hcol hrow hdual'
    have hsum_t : ∑ k : Fin (r.1 + 1), tw k = prefSum t r.1 := by
      unfold prefSum; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (l : Fin (r.1 + 1)) _ => (⟨l.1, by omega⟩ : Fin d))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hrhs_eq :
        (∑ i : Fin (d + 1), A i *
          ((33 / 10 : ℝ) * (∑ j : Fin (r.1 + 1), (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) ^ 2 -
            (23 / 10 : ℝ) * (gramSchmidt b ⟨r.1, r.2⟩ i) ^ 4 -
            (1101 / 1250 : ℝ) * (∑ j : Fin r.1, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4))) =
        M4 * ∑ i : Fin (d + 1), (1 / p i) *
          ((33 / 10 : ℝ) * (∑ k : Fin (r.1 + 1), uw k i) ^ 2 - ∑ k : Fin (r.1 + 1), Bw k * (uw k i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hBsum : (∑ k : Fin (r.1 + 1), Bw k * (uw k i) ^ 2) =
          (23 / 10 : ℝ) * (gramSchmidt b ⟨r.1, r.2⟩ i) ^ 4 +
            (1101 / 1250 : ℝ) * ∑ j : Fin r.1, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4 := by
        rw [Fin.sum_univ_castSucc, add_comm]
        congr 1
        · simp [Bw, uw, Fin.last]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : j.1 ≠ r.1 := by omega
          simp [Bw, uw, hne]; ring
      rw [hBsum]; dsimp only [A, uw]; ring
    rw [hrhs_eq] at hkZ
    rw [hsum_t] at hwf
    have hM4_wf := mul_le_mul_of_nonneg_left hwf (le_of_lt hM4)
    have hmul_assoc : M4 * (lam * prefSum t r.1) = M4 * prefSum t r.1 * lam := by ring
    linarith
  · -- (8) 2D-Voronoi `L₄` water-filling certificate when `1 ≤ r` and `t_r ≤ t_{r-1}`
    intro r hr1 hle lam mu hlam V2 Eprev hdual
    have hlov_r : (3 / 4 : ℝ) * t ⟨r.1 - 1, by omega⟩ ≤ t r := by
      have h := ht_ratio ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨(⟨r.1 - 1, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) = r :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    have hV2_pos : 0 < V2 := by
      have := ht_pos ⟨r.1 - 1, by omega⟩; dsimp only [V2]; linarith
    obtain ⟨a, ha⟩ := hsep r
    let A : Fin (d + 1) → ℝ := fun i => M4 / p i
    have hA : ∀ i, 0 ≤ A i := fun i => div_nonneg (le_of_lt hM4) (le_of_lt (hp_pos i))
    have hhkz_r : ∃ m : ℤ,
        |gsCoeff b ⟨r.1, r.2⟩ ⟨r.1 - 1, by omega⟩ - (m : ℝ)| ≤ 1 / 2 ∧
        normSq (gramSchmidt b ⟨r.1 - 1, by omega⟩) ≤
          normSq (gramSchmidt b ⟨r.1, r.2⟩) +
            (gsCoeff b ⟨r.1, r.2⟩ ⟨r.1 - 1, by omega⟩ - (m : ℝ)) ^ 2 *
              normSq (gramSchmidt b ⟨r.1 - 1, by omega⟩) := by
      have h := hT_hkz ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨(⟨r.1 - 1, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) = ⟨r.1, r.2⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [b, hidx1] using h
    obtain ⟨kZ, w, ⟨αw, βw, hw_span⟩, hw_4norm, hkZ⟩ :=
      exists_int_shift_l4_voronoi2 hb_li A hA r.1 hr1 r.2 hle hhkz_r a
    have hw_4norm_V2 : 4 * normSq w ≤ V2 := by
      have hr_eq : (⟨r.1, r.2⟩ : Fin d) = r := Fin.eta r r.2
      dsimp only [V2, t]; rwa [hr_eq] at hw_4norm
    have hlt := (ha kZ).2
    -- Apply `phi4_waterfilling_bound` on `m = (r.1 - 1) + 1` slots: `0..r-2` + top slot `(4 w², V2)`!
    let m0 : ℕ := r.1 - 1
    let Bw : Fin (m0 + 1) → ℝ := fun k => if k.1 = m0 then (23 / 10 : ℝ) else (1101 / 1250 : ℝ)
    let tw : Fin (m0 + 1) → ℝ := fun k => if h : k.1 < m0 then t ⟨k.1, by omega⟩ else V2
    let uw : Fin (m0 + 1) → Fin (d + 1) → ℝ := fun k i =>
      if h : k.1 < m0 then (gramSchmidt b ⟨k.1, by omega⟩ i) ^ 2 else 4 * (w i) ^ 2
    have hBw_pos : ∀ k, 0 < Bw k := fun k => by dsimp only [Bw]; split_ifs <;> norm_num
    have htw_pos : ∀ k, 0 < tw k := fun k => by dsimp only [tw]; split_ifs; exact ht_pos _; exact hV2_pos
    have huw_nn : ∀ k i, 0 ≤ uw k i := fun k i => by dsimp only [uw]; split_ifs <;> positivity
    have hcol : ∀ k, ∑ i : Fin (d + 1), uw k i ≤ tw k := fun k => by
      dsimp only [uw, tw]
      split_ifs with hk
      · have heq : ∑ i : Fin (d + 1), (gramSchmidt b ⟨k.1, by omega⟩ i) ^ 2 = t ⟨k.1, by omega⟩ := by
          dsimp only [t, normSq, dotVec]; refine Finset.sum_congr rfl fun i _ => sq _
        exact le_of_eq heq
      · have heq : ∑ i : Fin (d + 1), 4 * (w i) ^ 2 = 4 * normSq w := by
          rw [← Finset.mul_sum]; unfold normSq dotVec; congr 1
          refine Finset.sum_congr rfl fun i _ => sq _
        rw [heq]; exact hw_4norm_V2
    have hrow : ∀ i, ∑ k : Fin (m0 + 1), uw k i / tw k ≤ p i := by
      intro i
      rw [hp_eq_vS i, Fin.sum_univ_castSucc]
      have hcast : (∑ k : Fin m0, uw k.castSucc i / tw k.castSucc) =
          ∑ k : Fin m0, (gramSchmidt b ⟨k.1, by omega⟩ i) ^ 2 / normSq (gramSchmidt b ⟨k.1, by omega⟩) :=
        Finset.sum_congr rfl fun k _ => by simp [uw, tw, t, k.2]
      have hlast : uw (Fin.last m0) i / tw (Fin.last m0) = 4 * (w i) ^ 2 / V2 := by
        simp [uw, tw, Fin.last]
      rw [hcast, hlast]
      by_cases hw0 : normSq w = 0
      · have hwi0 : w i = 0 := congrFun (normSq_eq_zero.mp hw0) i
        rw [hwi0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_div, add_zero]
        exact bessel_orth_vS hvS_norm_pos
          (u := fun k : Fin m0 => gramSchmidt b ⟨k.1, by omega⟩)
          (fun k => ht_pos _)
          (fun k => hgs_orth_vS _)
          (fun k₁ k₂ hne => gramSchmidt_orthog hb_li (by
            intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h))) i
      · have hw_pos : 0 < normSq w := lt_of_le_of_ne (normSq_nonneg w) (Ne.symm hw0)
        have htop_le : 4 * (w i) ^ 2 / V2 ≤ (w i) ^ 2 / normSq w := by
          rw [div_le_div_iff₀ hV2_pos hw_pos]
          nlinarith [sq_nonneg (w i), hw_4norm_V2]
        have hw_orth_vS : dotVec w vS = 0 := by
          rw [hw_span, dotVec_add_left, dotVec_smul_left, dotVec_smul_left,
            hgs_orth_vS _, hgs_orth_vS _, mul_zero, mul_zero, add_zero]
        have hw_orth_gs : ∀ k : Fin m0, dotVec (gramSchmidt b ⟨k.1, by omega⟩) w = 0 := fun k => by
          rw [hw_span, dotVec_add_right, dotVec_smul_right, dotVec_smul_right,
            gramSchmidt_orthog hb_li (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            gramSchmidt_orthog hb_li (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            mul_zero, mul_zero, add_zero]
        let u_all : Fin (m0 + 1) → Fin (d + 1) → ℝ := fun k =>
          if h : k.1 < m0 then gramSchmidt b ⟨k.1, by omega⟩ else w
        have hbess := bessel_orth_vS hvS_norm_pos (u := u_all)
          (fun k => by dsimp only [u_all]; split_ifs; exact ht_pos _; exact hw_pos)
          (fun k => by dsimp only [u_all]; split_ifs; exact hgs_orth_vS _; exact hw_orth_vS)
          (fun k₁ k₂ hne => by
            dsimp only [u_all]
            by_cases h1 : k₁.1 < m0 <;> by_cases h2 : k₂.1 < m0 <;> simp only [h1, h2, ↓reduceDIte]
            · exact gramSchmidt_orthog hb_li (by
                intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h))
            · exact hw_orth_gs ⟨k₁.1, h1⟩
            · rw [dotVec_comm]; exact hw_orth_gs ⟨k₂.1, h2⟩
            · exfalso; apply hne; exact Fin.ext (by omega)) i
        rw [Fin.sum_univ_castSucc] at hbess
        have hc1 : (∑ k : Fin m0, (u_all k.castSucc i) ^ 2 / normSq (u_all k.castSucc)) =
            ∑ k : Fin m0, (gramSchmidt b ⟨k.1, by omega⟩ i) ^ 2 / normSq (gramSchmidt b ⟨k.1, by omega⟩) :=
          Finset.sum_congr rfl fun k _ => by simp [u_all, k.2]
        have hl1 : (u_all (Fin.last m0) i) ^ 2 / normSq (u_all (Fin.last m0)) = (w i) ^ 2 / normSq w := by
          simp [u_all, Fin.last]
        rw [hc1, hl1] at hbess
        linarith
    have hdual' : ∑ k : Fin (m0 + 1), (max 0 (mu - lam / tw k)) ^ 2 / (4 * Bw k) ≤ mu - (33 / 10 : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (max 0 (mu - lam / tw (Fin.last m0))) ^ 2 / (4 * Bw (Fin.last m0)) =
          (max 0 (mu - lam / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) := by
        simp [tw, Bw, Fin.last]
      have hcast : (∑ k : Fin m0, (max 0 (mu - lam / tw k.castSucc)) ^ 2 / (4 * Bw k.castSucc)) =
          ∑ k : Fin m0, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : k.1 ≠ m0 := by omega
        simp [tw, Bw, k.2, hne]
      rw [hlast, hcast, add_comm]; exact hdual
    have hwf := phi4_waterfilling_bound (Ac := 33 / 10) hlam hBw_pos htw_pos hp_pos huw_nn hcol hrow hdual'
    have hsum_t : ∑ k : Fin (m0 + 1), tw k = Eprev + V2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by simp [tw, k.2]
      · simp [tw, Fin.last]
    have hrhs_eq :
        (∑ i : Fin (d + 1), A i *
          ((33 / 10 : ℝ) *
              ((∑ j : Fin m0, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + 4 * (w i) ^ 2) ^ 2 -
            (23 / 10 : ℝ) * (4 * (w i) ^ 2) ^ 2 -
            (1101 / 1250 : ℝ) * (∑ j : Fin m0, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4))) =
        M4 * ∑ i : Fin (d + 1), (1 / p i) *
          ((33 / 10 : ℝ) * (∑ k : Fin (m0 + 1), uw k i) ^ 2 - ∑ k : Fin (m0 + 1), Bw k * (uw k i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu_sum : (∑ k : Fin (m0 + 1), uw k i) =
          (∑ j : Fin m0, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 2) + 4 * (w i) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by simp [uw, j.2]
        · simp [uw, Fin.last]
      have hBsum : (∑ k : Fin (m0 + 1), Bw k * (uw k i) ^ 2) =
          (23 / 10 : ℝ) * (4 * (w i) ^ 2) ^ 2 +
            (1101 / 1250 : ℝ) * ∑ j : Fin m0, (gramSchmidt b ⟨j.1, by omega⟩ i) ^ 4 := by
        rw [Fin.sum_univ_castSucc, add_comm]
        congr 1
        · simp [Bw, uw, Fin.last]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : j.1 ≠ m0 := by omega
          simp [Bw, uw, j.2, hne]; ring
      rw [hu_sum, hBsum]; dsimp only [A]; ring
    rw [hrhs_eq] at hkZ
    rw [hsum_t] at hwf
    have hM4_wf := mul_le_mul_of_nonneg_left hwf (le_of_lt hM4)
    have hmul_assoc : M4 * (lam * (Eprev + V2)) = M4 * (Eprev + V2) * lam := by ring
    linarith

end HolderWaterFilling

/-! ### Section 6A: Kernel-Fast Exact Rationals (`QPair`), Concrete `DualCap + 2D HKZ Voronoi`, Ellipsoid Bridge & `L₄` Hölder Adapters -/

/-- Exact rational pair `num / den` (`den > 0`) implemented purely with kernel-primitive `Int`/`Nat`
operations so `decide` reduces instantaneously in Lean 4.37 `module` mode (zero `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`). -/
structure QPair where
  num : ℤ
  den : ℕ
  deriving DecidableEq, Repr

namespace QPair

abbrev valid (q : QPair) : Prop := 0 < q.den

def toRat (q : QPair) : ℚ := (q.num : ℚ) / (q.den : ℚ)

def ofInt (z : ℤ) : QPair := ⟨z, 1⟩
def ofNat (n : ℕ) : QPair := ⟨(n : ℤ), 1⟩
def mkQ (n : ℤ) (d : ℕ) : QPair := ⟨n, d⟩

def add (a b : QPair) : QPair :=
  if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den⟩

def sub (a b : QPair) : QPair :=
  if a.den == b.den then ⟨a.num - b.num, a.den⟩
  else ⟨a.num * (b.den : ℤ) - b.num * (a.den : ℤ), a.den * b.den⟩

def mul (a b : QPair) : QPair := ⟨a.num * b.num, a.den * b.den⟩
def sq (a : QPair) : QPair := ⟨a.num * a.num, a.den * a.den⟩
def cube (a : QPair) : QPair := ⟨a.num * a.num * a.num, a.den * a.den * a.den⟩

/-- Exact quotient `a / b` when `0 < b.num` (and `a.valid`, `b.valid`). -/
def divPos (a b : QPair) : QPair := ⟨a.num * (b.den : ℤ), a.den * b.num.toNat⟩

def leB (a b : QPair) : Bool := decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))
def ltB (a b : QPair) : Bool := decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))
def minQ (a b : QPair) : QPair := if leB a b then a else b
def maxQ (a b : QPair) : QPair := if leB a b then b else a

/-- Upper rounding to denominator `D`: `⌈a * D⌉ / D ≥ a`. -/
def roundUp (a : QPair) (D : ℕ) : QPair :=
  ⟨Int.ediv (a.num * (D : ℤ) + (a.den : ℤ) - 1) (a.den : ℤ), D⟩

/-- Lower rounding to denominator `D`: `⌊a * D⌋ / D ≤ a`. -/
def roundDn (a : QPair) (D : ℕ) : QPair :=
  ⟨Int.ediv (a.num * (D : ℤ)) (a.den : ℤ), D⟩

def pow43 (k : ℕ) : QPair := ⟨(4 ^ k : ℕ), 3 ^ k⟩
def geomUp (m : ℕ) : QPair := ⟨3 * ((4 ^ m : ℕ) - (3 ^ m : ℕ) : ℤ), 3 ^ m⟩
def geomDn (m : ℕ) : QPair := ⟨4 * ((4 ^ m : ℕ) - (3 ^ m : ℕ) : ℤ), 4 ^ m⟩
def flagBQP (n r : ℕ) : QPair := ⟨((2 * r) ^ 2 : ℕ), ((n + 1) * (n + 1 - r)) ^ 2⟩
def flagCQP (n r : ℕ) : QPair := sub (flagBQP n (r + 1)) (flagBQP n r)

theorem ofInt_valid (z : ℤ) : (ofInt z).valid := by simp [valid, ofInt]
theorem ofNat_valid (n : ℕ) : (ofNat n).valid := by simp [valid, ofNat]
theorem toRat_ofInt (z : ℤ) : (ofInt z).toRat = (z : ℚ) := by simp [toRat, ofInt]
theorem toRat_ofNat (n : ℕ) : (ofNat n).toRat = (n : ℚ) := by simp [toRat, ofNat]
theorem toRat_mkQ (n : ℤ) (d : ℕ) : (mkQ n d).toRat = (n : ℚ) / (d : ℚ) := rfl

theorem add_valid {a b : QPair} (ha : a.valid) (hb : b.valid) : (add a b).valid := by
  unfold add valid at *; split_ifs; exact ha; exact Nat.mul_pos ha hb

theorem sub_valid {a b : QPair} (ha : a.valid) (hb : b.valid) : (sub a b).valid := by
  unfold sub valid at *; split_ifs; exact ha; exact Nat.mul_pos ha hb

theorem mul_valid {a b : QPair} (ha : a.valid) (hb : b.valid) : (mul a b).valid :=
  Nat.mul_pos ha hb

theorem sq_valid {a : QPair} (ha : a.valid) : (sq a).valid := Nat.mul_pos ha ha
theorem cube_valid {a : QPair} (ha : a.valid) : (cube a).valid := Nat.mul_pos (Nat.mul_pos ha ha) ha

theorem divPos_valid {a b : QPair} (ha : a.valid) (hb_pos : 0 < b.num) : (divPos a b).valid :=
  Nat.mul_pos ha (Int.lt_toNat.mpr hb_pos)

theorem minQ_valid {a b : QPair} (ha : a.valid) (hb : b.valid) : (minQ a b).valid := by
  unfold minQ; split_ifs <;> assumption

theorem maxQ_valid {a b : QPair} (ha : a.valid) (hb : b.valid) : (maxQ a b).valid := by
  unfold maxQ; split_ifs <;> assumption

theorem roundUp_valid (a : QPair) {D : ℕ} (hD : 0 < D) : (roundUp a D).valid := hD
theorem roundDn_valid (a : QPair) {D : ℕ} (hD : 0 < D) : (roundDn a D).valid := hD
theorem pow43_valid (k : ℕ) : (pow43 k).valid := pow_pos (by norm_num) k
theorem geomUp_valid (m : ℕ) : (geomUp m).valid := pow_pos (by norm_num) m
theorem geomDn_valid (m : ℕ) : (geomDn m).valid := pow_pos (by norm_num) m

theorem flagBQP_valid {n r : ℕ} (hr : r ≤ n) : (flagBQP n r).valid := by
  unfold flagBQP valid
  exact pow_pos (Nat.mul_pos (by omega) (by omega)) 2

theorem flagCQP_valid {n r : ℕ} (hr : r + 1 ≤ n) : (flagCQP n r).valid :=
  sub_valid (flagBQP_valid hr) (flagBQP_valid (by omega))

theorem toRat_add {a b : QPair} (ha : a.valid) (hb : b.valid) :
    (add a b).toRat = a.toRat + b.toRat := by
  unfold add toRat valid at *
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  split_ifs with heq
  · have hdeq : a.den = b.den := beq_iff_eq.mp heq
    rw [hdeq]; push_cast; ring
  · push_cast; field_simp [ha0, hb0]

theorem toRat_sub {a b : QPair} (ha : a.valid) (hb : b.valid) :
    (sub a b).toRat = a.toRat - b.toRat := by
  unfold sub toRat valid at *
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  split_ifs with heq
  · have hdeq : a.den = b.den := beq_iff_eq.mp heq
    rw [hdeq]; push_cast; ring
  · push_cast; field_simp [ha0, hb0]

theorem toRat_mul (a b : QPair) : (mul a b).toRat = a.toRat * b.toRat := by
  unfold mul toRat; push_cast; ring

theorem toRat_sq (a : QPair) : (sq a).toRat = a.toRat ^ 2 := by
  unfold sq toRat; push_cast; ring

theorem toRat_cube (a : QPair) : (cube a).toRat = a.toRat ^ 3 := by
  unfold cube toRat; push_cast; ring

theorem toRat_divPos {a b : QPair} (ha : a.valid) (hb : b.valid) (hb_pos : 0 < b.num) :
    (divPos a b).toRat = a.toRat / b.toRat := by
  unfold divPos toRat valid at *
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  have hbn_eq : (b.num.toNat : ℚ) = (b.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hb_pos)
  have hbn0 : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hb_pos)
  push_cast; rw [hbn_eq]; field_simp [ha0, hb0, hbn0]

theorem leB_iff {a b : QPair} (ha : a.valid) (hb : b.valid) :
    leB a b = true ↔ a.toRat ≤ b.toRat := by
  unfold leB toRat valid at *
  rw [decide_eq_true_eq, div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem ltB_iff {a b : QPair} (ha : a.valid) (hb : b.valid) :
    ltB a b = true ↔ a.toRat < b.toRat := by
  unfold ltB toRat valid at *
  rw [decide_eq_true_eq, div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem pos_num_of_lt_zero {a : QPair} (ha : a.valid) (h : 0 < a.toRat) : 0 < a.num := by
  unfold toRat valid at *
  have hpos : (0 : ℚ) < (a.num : ℚ) := by
    have hden : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
    exact (div_pos_iff_of_pos_right hden).mp h
  exact_mod_cast hpos

theorem toRat_minQ {a b : QPair} (ha : a.valid) (hb : b.valid) :
    (minQ a b).toRat = min a.toRat b.toRat := by
  unfold minQ
  by_cases h : leB a b = true
  · simp only [h, ↓reduceIte]; exact (min_eq_left ((leB_iff ha hb).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toRat ≤ a.toRat := le_of_not_ge fun hle => h ((leB_iff ha hb).mpr hle)
    exact (min_eq_right hgt).symm

theorem toRat_maxQ {a b : QPair} (ha : a.valid) (hb : b.valid) :
    (maxQ a b).toRat = max a.toRat b.toRat := by
  unfold maxQ
  by_cases h : leB a b = true
  · simp only [h, ↓reduceIte]; exact (max_eq_right ((leB_iff ha hb).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toRat ≤ a.toRat := le_of_not_ge fun hle => h ((leB_iff ha hb).mpr hle)
    exact (max_eq_left hgt).symm

theorem le_toRat_roundUp {a : QPair} (ha : a.valid) {D : ℕ} (hD : 0 < D) :
    a.toRat ≤ (roundUp a D).toRat := by
  unfold roundUp toRat valid at *
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hD)]
  have hd_pos : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have hrem := Int.emod_lt_of_pos (a.num * (D : ℤ) + (a.den : ℤ) - 1) hd_pos
  have hdiv := Int.mul_ediv_add_emod (a.num * (D : ℤ) + (a.den : ℤ) - 1) (a.den : ℤ)
  have hmul : Int.ediv (a.num * (D : ℤ) + (a.den : ℤ) - 1) (a.den : ℤ) * (a.den : ℤ) =
      (a.den : ℤ) * ((a.num * (D : ℤ) + (a.den : ℤ) - 1) / (a.den : ℤ)) := mul_comm _ _
  have hint : a.num * (D : ℤ) ≤
      Int.ediv (a.num * (D : ℤ) + (a.den : ℤ) - 1) (a.den : ℤ) * (a.den : ℤ) := by linarith
  exact_mod_cast hint

theorem toRat_roundDn_le {a : QPair} (ha : a.valid) {D : ℕ} (hD : 0 < D) :
    (roundDn a D).toRat ≤ a.toRat := by
  unfold roundDn toRat valid at *
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr ha)]
  have hd_pos : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have hrem := Int.emod_nonneg (a.num * (D : ℤ)) (ne_of_gt hd_pos)
  have hdiv := Int.mul_ediv_add_emod (a.num * (D : ℤ)) (a.den : ℤ)
  have hmul : Int.ediv (a.num * (D : ℤ)) (a.den : ℤ) * (a.den : ℤ) =
      (a.den : ℤ) * ((a.num * (D : ℤ)) / (a.den : ℤ)) := mul_comm _ _
  have hint : Int.ediv (a.num * (D : ℤ)) (a.den : ℤ) * (a.den : ℤ) ≤ a.num * (D : ℤ) := by linarith
  exact_mod_cast hint

theorem toRat_pow43 (k : ℕ) : (pow43 k).toRat = ((4 : ℚ) / 3) ^ k := by
  unfold pow43 toRat; push_cast; rw [div_pow]

theorem toRat_geomUp (m : ℕ) : (geomUp m).toRat = 3 * (((4 : ℚ) / 3) ^ m - 1) := by
  unfold geomUp toRat
  have h3 : ((3 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [div_pow]; field_simp [h3]

theorem toRat_geomDn (m : ℕ) : (geomDn m).toRat = 4 * (1 - ((3 : ℚ) / 4) ^ m) := by
  unfold geomDn toRat
  have h4 : ((4 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [div_pow]; field_simp [h4]

theorem toRat_flagBQP {n r : ℕ} (hr : r ≤ n) : (flagBQP n r).toRat = flagB n r := by
  unfold flagBQP toRat flagB
  have hsub : ((n + 1 - r : ℕ) : ℚ) = (n : ℚ) + 1 - (r : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast; rw [hsub, div_pow]

theorem toRat_flagCQP {n r : ℕ} (hr : r + 1 ≤ n) : (flagCQP n r).toRat = flagC n r := by
  unfold flagCQP flagC
  rw [toRat_sub (flagBQP_valid hr) (flagBQP_valid (by omega)),
    toRat_flagBQP hr, toRat_flagBQP (by omega)]

end QPair

section ConcreteDualV2AndEllipsoid

/-- Kernel-fast `QPair` validator for all hypotheses of `prod_gt_of_strict_prefix_ratio_v2_and_last_cap`
on any valid `QPair` marginal sequence `c : ℕ → QPair` in dimension `d = n - 1` (`n ≥ 4`). -/
def checkDualV2QP (n : ℕ) (c : ℕ → QPair) : Bool :=
  if 4 ≤ n then
    let d := n - 1
    let z := QPair.ofNat 0
    let r43 := QPair.mkQ 4 3
    let r67 := QPair.mkQ 6 7
    let r4849 := QPair.mkQ 48 49
    let U := QPair.mkQ 1 3
    let twoU := QPair.mkQ 2 3
    let hpos := (List.range d).all fun r => QPair.ltB z (c r)
    let hrat := (List.range (d - 1)).all fun r => QPair.leB (QPair.mul r43 (c r)) (c (r + 1))
    let S := QPair.add (c (d - 2)) (c (d - 1))
    let c3 := c (d - 3)
    let SmU := QPair.sub S U
    let c3Shift := QPair.sub (QPair.add c3 twoU) S
    let hU := QPair.ltB U (c (d - 1))
    let hS := QPair.leB (QPair.mul r43 SmU) U ||
      (QPair.leB SmU U && QPair.ltB S twoU &&
       QPair.leB (QPair.mul r43 c3Shift) (QPair.mul r67 SmU) &&
       QPair.leB (QPair.mul (QPair.mul c3 SmU) U)
         (QPair.mul (QPair.mul c3Shift r4849) (QPair.sq SmU)))
    hpos && hrat && hU && hS
  else false

/-- Decidable kernel-fast validator for `weighted_flag_bound_dual_v2` at runner count `n`. -/
def checkDualV2Hyps (n : ℕ) : Bool :=
  checkDualV2QP n (QPair.flagCQP n)

/-- Extract the 5 rational hypotheses of `prod_gt_of_strict_prefix_ratio_v2_and_last_cap`
from `checkDualV2QP n c = true`. -/
theorem dualV2QP_of_check {n : ℕ} {c : ℕ → QPair}
    (hval : 4 ≤ n → ∀ r < n - 1, (c r).valid)
    (hchk : checkDualV2QP n c = true) :
    4 ≤ n ∧
    (∀ r : Fin (n - 1), 0 < (c r.1).toRat) ∧
    (∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1, (4 : ℚ) / 3 * (c r.1).toRat ≤ (c (r.1 + 1)).toRat) ∧
    ((1 : ℚ) / 3 < (c (n - 2)).toRat) ∧
    (let S := (c (n - 3)).toRat + (c (n - 2)).toRat
     let c3 := (c (n - 4)).toRat
     (4 : ℚ) / 3 * (S - 1 / 3) ≤ 1 / 3 ∨
       (S - 1 / 3 ≤ 1 / 3 ∧ S < 2 * (1 / 3 : ℚ) ∧
        (4 : ℚ) / 3 * (c3 + 2 * (1 / 3 : ℚ) - S) ≤ (6 : ℚ) / 7 * (S - 1 / 3) ∧
        c3 * (S - 1 / 3) * (1 / 3) ≤
          (c3 + 2 * (1 / 3 : ℚ) - S) * ((48 : ℚ) / 49) * (S - 1 / 3) ^ 2)) := by
  unfold checkDualV2QP at hchk
  by_cases hn4 : 4 ≤ n
  · simp only [hn4, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨⟨⟨hpos, hrat⟩, hU⟩, hS⟩
    have hv := hval hn4
    have hd2 : n - 1 - 1 = n - 2 := by omega
    have hd3 : n - 1 - 2 = n - 3 := by omega
    have hd4 : n - 1 - 3 = n - 4 := by omega
    have hv_d1 : (c (n - 1 - 1)).valid := hv _ (by omega)
    have hv_d2 : (c (n - 1 - 2)).valid := hv _ (by omega)
    have hv_d3 : (c (n - 1 - 3)).valid := hv _ (by omega)
    have h43v : (QPair.mkQ 4 3).valid := by decide
    have h67v : (QPair.mkQ 6 7).valid := by decide
    have h4849v : (QPair.mkQ 48 49).valid := by decide
    have hUv : (QPair.mkQ 1 3).valid := by decide
    have h2Uv : (QPair.mkQ 2 3).valid := by decide
    have hSv : (QPair.add (c (n - 1 - 2)) (c (n - 1 - 1))).valid := QPair.add_valid hv_d2 hv_d1
    have hSmUv : (QPair.sub (QPair.add (c (n - 1 - 2)) (c (n - 1 - 1))) (QPair.mkQ 1 3)).valid :=
      QPair.sub_valid hSv hUv
    have hc3Sv : (QPair.sub (QPair.add (c (n - 1 - 3)) (QPair.mkQ 2 3))
        (QPair.add (c (n - 1 - 2)) (c (n - 1 - 1)))).valid :=
      QPair.sub_valid (QPair.add_valid hv_d3 h2Uv) hSv
    refine ⟨hn4, ?_, ?_, ?_, ?_⟩
    · intro r
      have h := (QPair.ltB_iff (QPair.ofNat_valid 0) (hv r.1 r.2)).mp (hpos r.1 r.2)
      simpa [QPair.toRat_ofNat] using h
    · intro r hr
      have h := (QPair.leB_iff (QPair.mul_valid h43v (hv r.1 r.2)) (hv (r.1 + 1) hr)).mp (hrat r.1 (by omega))
      rw [QPair.toRat_mul, QPair.toRat_mkQ] at h; simpa using h
    · have h := (QPair.ltB_iff hUv hv_d1).mp hU
      rw [QPair.toRat_mkQ, hd2] at h; simpa using h
    · dsimp only
      rcases hS with h1 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · left
        have h := (QPair.leB_iff (QPair.mul_valid h43v hSmUv) hUv).mp h1
        rw [QPair.toRat_mul, QPair.toRat_sub hSv hUv, QPair.toRat_add hv_d2 hv_d1,
          QPair.toRat_mkQ, QPair.toRat_mkQ, hd2, hd3] at h
        push_cast at h; linarith
      · right
        have h1' := (QPair.leB_iff hSmUv hUv).mp h1
        rw [QPair.toRat_sub hSv hUv, QPair.toRat_add hv_d2 hv_d1, QPair.toRat_mkQ, hd2, hd3] at h1'
        have h2' := (QPair.ltB_iff hSv h2Uv).mp h2
        rw [QPair.toRat_add hv_d2 hv_d1, QPair.toRat_mkQ, hd2, hd3] at h2'
        have h3' := (QPair.leB_iff (QPair.mul_valid h43v hc3Sv) (QPair.mul_valid h67v hSmUv)).mp h3
        rw [QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_sub (QPair.add_valid hv_d3 h2Uv) hSv,
          QPair.toRat_add hv_d3 h2Uv, QPair.toRat_sub hSv hUv, QPair.toRat_add hv_d2 hv_d1,
          QPair.toRat_mkQ, QPair.toRat_mkQ, QPair.toRat_mkQ, QPair.toRat_mkQ, hd2, hd3, hd4] at h3'
        have h4' := (QPair.leB_iff (QPair.mul_valid (QPair.mul_valid hv_d3 hSmUv) hUv)
          (QPair.mul_valid (QPair.mul_valid hc3Sv h4849v) (QPair.sq_valid hSmUv))).mp h4
        rw [QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_sq,
          QPair.toRat_sub (QPair.add_valid hv_d3 h2Uv) hSv, QPair.toRat_add hv_d3 h2Uv,
          QPair.toRat_sub hSv hUv, QPair.toRat_add hv_d2 hv_d1,
          QPair.toRat_mkQ, QPair.toRat_mkQ, QPair.toRat_mkQ, hd2, hd3, hd4] at h4'
        push_cast at h1' h2' h3' h4'
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp [hn4] at hchk

/-- Positivity of `flagKDual n` from `checkDualV2Hyps n = true`. -/
theorem flagKDual_pos_of_check {n : ℕ} (hchk : checkDualV2Hyps n = true) :
    0 < flagKDual n := by
  obtain ⟨hn4, hpos, _, hU, _⟩ := dualV2QP_of_check (fun _ r hr => QPair.flagCQP_valid (by omega)) hchk
  have hfc : ∀ r < n - 1, (QPair.flagCQP n r).toRat = flagC n r :=
    fun r hr => QPair.toRat_flagCQP (by omega)
  unfold flagKDual
  refine Finset.prod_pos fun r _ => ?_
  unfold flagCDual
  have hd1 : n - 1 - 1 = n - 2 := by omega
  have hd2 : n - 1 - 2 = n - 3 := by omega
  split_ifs with h1 h2
  · norm_num
  · have hcp : 0 < flagC n (n - 3) := by rw [← hfc (n - 3) (by omega)]; exact hpos ⟨n - 3, by omega⟩
    have hcl : (1 : ℚ) / 3 < flagC n (n - 2) := by rw [← hfc (n - 2) (by omega)]; exact hU
    unfold flagC at hcp hcl
    have hsub1 : n - 3 + 1 = n - 2 := by omega
    have hsub2 : n - 2 + 1 = n - 1 := by omega
    rw [hsub1] at hcp; rw [hsub2] at hcl; linarith
  · rw [← hfc r.1 r.2]; exact hpos r

/-- Concrete `weighted_flag_bound_dual_v2` via kernel-fast `checkDualV2Hyps n = true`. -/
theorem weighted_flag_bound_dual_v2_of_check {n : ℕ} (hchk : checkDualV2Hyps n = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKDual n : ℝ) < 1 := by
  obtain ⟨hn4, hpos, hrat, hU, hS⟩ := dualV2QP_of_check (fun _ r hr => QPair.flagCQP_valid (by omega)) hchk
  have hfc : ∀ r < n - 1, (QPair.flagCQP n r).toRat = flagC n r :=
    fun r hr => QPair.toRat_flagCQP (by omega)
  have hpos' : ∀ r : Fin (n - 1), 0 < flagC n r.1 := fun r => by rw [← hfc r.1 r.2]; exact hpos r
  have hrat' : ∀ r : Fin (n - 1), ∀ hr : r.1 + 1 < n - 1, (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1) :=
    fun r hr => by rw [← hfc r.1 r.2, ← hfc (r.1 + 1) hr]; exact hrat r hr
  have hU' : (1 : ℚ) / 3 < flagC n (n - 2) := by rw [← hfc (n - 2) (by omega)]; exact hU
  have hS' :
      let S : ℚ := flagC n (n - 3) + flagC n (n - 2)
      let c3 : ℚ := flagC n (n - 4)
      (4 / 3 : ℚ) * (S - 1 / 3) ≤ 1 / 3 ∨
        (S - 1 / 3 ≤ 1 / 3 ∧ S < 2 / 3 ∧
         (4 / 3 : ℚ) * (c3 + 2 / 3 - S) ≤ (6 / 7 : ℚ) * (S - 1 / 3) ∧
         c3 * (S - 1 / 3) * (1 / 3) ≤ (c3 + 2 / 3 - S) * (48 / 49 : ℚ) * (S - 1 / 3) ^ 2) := by
    dsimp only at hS ⊢
    rw [hfc (n - 3) (by omega), hfc (n - 2) (by omega), hfc (n - 4) (by omega)] at hS
    rcases hS with h1 | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by linarith, by linarith, by linarith⟩
  exact weighted_flag_bound_dual_v2 hn4 hprev hpos' hrat' hU' hS' hv_pos hprim hce hq_ge1 hpw

/-- All runner counts `6 ≤ n ≤ 21` (`k = 7..22`) pass `checkDualV2Hyps` unconditionally via kernel `decide`! -/
theorem checkDualV2Hyps_six_to_twentyone :
    ∀ n : ℕ, 6 ≤ n → n ≤ 21 → checkDualV2Hyps n = true := by
  intro n h6 h21
  have hall : (List.range 16).all (fun k => checkDualV2Hyps (k + 6)) = true := by decide
  rw [List.all_eq_true] at hall
  have hmem : n - 6 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h := hall (n - 6) hmem
  rwa [show n - 6 + 6 = n by omega] at h

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Flag Bound for ALL `6 ≤ n ≤ 21` (`k = 7..22`):**
strictly improves `ProductBound.weighted_flag_bound` for every `q_i ≥ 1` (including `shapeQ`)
with zero `H₀` recertification (`+1.805` nats at `n = 12`, `+2.512` at `n = 17`, `+2.647` at `n = 18`). -/
theorem weighted_flag_bound_dual_v2_six_to_twentyone {n : ℕ} (h6 : 6 ≤ n) (h21 : n ≤ 21)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKDual n : ℝ) < 1 :=
  weighted_flag_bound_dual_v2_of_check (checkDualV2Hyps_six_to_twentyone n h6 h21)
    hprev hv_pos hprim hce hq_ge1 hpw

/-- **Drop-In Speed-Adapted Ellipsoid Product Bound for Any Packing Theorem Requiring `q_i ≥ 1`:**
since `shapeQ x = 1 + 2x - x² ≥ 1` on `[0, 1]` (`dualShapeQ_ge_one`), any uniform packing constant
`PackK > 0` proved for diagonal weights `q_i ≥ 1` replaces `flagK n` directly with ZERO `H₀` recertification! -/
theorem ellipsoid_speed_product_bound_of_pack_ge_one {n K p₁ p₂ pm : ℕ}
    (hn : 3 ≤ n) (hK : 1 ≤ K) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hpm : 0 < pm)
    (hpm_le : pm ≤ K) (hp2_le : p₂ ≤ 2 * K)
    (hsum_p : p₁ + p₂ + (n - 3) * pm = n * K)
    {Cm Cp H₀ PackK : ℚ} (hCm_pos : 0 < Cm) (hCp_pos : 0 < Cp) (_hH₀_pos : 0 < H₀)
    (hPack_pos : 0 < PackK)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp : ℝ) * x ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≤
        (shapeQ x) ^ (n * K - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K))
    (hH : H₀ ^ (n * K) * ((p₁ : ℚ) ^ p₁ * (p₂ : ℚ) ^ p₂ * (pm : ℚ) ^ ((n - 3) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * 2 ^ (n * K - p₁) * Cm ^ (n - 3) * Cp)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    (hpack : ∀ {q : Fin n → ℝ}, (∀ i, (1 : ℝ) ≤ q i) →
      (∀ i j, i ≠ j →
        q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) →
      (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (PackK : ℝ) < 1) :
    ((speedProd v : ℚ) ^ 2) * ((H₀ * PackK) ^ n) < 1 := by
  let M : ℕ := n * K
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hK
  have hp1_le_M : p₁ ≤ M := by omega
  have hp2_le_M : p₂ ≤ M := by omega
  have hpm_le_M : pm ≤ M :=
    calc pm ≤ K := hpm_le
      _ = 1 * K := (one_mul K).symm
      _ ≤ n * K := Nat.mul_le_mul_right K (by omega)
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, _hall_mid, hC1⟩ :=
    counterexample_interval_cut hn hv_pos hce
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ q i := fun i => by
    dsimp only [q, shapeQ]
    exact dualShapeQ_ge_one (le_of_lt (hu_pos i)) (hu_le1 i)
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  have hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    intro i j _
    have h1 := shapeQ_pairwise (le_of_lt (hu_pos i)) (hu_le1 i) (le_of_lt (hu_pos j)) (hu_le1 j)
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v i₁ : ℝ))
    have hvi : u i * (v i₁ : ℝ) = (v i : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hvj : u j * (v i₁ : ℝ) = (v j : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hL : (q i * (u j) ^ 2 + q j * (u i) ^ 2) * (v i₁ : ℝ) ^ 2 =
        q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 := by
      dsimp only [q]
      calc (shapeQ (u i) * (u j) ^ 2 + shapeQ (u j) * (u i) ^ 2) * (v i₁ : ℝ) ^ 2
          = shapeQ (u i) * (u j * (v i₁ : ℝ)) ^ 2 + shapeQ (u j) * (u i * (v i₁ : ℝ)) ^ 2 := by ring
        _ = shapeQ (u i) * (v j : ℝ) ^ 2 + shapeQ (u j) * (v i : ℝ) ^ 2 := by rw [hvi, hvj]
    have hR : (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
      calc (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 = (u i * (v i₁ : ℝ) + u j * (v i₁ : ℝ)) ^ 2 := by ring
        _ = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by rw [hvi, hvj]
    linarith
  have hwf := hpack hq_ge1 hpw
  have hsum_scale : (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
      (v i₁ : ℝ) ^ 2 * (∑ i : Fin n, shapeW (u i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [shapeW, q, u]
    field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos i)]
  rw [hsum_scale] at hwf
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  let smid : Finset (Fin n) := (s.erase i₁).erase i₂
  have hsmid_card : smid.card = n - 3 := by
    have h1 : (s.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi1_s, Finset.card_erase_of_mem (Finset.mem_univ iₙ),
        Finset.card_univ, Fintype.card_fin]; omega
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [Finset.card_erase_of_mem hi2_s', h1]; omega
  let p : Fin n → ℕ := fun i => if i = i₁ then p₁ else if i = i₂ then p₂ else pm
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i _ => by dsimp only [p]; split_ifs <;> assumption
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i => div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hp_sum : ∑ i ∈ s, p i = M := by
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [← Finset.add_sum_erase s p hi1_s, ← Finset.add_sum_erase (s.erase i₁) p hi2_s']
    have hp1_eq : p i₁ = p₁ := by simp [p]
    have hp2_eq : p i₂ = p₂ := by simp [p, h12.symm]
    have hmid_eq : ∑ i ∈ smid, p i = (n - 3) * pm := by
      have hcongr : ∀ i ∈ smid, p i = pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hsmid_card, smul_eq_mul]
    rw [hp1_eq, hp2_eq, hmid_eq]; omega
  have hp_sumR : (∑ i ∈ s, (p i : ℝ)) = (M : ℝ) := by rw [← Nat.cast_sum, hp_sum]
  have hamgm := weighted_amgm_finset s p (fun i => shapeW (u i)) hp_pos (fun i _ => hw_pos i) ⟨i₁, hi1_s⟩
  rw [hp_sum, hp_sumR] at hamgm
  have hsum_le_univ : ∑ i ∈ s, shapeW (u i) ≤ ∑ i : Fin n, shapeW (u i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => le_of_lt (hw_pos i))
  have hamgm_univ : (M : ℝ) ^ M * (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M :=
    le_trans hamgm (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)) hsum_le_univ M)
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  have hprod_w : (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
      ((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) := by
    rw [← Finset.mul_prod_erase s _ hi1_s, ← Finset.mul_prod_erase (s.erase i₁) _ hi2_s']
    have h1 : (shapeW (u i₁) / (p i₁ : ℝ)) ^ (p i₁) = (1 / 2) ^ p₁ / (p₁ : ℝ) ^ p₁ := by
      simp [p, hu1, shapeW_one, div_pow]
    have h2 : (shapeW (u i₂) / (p i₂ : ℝ)) ^ (p i₂) = (shapeW (u i₂)) ^ p₂ / (p₂ : ℝ) ^ p₂ := by
      simp [p, h12.symm, div_pow]
    have h3 : (∏ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ smid, (shapeW (u i)) ^ pm) / (pm : ℝ) ^ ((n - 3) * pm) := by
      have hc : ∀ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ pm / (pm : ℝ) ^ pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsmid_card, ← pow_mul, mul_comm]
    rw [h1, h2, h3]; ring
  have hprod_q : (∏ i : Fin n, q i) ^ M =
      (2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s q hi1_s, ← Finset.mul_prod_erase (s.erase i₁) q hi2_s']
    have hq1 : q i₁ = 2 := by dsimp only [q]; rw [hu1, shapeQ_one]
    rw [hq1, mul_pow, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hprod_u : (∏ i : Fin n, u i) ^ (2 * K) =
      (u i₂) ^ (2 * K) * (∏ i ∈ smid, (u i) ^ (2 * K)) * (u iₙ) ^ (2 * K) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      hu1, one_mul, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hmid_prod : (Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K)) ≤
      (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (Cm : ℝ) ^ (n - 3) = ∏ _i ∈ smid, (Cm : ℝ) := by rw [Finset.prod_const, hsmid_card]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg smid (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm_pos))
        (pow_nonneg (le_of_lt (hu_pos i)) _)) fun i _ => ?_
    have h1 := hmid (u i) (hu_pos i) (hu_le1 i)
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hu_pos i)) (2 * pm))
    have hL : (Cm : ℝ) * (u i) ^ (2 * K - 2 * pm) * (u i) ^ (2 * pm) = (Cm : ℝ) * (u i) ^ (2 * K) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hR : (shapeQ (u i)) ^ (M - pm) * (u i) ^ (2 * pm) = (shapeW (u i)) ^ pm * (q i) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i) (hu_le1 i) hpm_le_M
    linarith
  have hpair_prod : (Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) ≤
      (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]; rw [div_le_div_iff₀ hden2_pos (by linarith)]; nlinarith [hu_le1 i₂]
    have hun_lt_y2 : u iₙ < y₂ := hC1
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hun_lt_y2) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hun_lt_y2)
    have hanti_K : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K ≤ ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K :=
      pow_le_pow_left₀ (by
        have hy2_le1 : y₂ ≤ 1 := le_trans hy2_le (by rw [div_le_one (by linarith)]; linarith)
        exact div_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hy2_pos hy2_le1)) n) (sq_nonneg _))
        hanti K
    have hLHS_y2 : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      shapeQ_C1_pow_eq hn (hu_pos i₂) (hu_le1 i₂)
    have hRHS_un : ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K = (q iₙ) ^ M / (u iₙ) ^ (2 * K) := by
      dsimp only [q, M]; rw [div_pow, ← pow_mul, ← pow_mul]
    rw [hLHS_y2, hRHS_un] at hanti_K
    have hp_ineq := hpair (u i₂) (hu_pos i₂) (hu_le1 i₂)
    have hstep1 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
      have hden_all : 0 < (u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) :=
        mul_pos (pow_pos (hu_pos i₂) _) (pow_pos hden2_pos _)
      rw [mul_div_assoc', le_div_iff₀ hden_all]
      have hpow_u : (u i₂) ^ (4 * K - 2 * p₂) * (u i₂) ^ (2 * p₂) =
          (u i₂) ^ (2 * K) * (u i₂) ^ (2 * K) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]; congr 1; omega
      calc (Cp : ℝ) * (u i₂) ^ (2 * K) * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))
          = (Cp : ℝ) * ((u i₂) ^ (2 * K) * (u i₂) ^ (2 * K)) *
              ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) := by ring
        _ = (Cp : ℝ) * (u i₂) ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) *
              (u i₂) ^ (2 * p₂) := by rw [← hpow_u]; ring
        _ ≤ (shapeQ (u i₂)) ^ (M - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M *
              (u i₂) ^ (2 * p₂) :=
            mul_le_mul_of_nonneg_right hp_ineq (pow_nonneg (le_of_lt (hu_pos i₂)) _)
        _ = (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) *
              ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M := by ring
    have hstep2 : (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) =
        (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i₂) (hu_le1 i₂) hp2_le_M
    have hstep3 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) := by
      calc (Cp : ℝ) * (u i₂) ^ (2 * K)
          ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) *
            (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
              ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
            rw [← hstep2]; exact hstep1
        _ ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) :=
            mul_le_mul_of_nonneg_left hanti_K (mul_nonneg (pow_nonneg (le_of_lt (hw_pos i₂)) _)
              (pow_nonneg (le_of_lt (hq_pos i₂)) _))
    rw [mul_div_assoc', le_div_iff₀ (pow_pos (hu_pos iₙ) _)] at hstep3
    linarith
  have hH_R : (H₀ : ℝ) ^ M * ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) ≤
      (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hH; simpa [M] using h
  have hden_p_pos : (0 : ℝ) < (p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm) := by
    have h1 : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1
    have h2 : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp2
    have h3 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr hpm
    positivity
  have hpow2 : ((1 / 2 : ℝ) ^ p₁) * (2 : ℝ) ^ M = (2 : ℝ) ^ (M - p₁) := by
    have h2eq : (2 : ℝ) ^ M = (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (M - p₁) := by
      rw [← pow_add, Nat.add_sub_of_le hp1_le_M]
    rw [h2eq, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p₁ (by norm_num)), one_mul]
  have hbig_M : (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := by
    have h1 : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
        (∏ i : Fin n, u i) ^ (2 * K) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have hmul_q := mul_le_mul_of_nonneg_right hamgm_univ
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hq_pos i)) M)
      rw [hprod_w, hprod_q] at hmul_q
      have hmul_den := mul_le_mul_of_nonneg_left hmul_q (le_of_lt hden_p_pos)
      have hL_simp : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((M : ℝ) ^ M *
            (((1 / 2 : ℝ) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
              ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm))) *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by
        field_simp [ne_of_gt hden_p_pos]; rw [← hpow2]; ring
      rw [hL_simp] at hmul_den
      have hcomb : ((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
          ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K)) ≤
          ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
          ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) :=
        mul_le_mul hmid_prod hpair_prod
          (mul_nonneg (mul_nonneg (by exact_mod_cast le_of_lt hCp_pos)
            (pow_nonneg (le_of_lt (hu_pos i₂)) _)) (pow_nonneg (le_of_lt (hu_pos iₙ)) _))
          (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hw_pos i)) _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hq_pos i)) _))
      have hcomb2 := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg M) M)
          (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M - p₁)))
      have hL_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
          (∏ i : Fin n, u i) ^ (2 * K) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
              ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K))) := by
        rw [hprod_u]; ring
      have hR_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
              ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by ring
      have hq_back : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by rw [← hprod_q]
      linarith
    have h2 : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have h3 := mul_le_mul_of_nonneg_right hH_R
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hu_pos i)) (2 * K))
      linarith
    exact le_of_mul_le_mul_left h2 hden_p_pos
  have hbig_n : (H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2 ≤
      ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n := by
    refine le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
      (pow_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))
        (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))) n) ?_
    calc ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) ^ K
        = (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) := by
          dsimp only [M]; rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := hbig_M
      _ = (((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n) ^ K := by
          dsimp only [M]; rw [← pow_mul, mul_pow]
  have hprod_v_eq : ((speedProd v : ℕ) : ℝ) = (v i₁ : ℝ) ^ n * (∏ i : Fin n, u i) := by
    unfold speedProd; rw [Nat.cast_prod]
    have h1 : (v i₁ : ℝ) ^ n = ∏ _i : Fin n, (v i₁ : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [u]; field_simp [ne_of_gt hv1_pos]
  have hK_pos_R : (0 : ℝ) < (PackK : ℝ) := Rat.cast_pos.mpr hPack_pos
  have hwf_nn : 0 ≤ (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) *
      (PackK : ℝ) :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))))
      (le_of_lt hK_pos_R)
  have hfinal_R : (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (PackK : ℝ)) ^ n) < 1 := by
    calc (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (PackK : ℝ)) ^ n)
        = (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n * ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) := by
          rw [hprod_v_eq, mul_pow, mul_pow, ← pow_mul, mul_comm n 2]; ring
      _ ≤ (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n *
          ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n :=
          mul_le_mul_of_nonneg_left hbig_n
            (mul_nonneg (pow_nonneg (le_of_lt hv1_pos) _) (pow_nonneg (le_of_lt hK_pos_R) _))
      _ = ((∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ)) ^ n := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ < 1 := pow_lt_one₀ hwf_nn hwf (by omega)
  exact_mod_cast hfinal_R

/-- **Ready-to-Use `DualCap + 2D HKZ Voronoi` Speed-Product Bound for ALL `6 ≤ n ≤ 21`:**
drop-in replacement for `ProductBound.ellipsoid_speed_product_bound`, replacing `flagK n`
with `flagKDual n` using the EXACT same published `H₀` certificate (zero recertification!). -/
theorem ellipsoid_speed_product_bound_dual_v2 {n K p₁ p₂ pm : ℕ}
    (h6 : 6 ≤ n) (h21 : n ≤ 21)
    (hK : 1 ≤ K) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hpm : 0 < pm)
    (hpm_le : pm ≤ K) (hp2_le : p₂ ≤ 2 * K)
    (hsum_p : p₁ + p₂ + (n - 3) * pm = n * K)
    {Cm Cp H₀ : ℚ} (hCm_pos : 0 < Cm) (hCp_pos : 0 < Cp) (hH₀_pos : 0 < H₀)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp : ℝ) * x ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≤
        (shapeQ x) ^ (n * K - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K))
    (hH : H₀ ^ (n * K) * ((p₁ : ℚ) ^ p₁ * (p₂ : ℚ) ^ p₂ * (pm : ℚ) ^ ((n - 3) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * 2 ^ (n * K - p₁) * Cm ^ (n - 3) * Cp)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * ((H₀ * flagKDual n) ^ n) < 1 :=
  ellipsoid_speed_product_bound_of_pack_ge_one (by omega) hK hp1 hp2 hpm hpm_le hp2_le hsum_p
    hCm_pos hCp_pos hH₀_pos (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone n h6 h21))
    hmid hpair hH hv_pos hce
    (fun hq_ge1 hpw => weighted_flag_bound_dual_v2_six_to_twentyone h6 h21 hprev hv_pos hprim hce hq_ge1 hpw)

/-- **Unconditional Unit-Weight (`q_i = 1`) `M₄ = 1` Hölder Lemma (zero `rpow`!):**
for all positive `v`, all `0 < p_i ≤ 1`, and all `x, y ≥ 0`,
`(v_i √1 x + v_j √1 y)⁴ ≤ 1 · (v_i + v_j)⁴ (x⁴ / p_j + y⁴ / p_i)`. -/
theorem pair4_unit_weights {n : ℕ} {v p : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (i j : Fin n) (_hij : i ≠ j) (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (v i * Real.sqrt 1 * x + v j * Real.sqrt 1 * y) ^ 4 ≤
      (1 : ℝ) * (v i + v j) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i) := by
  rw [Real.sqrt_one, mul_one, mul_one, one_mul]
  let w : ℝ := v i / (v i + v j)
  have hsum_pos : 0 < v i + v j := add_pos (hv i) (hv j)
  have hw0 : 0 ≤ w := div_nonneg (le_of_lt (hv i)) (le_of_lt hsum_pos)
  have hw1 : w ≤ 1 := (div_le_one hsum_pos).mpr (by linarith [hv j])
  have h1w : 1 - w = v j / (v i + v j) := by
    dsimp only [w]; field_simp [ne_of_gt hsum_pos]; ring
  have hconv2 : (w * x + (1 - w) * y) ^ 2 ≤ w * x ^ 2 + (1 - w) * y ^ 2 := by
    have hid : (w * x ^ 2 + (1 - w) * y ^ 2) - (w * x + (1 - w) * y) ^ 2 =
        w * (1 - w) * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ w * (1 - w) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (sq_nonneg _)
    linarith
  have hconv4 : (w * x ^ 2 + (1 - w) * y ^ 2) ^ 2 ≤ w * x ^ 4 + (1 - w) * y ^ 4 := by
    have hid : (w * x ^ 4 + (1 - w) * y ^ 4) - (w * x ^ 2 + (1 - w) * y ^ 2) ^ 2 =
        w * (1 - w) * (x ^ 2 - y ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ w * (1 - w) * (x ^ 2 - y ^ 2) ^ 2 :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (sq_nonneg _)
    linarith
  have hsq : ((w * x + (1 - w) * y) ^ 2) ^ 2 ≤ (w * x ^ 2 + (1 - w) * y ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hconv2 2
  have h4 : (w * x + (1 - w) * y) ^ 4 ≤ w * x ^ 4 + (1 - w) * y ^ 4 := by
    have heq : (w * x + (1 - w) * y) ^ 4 = ((w * x + (1 - w) * y) ^ 2) ^ 2 := by ring
    linarith
  have hle_sum : w * x ^ 4 + (1 - w) * y ^ 4 ≤ x ^ 4 / p j + y ^ 4 / p i := by
    have hx4 : x ^ 4 ≤ x ^ 4 / p j := by
      rw [le_div_iff₀ (hp j)]; nlinarith [hp1 j, sq_nonneg (x ^ 2)]
    have hy4 : y ^ 4 ≤ y ^ 4 / p i := by
      rw [le_div_iff₀ (hp i)]; nlinarith [hp1 i, sq_nonneg (y ^ 2)]
    have hwx : w * x ^ 4 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]
    have hwy : (1 - w) * y ^ 4 ≤ y ^ 4 := by nlinarith [sq_nonneg (y ^ 2)]
    linarith
  have hcomb : (w * x + (1 - w) * y) ^ 4 ≤ x ^ 4 / p j + y ^ 4 / p i := le_trans h4 hle_sum
  have hscale := mul_le_mul_of_nonneg_left hcomb (pow_nonneg (le_of_lt hsum_pos) 4)
  have hL : (v i + v j) ^ 4 * (w * x + (1 - w) * y) ^ 4 = (v i * x + v j * y) ^ 4 := by
    rw [← mul_pow, mul_add, h1w]; dsimp only [w]
    have hne : v i + v j ≠ 0 := ne_of_gt hsum_pos
    congr 1; field_simp [hne]
  linarith

/-- **Elementary Cube-Root Witness Bridge to `hpair4` (zero `rpow`!):**
connects arbitrary `q_i > 0` and any Hölder constant `M4 > 0` to `exists_hkz_flag_with_l4`
directly via `holder4_two_term`. -/
theorem pair4_of_cube_witness {vi vj qi qj pi pj M4 a b x y : ℝ}
    (hvi : 0 ≤ vi) (hvj : 0 ≤ vj)
    (hpi : 0 < pi) (hpj : 0 < pj) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : vi * Real.sqrt qj * Real.sqrt (Real.sqrt pj) ≤ a ^ 3)
    (hB : vj * Real.sqrt qi * Real.sqrt (Real.sqrt pi) ≤ b ^ 3)
    (hM : (a ^ 4 + b ^ 4) ^ 3 ≤ M4 * (vi + vj) ^ 4) :
    (vi * Real.sqrt qj * x + vj * Real.sqrt qi * y) ^ 4 ≤
      M4 * (vi + vj) ^ 4 * (x ^ 4 / pj + y ^ 4 / pi) := by
  let rpi := Real.sqrt (Real.sqrt pi)
  let rpj := Real.sqrt (Real.sqrt pj)
  have hrpi_pos : 0 < rpi := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpi)
  have hrpj_pos : 0 < rpj := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpj)
  have hrpi4 : rpi ^ 4 = pi := by
    have h1 : rpi ^ 2 = Real.sqrt pi := Real.sq_sqrt (Real.sqrt_nonneg pi)
    calc rpi ^ 4 = (rpi ^ 2) ^ 2 := by ring
      _ = (Real.sqrt pi) ^ 2 := by rw [h1]
      _ = pi := Real.sq_sqrt (le_of_lt hpi)
  have hrpj4 : rpj ^ 4 = pj := by
    have h1 : rpj ^ 2 = Real.sqrt pj := Real.sq_sqrt (Real.sqrt_nonneg pj)
    calc rpj ^ 4 = (rpj ^ 2) ^ 2 := by ring
      _ = (Real.sqrt pj) ^ 2 := by rw [h1]
      _ = pj := Real.sq_sqrt (le_of_lt hpj)
  let u := x / rpj
  let w := y / rpi
  have hu : 0 ≤ u := div_nonneg hx (le_of_lt hrpj_pos)
  have hw : 0 ≤ w := div_nonneg hy (le_of_lt hrpi_pos)
  have h1 : vi * Real.sqrt qj * x + vj * Real.sqrt qi * y ≤ a ^ 3 * u + b ^ 3 * w := by
    have h1a : vi * Real.sqrt qj * x ≤ a ^ 3 * u := by
      have hm := mul_le_mul_of_nonneg_right hA hu
      have heq : vi * Real.sqrt qj * rpj * u = vi * Real.sqrt qj * x := by
        dsimp only [u]; field_simp [ne_of_gt hrpj_pos]
      linarith
    have h1b : vj * Real.sqrt qi * y ≤ b ^ 3 * w := by
      have hm := mul_le_mul_of_nonneg_right hB hw
      have heq : vj * Real.sqrt qi * rpi * w = vj * Real.sqrt qi * y := by
        dsimp only [w]; field_simp [ne_of_gt hrpi_pos]
      linarith
    linarith
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ vi * Real.sqrt qj * x + vj * Real.sqrt qi * y) h1 4
  have hhold := holder4_two_term ha hb hu hw
  have huw4 : u ^ 4 + w ^ 4 = x ^ 4 / pj + y ^ 4 / pi := by
    dsimp only [u, w]; rw [div_pow, div_pow, hrpj4, hrpi4]
  rw [huw4] at hhold
  have hmul := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ x ^ 4 / pj + y ^ 4 / pi)
  linarith

end ConcreteDualV2AndEllipsoid


/-! ### Section 6B: Sound Kernel-Fast 2D-Box `(t_r, t_{r-1})` Rational Abel + 2D-Voronoi `L₄` Booster -/

section CertifiedL4Booster

/-- Fixed 20-bit denominator `2^20` preventing denominator blowup in `QPair` kernel `decide`. -/
def certDen : ℕ := 1048576

theorem certDen_pos : 0 < certDen := by decide

/-- Helper: `prefSum t r = prefSum t (r - 1) + t r` for `1 ≤ r < d`. -/
theorem prefSum_sub_one {d : ℕ} (t : Fin d → ℝ) (r : Fin d) (hr1 : 1 ≤ r.1) :
    prefSum t r.1 = prefSum t (r.1 - 1) + t r := by
  have h := prefSum_succ t (r := r.1 - 1) (by omega)
  have h1 : r.1 - 1 + 1 = r.1 := by omega
  have h2 : (⟨r.1 - 1 + 1, by omega⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
  rw [h2] at h
  simpa [h1] using h

/-- Helper: `∑ j : Fin (m + 1), t j = prefSum t m` for `m < d`. -/
theorem sum_fin_eq_prefSum {d : ℕ} (t : Fin d → ℝ) {m : ℕ} (hm : m < d) :
    (∑ j : Fin (m + 1), t ⟨j.1, by omega⟩) = prefSum t m := by
  unfold prefSum; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : Fin (m + 1)) _ => (⟨j.1, by omega⟩ : Fin d))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Helper: `prefSum t r = (∑ j : Fin (r - 1), t j) + t (r - 1) + t r` for `1 ≤ r < d`. -/
theorem prefSum_split2 {d : ℕ} (t : Fin d → ℝ) (r : Fin d) (hr1 : 1 ≤ r.1) :
    prefSum t r.1 = (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) + t ⟨r.1 - 1, by omega⟩ + t r := by
  rw [prefSum_sub_one t r hr1]
  congr 1
  by_cases hr_eq1 : r.1 = 1
  · have h0 : r.1 - 1 = 0 := by omega
    have hz : prefSum t (r.1 - 1) = t ⟨r.1 - 1, by omega⟩ := by
      have h := prefSum_zero (s := t) (by omega : 0 < d)
      have hidx : (⟨0, by omega⟩ : Fin d) = ⟨r.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h; simpa [h0] using h
    have hsum0 : (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) = 0 := by
      have hsub : ∀ j : Fin (r.1 - 1), False := fun j => by have := j.2; omega
      exact Finset.sum_eq_zero fun j _ => (hsub j).elim
    rw [hz, hsum0, zero_add]
  · have hr2 : 2 ≤ r.1 := by omega
    have hprev := prefSum_sub_one t ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
    dsimp only at hprev
    rw [hprev]
    congr 1
    have hsub : r.1 - 1 - 1 + 1 = r.1 - 1 := by omega
    have hsum := sum_fin_eq_prefSum t (m := r.1 - 1 - 1) (by omega)
    rw [← hsum]
    refine Finset.sum_bij (fun (j : Fin (r.1 - 1 - 1 + 1)) _ => ⟨j.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

theorem geomUp_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (QPair.geomUp m).toRat := by
  rw [QPair.toRat_geomUp]
  have hpow : (1 : ℚ) < ((4 : ℚ) / 3) ^ m := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem geomDn_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (QPair.geomDn m).toRat := by
  rw [QPair.toRat_geomDn]
  have hpow : ((3 : ℚ) / 4) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Iterated Lovász ratio along a flag: `(3/4)^s t_k ≤ t_{k+s}` and `t_k ≤ (4/3)^s t_{k+s}`. -/
theorem lovasz_iter {d : ℕ} {t : Fin d → ℝ}
    (ht_ratio : ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩) :
    ∀ (s : ℕ) (k : ℕ) (hkm : k + s < d),
      ((3 : ℝ) / 4) ^ s * t ⟨k, by omega⟩ ≤ t ⟨k + s, hkm⟩ ∧
      t ⟨k, by omega⟩ ≤ ((4 : ℝ) / 3) ^ s * t ⟨k + s, hkm⟩ := by
  intro s
  induction s with
  | zero => intro k hkm; simp
  | succ s ih =>
    intro k hkm
    obtain ⟨h1, h2⟩ := ih k (by omega)
    have hstep := ht_ratio ⟨k + s, by omega⟩ (by dsimp; omega)
    have hidx : (⟨(⟨k + s, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) = ⟨k + (s + 1), hkm⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    constructor
    · rw [pow_succ, mul_comm (((3 : ℝ) / 4) ^ s), mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) hstep
    · rw [pow_succ, mul_assoc]
      have hstep' : t ⟨k + s, by omega⟩ ≤ (4 / 3 : ℝ) * t ⟨k + (s + 1), hkm⟩ := by linarith
      exact le_trans h2 (mul_le_mul_of_nonneg_left hstep' (pow_nonneg (by norm_num) s))

/-- Lovász upper bound on a prefix sum: `prefSum t m ≤ geomUp (m + 1) * t m`. -/
theorem prefSum_le_geomUp_mul {d : ℕ} {t : Fin d → ℝ}
    (ht_ratio : ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩) :
    ∀ (m : ℕ) (hm : m < d), prefSum t m ≤ ((QPair.geomUp (m + 1)).toRat : ℝ) * t ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [prefSum_zero hm, QPair.toRat_geomUp]
    push_cast; norm_num
  | succ m ih =>
    intro hm
    rw [prefSum_succ t hm]
    have hprev := ih (by omega)
    have hstep := ht_ratio ⟨m, by omega⟩ (by dsimp; omega)
    have hidx : (⟨(⟨m, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) = ⟨m + 1, hm⟩ :=
      Fin.ext (by dsimp)
    rw [hidx] at hstep
    have htm : t ⟨m, by omega⟩ ≤ (4 / 3 : ℝ) * t ⟨m + 1, hm⟩ := by linarith
    have hgp : (0 : ℝ) ≤ ((QPair.geomUp (m + 1)).toRat : ℝ) :=
      Rat.cast_nonneg.mpr (le_of_lt (geomUp_pos (by omega)))
    have hmul := mul_le_mul_of_nonneg_left htm hgp
    have hgid : ((QPair.geomUp (m + 1)).toRat : ℝ) * ((4 : ℝ) / 3) + 1 =
        ((QPair.geomUp (m + 2)).toRat : ℝ) := by
      rw [QPair.toRat_geomUp, QPair.toRat_geomUp]; push_cast; rw [pow_succ]; ring
    have hrhs : ((QPair.geomUp (m + 1)).toRat : ℝ) * ((4 / 3 : ℝ) * t ⟨m + 1, hm⟩) + t ⟨m + 1, hm⟩ =
        ((QPair.geomUp (m + 2)).toRat : ℝ) * t ⟨m + 1, hm⟩ := by
      rw [← hgid]; ring
    linarith

/-- Lovász lower bound on a tail sum: `geomDn (m - k) * t_k ≤ ∑_{j=k}^{m-1} t_j`. -/
theorem geomDn_mul_le_tailSum {d : ℕ} {t : Fin d → ℝ}
    (ht_ratio : ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩) :
    ∀ (m : ℕ) (hm : m ≤ d) (k : ℕ) (hkm : k < m),
      ((QPair.geomDn (m - k)).toRat : ℝ) * t ⟨k, by omega⟩ ≤
        ∑ j : Fin m, if k ≤ j.1 then t ⟨j.1, by omega⟩ else 0 := by
  intro m
  induction m with
  | zero => intro _ _ hkm; omega
  | succ m ih =>
    intro hm k hkm
    rw [Fin.sum_univ_castSucc]
    have hlast_ge : k ≤ (Fin.last m).1 := by change k ≤ m; omega
    simp only [hlast_ge, ↓reduceIte]
    by_cases hkeq : k = m
    · subst hkeq
      have h0 : ∑ j : Fin k, (if k ≤ j.castSucc.1 then t ⟨j.castSucc.1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hn : ¬ k ≤ j.castSucc.1 := by change ¬ k ≤ j.1; omega
          simp [show ¬ k ≤ j.1 from hn]
      rw [h0, zero_add]
      have hsub : k + 1 - k = 1 := by omega
      rw [hsub, QPair.toRat_geomDn]; push_cast; linarith
    · have hklt : k < m := by omega
      have hih := ih (by omega) k hklt
      have hcast_eq :
          (∑ j : Fin m, if k ≤ j.castSucc.1 then t ⟨j.castSucc.1, by omega⟩ else 0) =
          ∑ j : Fin m, if k ≤ j.1 then t ⟨j.1, by omega⟩ else 0 := rfl
      rw [hcast_eq]
      have hiter := (lovasz_iter ht_ratio (m - k) k (by omega)).1
      have hidx : (⟨k + (m - k), by omega⟩ : Fin d) = ⟨(Fin.last m).1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hiter
      have hgid : ((QPair.geomDn (m + 1 - k)).toRat : ℝ) =
          ((QPair.geomDn (m - k)).toRat : ℝ) + ((3 : ℝ) / 4) ^ (m - k) := by
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, QPair.toRat_geomDn, QPair.toRat_geomDn]; push_cast; rw [pow_succ]; ring
      rw [hgid, add_mul]
      linarith

/-- Splitting `∑_{j < m} t_j` at `k`: `tailSum = (∑_{j < m} t_j) - (if k = 0 then 0 else prefSum t (k-1))`. -/
theorem tailSum_eq_sub_prefSum {d : ℕ} (t : Fin d → ℝ) {m : ℕ} (hm : m ≤ d) {k : ℕ} (hkm : k < m) :
    (∑ j : Fin m, if k ≤ j.1 then t ⟨j.1, by omega⟩ else 0) =
      (∑ j : Fin m, t ⟨j.1, by omega⟩) - (if h : k = 0 then 0 else prefSum t (k - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ↓reduceDIte]
    have hpref : prefSum t (k - 1) = ∑ j : Fin m, if j.1 < k then t ⟨j.1, by omega⟩ else 0 := by
      unfold prefSum
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : Fin d) hj => ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => by
          have h1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
          rfl⟩)
        (fun _ _ => rfl)
    rw [hpref]
    have hsplit : (∑ j : Fin m, t ⟨j.1, by omega⟩) =
        (∑ j : Fin m, if k ≤ j.1 then t ⟨j.1, by omega⟩ else 0) +
        (∑ j : Fin m, if j.1 < k then t ⟨j.1, by omega⟩ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : k ≤ j.1
      · have hn : ¬ j.1 < k := by omega
        simp [h, hn]
      · have hlt : j.1 < k := by omega
        simp [h, hlt]
    linarith

/-- Kernel-fast `QPair` implementation of `slopeH mu lam u`. -/
def slopeHQP (mu lam u : QPair) : QPair :=
  if QPair.leB u (QPair.ofNat 0) then QPair.ofNat 0
  else if QPair.leB (QPair.mul mu u) lam then QPair.ofNat 0
  else if QPair.leB (QPair.mul mu u) (QPair.mul (QPair.ofNat 3) lam) then
    let diff := QPair.sub mu (QPair.divPos lam u)
    QPair.divPos (QPair.sq diff) u
  else
    QPair.divPos (QPair.mul (QPair.ofNat 4) (QPair.cube mu)) (QPair.mul (QPair.ofNat 27) lam)

/-- Kernel-fast `QPair` implementation of `(max 0 (mu - lam / t))²`. -/
def hValQP (mu lam t : QPair) : QPair :=
  if QPair.leB t (QPair.ofNat 0) then QPair.ofNat 0
  else
    let diff := QPair.sub mu (QPair.divPos lam t)
    if QPair.ltB (QPair.ofNat 0) diff then QPair.sq diff else QPair.ofNat 0

theorem slopeHQP_valid {mu lam u : QPair} (hmu : mu.valid) (hlam : lam.valid) (hu : u.valid)
    (hlam_pos : 0 < lam.toRat) : (slopeHQP mu lam u).valid := by
  unfold slopeHQP
  by_cases hu0 : QPair.leB u (QPair.ofNat 0) = true
  · simp only [hu0, ↓reduceIte]; exact QPair.ofNat_valid 0
  · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
    have hu_posQ : 0 < u.toRat := by
      by_contra hle; push Not at hle
      exact hu0 ((QPair.leB_iff hu (QPair.ofNat_valid 0)).mpr (by simpa [QPair.toRat_ofNat] using hle))
    have hu_num : 0 < u.num := QPair.pos_num_of_lt_zero hu hu_posQ
    have hlam_num : 0 < lam.num := QPair.pos_num_of_lt_zero hlam hlam_pos
    by_cases h1 : QPair.leB (QPair.mul mu u) lam = true
    · simp only [h1, ↓reduceIte]; exact QPair.ofNat_valid 0
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : QPair.leB (QPair.mul mu u) (QPair.mul (QPair.ofNat 3) lam) = true
      · simp only [h2, ↓reduceIte]
        exact QPair.divPos_valid (QPair.sq_valid (QPair.sub_valid hmu (QPair.divPos_valid hlam hu_num))) hu_num
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        refine QPair.divPos_valid (QPair.mul_valid (QPair.ofNat_valid 4) (QPair.cube_valid hmu)) ?_
        dsimp only [QPair.mul, QPair.ofNat]; omega

theorem slopeHQP_toRat_eq {mu lam u : QPair} (hmu : mu.valid) (hlam : lam.valid) (hu : u.valid)
    (hlam_pos : 0 < lam.toRat) (hu_pos : 0 < u.toRat) :
    ((slopeHQP mu lam u).toRat : ℝ) = slopeH (mu.toRat : ℝ) (lam.toRat : ℝ) (u.toRat : ℝ) := by
  unfold slopeHQP slopeH
  have hu0 : QPair.leB u (QPair.ofNat 0) = false := by
    rw [Bool.eq_false_iff]; intro h
    have hle := (QPair.leB_iff hu (QPair.ofNat_valid 0)).mp h
    rw [QPair.toRat_ofNat] at hle; push_cast at hle; linarith
  simp only [hu0, Bool.false_eq_true, ↓reduceIte]
  have hu_num : 0 < u.num := QPair.pos_num_of_lt_zero hu hu_pos
  have hlam_num : 0 < lam.num := QPair.pos_num_of_lt_zero hlam hlam_pos
  by_cases h1 : QPair.leB (QPair.mul mu u) lam = true
  · simp only [h1, ↓reduceIte]
    have hleQ := (QPair.leB_iff (QPair.mul_valid hmu hu) hlam).mp h1
    rw [QPair.toRat_mul] at hleQ
    have hleR : (mu.toRat : ℝ) * (u.toRat : ℝ) ≤ (lam.toRat : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h; exact h
    simp only [hleR, ↓reduceIte, QPair.toRat_ofNat]; norm_num
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hgtQ : lam.toRat < mu.toRat * u.toRat := by
      by_contra hle; push Not at hle
      exact h1 ((QPair.leB_iff (QPair.mul_valid hmu hu) hlam).mpr (by rwa [QPair.toRat_mul]))
    have hn1 : ¬ (mu.toRat : ℝ) * (u.toRat : ℝ) ≤ (lam.toRat : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr hgtQ; push_cast at h; linarith
    simp only [hn1, ↓reduceIte]
    by_cases h2 : QPair.leB (QPair.mul mu u) (QPair.mul (QPair.ofNat 3) lam) = true
    · simp only [h2, ↓reduceIte]
      have hleQ := (QPair.leB_iff (QPair.mul_valid hmu hu) (QPair.mul_valid (QPair.ofNat_valid 3) hlam)).mp h2
      rw [QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_ofNat] at hleQ
      have hleR : (mu.toRat : ℝ) * (u.toRat : ℝ) ≤ 3 * (lam.toRat : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h; exact h
      simp only [hleR, ↓reduceIte]
      have hdv := QPair.divPos_valid hlam hu_num
      have hsubv := QPair.sub_valid hmu hdv
      rw [QPair.toRat_divPos (QPair.sq_valid hsubv) hu hu_num, QPair.toRat_sq,
        QPair.toRat_sub hmu hdv, QPair.toRat_divPos hlam hu hu_num]
      push_cast; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hgtQ2 : 3 * lam.toRat < mu.toRat * u.toRat := by
        by_contra hle; push Not at hle
        exact h2 ((QPair.leB_iff (QPair.mul_valid hmu hu) (QPair.mul_valid (QPair.ofNat_valid 3) hlam)).mpr
          (by rw [QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_ofNat]; exact hle))
      have hn2 : ¬ (mu.toRat : ℝ) * (u.toRat : ℝ) ≤ 3 * (lam.toRat : ℝ) := by
        have h := Rat.cast_lt (K := ℝ).mpr hgtQ2; push_cast at h; linarith
      simp only [hn2, ↓reduceIte]
      have h27v := QPair.mul_valid (QPair.ofNat_valid 27) hlam
      have h27n : 0 < (QPair.mul (QPair.ofNat 27) lam).num := by dsimp [QPair.mul, QPair.ofNat]; omega
      rw [QPair.toRat_divPos (QPair.mul_valid (QPair.ofNat_valid 4) (QPair.cube_valid hmu)) h27v h27n,
        QPair.toRat_mul, QPair.toRat_ofNat, QPair.toRat_cube, QPair.toRat_mul, QPair.toRat_ofNat]
      push_cast; rfl

theorem hValQP_valid {mu lam t : QPair} (hmu : mu.valid) (hlam : lam.valid) (ht : t.valid) :
    (hValQP mu lam t).valid := by
  unfold hValQP
  by_cases ht0 : QPair.leB t (QPair.ofNat 0) = true
  · simp only [ht0, ↓reduceIte]; exact QPair.ofNat_valid 0
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    have ht_posQ : 0 < t.toRat := by
      by_contra hle; push Not at hle
      exact ht0 ((QPair.leB_iff ht (QPair.ofNat_valid 0)).mpr (by simpa [QPair.toRat_ofNat] using hle))
    have ht_num : 0 < t.num := QPair.pos_num_of_lt_zero ht ht_posQ
    split_ifs
    · exact QPair.sq_valid (QPair.sub_valid hmu (QPair.divPos_valid hlam ht_num))
    · exact QPair.ofNat_valid 0

theorem hValQP_toRat_eq {mu lam t : QPair} (hmu : mu.valid) (hlam : lam.valid) (ht : t.valid)
    (ht_pos : 0 < t.toRat) :
    ((hValQP mu lam t).toRat : ℝ) = (max 0 ((mu.toRat : ℝ) - (lam.toRat : ℝ) / (t.toRat : ℝ))) ^ 2 := by
  unfold hValQP
  have ht0 : QPair.leB t (QPair.ofNat 0) = false := by
    rw [Bool.eq_false_iff]; intro h
    have hle := (QPair.leB_iff ht (QPair.ofNat_valid 0)).mp h
    rw [QPair.toRat_ofNat] at hle; push_cast at hle; linarith
  simp only [ht0, Bool.false_eq_true, ↓reduceIte]
  have ht_num : 0 < t.num := QPair.pos_num_of_lt_zero ht ht_pos
  have hdv := QPair.divPos_valid hlam ht_num
  have hsubv := QPair.sub_valid hmu hdv
  have hsub_eq : (QPair.sub mu (QPair.divPos lam t)).toRat = mu.toRat - lam.toRat / t.toRat := by
    rw [QPair.toRat_sub hmu hdv, QPair.toRat_divPos hlam ht ht_num]
  by_cases hpos : QPair.ltB (QPair.ofNat 0) (QPair.sub mu (QPair.divPos lam t)) = true
  · simp only [hpos, ↓reduceIte]
    have hltQ := (QPair.ltB_iff (QPair.ofNat_valid 0) hsubv).mp hpos
    rw [QPair.toRat_ofNat, hsub_eq] at hltQ
    have hltR : (0 : ℝ) < (mu.toRat : ℝ) - (lam.toRat : ℝ) / (t.toRat : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr hltQ; push_cast at h; exact h
    rw [max_eq_right (le_of_lt hltR), QPair.toRat_sq, hsub_eq]; push_cast; rfl
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
    have hleQ : mu.toRat - lam.toRat / t.toRat ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hpos ((QPair.ltB_iff (QPair.ofNat_valid 0) hsubv).mpr (by rw [QPair.toRat_ofNat, hsub_eq]; exact hgt))
    have hleR : (mu.toRat : ℝ) - (lam.toRat : ℝ) / (t.toRat : ℝ) ≤ 0 := by
      have h := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h; exact h
    rw [max_eq_left hleR, QPair.toRat_ofNat]; norm_num

theorem hVal_mono_t {mu lam t u : ℝ} (hlam : 0 < lam) (ht : 0 < t) (htu : t ≤ u) :
    (max 0 (mu - lam / t)) ^ 2 ≤ (max 0 (mu - lam / u)) ^ 2 := by
  have hdiv : lam / u ≤ lam / t := div_le_div_of_nonneg_left (le_of_lt hlam) ht htu
  have hmax : max 0 (mu - lam / t) ≤ max 0 (mu - lam / u) := max_le_max_left 0 (by linarith)
  exact pow_le_pow_left₀ (le_max_left _ _) hmax 2

/-- Constant `4 * B_oth = 4 * 1101/1250 = 2202/625` and `4 * B_top = 4 * 23/10 = 46/5` in `QPair`. -/
def fourBOthQP : QPair := QPair.mkQ 2202 625
def fourBTopQP : QPair := QPair.mkQ 46 5
def acQP : QPair := QPair.mkQ 33 10

theorem fourBOthQP_toRat : fourBOthQP.toRat = 4 * (1101 / 1250 : ℚ) := by unfold fourBOthQP QPair.toRat QPair.mkQ; norm_num
theorem fourBTopQP_toRat : fourBTopQP.toRat = 4 * (23 / 10 : ℚ) := by unfold fourBTopQP QPair.toRat QPair.mkQ; norm_num
theorem acQP_toRat : acQP.toRat = (33 / 10 : ℚ) := by unfold acQP QPair.toRat QPair.mkQ; norm_num

/-- Single-slot rounded upper bound `u_k` in `QPair`. -/
def abelSlotUQP (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi : QPair) (k : ℕ) : QPair :=
  let prevB := if k = 0 then QPair.ofNat 0 else Bp (k - 1)
  let b1 := QPair.mul (QPair.pow43 (m - k)) tm_hi
  let b2 := if QPair.ltB prevB e_hi then QPair.divPos (QPair.sub e_hi prevB) (QPair.geomDn (m - k))
    else QPair.ofNat 0
  QPair.roundUp (QPair.minQ b1 b2) certDen

/-- Running-maximum nondecreasing slope sequence `s(k) = abelSlopeSeqQP ... (k + 1)`. -/
def abelSlopeSeqQP (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi mu lam : QPair) : ℕ → QPair
  | 0 => QPair.ofNat 0
  | k + 1 =>
    let prevS := abelSlopeSeqQP Bp m e_hi tm_hi mu lam k
    let uk := abelSlotUQP Bp m e_hi tm_hi k
    let sk := QPair.roundUp (QPair.divPos (slopeHQP mu lam uk) fourBOthQP) certDen
    QPair.maxQ prevS sk

theorem abelSlopeSeqQP_valid (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi mu lam : QPair) :
    ∀ k : ℕ, (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k).valid := by
  intro k
  induction k with
  | zero => exact QPair.ofNat_valid 0
  | succ k ih =>
    unfold abelSlopeSeqQP
    exact QPair.maxQ_valid ih (QPair.roundUp_valid _ certDen_pos)

theorem abelSlopeSeqQP_nonneg (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi mu lam : QPair) :
    ∀ k : ℕ, 0 ≤ (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k).toRat := by
  intro k
  induction k with
  | zero => simp [abelSlopeSeqQP, QPair.toRat_ofNat]
  | succ k ih =>
    unfold abelSlopeSeqQP
    rw [QPair.toRat_maxQ (abelSlopeSeqQP_valid Bp m e_hi tm_hi mu lam k) (QPair.roundUp_valid _ certDen_pos)]
    exact le_trans ih (le_max_left _ _)

theorem abelSlopeSeqQP_mono (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi mu lam : QPair) (k : ℕ) :
    (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k).toRat ≤
      (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (k + 1)).toRat := by
  change (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k).toRat ≤
    (QPair.maxQ (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k) _).toRat
  rw [QPair.toRat_maxQ (abelSlopeSeqQP_valid Bp m e_hi tm_hi mu lam k) (QPair.roundUp_valid _ certDen_pos)]
  exact le_max_left _ _

/-- Linear-time `O(m)` `QPair` Abel-tail accumulator. -/
def abelTailLoopQP (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi mu lam : QPair) :
    ℕ → QPair → QPair → QPair
  | 0, prevS, acc => QPair.sub (QPair.mul prevS e_hi) acc
  | rem + 1, prevS, acc =>
    let k := m - (rem + 1)
    let uk := abelSlotUQP Bp m e_hi tm_hi k
    let sk := QPair.roundUp (QPair.divPos (slopeHQP mu lam uk) fourBOthQP) certDen
    let curS := QPair.maxQ prevS sk
    let acc' := if k = 0 then acc else QPair.add acc (QPair.mul (QPair.sub curS prevS) (Bp (k - 1)))
    abelTailLoopQP Bp m e_hi tm_hi mu lam rem curS acc'

def abelTailQP (Bp : ℕ → QPair) (m : ℕ) (e_hi tm_hi mu lam : QPair) : QPair :=
  if m = 0 then QPair.ofNat 0
  else abelTailLoopQP Bp m e_hi tm_hi mu lam m (QPair.ofNat 0) (QPair.ofNat 0)

theorem abelTailLoopQP_valid {Bp : ℕ → QPair} {m : ℕ} (hBp_v : ∀ j < m, (Bp j).valid)
    {e_hi tm_hi mu lam : QPair} (he : e_hi.valid) :
    ∀ (rem : ℕ) (_hrem : rem ≤ m) (prevS acc : QPair), prevS.valid → acc.valid →
      (abelTailLoopQP Bp m e_hi tm_hi mu lam rem prevS acc).valid := by
  intro rem
  induction rem with
  | zero =>
    intro _ prevS acc hp ha
    exact QPair.sub_valid (QPair.mul_valid hp he) ha
  | succ rem ih =>
    intro hrem prevS acc hp ha
    dsimp only [abelTailLoopQP]
    have hcur : (QPair.maxQ prevS (QPair.roundUp
        (QPair.divPos (slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi (m - (rem + 1)))) fourBOthQP) certDen)).valid :=
      QPair.maxQ_valid hp (QPair.roundUp_valid _ certDen_pos)
    refine ih (by omega) _ _ hcur ?_
    by_cases hk0 : m - (rem + 1) = 0
    · simp only [hk0, ↓reduceIte]; exact ha
    · simp only [hk0, ↓reduceIte]
      exact QPair.add_valid ha (QPair.mul_valid (QPair.sub_valid hcur hp) (hBp_v _ (by omega)))

theorem abelTailQP_valid {Bp : ℕ → QPair} {m : ℕ} (hBp_v : ∀ j < m, (Bp j).valid)
    {e_hi tm_hi mu lam : QPair} (he : e_hi.valid) :
    (abelTailQP Bp m e_hi tm_hi mu lam).valid := by
  unfold abelTailQP
  split_ifs
  · exact QPair.ofNat_valid 0
  · exact abelTailLoopQP_valid hBp_v he m (le_refl m) _ _ (QPair.ofNat_valid 0) (QPair.ofNat_valid 0)

theorem abelTailLoopQP_toRat {Bp : ℕ → QPair} {m : ℕ} (hBp_v : ∀ j < m, (Bp j).valid)
    {e_hi tm_hi mu lam : QPair} (he : e_hi.valid) :
    ∀ (rem : ℕ) (_hrem : rem ≤ m) (acc : QPair), acc.valid →
      (abelTailLoopQP Bp m e_hi tm_hi mu lam rem
        (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (m - rem)) acc).toRat =
      (abelSlopeSeqQP Bp m e_hi tm_hi mu lam m).toRat * e_hi.toRat -
        (acc.toRat + ∑ j : Fin m,
          if m - rem ≤ j.1 + 1 ∧ j.1 + 1 < m then
            ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
              (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat
          else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc hacc
    dsimp only [abelTailLoopQP]
    rw [Nat.sub_zero, QPair.toRat_sub (QPair.mul_valid (abelSlopeSeqQP_valid ..) he) hacc, QPair.toRat_mul]
    have h0 : ∑ j : Fin m,
        (if m ≤ j.1 + 1 ∧ j.1 + 1 < m then
          ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
            (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hn : ¬ (m ≤ j.1 + 1 ∧ j.1 + 1 < m) := by omega
        simp [hn]
    rw [h0, add_zero]
  | succ rem ih =>
    intro hrem acc hacc
    dsimp only [abelTailLoopQP]
    set k := m - (rem + 1) with hk_def
    have hk_eq : m - rem = k + 1 := by omega
    have hcur_eq : QPair.maxQ (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k)
        (QPair.roundUp (QPair.divPos (slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k)) fourBOthQP) certDen) =
        abelSlopeSeqQP Bp m e_hi tm_hi mu lam (m - rem) := by
      rw [hk_eq]; rfl
    rw [hcur_eq]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      rw [ih (by omega) acc hacc]
      refine congrArg (fun x => (abelSlopeSeqQP Bp m e_hi tm_hi mu lam m).toRat * e_hi.toRat - (acc.toRat + x))
        (Finset.sum_congr rfl fun j _ => ?_)
      have hiff : (m - rem ≤ j.1 + 1 ∧ j.1 + 1 < m) ↔ (0 ≤ j.1 + 1 ∧ j.1 + 1 < m) := by omega
      simp only [hiff]
    · simp only [hk0, ↓reduceIte]
      have hacc'_v : (QPair.add acc (QPair.mul (QPair.sub (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (m - rem))
          (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k)) (Bp (k - 1)))).valid :=
        QPair.add_valid hacc (QPair.mul_valid
          (QPair.sub_valid (abelSlopeSeqQP_valid ..) (abelSlopeSeqQP_valid ..)) (hBp_v (k - 1) (by omega)))
      rw [ih (by omega) _ hacc'_v,
        QPair.toRat_add hacc (QPair.mul_valid
          (QPair.sub_valid (abelSlopeSeqQP_valid ..) (abelSlopeSeqQP_valid ..)) (hBp_v (k - 1) (by omega))),
        QPair.toRat_mul,
        QPair.toRat_sub (abelSlopeSeqQP_valid ..) (abelSlopeSeqQP_valid ..)]
      let fk : Fin m := ⟨k - 1, by omega⟩
      have hsplit :
          (∑ j : Fin m, if k ≤ j.1 + 1 ∧ j.1 + 1 < m then
            ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
              (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat else 0) =
          ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (m - rem)).toRat -
            (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k).toRat) * (Bp (k - 1)).toRat +
          (∑ j : Fin m, if m - rem ≤ j.1 + 1 ∧ j.1 + 1 < m then
            ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
              (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat else 0) := by
        have hsum_add :
            (∑ j : Fin m, if k ≤ j.1 + 1 ∧ j.1 + 1 < m then
              ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
                (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat else 0) =
            (∑ j : Fin m, if j = fk then
              ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (m - rem)).toRat -
                (abelSlopeSeqQP Bp m e_hi tm_hi mu lam k).toRat) * (Bp (k - 1)).toRat else 0) +
            (∑ j : Fin m, if m - rem ≤ j.1 + 1 ∧ j.1 + 1 < m then
              ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
                (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = fk
          · subst hj
            have hi1 : fk.1 + 1 = k := by dsimp [fk]; omega
            have hi2 : fk.1 + 2 = m - rem := by dsimp [fk]; omega
            have hL2 : k < m := by omega
            have hR1 : ¬ (m - rem ≤ k) := by omega
            rw [hi1, hi2]; simp [hL2, hR1, fk]
          · have hne : j.1 ≠ k - 1 := fun h => hj (Fin.ext h)
            have hiff : (k ≤ j.1 + 1 ∧ j.1 + 1 < m) ↔ (m - rem ≤ j.1 + 1 ∧ j.1 + 1 < m) := by omega
            simp only [hj, ↓reduceIte, zero_add, hiff]
        rw [hsum_add]; congr 1; simp
      rw [hsplit]; ring

theorem abelTailQP_toRat_eq_sum {Bp : ℕ → QPair} {m : ℕ} (hm : 1 ≤ m) (hBp_v : ∀ j < m, (Bp j).valid)
    {e_hi tm_hi mu lam : QPair} (he : e_hi.valid) :
    (abelTailQP Bp m e_hi tm_hi mu lam).toRat =
      (abelSlopeSeqQP Bp m e_hi tm_hi mu lam m).toRat * e_hi.toRat -
        ∑ j : Fin (m - 1),
          ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 2)).toRat -
            (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (j.1 + 1)).toRat) * (Bp j.1).toRat := by
  unfold abelTailQP
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have h := abelTailLoopQP_toRat (tm_hi := tm_hi) (mu := mu) (lam := lam) hBp_v he m (le_refl m)
    (QPair.ofNat 0) (QPair.ofNat_valid 0)
  rw [Nat.sub_self, QPair.toRat_ofNat] at h
  push_cast at h
  rw [zero_add] at h
  change (abelTailLoopQP Bp m e_hi tm_hi mu lam m
    (abelSlopeSeqQP Bp m e_hi tm_hi mu lam 0) (QPair.ofNat 0)).toRat = _
  rw [h]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : Fin m) hj => ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.1, by have := j.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨trivial, by dsimp; have := j.2; omega⟩⟩, rfl⟩)
    (fun _ _ => rfl)

/-- **Soundness of `abelTailQP`:** for any Lovász flag `t`, `(abelTailQP ...).toRat` upper-bounds
the exact `L₄` tail dual sum `∑_{k < m} (max 0 (mu - lam / t_k))² / (4 * 1101/1250)`. -/
theorem abelTailQP_sound {d m : ℕ} (hm : m < d)
    {t : Fin d → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_ratio : ∀ j : Fin d, ∀ hj : j.1 + 1 < d, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    {Bp : ℕ → QPair} (hBp_v : ∀ j < m, (Bp j).valid)
    (hBp : ∀ j : ℕ, j < m → ((Bp j).toRat : ℝ) < prefSum t j)
    {e_hi tm_hi mu lam : QPair} (he_v : e_hi.valid) (htm_v : tm_hi.valid)
    (hmu_v : mu.valid) (hlam_v : lam.valid)
    (hmu : 0 < mu.toRat) (hlam : 0 < lam.toRat)
    (htm_le : t ⟨m, hm⟩ ≤ (tm_hi.toRat : ℝ))
    (he_le : ∑ j : Fin m, t ⟨j.1, by omega⟩ ≤ (e_hi.toRat : ℝ)) :
    ∑ k : Fin m, (max 0 ((mu.toRat : ℝ) - (lam.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
        (4 * (1101 / 1250 : ℝ)) ≤
      ((abelTailQP Bp m e_hi tm_hi mu lam).toRat : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [abelTailQP, QPair.toRat_ofNat]
  · have hm1 : 1 ≤ m := by omega
    have hmuR : (0 : ℝ) < (mu.toRat : ℝ) := Rat.cast_pos.mpr hmu
    have hlamR : (0 : ℝ) < (lam.toRat : ℝ) := Rat.cast_pos.mpr hlam
    let sR : Fin m → ℝ := fun k => ((abelSlopeSeqQP Bp m e_hi tm_hi mu lam (k.1 + 1)).toRat : ℝ)
    let tR : Fin m → ℝ := fun k => t ⟨k.1, by omega⟩
    let BR : Fin m → ℝ := fun k => ((Bp k.1).toRat : ℝ)
    have hpt : ∀ k : Fin m,
        (max 0 ((mu.toRat : ℝ) - (lam.toRat : ℝ) / tR k)) ^ 2 / (4 * (1101 / 1250 : ℝ)) ≤
          sR k * tR k := by
      intro k
      have htk_pos : 0 < tR k := ht_pos _
      let prevB := if k.1 = 0 then QPair.ofNat 0 else Bp (k.1 - 1)
      have hprevB_v : prevB.valid := by
        dsimp only [prevB]; split_ifs; exact QPair.ofNat_valid 0; exact hBp_v (k.1 - 1) (by omega)
      let b1 := QPair.mul (QPair.pow43 (m - k.1)) tm_hi
      have hb1_v : b1.valid := QPair.mul_valid (QPair.pow43_valid _) htm_v
      have htk_le_b1 : tR k ≤ (b1.toRat : ℝ) := by
        have hiter := (lovasz_iter ht_ratio (m - k.1) k.1 (by omega)).2
        have hidx : (⟨k.1 + (m - k.1), by omega⟩ : Fin d) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hiter
        have hmul := mul_le_mul_of_nonneg_left htm_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (m - k.1))
        dsimp only [b1]; rw [QPair.toRat_mul, QPair.toRat_pow43]; push_cast; exact le_trans hiter hmul
      let b2 := if QPair.ltB prevB e_hi then QPair.divPos (QPair.sub e_hi prevB) (QPair.geomDn (m - k.1))
        else QPair.ofNat 0
      have hgd_posQ : 0 < (QPair.geomDn (m - k.1)).toRat := geomDn_pos (by omega)
      have hgd_num : 0 < (QPair.geomDn (m - k.1)).num :=
        QPair.pos_num_of_lt_zero (QPair.geomDn_valid _) hgd_posQ
      have hb2_v : b2.valid := by
        dsimp only [b2]; split_ifs
        · exact QPair.divPos_valid (QPair.sub_valid he_v hprevB_v) hgd_num
        · exact QPair.ofNat_valid 0
      have htk_le_b2 : tR k ≤ (b2.toRat : ℝ) := by
        have htail := geomDn_mul_le_tailSum ht_ratio m (by omega) k.1 k.2
        rw [tailSum_eq_sub_prefSum t (by omega) k.2] at htail
        have hprev_le : (prevB.toRat : ℝ) ≤ (if h : k.1 = 0 then (0 : ℝ) else prefSum t (k.1 - 1)) := by
          dsimp only [prevB]
          by_cases hk0 : k.1 = 0
          · simp [hk0, QPair.toRat_ofNat]
          · simp only [hk0, ↓reduceIte, ↓reduceDIte]
            exact le_of_lt (hBp (k.1 - 1) (by omega))
        have hgd_posR : (0 : ℝ) < ((QPair.geomDn (m - k.1)).toRat : ℝ) := Rat.cast_pos.mpr hgd_posQ
        have hmul_pos : 0 < ((QPair.geomDn (m - k.1)).toRat : ℝ) * tR k := mul_pos hgd_posR htk_pos
        have hlt_eR : (prevB.toRat : ℝ) < (e_hi.toRat : ℝ) := by linarith
        have hlt_eQ : prevB.toRat < e_hi.toRat := Rat.cast_lt.mp hlt_eR
        have hltB : QPair.ltB prevB e_hi = true := (QPair.ltB_iff hprevB_v he_v).mpr hlt_eQ
        dsimp only [b2]; simp only [hltB, ↓reduceIte]
        rw [QPair.toRat_divPos (QPair.sub_valid he_v hprevB_v) (QPair.geomDn_valid _) hgd_num,
          QPair.toRat_sub he_v hprevB_v]
        push_cast; rw [le_div_iff₀ hgd_posR, mul_comm]; linarith
      have htk_le_uk : tR k ≤ ((abelSlotUQP Bp m e_hi tm_hi k.1).toRat : ℝ) := by
        have hmin : tR k ≤ ((QPair.minQ b1 b2).toRat : ℝ) := by
          rw [QPair.toRat_minQ hb1_v hb2_v, Rat.cast_min]; exact le_min htk_le_b1 htk_le_b2
        refine le_trans hmin (Rat.cast_le.mpr ?_)
        exact QPair.le_toRat_roundUp (QPair.minQ_valid hb1_v hb2_v) certDen_pos
      have huk_v : (abelSlotUQP Bp m e_hi tm_hi k.1).valid := QPair.roundUp_valid _ certDen_pos
      have huk_posQ : 0 < (abelSlotUQP Bp m e_hi tm_hi k.1).toRat :=
        Rat.cast_pos.mp (lt_of_lt_of_le htk_pos htk_le_uk)
      have hsl := slopeH_bound hmuR hlamR htk_pos htk_le_uk
      rw [← slopeHQP_toRat_eq hmu_v hlam_v huk_v hlam huk_posQ] at hsl
      have hs_v : (slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)).valid :=
        slopeHQP_valid hmu_v hlam_v huk_v hlam
      have h4v : fourBOthQP.valid := by decide
      have h4n : 0 < fourBOthQP.num := by decide
      have hdiv_v : (QPair.divPos (slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)) fourBOthQP).valid :=
        QPair.divPos_valid hs_v h4n
      have hsQ_ge : (slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)).toRat / (4 * (1101 / 1250 : ℚ)) ≤
          (abelSlopeSeqQP Bp m e_hi tm_hi mu lam (k.1 + 1)).toRat := by
        unfold abelSlopeSeqQP
        rw [QPair.toRat_maxQ (abelSlopeSeqQP_valid ..) (QPair.roundUp_valid _ certDen_pos)]
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (QPair.le_toRat_roundUp hdiv_v certDen_pos)
        rw [QPair.toRat_divPos hs_v h4v h4n, fourBOthQP_toRat]
      have hsR_ge : ((slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)).toRat : ℝ) /
          (4 * (1101 / 1250 : ℝ)) ≤ sR k := by
        have h := Rat.cast_le (K := ℝ).mpr hsQ_ge; push_cast at h; exact h
      have hdiv_le : (max 0 ((mu.toRat : ℝ) - (lam.toRat : ℝ) / tR k)) ^ 2 / (4 * (1101 / 1250 : ℝ)) ≤
          (((slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)).toRat : ℝ) / (4 * (1101 / 1250 : ℝ))) * tR k := by
        have h1 := div_le_div_of_nonneg_right hsl (by norm_num : (0 : ℝ) ≤ 4 * (1101 / 1250 : ℝ))
        linarith [show ((slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)).toRat : ℝ) * tR k /
            (4 * (1101 / 1250 : ℝ)) =
          (((slopeHQP mu lam (abelSlotUQP Bp m e_hi tm_hi k.1)).toRat : ℝ) / (4 * (1101 / 1250 : ℝ))) * tR k by ring]
      exact le_trans hdiv_le (mul_le_mul_of_nonneg_right hsR_ge (le_of_lt htk_pos))
    have hs_mono : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, sR k ≤ sR ⟨k.1 + 1, hk⟩ := fun k _ =>
      Rat.cast_le.mpr (abelSlopeSeqQP_mono Bp m e_hi tm_hi mu lam (k.1 + 1))
    have hB_le : ∀ k : Fin m, k.1 + 1 < m → BR k ≤ ∑ j : Fin m, if j.1 ≤ k.1 then tR j else 0 := by
      intro k _
      have hpref_eq : prefSum t k.1 = ∑ j : Fin m, if j.1 ≤ k.1 then tR j else 0 := by
        unfold prefSum; rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin d) hj => ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [← hpref_eq]; exact le_of_lt (hBp k.1 k.2)
    have habel := abel_sum_nondecreasing m hm1 sR tR BR hs_mono hB_le
    have hsum_le : (∑ k : Fin m, (max 0 ((mu.toRat : ℝ) - (lam.toRat : ℝ) / tR k)) ^ 2 /
        (4 * (1101 / 1250 : ℝ))) ≤ ∑ k : Fin m, sR k * tR k :=
      Finset.sum_le_sum fun k _ => hpt k
    have hs_last_nn : 0 ≤ sR ⟨m - 1, by omega⟩ :=
      Rat.cast_nonneg.mpr (abelSlopeSeqQP_nonneg Bp m e_hi tm_hi mu lam _)
    have he_mul : sR ⟨m - 1, by omega⟩ * (∑ k : Fin m, tR k) ≤ sR ⟨m - 1, by omega⟩ * (e_hi.toRat : ℝ) :=
      mul_le_mul_of_nonneg_left he_le hs_last_nn
    have hcast_abel : ((abelTailQP Bp m e_hi tm_hi mu lam).toRat : ℝ) =
        sR ⟨m - 1, by omega⟩ * (e_hi.toRat : ℝ) -
          ∑ k : Fin (m - 1), (sR ⟨k.1 + 1, by omega⟩ - sR ⟨k.1, by omega⟩) * BR ⟨k.1, by omega⟩ := by
      rw [abelTailQP_toRat_eq_sum hm1 hBp_v he_v]
      push_cast
      have hm_eq : m - 1 + 1 = m := by omega
      simp only [sR, BR, hm_eq]
    linarith

/-- Kernel-fast 2D-box checker on `[tr_lo, tr_hi] × [tm_lo, tm_hi]` in `QPair`. -/
def checkBox2DQP (r : ℕ) (Bp : ℕ → QPair) (B_cand B_eu M4 tr_lo tr_hi tm_lo tm_hi mu : QPair)
    (useV2 : Bool) : Bool :=
  let z := QPair.ofNat 0
  if ¬ (0 < tr_lo.den ∧ 0 < tr_hi.den ∧ 0 < tm_lo.den ∧ 0 < tm_hi.den ∧ 0 < mu.den ∧
        QPair.ltB z tr_lo = true ∧ QPair.leB tr_lo tr_hi = true ∧
        QPair.ltB z tm_lo = true ∧ QPair.leB tm_lo tm_hi = true) then false
  else
    let e2_hi := QPair.sub (QPair.sub B_cand tr_lo) tm_lo
    if 2 ≤ r ∧ QPair.leB e2_hi (Bp (r - 2)) = true then true
    else if r = 1 ∧ QPair.ltB e2_hi z = true then true
    else if !useV2 then
      if QPair.leB mu acQP = true then false
      else
        let lam := QPair.roundDn (QPair.divPos (QPair.sq B_eu) (QPair.mul M4 B_cand)) certDen
        if QPair.leB lam z = true then false
        else
          let tail := abelTailQP Bp (r - 1) e2_hi tm_hi mu lam
          let t1 := QPair.divPos (hValQP mu lam tm_hi) fourBOthQP
          let t2 := QPair.divPos (hValQP mu lam tr_hi) fourBTopQP
          QPair.leB (QPair.add (QPair.add tail t1) t2) (QPair.sub mu acQP)
    else
      if QPair.leB tr_hi tm_lo = false then false
      else
        let e_v2_hi := QPair.add B_cand (QPair.mul (QPair.mkQ 5 3) (QPair.sub tr_hi tm_lo))
        if QPair.leB e_v2_hi B_eu = true then true
        else
          let v2_hi := QPair.sub (QPair.mul (QPair.mkQ 8 3) tr_hi) (QPair.mul (QPair.mkQ 2 3) tm_lo)
          if QPair.leB v2_hi z = true then true
          else if QPair.leB mu acQP = true then false
          else
            let lam := QPair.roundDn (QPair.divPos (QPair.sq B_eu) (QPair.mul M4 e_v2_hi)) certDen
            if QPair.leB lam z = true then false
            else
              let tail := abelTailQP Bp (r - 1) e2_hi tm_hi mu lam
              let t2 := QPair.divPos (hValQP mu lam v2_hi) fourBTopQP
              QPair.leB (QPair.add tail t2) (QPair.sub mu acQP)

theorem checkBox2DQP_sound {n : ℕ} (hn : 4 ≤ n)
    {t : Fin (n - 1) → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_ratio : ∀ j : Fin (n - 1), ∀ hj : j.1 + 1 < n - 1, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hv2_all : ∀ r : Fin (n - 1), 1 ≤ r.1 →
      (flagB n (r.1 + 1) : ℝ) <
        (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) +
          (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩)
    {M4 : QPair} (hM4_v : M4.valid) (hM4_pos : 0 < M4.toRat)
    (hl4_std : ∀ r : Fin (n - 1), ∀ lam mu : ℝ, 0 < lam →
      (max 0 (mu - lam / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin r.1, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * prefSum t r.1 * lam)
    (hl4_v2 : ∀ r : Fin (n - 1), 1 ≤ r.1 → t r ≤ t ⟨r.1 - 1, by omega⟩ → ∀ lam mu : ℝ, 0 < lam →
      let V2 : ℝ := (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩
      let Eprev : ℝ := ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩
      (max 0 (mu - lam / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin (r.1 - 1), (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * (Eprev + V2) * lam)
    {r : Fin (n - 1)} (hr1 : 1 ≤ r.1)
    {Bp : ℕ → QPair} (hBp_v : ∀ j < r.1, (Bp j).valid)
    (hBp : ∀ j : ℕ, j < r.1 → ((Bp j).toRat : ℝ) < prefSum t j)
    {B_cand tr_lo tr_hi tm_lo tm_hi mu : QPair} {useV2 : Bool}
    (hBc_v : B_cand.valid) (hBc_pos : 0 < B_cand.toRat)
    (hEr_le : prefSum t r.1 ≤ (B_cand.toRat : ℝ))
    (htr_lo : (tr_lo.toRat : ℝ) ≤ t r) (htr_hi : t r ≤ (tr_hi.toRat : ℝ))
    (htm_lo : (tm_lo.toRat : ℝ) ≤ t ⟨r.1 - 1, by omega⟩) (htm_hi : t ⟨r.1 - 1, by omega⟩ ≤ (tm_hi.toRat : ℝ))
    (hchk : checkBox2DQP r.1 Bp B_cand (QPair.flagBQP n (r.1 + 1)) M4 tr_lo tr_hi tm_lo tm_hi mu useV2 = true) :
    False := by
  let B_euQP := QPair.flagBQP n (r.1 + 1)
  have hBeu_v : B_euQP.valid := QPair.flagBQP_valid (by omega)
  have hBeu_eq : B_euQP.toRat = flagB n (r.1 + 1) := QPair.toRat_flagBQP (by omega)
  have hEsplit := prefSum_split2 t r hr1
  unfold checkBox2DQP at hchk
  dsimp only at hchk
  by_cases hbox : (0 < tr_lo.den ∧ 0 < tr_hi.den ∧ 0 < tm_lo.den ∧ 0 < tm_hi.den ∧ 0 < mu.den ∧
      QPair.ltB (QPair.ofNat 0) tr_lo = true ∧ QPair.leB tr_lo tr_hi = true ∧
      QPair.ltB (QPair.ofNat 0) tm_lo = true ∧ QPair.leB tm_lo tm_hi = true)
  · simp only [hbox] at hchk
    rcases hbox with ⟨htr_lo_v, htr_hi_v, htm_lo_v, htm_hi_v, hmu_v, htr_lo_pB, htr_ordB, htm_lo_pB, htm_ordB⟩
    let e2_hi := QPair.sub (QPair.sub B_cand tr_lo) tm_lo
    have he2_v : e2_hi.valid := QPair.sub_valid (QPair.sub_valid hBc_v htr_lo_v) htm_lo_v
    have he2_rat : e2_hi.toRat = B_cand.toRat - tr_lo.toRat - tm_lo.toRat := by
      dsimp only [e2_hi]
      rw [QPair.toRat_sub (QPair.sub_valid hBc_v htr_lo_v) htm_lo_v, QPair.toRat_sub hBc_v htr_lo_v]
    have hEprev_le : ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩ ≤ (e2_hi.toRat : ℝ) := by
      rw [he2_rat]; push_cast; linarith
    by_cases hkill2 : 2 ≤ r.1 ∧ QPair.leB e2_hi (Bp (r.1 - 2)) = true
    · have hleQ := (QPair.leB_iff he2_v (hBp_v (r.1 - 2) (by omega))).mp hkill2.2
      have hleR := Rat.cast_le (K := ℝ).mpr hleQ
      have hBp2 := hBp (r.1 - 2) (by omega)
      have hpref2 : (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) = prefSum t (r.1 - 2) := by
        have hsub : r.1 - 2 + 1 = r.1 - 1 := by omega
        rw [← sum_fin_eq_prefSum t (m := r.1 - 2) (by omega)]
        refine Finset.sum_bij (fun (j : Fin (r.1 - 1)) _ => ⟨j.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      linarith
    · dsimp only [e2_hi] at hkill2
      simp only [hkill2, ↓reduceIte] at hchk
      by_cases hkill1 : r.1 = 1 ∧ QPair.ltB e2_hi (QPair.ofNat 0) = true
      · have hltQ := (QPair.ltB_iff he2_v (QPair.ofNat_valid 0)).mp hkill1.2
        rw [QPair.toRat_ofNat] at hltQ
        have hltR := Rat.cast_lt (K := ℝ).mpr hltQ
        have hsum0 : (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun j _ => by have := j.2; omega
        push_cast at hltR; linarith
      · dsimp only [e2_hi] at hkill1
        simp only [hkill1, ↓reduceIte] at hchk
        have htr_hi_pos : 0 < tr_hi.toRat :=
          lt_of_lt_of_le (by simpa [QPair.toRat_ofNat] using (QPair.ltB_iff (QPair.ofNat_valid 0) htr_lo_v).mp htr_lo_pB)
            ((QPair.leB_iff htr_lo_v htr_hi_v).mp htr_ordB)
        have htm_hi_pos : 0 < tm_hi.toRat :=
          lt_of_lt_of_le (by simpa [QPair.toRat_ofNat] using (QPair.ltB_iff (QPair.ofNat_valid 0) htm_lo_v).mp htm_lo_pB)
            ((QPair.leB_iff htm_lo_v htm_hi_v).mp htm_ordB)
        have h4o_v : fourBOthQP.valid := by decide
        have h4o_n : 0 < fourBOthQP.num := by decide
        have h4t_v : fourBTopQP.valid := by decide
        have h4t_n : 0 < fourBTopQP.num := by decide
        have hac_v : acQP.valid := by decide
        cases useV2 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hchk
          by_cases hmu_le : QPair.leB mu acQP = true
          · simp [hmu_le] at hchk
          · simp only [hmu_le, Bool.false_eq_true, ↓reduceIte] at hchk
            have hmu_gt_ac : (33 / 10 : ℚ) < mu.toRat := by
              by_contra hle; push Not at hle
              exact hmu_le ((QPair.leB_iff hmu_v hac_v).mpr (by rwa [acQP_toRat]))
            have hmu_pos : 0 < mu.toRat := by linarith
            let denQP := QPair.mul M4 B_cand
            have hden_v : denQP.valid := QPair.mul_valid hM4_v hBc_v
            have hden_pos : 0 < denQP.toRat := by rw [QPair.toRat_mul]; exact mul_pos hM4_pos hBc_pos
            have hden_n : 0 < denQP.num := QPair.pos_num_of_lt_zero hden_v hden_pos
            let lamQP := QPair.roundDn (QPair.divPos (QPair.sq B_euQP) denQP) certDen
            have hlam_v : lamQP.valid := QPair.roundDn_valid _ certDen_pos
            by_cases hlam_le : QPair.leB lamQP (QPair.ofNat 0) = true
            · simp [lamQP, denQP, B_euQP, hlam_le] at hchk
            · have hlam_f : QPair.leB (QPair.roundDn (QPair.divPos (QPair.sq (QPair.flagBQP n (r.1 + 1)))
                  (QPair.mul M4 B_cand)) certDen) (QPair.ofNat 0) = false :=
                Bool.eq_false_iff.mpr hlam_le
              simp only [hlam_f, Bool.false_eq_true, ↓reduceIte] at hchk
              have hlam_pos : 0 < lamQP.toRat := by
                by_contra hle; push Not at hle
                exact hlam_le ((QPair.leB_iff hlam_v (QPair.ofNat_valid 0)).mpr
                  (by simpa [QPair.toRat_ofNat] using hle))
              have hlamR_pos : (0 : ℝ) < (lamQP.toRat : ℝ) := Rat.cast_pos.mpr hlam_pos
              have htail := abelTailQP_sound (m := r.1 - 1) (by omega) ht_pos ht_ratio
                (fun j hj => hBp_v j (by omega)) (fun j hj => hBp j (by omega))
                he2_v htm_hi_v hmu_v hlam_v hmu_pos hlam_pos htm_hi hEprev_le
              have htm_mono := hVal_mono_t (mu := (mu.toRat : ℝ)) hlamR_pos (ht_pos ⟨r.1 - 1, by omega⟩) htm_hi
              have htr_mono := hVal_mono_t (mu := (mu.toRat : ℝ)) hlamR_pos (ht_pos r) htr_hi
              rw [← hValQP_toRat_eq hmu_v hlam_v htm_hi_v htm_hi_pos] at htm_mono
              rw [← hValQP_toRat_eq hmu_v hlam_v htr_hi_v htr_hi_pos] at htr_mono
              let tailQP := abelTailQP Bp (r.1 - 1) e2_hi tm_hi mu lamQP
              let t1QP := QPair.divPos (hValQP mu lamQP tm_hi) fourBOthQP
              let t2QP := QPair.divPos (hValQP mu lamQP tr_hi) fourBTopQP
              have htail_v : tailQP.valid := abelTailQP_valid (fun j hj => hBp_v j (by omega)) he2_v
              have ht1_v : t1QP.valid := QPair.divPos_valid (hValQP_valid hmu_v hlam_v htm_hi_v) h4o_n
              have ht2_v : t2QP.valid := QPair.divPos_valid (hValQP_valid hmu_v hlam_v htr_hi_v) h4t_n
              have hchkQ := (QPair.leB_iff (QPair.add_valid (QPair.add_valid htail_v ht1_v) ht2_v)
                (QPair.sub_valid hmu_v hac_v)).mp hchk
              rw [QPair.toRat_add (QPair.add_valid htail_v ht1_v) ht2_v,
                QPair.toRat_add htail_v ht1_v,
                QPair.toRat_divPos (hValQP_valid hmu_v hlam_v htm_hi_v) h4o_v h4o_n,
                QPair.toRat_divPos (hValQP_valid hmu_v hlam_v htr_hi_v) h4t_v h4t_n,
                QPair.toRat_sub hmu_v hac_v, fourBOthQP_toRat, fourBTopQP_toRat, acQP_toRat] at hchkQ
              have hchkR := Rat.cast_le (K := ℝ).mpr hchkQ
              push_cast at hchkR
              have hsum_split : (∑ k : Fin r.1, (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
                  (4 * (1101 / 1250 : ℝ))) =
                  (∑ k : Fin (r.1 - 1), (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
                    (4 * (1101 / 1250 : ℝ))) +
                  (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨r.1 - 1, by omega⟩)) ^ 2 /
                    (4 * (1101 / 1250 : ℝ)) := by
                have hcast : (∑ k : Fin r.1, (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
                    (4 * (1101 / 1250 : ℝ))) =
                    ∑ k : Fin ((r.1 - 1) + 1), (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
                      (4 * (1101 / 1250 : ℝ)) :=
                  Finset.sum_bij (fun (k : Fin r.1) _ => ⟨k.1, by omega⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
                rw [hcast, Fin.sum_univ_castSucc]; rfl
              have hdual : (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) +
                  (∑ k : Fin r.1, (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
                    (4 * (1101 / 1250 : ℝ))) ≤ (mu.toRat : ℝ) - (33 / 10 : ℝ) := by
                rw [hsum_split]
                have h1 := div_le_div_of_nonneg_right htm_mono (by norm_num : (0 : ℝ) ≤ 4 * (1101 / 1250 : ℝ))
                have h2 := div_le_div_of_nonneg_right htr_mono (by norm_num : (0 : ℝ) ≤ 4 * (23 / 10 : ℝ))
                linarith
              have hcontra := hl4_std r (lamQP.toRat : ℝ) (mu.toRat : ℝ) hlamR_pos hdual
              have hlam_leQ : lamQP.toRat ≤ (flagB n (r.1 + 1)) ^ 2 / (M4.toRat * B_cand.toRat) := by
                have h1 := QPair.toRat_roundDn_le (QPair.divPos_valid (QPair.sq_valid hBeu_v) hden_n) certDen_pos
                rw [QPair.toRat_divPos (QPair.sq_valid hBeu_v) hden_v hden_n,
                  QPair.toRat_sq, QPair.toRat_mul, hBeu_eq] at h1
                exact h1
              have hlam_leR : (lamQP.toRat : ℝ) ≤ (flagB n (r.1 + 1) : ℝ) ^ 2 / ((M4.toRat : ℝ) * (B_cand.toRat : ℝ)) := by
                have h := Rat.cast_le (K := ℝ).mpr hlam_leQ; push_cast at h; exact h
              have hM4B_pos : 0 < (M4.toRat : ℝ) * (B_cand.toRat : ℝ) :=
                mul_pos (Rat.cast_pos.mpr hM4_pos) (Rat.cast_pos.mpr hBc_pos)
              have hlam_mul : (M4.toRat : ℝ) * (B_cand.toRat : ℝ) * (lamQP.toRat : ℝ) ≤ (flagB n (r.1 + 1) : ℝ) ^ 2 := by
                have h := (le_div_iff₀ hM4B_pos).mp hlam_leR; rw [mul_comm] at h; exact h
              have hM4_posR : (0 : ℝ) < (M4.toRat : ℝ) := Rat.cast_pos.mpr hM4_pos
              have hprod_le : (M4.toRat : ℝ) * prefSum t r.1 * (lamQP.toRat : ℝ) ≤
                  (M4.toRat : ℝ) * (B_cand.toRat : ℝ) * (lamQP.toRat : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEr_le (le_of_lt hM4_posR))
                  (le_of_lt hlamR_pos)
              linarith
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hord : QPair.leB tr_hi tm_lo = false
          · simp [hord] at hchk
          · simp only [hord] at hchk
            have hordT : QPair.leB tr_hi tm_lo = true := Bool.eq_true_of_not_eq_false hord
            have htr_le_tm : t r ≤ t ⟨r.1 - 1, by omega⟩ :=
              le_trans htr_hi (le_trans (Rat.cast_le.mpr ((QPair.leB_iff htr_hi_v htm_lo_v).mp hordT)) htm_lo)
            let e_v2_hi := QPair.add B_cand (QPair.mul (QPair.mkQ 5 3) (QPair.sub tr_hi tm_lo))
            have hev2_v : e_v2_hi.valid :=
              QPair.add_valid hBc_v (QPair.mul_valid (by decide) (QPair.sub_valid htr_hi_v htm_lo_v))
            have hev2_rat : e_v2_hi.toRat = B_cand.toRat + (5 / 3 : ℚ) * (tr_hi.toRat - tm_lo.toRat) := by
              dsimp only [e_v2_hi]
              rw [QPair.toRat_add hBc_v (QPair.mul_valid (by decide) (QPair.sub_valid htr_hi_v htm_lo_v)),
                QPair.toRat_mul, QPair.toRat_mkQ, QPair.toRat_sub htr_hi_v htm_lo_v]
              push_cast; rfl
            let V2 : ℝ := (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩
            let Eprev : ℝ := ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩
            have hEv2_le : Eprev + V2 ≤ (e_v2_hi.toRat : ℝ) := by
              rw [hev2_rat]; dsimp only [Eprev, V2]; push_cast; linarith
            by_cases hev2_kill : QPair.leB e_v2_hi B_euQP = true
            · have hleQ := (QPair.leB_iff hev2_v hBeu_v).mp hev2_kill
              rw [hBeu_eq] at hleQ
              have hleR := Rat.cast_le (K := ℝ).mpr hleQ
              have hv2_r := hv2_all r hr1
              dsimp only [Eprev, V2] at hEv2_le
              linarith
            · dsimp only [e_v2_hi, B_euQP] at hev2_kill
              simp only [hev2_kill] at hchk
              let v2_hi := QPair.sub (QPair.mul (QPair.mkQ 8 3) tr_hi) (QPair.mul (QPair.mkQ 2 3) tm_lo)
              have hv2_v : v2_hi.valid :=
                QPair.sub_valid (QPair.mul_valid (by decide) htr_hi_v) (QPair.mul_valid (by decide) htm_lo_v)
              have hv2_rat : v2_hi.toRat = (8 / 3 : ℚ) * tr_hi.toRat - (2 / 3 : ℚ) * tm_lo.toRat := by
                dsimp only [v2_hi]
                rw [QPair.toRat_sub (QPair.mul_valid (by decide) htr_hi_v) (QPair.mul_valid (by decide) htm_lo_v),
                  QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_mkQ, QPair.toRat_mkQ]
                push_cast; rfl
              have hlov := ht_ratio ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
              have hidx : (⟨(⟨r.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by dsimp; omega⟩ : Fin (n - 1)) = r :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hlov
              have hV2_pos : 0 < V2 := by have := ht_pos ⟨r.1 - 1, by omega⟩; dsimp only [V2]; linarith
              have hV2_le : V2 ≤ (v2_hi.toRat : ℝ) := by rw [hv2_rat]; dsimp only [V2]; push_cast; linarith
              by_cases hv2_kill : QPair.leB v2_hi (QPair.ofNat 0) = true
              · have hleQ := (QPair.leB_iff hv2_v (QPair.ofNat_valid 0)).mp hv2_kill
                rw [QPair.toRat_ofNat] at hleQ
                have hleR := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at hleR; linarith
              · dsimp only [v2_hi] at hv2_kill
                simp only [hv2_kill] at hchk
                have hv2_posQ : 0 < v2_hi.toRat := Rat.cast_pos.mp (lt_of_lt_of_le hV2_pos hV2_le)
                by_cases hmu_le : QPair.leB mu acQP = true
                · simp [hmu_le] at hchk
                · simp only [hmu_le, Bool.false_eq_true, ↓reduceIte] at hchk
                  have hmu_gt_ac : (33 / 10 : ℚ) < mu.toRat := by
                    by_contra hle; push Not at hle
                    exact hmu_le ((QPair.leB_iff hmu_v hac_v).mpr (by rwa [acQP_toRat]))
                  have hmu_pos : 0 < mu.toRat := by linarith
                  have hev2_posR : (0 : ℝ) < (e_v2_hi.toRat : ℝ) := by
                    have h1 := hv2_all r hr1
                    have h2 : (0 : ℝ) ≤ (flagB n (r.1 + 1) : ℝ) := by
                      unfold flagB; positivity
                    dsimp only [Eprev, V2] at hEv2_le; linarith
                  have hev2_posQ : 0 < e_v2_hi.toRat := Rat.cast_pos.mp hev2_posR
                  let denQP := QPair.mul M4 e_v2_hi
                  have hden_v : denQP.valid := QPair.mul_valid hM4_v hev2_v
                  have hden_pos : 0 < denQP.toRat := by rw [QPair.toRat_mul]; exact mul_pos hM4_pos hev2_posQ
                  have hden_n : 0 < denQP.num := QPair.pos_num_of_lt_zero hden_v hden_pos
                  let lamQP := QPair.roundDn (QPair.divPos (QPair.sq B_euQP) denQP) certDen
                  have hlam_v : lamQP.valid := QPair.roundDn_valid _ certDen_pos
                  by_cases hlam_le : QPair.leB lamQP (QPair.ofNat 0) = true
                  · simp [lamQP, denQP, e_v2_hi, B_euQP, hlam_le] at hchk
                  · have hlam_f : QPair.leB (QPair.roundDn (QPair.divPos (QPair.sq (QPair.flagBQP n (r.1 + 1)))
                        (QPair.mul M4 (QPair.add B_cand (QPair.mul (QPair.mkQ 5 3) (QPair.sub tr_hi tm_lo)))))
                        certDen) (QPair.ofNat 0) = false :=
                      Bool.eq_false_iff.mpr hlam_le
                    simp only [hlam_f, Bool.false_eq_true, ↓reduceIte] at hchk
                    have hlam_pos : 0 < lamQP.toRat := by
                      by_contra hle; push Not at hle
                      exact hlam_le ((QPair.leB_iff hlam_v (QPair.ofNat_valid 0)).mpr
                        (by simpa [QPair.toRat_ofNat] using hle))
                    have hlamR_pos : (0 : ℝ) < (lamQP.toRat : ℝ) := Rat.cast_pos.mpr hlam_pos
                    have htail := abelTailQP_sound (m := r.1 - 1) (by omega) ht_pos ht_ratio
                      (fun j hj => hBp_v j (by omega)) (fun j hj => hBp j (by omega))
                      he2_v htm_hi_v hmu_v hlam_v hmu_pos hlam_pos htm_hi hEprev_le
                    have hv2_mono := hVal_mono_t (mu := (mu.toRat : ℝ)) hlamR_pos hV2_pos hV2_le
                    rw [← hValQP_toRat_eq hmu_v hlam_v hv2_v hv2_posQ] at hv2_mono
                    let tailQP := abelTailQP Bp (r.1 - 1) e2_hi tm_hi mu lamQP
                    let t2QP := QPair.divPos (hValQP mu lamQP v2_hi) fourBTopQP
                    have htail_v : tailQP.valid := abelTailQP_valid (fun j hj => hBp_v j (by omega)) he2_v
                    have ht2_v : t2QP.valid := QPair.divPos_valid (hValQP_valid hmu_v hlam_v hv2_v) h4t_n
                    have hchkQ := (QPair.leB_iff (QPair.add_valid htail_v ht2_v)
                      (QPair.sub_valid hmu_v hac_v)).mp hchk
                    rw [QPair.toRat_add htail_v ht2_v,
                      QPair.toRat_divPos (hValQP_valid hmu_v hlam_v hv2_v) h4t_v h4t_n,
                      QPair.toRat_sub hmu_v hac_v, fourBTopQP_toRat, acQP_toRat] at hchkQ
                    have hchkR := Rat.cast_le (K := ℝ).mpr hchkQ
                    push_cast at hchkR
                    have hdual : (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) +
                        (∑ k : Fin (r.1 - 1), (max 0 ((mu.toRat : ℝ) - (lamQP.toRat : ℝ) / t ⟨k.1, by omega⟩)) ^ 2 /
                          (4 * (1101 / 1250 : ℝ))) ≤ (mu.toRat : ℝ) - (33 / 10 : ℝ) := by
                      have h1 := div_le_div_of_nonneg_right hv2_mono (by norm_num : (0 : ℝ) ≤ 4 * (23 / 10 : ℝ))
                      linarith
                    have hcontra := hl4_v2 r hr1 htr_le_tm (lamQP.toRat : ℝ) (mu.toRat : ℝ) hlamR_pos hdual
                    have hlam_leQ : lamQP.toRat ≤ (flagB n (r.1 + 1)) ^ 2 / (M4.toRat * e_v2_hi.toRat) := by
                      have h1 := QPair.toRat_roundDn_le (QPair.divPos_valid (QPair.sq_valid hBeu_v) hden_n) certDen_pos
                      rw [QPair.toRat_divPos (QPair.sq_valid hBeu_v) hden_v hden_n,
                        QPair.toRat_sq, QPair.toRat_mul, hBeu_eq] at h1
                      exact h1
                    have hlam_leR : (lamQP.toRat : ℝ) ≤
                        (flagB n (r.1 + 1) : ℝ) ^ 2 / ((M4.toRat : ℝ) * (e_v2_hi.toRat : ℝ)) := by
                      have h := Rat.cast_le (K := ℝ).mpr hlam_leQ; push_cast at h; exact h
                    have hM4E_pos : 0 < (M4.toRat : ℝ) * (e_v2_hi.toRat : ℝ) :=
                      mul_pos (Rat.cast_pos.mpr hM4_pos) hev2_posR
                    have hlam_mul : (M4.toRat : ℝ) * (e_v2_hi.toRat : ℝ) * (lamQP.toRat : ℝ) ≤
                        (flagB n (r.1 + 1) : ℝ) ^ 2 := by
                      have h := (le_div_iff₀ hM4E_pos).mp hlam_leR; rw [mul_comm] at h; exact h
                    have hM4_posR : (0 : ℝ) < (M4.toRat : ℝ) := Rat.cast_pos.mpr hM4_pos
                    dsimp only [Eprev, V2] at hEv2_le
                    have hprod_le : (M4.toRat : ℝ) *
                        ((∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) +
                          ((8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩)) * (lamQP.toRat : ℝ) ≤
                        (M4.toRat : ℝ) * (e_v2_hi.toRat : ℝ) * (lamQP.toRat : ℝ) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEv2_le (le_of_lt hM4_posR))
                        (le_of_lt hlamR_pos)
                    linarith
  · simp [hbox] at hchk

/-- Check that `pieces : List (QPair × QPair × Bool)` covers `(cur, tm_max]`. -/
def checkTmChainQP (r : ℕ) (Bp : ℕ → QPair) (B_cand B_eu M4 tr_lo tr_hi tm_max : QPair) :
    QPair → List (QPair × QPair × Bool) → Bool
  | cur, [] => QPair.leB tm_max cur
  | cur, (tm_hi, mu, useV2) :: rest =>
    checkBox2DQP r Bp B_cand B_eu M4 tr_lo tr_hi cur tm_hi mu useV2 &&
      checkTmChainQP r Bp B_cand B_eu M4 tr_lo tr_hi tm_max tm_hi rest

/-- Check that `slices : List (QPair × List (QPair × QPair × Bool))` covers `(cur, tr_max]`. -/
def checkTrChainQP (r : ℕ) (Bp : ℕ → QPair) (B_cand B_eu M4 tr_max : QPair) :
    QPair → List (QPair × List (QPair × QPair × Bool)) → Bool
  | cur, [] => QPair.leB tr_max cur
  | cur, (tr_hi, tmPieces) :: rest =>
    let z := QPair.ofNat 0
    let bp_prev2 := if 2 ≤ r then Bp (r - 2) else z
    let tm_min := QPair.roundDn (QPair.divPos (QPair.maxQ (Bp (r - 1)) (QPair.sub B_eu tr_hi)) (QPair.geomUp r)) certDen
    let tm_max := QPair.roundUp (QPair.minQ (QPair.mul (QPair.mkQ 4 3) tr_hi)
      (QPair.minQ (QPair.sub (QPair.sub B_cand cur) bp_prev2)
        (QPair.add tr_hi (QPair.mul (QPair.mkQ 3 5) (QPair.sub B_cand B_eu))))) certDen
    decide (0 < cur.den ∧ 0 < tr_hi.den) && QPair.ltB z cur && QPair.leB cur tr_hi &&
      (QPair.leB tm_max tm_min ||
        (QPair.ltB z tm_min && checkTmChainQP r Bp B_cand B_eu M4 cur tr_hi tm_max tm_min tmPieces)) &&
      checkTrChainQP r Bp B_cand B_eu M4 tr_max tr_hi rest

/-- Top-level kernel-fast single-step `L₄ + 2D-Voronoi` booster certificate checker for step `r`. -/
def checkL4StepQP (n r : ℕ) (Bp : ℕ → QPair) (B_cand M4 : QPair)
    (slices : List (QPair × List (QPair × QPair × Bool))) : Bool :=
  let d := n - 1
  let z := QPair.ofNat 0
  let B_eu := QPair.flagBQP n (r + 1)
  if QPair.leB B_cand B_eu then true
  else
    let tr_min := QPair.roundDn (QPair.divPos B_eu (QPair.geomUp (r + 1))) certDen
    let diffB := QPair.sub B_cand (Bp (r - 1))
    let tr_max_raw := if r = d - 1 then QPair.minQ diffB (QPair.mkQ 1 3) else diffB
    let tr_max := QPair.roundUp tr_max_raw certDen
    QPair.ltB z B_eu && QPair.ltB z B_cand && QPair.ltB z M4 &&
      (QPair.leB tr_max tr_min ||
        (QPair.ltB z tr_min && checkTrChainQP r Bp B_cand B_eu M4 tr_max tr_min slices))

theorem checkTmChainQP_sound {n : ℕ} (hn : 4 ≤ n)
    {t : Fin (n - 1) → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_ratio : ∀ j : Fin (n - 1), ∀ hj : j.1 + 1 < n - 1, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hv2_all : ∀ r : Fin (n - 1), 1 ≤ r.1 →
      (flagB n (r.1 + 1) : ℝ) <
        (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) +
          (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩)
    {M4 : QPair} (hM4_v : M4.valid) (hM4_pos : 0 < M4.toRat)
    (hl4_std : ∀ r : Fin (n - 1), ∀ lam mu : ℝ, 0 < lam →
      (max 0 (mu - lam / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin r.1, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * prefSum t r.1 * lam)
    (hl4_v2 : ∀ r : Fin (n - 1), 1 ≤ r.1 → t r ≤ t ⟨r.1 - 1, by omega⟩ → ∀ lam mu : ℝ, 0 < lam →
      let V2 : ℝ := (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩
      let Eprev : ℝ := ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩
      (max 0 (mu - lam / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin (r.1 - 1), (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * (Eprev + V2) * lam)
    {r : Fin (n - 1)} (hr1 : 1 ≤ r.1)
    {Bp : ℕ → QPair} (hBp_v : ∀ j < r.1, (Bp j).valid)
    (hBp : ∀ j : ℕ, j < r.1 → ((Bp j).toRat : ℝ) < prefSum t j)
    {B_cand tr_lo tr_hi tm_max : QPair}
    (hBc_v : B_cand.valid) (hBc_pos : 0 < B_cand.toRat) (htm_max_v : tm_max.valid)
    (hEr_le : prefSum t r.1 ≤ (B_cand.toRat : ℝ))
    (htr_lo : (tr_lo.toRat : ℝ) ≤ t r) (htr_hi : t r ≤ (tr_hi.toRat : ℝ))
    (htm_max : t ⟨r.1 - 1, by omega⟩ ≤ (tm_max.toRat : ℝ)) :
    ∀ (pieces : List (QPair × QPair × Bool)) (cur : QPair), cur.valid →
      (cur.toRat : ℝ) < t ⟨r.1 - 1, by omega⟩ →
      checkTmChainQP r.1 Bp B_cand (QPair.flagBQP n (r.1 + 1)) M4 tr_lo tr_hi tm_max cur pieces = true →
      False := by
  intro pieces
  induction pieces with
  | nil =>
    intro cur hcur_v hcur hchk
    simp only [checkTmChainQP] at hchk
    have hle := Rat.cast_le (K := ℝ).mpr ((QPair.leB_iff htm_max_v hcur_v).mp hchk)
    linarith
  | cons hd rest ih =>
    rcases hd with ⟨tm_hi, mu, useV2⟩
    intro cur _ hcur hchk
    simp only [checkTmChainQP, Bool.and_eq_true] at hchk
    have htm_hi_v : tm_hi.valid := by
      have h1 := hchk.1
      unfold checkBox2DQP at h1; dsimp only at h1
      by_cases hneg : (0 < tr_lo.den ∧ 0 < tr_hi.den ∧ 0 < cur.den ∧ 0 < tm_hi.den ∧ 0 < mu.den ∧
          QPair.ltB (QPair.ofNat 0) tr_lo = true ∧ QPair.leB tr_lo tr_hi = true ∧
          QPair.ltB (QPair.ofNat 0) cur = true ∧ QPair.leB cur tm_hi = true)
      · exact hneg.2.2.2.1
      · simp [hneg] at h1
    by_cases hle : t ⟨r.1 - 1, by omega⟩ ≤ (tm_hi.toRat : ℝ)
    · exact checkBox2DQP_sound hn ht_pos ht_ratio hv2_all hM4_v hM4_pos hl4_std hl4_v2 hr1
        hBp_v hBp hBc_v hBc_pos hEr_le htr_lo htr_hi (le_of_lt hcur) hle hchk.1
    · exact ih tm_hi htm_hi_v (lt_of_not_ge hle) hchk.2

theorem checkTrChainQP_sound {n : ℕ} (hn : 4 ≤ n)
    {t : Fin (n - 1) → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_ratio : ∀ j : Fin (n - 1), ∀ hj : j.1 + 1 < n - 1, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hv2_all : ∀ r : Fin (n - 1), 1 ≤ r.1 →
      (flagB n (r.1 + 1) : ℝ) <
        (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) +
          (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩)
    {M4 : QPair} (hM4_v : M4.valid) (hM4_pos : 0 < M4.toRat)
    (hl4_std : ∀ r : Fin (n - 1), ∀ lam mu : ℝ, 0 < lam →
      (max 0 (mu - lam / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin r.1, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * prefSum t r.1 * lam)
    (hl4_v2 : ∀ r : Fin (n - 1), 1 ≤ r.1 → t r ≤ t ⟨r.1 - 1, by omega⟩ → ∀ lam mu : ℝ, 0 < lam →
      let V2 : ℝ := (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩
      let Eprev : ℝ := ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩
      (max 0 (mu - lam / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin (r.1 - 1), (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * (Eprev + V2) * lam)
    {r : Fin (n - 1)} (hr1 : 1 ≤ r.1)
    (heu_r : (flagB n (r.1 + 1) : ℝ) < prefSum t r.1)
    {Bp : ℕ → QPair} (hBp_v : ∀ j < r.1, (Bp j).valid)
    (hBp : ∀ j : ℕ, j < r.1 → ((Bp j).toRat : ℝ) < prefSum t j)
    {B_cand tr_max : QPair}
    (hBc_v : B_cand.valid) (hBc_pos : 0 < B_cand.toRat) (htr_max_v : tr_max.valid)
    (hEr_le : prefSum t r.1 ≤ (B_cand.toRat : ℝ))
    (htr_max : t r ≤ (tr_max.toRat : ℝ)) :
    ∀ (slices : List (QPair × List (QPair × QPair × Bool))) (cur : QPair), cur.valid →
      (cur.toRat : ℝ) < t r →
      checkTrChainQP r.1 Bp B_cand (QPair.flagBQP n (r.1 + 1)) M4 tr_max cur slices = true →
      False := by
  intro slices
  induction slices with
  | nil =>
    intro cur hcur_v hcur hchk
    simp only [checkTrChainQP] at hchk
    have hle := Rat.cast_le (K := ℝ).mpr ((QPair.leB_iff htr_max_v hcur_v).mp hchk)
    linarith
  | cons hd rest ih =>
    rcases hd with ⟨tr_hi, tmPieces⟩
    intro cur hcur_v hcur hchk
    simp only [checkTrChainQP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨_, htr_hi_v⟩, _⟩, _⟩, htm_branch⟩, hrest⟩
    by_cases hle : t r ≤ (tr_hi.toRat : ℝ)
    · let B_euQP := QPair.flagBQP n (r.1 + 1)
      have hBeu_v : B_euQP.valid := QPair.flagBQP_valid (by omega)
      have hBeu_eq : B_euQP.toRat = flagB n (r.1 + 1) := QPair.toRat_flagBQP (by omega)
      let bp_prev2 := if 2 ≤ r.1 then Bp (r.1 - 2) else QPair.ofNat 0
      have hbp2_v : bp_prev2.valid := by
        dsimp only [bp_prev2]; split_ifs; exact hBp_v (r.1 - 2) (by omega); exact QPair.ofNat_valid 0
      have hgu_posQ : 0 < (QPair.geomUp r.1).toRat := geomUp_pos hr1
      have hgu_num : 0 < (QPair.geomUp r.1).num := QPair.pos_num_of_lt_zero (QPair.geomUp_valid _) hgu_posQ
      have hgu_posR : (0 : ℝ) < ((QPair.geomUp r.1).toRat : ℝ) := Rat.cast_pos.mpr hgu_posQ
      let tm_min_raw := QPair.divPos (QPair.maxQ (Bp (r.1 - 1)) (QPair.sub B_euQP tr_hi)) (QPair.geomUp r.1)
      let tm_min := QPair.roundDn tm_min_raw certDen
      have htm_min_raw_v : tm_min_raw.valid :=
        QPair.divPos_valid (QPair.maxQ_valid (hBp_v (r.1 - 1) (by omega)) (QPair.sub_valid hBeu_v htr_hi_v)) hgu_num
      have htm_min_v : tm_min.valid := QPair.roundDn_valid _ certDen_pos
      let ub1 := QPair.mul (QPair.mkQ 4 3) tr_hi
      let ub2 := QPair.sub (QPair.sub B_cand cur) bp_prev2
      let ub3 := QPair.add tr_hi (QPair.mul (QPair.mkQ 3 5) (QPair.sub B_cand B_euQP))
      have hub1_v : ub1.valid := QPair.mul_valid (by decide) htr_hi_v
      have hub2_v : ub2.valid := QPair.sub_valid (QPair.sub_valid hBc_v hcur_v) hbp2_v
      have hub3_v : ub3.valid := QPair.add_valid htr_hi_v (QPair.mul_valid (by decide) (QPair.sub_valid hBc_v hBeu_v))
      let tm_max_raw := QPair.minQ ub1 (QPair.minQ ub2 ub3)
      let tm_max := QPair.roundUp tm_max_raw certDen
      have htm_max_raw_v : tm_max_raw.valid := QPair.minQ_valid hub1_v (QPair.minQ_valid hub2_v hub3_v)
      have htm_max_v : tm_max.valid := QPair.roundUp_valid _ certDen_pos
      -- Lower bound `tm_min < t (r - 1)`
      have hEr_split := prefSum_sub_one t r hr1
      have hpref_m_le := prefSum_le_geomUp_mul ht_ratio (r.1 - 1) (by omega)
      have hsub_r : r.1 - 1 + 1 = r.1 := by omega
      rw [hsub_r] at hpref_m_le
      have hpref_m_gt1 : ((Bp (r.1 - 1)).toRat : ℝ) < prefSum t (r.1 - 1) := hBp (r.1 - 1) (by omega)
      have hpref_m_gt2 : (flagB n (r.1 + 1) : ℝ) - (tr_hi.toRat : ℝ) < prefSum t (r.1 - 1) := by linarith
      have htm_gt_raw : (tm_min_raw.toRat : ℝ) < t ⟨r.1 - 1, by omega⟩ := by
        dsimp only [tm_min_raw]
        rw [QPair.toRat_divPos (QPair.maxQ_valid (hBp_v (r.1 - 1) (by omega)) (QPair.sub_valid hBeu_v htr_hi_v))
            (QPair.geomUp_valid _) hgu_num,
          QPair.toRat_maxQ (hBp_v (r.1 - 1) (by omega)) (QPair.sub_valid hBeu_v htr_hi_v),
          QPair.toRat_sub hBeu_v htr_hi_v, hBeu_eq]
        push_cast; rw [div_lt_iff₀ hgu_posR, mul_comm]
        have hmax_lt : max ((Bp (r.1 - 1)).toRat : ℝ) ((flagB n (r.1 + 1) : ℝ) - (tr_hi.toRat : ℝ)) <
            prefSum t (r.1 - 1) := max_lt hpref_m_gt1 hpref_m_gt2
        linarith
      have htm_gt_min : (tm_min.toRat : ℝ) < t ⟨r.1 - 1, by omega⟩ :=
        lt_of_le_of_lt (Rat.cast_le.mpr (QPair.toRat_roundDn_le htm_min_raw_v certDen_pos)) htm_gt_raw
      -- Upper bounds `t (r - 1) ≤ tm_max`
      have hE2_split := prefSum_split2 t r hr1
      have htm_ub1 : t ⟨r.1 - 1, by omega⟩ ≤ (ub1.toRat : ℝ) := by
        dsimp only [ub1]; rw [QPair.toRat_mul, QPair.toRat_mkQ]; push_cast
        have hlov := ht_ratio ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨r.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by dsimp; omega⟩ : Fin (n - 1)) = r :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hlov; linarith
      have htm_ub2 : t ⟨r.1 - 1, by omega⟩ ≤ (ub2.toRat : ℝ) := by
        dsimp only [ub2]
        rw [QPair.toRat_sub (QPair.sub_valid hBc_v hcur_v) hbp2_v, QPair.toRat_sub hBc_v hcur_v]
        push_cast
        by_cases hr2 : 2 ≤ r.1
        · have hbp : (bp_prev2.toRat : ℝ) = ((Bp (r.1 - 2)).toRat : ℝ) := by dsimp [bp_prev2]; simp [hr2]
          rw [hbp]
          have hBp2 := hBp (r.1 - 2) (by omega)
          have hpref2 : (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) = prefSum t (r.1 - 2) := by
            rw [← sum_fin_eq_prefSum t (m := r.1 - 2) (by omega)]
            refine Finset.sum_bij (fun (j : Fin (r.1 - 1)) _ => ⟨j.1, by omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          linarith
        · have hbp : (bp_prev2.toRat : ℝ) = 0 := by dsimp [bp_prev2]; simp [hr2, QPair.toRat_ofNat]
          rw [hbp]
          have h0 : (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) = 0 :=
            Finset.sum_eq_zero fun j _ => by have := j.2; omega
          linarith
      have htm_ub3 : t ⟨r.1 - 1, by omega⟩ ≤ (ub3.toRat : ℝ) := by
        dsimp only [ub3]
        rw [QPair.toRat_add htr_hi_v (QPair.mul_valid (by decide) (QPair.sub_valid hBc_v hBeu_v)),
          QPair.toRat_mul, QPair.toRat_mkQ, QPair.toRat_sub hBc_v hBeu_v, hBeu_eq]
        push_cast
        have hv2_r := hv2_all r hr1
        linarith
      have htm_le_max : t ⟨r.1 - 1, by omega⟩ ≤ (tm_max.toRat : ℝ) := by
        have hle_min : t ⟨r.1 - 1, by omega⟩ ≤ (tm_max_raw.toRat : ℝ) := by
          dsimp only [tm_max_raw]
          rw [QPair.toRat_minQ hub1_v (QPair.minQ_valid hub2_v hub3_v), QPair.toRat_minQ hub2_v hub3_v,
            Rat.cast_min, Rat.cast_min]
          exact le_min htm_ub1 (le_min htm_ub2 htm_ub3)
        exact le_trans hle_min (Rat.cast_le.mpr (QPair.le_toRat_roundUp htm_max_raw_v certDen_pos))
      rcases htm_branch with h_empty | ⟨_, htm_ok⟩
      · have hle_m := Rat.cast_le (K := ℝ).mpr ((QPair.leB_iff htm_max_v htm_min_v).mp h_empty)
        linarith
      · exact checkTmChainQP_sound hn ht_pos ht_ratio hv2_all hM4_v hM4_pos hl4_std hl4_v2 hr1
          hBp_v hBp hBc_v hBc_pos htm_max_v hEr_le (le_of_lt hcur) hle htm_le_max tmPieces
          tm_min htm_min_v htm_gt_min htm_ok
    · exact ih tr_hi htr_hi_v (lt_of_not_ge hle) hrest

/-- **Main Step Soundness Theorem for `checkL4StepQP`:**
if `checkL4StepQP n r Bp B_cand M4 slices = true`, then `(B_cand.toRat : ℝ) < prefSum t r`. -/
theorem checkL4StepQP_sound {n : ℕ} (hn : 4 ≤ n)
    {t : Fin (n - 1) → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_ratio : ∀ j : Fin (n - 1), ∀ hj : j.1 + 1 < n - 1, (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (ht_cap : t ⟨n - 2, by omega⟩ ≤ (1 / 3 : ℝ))
    (heu_all : ∀ r : Fin (n - 1), (flagB n (r.1 + 1) : ℝ) < prefSum t r.1)
    (hv2_all : ∀ r : Fin (n - 1), 1 ≤ r.1 →
      (flagB n (r.1 + 1) : ℝ) <
        (∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩) +
          (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩)
    {M4 : QPair} (hM4_v : M4.valid)
    (hl4_std : ∀ r : Fin (n - 1), ∀ lam mu : ℝ, 0 < lam →
      (max 0 (mu - lam / t r)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin r.1, (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * prefSum t r.1 * lam)
    (hl4_v2 : ∀ r : Fin (n - 1), 1 ≤ r.1 → t r ≤ t ⟨r.1 - 1, by omega⟩ → ∀ lam mu : ℝ, 0 < lam →
      let V2 : ℝ := (8 / 3 : ℝ) * t r - (2 / 3 : ℝ) * t ⟨r.1 - 1, by omega⟩
      let Eprev : ℝ := ∑ j : Fin (r.1 - 1), t ⟨j.1, by omega⟩
      (max 0 (mu - lam / V2)) ^ 2 / (4 * (23 / 10 : ℝ)) +
        (∑ k : Fin (r.1 - 1), (max 0 (mu - lam / t ⟨k.1, by omega⟩)) ^ 2 / (4 * (1101 / 1250 : ℝ))) ≤
          mu - (33 / 10 : ℝ) →
      (flagB n (r.1 + 1) : ℝ) ^ 2 < (M4.toRat : ℝ) * (Eprev + V2) * lam)
    {r : Fin (n - 1)} (hr1 : 1 ≤ r.1)
    {Bp : ℕ → QPair} (hBp_v : ∀ j < r.1, (Bp j).valid)
    (hBp : ∀ j : ℕ, j < r.1 → ((Bp j).toRat : ℝ) < prefSum t j)
    {B_cand : QPair} (hBc_v : B_cand.valid)
    {slices : List (QPair × List (QPair × QPair × Bool))}
    (hchk : checkL4StepQP n r.1 Bp B_cand M4 slices = true) :
    (B_cand.toRat : ℝ) < prefSum t r.1 := by
  let B_euQP := QPair.flagBQP n (r.1 + 1)
  have hBeu_v : B_euQP.valid := QPair.flagBQP_valid (by omega)
  have hBeu_eq : B_euQP.toRat = flagB n (r.1 + 1) := QPair.toRat_flagBQP (by omega)
  unfold checkL4StepQP at hchk
  dsimp only at hchk
  by_cases hle_eu : QPair.leB B_cand B_euQP = true
  · have hleQ := (QPair.leB_iff hBc_v hBeu_v).mp hle_eu
    rw [hBeu_eq] at hleQ
    exact lt_of_le_of_lt (Rat.cast_le.mpr hleQ) (heu_all r)
  · dsimp only [B_euQP] at hle_eu
    simp only [hle_eu, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
    rcases hchk with ⟨⟨⟨_, hBc_pB⟩, hM4_pB⟩, htr_branch⟩
    have hBc_pos : 0 < B_cand.toRat := by
      simpa [QPair.toRat_ofNat] using (QPair.ltB_iff (QPair.ofNat_valid 0) hBc_v).mp hBc_pB
    have hM4_pos : 0 < M4.toRat := by
      simpa [QPair.toRat_ofNat] using (QPair.ltB_iff (QPair.ofNat_valid 0) hM4_v).mp hM4_pB
    by_contra hnot
    have hEr_le : prefSum t r.1 ≤ (B_cand.toRat : ℝ) := le_of_not_gt hnot
    have hgu_posQ : 0 < (QPair.geomUp (r.1 + 1)).toRat := geomUp_pos (by omega)
    have hgu_num : 0 < (QPair.geomUp (r.1 + 1)).num := QPair.pos_num_of_lt_zero (QPair.geomUp_valid _) hgu_posQ
    have hgu_posR : (0 : ℝ) < ((QPair.geomUp (r.1 + 1)).toRat : ℝ) := Rat.cast_pos.mpr hgu_posQ
    let tr_min_raw := QPair.divPos B_euQP (QPair.geomUp (r.1 + 1))
    let tr_min := QPair.roundDn tr_min_raw certDen
    have htr_min_raw_v : tr_min_raw.valid := QPair.divPos_valid hBeu_v hgu_num
    have htr_min_v : tr_min.valid := QPair.roundDn_valid _ certDen_pos
    let diffB := QPair.sub B_cand (Bp (r.1 - 1))
    have hdiff_v : diffB.valid := QPair.sub_valid hBc_v (hBp_v (r.1 - 1) (by omega))
    let tr_max_raw := if r.1 = n - 1 - 1 then QPair.minQ diffB (QPair.mkQ 1 3) else diffB
    have htr_max_raw_v : tr_max_raw.valid := by
      dsimp only [tr_max_raw]; split_ifs
      · exact QPair.minQ_valid hdiff_v (by decide)
      · exact hdiff_v
    let tr_max := QPair.roundUp tr_max_raw certDen
    have htr_max_v : tr_max.valid := QPair.roundUp_valid _ certDen_pos
    have hpref_r_le := prefSum_le_geomUp_mul ht_ratio r.1 r.2
    have htr_gt_raw : (tr_min_raw.toRat : ℝ) < t r := by
      dsimp only [tr_min_raw]
      rw [QPair.toRat_divPos hBeu_v (QPair.geomUp_valid _) hgu_num, hBeu_eq]
      push_cast; rw [div_lt_iff₀ hgu_posR, mul_comm]
      have h1 := heu_all r
      have hidx : (⟨r.1, r.2⟩ : Fin (n - 1)) = r := Fin.eta r r.2
      rw [hidx] at hpref_r_le; linarith
    have htr_gt_min : (tr_min.toRat : ℝ) < t r :=
      lt_of_le_of_lt (Rat.cast_le.mpr (QPair.toRat_roundDn_le htr_min_raw_v certDen_pos)) htr_gt_raw
    have hEr_split := prefSum_sub_one t r hr1
    have htr_lt_diff : t r < (diffB.toRat : ℝ) := by
      dsimp only [diffB]
      rw [QPair.toRat_sub hBc_v (hBp_v (r.1 - 1) (by omega))]
      have h1 := hBp (r.1 - 1) (by omega); push_cast; linarith
    have htr_le_max : t r ≤ (tr_max.toRat : ℝ) := by
      have hle_raw : t r ≤ (tr_max_raw.toRat : ℝ) := by
        dsimp only [tr_max_raw]
        split_ifs with hlast
        · rw [QPair.toRat_minQ hdiff_v (by decide), Rat.cast_min]
          refine le_min (le_of_lt htr_lt_diff) ?_
          have hidx : r = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, QPair.toRat_mkQ]; push_cast; exact ht_cap
        · exact le_of_lt htr_lt_diff
      exact le_trans hle_raw (Rat.cast_le.mpr (QPair.le_toRat_roundUp htr_max_raw_v certDen_pos))
    rcases htr_branch with h_empty | ⟨_, htr_ok⟩
    · have hle_m := Rat.cast_le (K := ℝ).mpr ((QPair.leB_iff htr_max_v htr_min_v).mp h_empty)
      linarith
    · exact checkTrChainQP_sound hn ht_pos ht_ratio hv2_all hM4_v hM4_pos hl4_std hl4_v2 hr1
        (heu_all r) hBp_v hBp hBc_v hBc_pos htr_max_v hEr_le htr_le_max slices tr_min htr_min_v
        htr_gt_min htr_ok

/-- Marginal `QPair` increment sequence from a boosted prefix table `Bp_list : List QPair`. -/
def cOfBpQP (Bp_list : List QPair) (r : ℕ) : QPair :=
  if r = 0 then Bp_list.getD 0 (QPair.ofNat 0)
  else QPair.sub (Bp_list.getD r (QPair.ofNat 0)) (Bp_list.getD (r - 1) (QPair.ofNat 0))

/-- Boosted `L₄ + 2D-Voronoi + DualCap` flag packing constant `flagKL4 n Bp_list ∈ ℚ`. -/
def flagKL4 (n : ℕ) (Bp_list : List QPair) : ℚ :=
  let d := n - 1
  let c := fun r => (cOfBpQP Bp_list r).toRat
  (∏ i : Fin d, if i.1 < d - 2 then c i.1 else 1) *
    (c (d - 2) + c (d - 1) - (1 / 3 : ℚ)) * (1 / 3 : ℚ)

theorem prefSum_cOfBpQP {Bp_list : List QPair} {d : ℕ}
    (hval : ∀ j < d, (Bp_list.getD j (QPair.ofNat 0)).valid) (r : Fin d) :
    prefSum (fun j : Fin d => ((cOfBpQP Bp_list j.1).toRat : ℝ)) r.1 =
      ((Bp_list.getD r.1 (QPair.ofNat 0)).toRat : ℝ) := by
  have haux : ∀ m : ℕ, ∀ hm : m < d,
      prefSum (fun j : Fin d => ((cOfBpQP Bp_list j.1).toRat : ℝ)) m =
        ((Bp_list.getD m (QPair.ofNat 0)).toRat : ℝ) := by
    intro m
    induction m with
    | zero => intro hm; rw [prefSum_zero hm]; simp [cOfBpQP]
    | succ m ih =>
      intro hm; rw [prefSum_succ _ hm, ih (by omega)]
      simp only [cOfBpQP, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [QPair.toRat_sub (hval (m + 1) hm) (hval m (by omega))]
      push_cast; ring
  exact haux r.1 r.2

/-- **Master Certified `L₄ + 2D-Voronoi + DualCap` Weighted Flag Bound:**
given any runner count `n ≥ 4`, Hölder constant `M4 > 0`, and valid boosted prefix table `Bp_list`
passing `checkDualV2QP` and step-by-step `checkL4StepQP`, every primitive positive counterexample `v`
and weights `q_i ≥ 1` obeying `hpw` and `hpair4` satisfy
`(∏ q_i)(∑ v_i² / q_i) * flagKL4 n Bp_list < 1`. -/
theorem weighted_flag_bound_l4_of_cert {n : ℕ} {M4 : QPair}
    (hM4_v : M4.valid) (hM4_pos : 0 < M4.toRat)
    {Bp_list : List QPair} {slices_list : List (List (QPair × List (QPair × QPair × Bool)))}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid)
    (hdual_chk : checkDualV2QP n (cOfBpQP Bp_list) = true)
    (hB0 : (Bp_list.getD 0 (QPair.ofNat 0)).toRat ≤ flagB n 1)
    (hBlast : (Bp_list.getD (n - 2) (QPair.ofNat 0)).toRat ≤ flagB n (n - 1))
    (hsteps : ∀ r : Fin (n - 1), 1 ≤ r.1 →
      checkL4StepQP n r.1 (fun j => Bp_list.getD j (QPair.ofNat 0))
        (Bp_list.getD r.1 (QPair.ofNat 0)) M4 (slices_list.getD r.1 []) = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    (hpair4 :
      let normV := ∑ k : Fin n, (v k : ℝ) ^ 2 / q k
      let p : Fin n → ℝ := fun i => 1 - ((v i : ℝ) ^ 2 / q i) / normV
      ∀ i j : Fin n, i ≠ j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        ((v i : ℝ) * Real.sqrt (q j) * x + (v j : ℝ) * Real.sqrt (q i) * y) ^ 4 ≤
          (M4.toRat : ℝ) * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i)) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKL4 n Bp_list : ℝ) < 1 := by
  have hc_val : 4 ≤ n → ∀ r < n - 1, (cOfBpQP Bp_list r).valid := by
    intro _ r hr; unfold cOfBpQP; split_ifs
    · exact hBp_val 0 (by omega)
    · exact QPair.sub_valid (hBp_val r hr) (hBp_val (r - 1) (by omega))
  obtain ⟨hn4, hc_pos, hc_rat, hU_lt, hS_bound⟩ := dualV2QP_of_check hc_val hdual_chk
  have hM4R : (0 : ℝ) < (M4.toRat : ℝ) := Rat.cast_pos.mpr hM4_pos
  obtain ⟨t, hdet, ht_pos, ht_ratio, ht_cap, heu_all, hv2_all, hl4_std, hl4_v2⟩ :=
    exists_hkz_flag_with_l4 hn4 hprev hv_pos hprim hce hq_ge1 hpw hM4R hpair4
  have hBp_strict : ∀ m : ℕ, m < n - 1 → ((Bp_list.getD m (QPair.ofNat 0)).toRat : ℝ) < prefSum t m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => exact lt_of_le_of_lt (Rat.cast_le.mpr hB0) (heu_all ⟨0, hm⟩)
      | succ k =>
        exact checkL4StepQP_sound hn4 ht_pos ht_ratio ht_cap heu_all hv2_all hM4_v hl4_std hl4_v2
          (r := ⟨k + 1, hm⟩) (by dsimp; omega) (fun j hj => hBp_val j (by omega))
          (fun j hj => ih j hj (by omega)) (hBp_val (k + 1) hm)
          (hsteps ⟨k + 1, hm⟩ (by dsimp; omega))
  let d := n - 1
  have hd3 : 3 ≤ d := by omega
  let cR : Fin d → ℝ := fun i => ((cOfBpQP Bp_list i.1).toRat : ℝ)
  have hcR_pos : ∀ i : Fin d, 0 < cR i := fun i => Rat.cast_pos.mpr (hc_pos i)
  have hcR_rat : ∀ i : Fin d, ∀ hi : i.1 + 1 < d, (4 : ℝ) / 3 * cR i ≤ cR ⟨i.1 + 1, hi⟩ := fun i hi => by
    have h := Rat.cast_le (K := ℝ).mpr (hc_rat i hi); push_cast at h; exact h
  have hpref_strict : ∀ r : Fin d, prefSum cR r.1 < prefSum t r.1 := fun r => by
    rw [prefSum_cOfBpQP hBp_val r]; exact hBp_strict r.1 r.2
  have hU_ltR : (1 / 3 : ℝ) < cR ⟨d - 1, by omega⟩ := by
    have h := Rat.cast_lt (K := ℝ).mpr hU_lt
    have heq : n - 2 = d - 1 := by omega
    rw [heq] at h; push_cast at h; exact h
  have hS_boundR :
      let S := cR ⟨d - 2, by omega⟩ + cR ⟨d - 1, by omega⟩
      let c3 := cR ⟨d - 3, by omega⟩
      (4 / 3 : ℝ) * (S - 1 / 3) ≤ 1 / 3 ∨
        (S - 1 / 3 ≤ 1 / 3 ∧ S < 2 * (1 / 3 : ℝ) ∧
         (4 / 3 : ℝ) * (c3 + 2 * (1 / 3 : ℝ) - S) ≤ (6 / 7 : ℝ) * (S - 1 / 3) ∧
         c3 * (S - 1 / 3) * (1 / 3) ≤ (c3 + 2 * (1 / 3 : ℝ) - S) * (48 / 49 : ℝ) * (S - 1 / 3) ^ 2) := by
    have heq1 : n - 2 = d - 1 := by omega
    have heq2 : n - 3 = d - 2 := by omega
    have heq3 : n - 4 = d - 3 := by omega
    dsimp only [cR] at hS_bound ⊢
    rw [heq1, heq2, heq3] at hS_bound
    rcases hS_bound with h1 | ⟨h1, h2, h3, h4⟩
    · left; have hR := Rat.cast_le (K := ℝ).mpr h1; push_cast at hR; linarith
    · right
      have h1R := Rat.cast_le (K := ℝ).mpr h1
      have h2R := Rat.cast_lt (K := ℝ).mpr h2
      have h3R := Rat.cast_le (K := ℝ).mpr h3
      have h4R := Rat.cast_le (K := ℝ).mpr h4
      push_cast at h1R h2R h3R h4R
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcap' : t ⟨d - 1, by omega⟩ ≤ (1 / 3 : ℝ) := by
    have hidx : (⟨d - 1, by omega⟩ : Fin d) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [hidx]; exact ht_cap
  have hv2_last :
      prefSum cR (d - 1) <
        prefSum t (d - 3) + (8 / 3 : ℝ) * t ⟨d - 1, by omega⟩ - (2 / 3 : ℝ) * t ⟨d - 2, by omega⟩ := by
    have h := hv2_all ⟨d - 1, by omega⟩ (by dsimp [d]; omega)
    have hsum_t : (∑ j : Fin (d - 1 - 1), t ⟨j.1, by omega⟩) = prefSum t (d - 3) := by
      rw [← sum_fin_eq_prefSum t (m := d - 3) (by omega)]
      refine Finset.sum_bij (fun (j : Fin (d - 1 - 1)) _ => ⟨j.1, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hsub1 : (⟨d - 1, by omega⟩ : Fin d).1 - 1 = d - 2 := by dsimp; omega
    have hsub2 : (⟨d - 1, by omega⟩ : Fin d).1 + 1 = n - 1 := by dsimp [d]; omega
    have hidx2 : (⟨(⟨d - 1, by omega⟩ : Fin d).1 - 1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hsum_t, hidx2, hsub2] at h
    have hc_eq : prefSum cR (d - 1) = ((Bp_list.getD (n - 2) (QPair.ofNat 0)).toRat : ℝ) := by
      have hidx : (⟨d - 1, by omega⟩ : Fin d).1 = n - 2 := by dsimp [d]; omega
      rw [prefSum_cOfBpQP hBp_val ⟨d - 1, by omega⟩, hidx]
    rw [hc_eq]
    have hle := Rat.cast_le (K := ℝ).mpr hBlast
    linarith
  have hprod_gt := prod_gt_of_strict_prefix_ratio_v2_and_last_cap hd3 (U := 1 / 3) (by norm_num)
    hcR_pos hcR_rat ht_pos ht_ratio hpref_strict hcap' hv2_last hU_ltR hS_boundR
  have hK_eq : (flagKL4 n Bp_list : ℝ) =
      (∏ i : Fin d, if i.1 < d - 2 then cR i else 1) *
        (cR ⟨d - 2, by omega⟩ + cR ⟨d - 1, by omega⟩ - 1 / 3) * (1 / 3) := by
    unfold flagKL4
    push_cast
    have hprod_eq : (∏ i : Fin d, ((if i.1 < d - 2 then (cOfBpQP Bp_list i.1).toRat else 1 : ℚ) : ℝ)) =
        ∏ i : Fin d, if i.1 < d - 2 then cR i else 1 :=
      Finset.prod_congr rfl fun i _ => by split_ifs <;> simp [cR]
    rw [hprod_eq]
  rw [← hK_eq] at hprod_gt
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  have hv_sum_pos : 0 < ∑ i : Fin n, (v i : ℝ) ^ 2 / q i := by
    have hi0 : 0 < (v ⟨0, by omega⟩ : ℝ) ^ 2 / q ⟨0, by omega⟩ :=
      div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (hv_pos _))) (hq_pos _)
    have hle := Finset.single_le_sum (f := fun i => (v i : ℝ) ^ 2 / q i)
      (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos i))) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
    linarith
  have hfac_pos : 0 < (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) :=
    mul_pos (Finset.prod_pos fun i _ => hq_pos i) hv_sum_pos
  calc (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKL4 n Bp_list : ℝ)
      < (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j) :=
        mul_lt_mul_of_pos_left hprod_gt hfac_pos
    _ = 1 := hdet

end CertifiedL4Booster


/-! ### Section 6C: Concrete Certified `L₄ + 2D-Voronoi + DualCap` Theorems for `k = 18, 19` -/

section CertifiedL4Instances

set_option maxRecDepth 16384

/-- Helper turning `List.all` validity check on `Bp_list` into pointwise `.valid`. -/
theorem bp_valid_of_all : ∀ (l : List QPair), l.all (fun q => decide (0 < q.den)) = true →
    ∀ j : ℕ, (l.getD j (QPair.ofNat 0)).valid := by
  intro l
  induction l with
  | nil => intro _ j; simp [QPair.ofNat_valid]
  | cons hd tl ih =>
    intro hall j
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases j with
    | zero => simpa using hall.1
    | succ j => simpa using ih hall.2 j

/-- Helper turning `QPair.leB` check into `(a.toRat ≤ flagB n r)`. -/
theorem toRat_le_flagB_of_leB {n r : ℕ} (hr : r ≤ n) {a : QPair} (ha : a.valid)
    (hle : QPair.leB a (QPair.flagBQP n r) = true) :
    a.toRat ≤ flagB n r := by
  have h := (QPair.leB_iff ha (QPair.flagBQP_valid hr)).mp hle
  rwa [QPair.toRat_flagBQP hr] at h

/-- Helper turning unit weights `q = 1` + `weighted_flag_bound_l4_of_cert` into an unconditional
Euclidean-lattice (`q_i = 1`, `M₄ = 1`) theorem requiring zero `hpair4` hypothesis. -/
theorem weighted_flag_bound_l4_unit_of_cert {n : ℕ} (hn4 : 4 ≤ n)
    {Bp_list : List QPair} {slices_list : List (List (QPair × List (QPair × QPair × Bool)))}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid)
    (hdual_chk : checkDualV2QP n (cOfBpQP Bp_list) = true)
    (hB0 : (Bp_list.getD 0 (QPair.ofNat 0)).toRat ≤ flagB n 1)
    (hBlast : (Bp_list.getD (n - 2) (QPair.ofNat 0)).toRat ≤ flagB n (n - 1))
    (hsteps : ∀ r : Fin (n - 1), 1 ≤ r.1 →
      checkL4StepQP n r.1 (fun j => Bp_list.getD j (QPair.ofNat 0))
        (Bp_list.getD r.1 (QPair.ofNat 0)) (QPair.ofNat 1) (slices_list.getD r.1 []) = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    (∑ i : Fin n, (v i : ℝ) ^ 2) * (flagKL4 n Bp_list : ℝ) < 1 := by
  have hM1_pos : 0 < (QPair.ofNat 1).toRat := by rw [QPair.toRat_ofNat]; norm_num
  have hmain := weighted_flag_bound_l4_of_cert (M4 := QPair.ofNat 1) (QPair.ofNat_valid 1) hM1_pos
    hBp_val hdual_chk hB0 hBlast hsteps hprev hv_pos hprim hce
    (q := fun _ => (1 : ℝ)) (fun _ => le_refl 1)
    (fun i j _ => by
      have hi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hv_pos i)
      have hj : (0 : ℝ) < (v j : ℝ) := Nat.cast_pos.mpr (hv_pos j)
      nlinarith)
    (by
      dsimp only
      intro i j hij x y hx hy
      let normV : ℝ := ∑ k : Fin n, (v k : ℝ) ^ 2 / 1
      let p : Fin n → ℝ := fun k => 1 - ((v k : ℝ) ^ 2 / 1) / normV
      have hp_pos : ∀ k : Fin n, 0 < p k := by
        intro k
        have hother : ∃ l : Fin n, l ≠ k := by
          by_cases hk : k.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        obtain ⟨l, hlk⟩ := hother
        have hsub : ({k, l} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun m => (v m : ℝ) ^ 2 / 1)
          (fun m _ _ => by positivity)
        rw [Finset.sum_pair hlk.symm] at hge
        have hl_pos : (0 : ℝ) < (v l : ℝ) ^ 2 / 1 := by
          have : (0 : ℝ) < (v l : ℝ) := Nat.cast_pos.mpr (hv_pos l); positivity
        have hnorm_pos : 0 < normV := by
          have hk_nn : (0 : ℝ) ≤ (v k : ℝ) ^ 2 / 1 := by positivity
          dsimp only [normV]; linarith
        have hlt : ((v k : ℝ) ^ 2 / 1) / normV < 1 := by
          rw [div_lt_one hnorm_pos]; dsimp only [normV]; linarith
        dsimp only [p]; linarith
      have hp_le1 : ∀ k : Fin n, p k ≤ 1 := by
        intro k
        have hnorm_nn : 0 ≤ normV := Finset.sum_nonneg fun m _ => by positivity
        have hdiv_nn : 0 ≤ ((v k : ℝ) ^ 2 / 1) / normV := div_nonneg (by positivity) hnorm_nn
        dsimp only [p]; linarith
      have h1 := pair4_unit_weights (v := fun k => (v k : ℝ)) (p := p)
        (fun k => Nat.cast_pos.mpr (hv_pos k)) hp_pos hp_le1 i j hij x y hx hy
      simpa [p, normV, QPair.toRat_ofNat] using h1)
  simpa using hmain

def cert17_M1_Bp : List QPair := [⟨1, 23409⟩, ⟨1, 5184⟩, ⟨1, 2025⟩, ⟨4, 3969⟩, ⟨15, 8192⟩, ⟨13, 4096⟩, ⟨341, 65536⟩, ⟨17, 2048⟩, ⟨859, 65536⟩, ⟨337, 16384⟩, ⟨2135, 65536⟩, ⟨3457, 65536⟩, ⟨5811, 65536⟩, ⟨10417, 65536⟩, ⟨20561, 65536⟩, ⟨64, 81⟩]
def cert17_M1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [(⟨91, 262144⟩, [(⟨23, 65536⟩, ⟨37, 10⟩, false)]), (⟨531, 1048576⟩, [(⟨93, 262144⟩, ⟨15, 4⟩, false), (⟨113, 262144⟩, ⟨39, 10⟩, false), (⟨531, 1048576⟩, ⟨15, 4⟩, false), (⟨535, 1048576⟩, ⟨77, 20⟩, false)]), (⟨307, 524288⟩, [(⟨407, 1048576⟩, ⟨15, 4⟩, false), (⟨255, 524288⟩, ⟨39, 10⟩, false), (⟨307, 524288⟩, ⟨15, 4⟩, false), (⟨309, 524288⟩, ⟨79, 20⟩, false)]), (⟨349, 524288⟩, [(⟨221, 524288⟩, ⟨39, 10⟩, false), (⟨285, 524288⟩, ⟨15, 4⟩, false), (⟨349, 524288⟩, ⟨77, 20⟩, false), (⟨351, 524288⟩, ⟨51, 10⟩, true)]), (⟨185, 262144⟩, [(⟨443, 1048576⟩, ⟨4, 1⟩, false), (⟨287, 524288⟩, ⟨79, 20⟩, false), (⟨705, 1048576⟩, ⟨79, 20⟩, false)]), (⟨781, 1048576⟩, [(⟨209, 524288⟩, ⟨81, 20⟩, false), (⟨663, 1048576⟩, ⟨15, 4⟩, false)]), (⟨27, 32768⟩, [(⟨49, 131072⟩, ⟨21, 5⟩, false), (⟨311, 524288⟩, ⟨39, 10⟩, false)])],
  [(⟨95, 262144⟩, [(⟨435, 1048576⟩, ⟨37, 10⟩, false)]), (⟨263, 524288⟩, [(⟨101, 262144⟩, ⟨39, 10⟩, false), (⟨217, 524288⟩, ⟨15, 4⟩, false), (⟨465, 1048576⟩, ⟨37, 10⟩, false), (⟨263, 524288⟩, ⟨15, 4⟩, false), (⟨581, 1048576⟩, ⟨37, 10⟩, true)]), (⟨563, 1048576⟩, [(⟨563, 1048576⟩, ⟨37, 10⟩, false), (⟨309, 524288⟩, ⟨15, 4⟩, false)]), (⟨75, 131072⟩, [(⟨75, 131072⟩, ⟨37, 10⟩, false), (⟨655, 1048576⟩, ⟨15, 4⟩, false)]), (⟨673, 1048576⟩, [(⟨469, 1048576⟩, ⟨15, 4⟩, false), (⟨571, 1048576⟩, ⟨39, 10⟩, false), (⟨673, 1048576⟩, ⟨15, 4⟩, false), (⟨91, 131072⟩, ⟨79, 20⟩, false)]), (⟨205, 262144⟩, [(⟨535, 1048576⟩, ⟨77, 20⟩, false), (⟨205, 262144⟩, ⟨77, 20⟩, false), (⟨875, 1048576⟩, ⟨39, 10⟩, false)]), (⟨967, 1048576⟩, [(⟨601, 1048576⟩, ⟨37, 10⟩, false), (⟨49, 65536⟩, ⟨79, 20⟩, false), (⟨219, 262144⟩, ⟨77, 20⟩, false), (⟨967, 1048576⟩, ⟨77, 20⟩, false), (⟨511, 524288⟩, ⟨77, 20⟩, false)]), (⟨557, 524288⟩, [(⟨111, 262144⟩, ⟨81, 20⟩, false), (⟨667, 1048576⟩, ⟨79, 20⟩, false), (⟨445, 524288⟩, ⟨15, 4⟩, false), (⟨557, 524288⟩, ⟨15, 4⟩, false), (⟨1169, 1048576⟩, ⟨24, 5⟩, true)]), (⟨297, 262144⟩, [(⟨685, 1048576⟩, ⟨77, 20⟩, false), (⟨461, 524288⟩, ⟨39, 10⟩, false), (⟨579, 524288⟩, ⟨79, 20⟩, false)]), (⟨1261, 1048576⟩, [(⟨161, 262144⟩, ⟨39, 10⟩, false), (⟨27, 32768⟩, ⟨4, 1⟩, false), (⟨271, 262144⟩, ⟨81, 20⟩, false)]), (⟨11, 8192⟩, [(⟨605, 1048576⟩, ⟨79, 20⟩, false), (⟨1011, 1048576⟩, ⟨77, 20⟩, false)])],
  [(⟨251, 524288⟩, [(⟨251, 524288⟩, ⟨15, 4⟩, false), (⟨267, 524288⟩, ⟨18, 5⟩, true), (⟨283, 524288⟩, ⟨73, 20⟩, true), (⟨631, 1048576⟩, ⟨37, 10⟩, true)]), (⟨309, 524288⟩, [(⟨309, 524288⟩, ⟨73, 20⟩, false), (⟨341, 524288⟩, ⟨15, 4⟩, true), (⟨357, 524288⟩, ⟨15, 4⟩, true), (⟨747, 1048576⟩, ⟨37, 10⟩, true)]), (⟨367, 524288⟩, [(⟨265, 524288⟩, ⟨37, 10⟩, false), (⟨79, 131072⟩, ⟨39, 10⟩, false), (⟨683, 1048576⟩, ⟨77, 20⟩, false), (⟨367, 524288⟩, ⟨37, 10⟩, false), (⟨863, 1048576⟩, ⟨37, 10⟩, true)]), (⟨425, 524288⟩, [(⟨73, 131072⟩, ⟨15, 4⟩, false), (⟨425, 524288⟩, ⟨37, 10⟩, false), (⟨979, 1048576⟩, ⟨15, 4⟩, false)]), (⟨483, 524288⟩, [(⟨637, 1048576⟩, ⟨39, 10⟩, false), (⟨483, 524288⟩, ⟨15, 4⟩, false), (⟨1095, 1048576⟩, ⟨15, 4⟩, false)]), (⟨599, 524288⟩, [(⟨259, 524288⟩, ⟨79, 20⟩, false), (⟨93, 131072⟩, ⟨77, 20⟩, false), (⟨971, 1048576⟩, ⟨15, 4⟩, false), (⟨599, 524288⟩, ⟨39, 10⟩, false), (⟨1327, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1663, 1048576⟩, [(⟨15, 16384⟩, ⟨73, 20⟩, false), (⟨41, 32768⟩, ⟨77, 20⟩, false), (⟨93, 65536⟩, ⟨15, 4⟩, false), (⟨1663, 1048576⟩, ⟨15, 4⟩, false), (⟨7, 4096⟩, ⟨15, 4⟩, false)]), (⟨237, 131072⟩, [(⟨649, 1048576⟩, ⟨4, 1⟩, false), (⟨1057, 1048576⟩, ⟨81, 20⟩, false), (⟨1465, 1048576⟩, ⟨39, 10⟩, false), (⟨1873, 1048576⟩, ⟨79, 20⟩, false)]), (⟨133, 65536⟩, [(⟨235, 262144⟩, ⟨77, 20⟩, false), (⟨205, 131072⟩, ⟨15, 4⟩, false)])],
  [(⟨337, 524288⟩, [(⟨337, 524288⟩, ⟨18, 5⟩, false), (⟨393, 524288⟩, ⟨37, 10⟩, true), (⟨421, 524288⟩, ⟨73, 20⟩, true), (⟨899, 1048576⟩, ⟨73, 20⟩, true)]), (⟨429, 524288⟩, [(⟨155, 262144⟩, ⟨15, 4⟩, false), (⟨429, 524288⟩, ⟨73, 20⟩, false), (⟨555, 524288⟩, ⟨73, 20⟩, true)]), (⟨521, 524288⟩, [(⟨353, 524288⟩, ⟨77, 20⟩, false), (⟨521, 524288⟩, ⟨15, 4⟩, false), (⟨1105, 1048576⟩, ⟨37, 10⟩, true), (⟨73, 65536⟩, ⟨37, 10⟩, true), (⟨647, 524288⟩, ⟨15, 4⟩, true)]), (⟨613, 524288⟩, [(⟨397, 524288⟩, ⟨15, 4⟩, false), (⟨505, 524288⟩, ⟨39, 10⟩, false), (⟨613, 524288⟩, ⟨37, 10⟩, false), (⟨739, 524288⟩, ⟨37, 10⟩, true)]), (⟨705, 524288⟩, [(⟨441, 524288⟩, ⟨15, 4⟩, false), (⟨705, 524288⟩, ⟨15, 4⟩, false), (⟨3, 2048⟩, ⟨15, 4⟩, false), (⟨831, 524288⟩, ⟨37, 10⟩, true)]), (⟨889, 524288⟩, [(⟨33, 32768⟩, ⟨15, 4⟩, false), (⟨1417, 1048576⟩, ⟨39, 10⟩, false), (⟨889, 524288⟩, ⟨77, 20⟩, false), (⟨1015, 524288⟩, ⟨79, 20⟩, false)]), (⟨2513, 1048576⟩, [(⟨351, 262144⟩, ⟨73, 20⟩, false), (⟨979, 524288⟩, ⟨39, 10⟩, false), (⟨559, 262144⟩, ⟨15, 4⟩, false), (⟨2513, 1048576⟩, ⟨15, 4⟩, false), (⟨2765, 1048576⟩, ⟨15, 4⟩, false)]), (⟨45, 16384⟩, [(⟨463, 524288⟩, ⟨81, 20⟩, false), (⟨393, 262144⟩, ⟨4, 1⟩, false), (⟨1109, 524288⟩, ⟨39, 10⟩, false), (⟨2863, 1048576⟩, ⟨79, 20⟩, false)]), (⟨203, 65536⟩, [(⟨347, 262144⟩, ⟨77, 20⟩, false), (⟨39, 16384⟩, ⟨15, 4⟩, false)])],
  [(⟨117, 131072⟩, [(⟨117, 131072⟩, ⟨73, 20⟩, false), (⟨39, 32768⟩, ⟨18, 5⟩, true)]), (⟨1229, 1048576⟩, [(⟨1229, 1048576⟩, ⟨73, 20⟩, false), (⟨1639, 1048576⟩, ⟨73, 20⟩, true)]), (⟨761, 524288⟩, [(⟨243, 262144⟩, ⟨37, 10⟩, false), (⟨761, 524288⟩, ⟨73, 20⟩, false), (⟨821, 524288⟩, ⟨15, 4⟩, true), (⟨881, 524288⟩, ⟨37, 10⟩, true), (⟨1001, 524288⟩, ⟨15, 4⟩, true)]), (⟨1815, 1048576⟩, [(⟨557, 524288⟩, ⟨15, 4⟩, false), (⟨183, 131072⟩, ⟨15, 4⟩, false), (⟨205, 131072⟩, ⟨15, 4⟩, false), (⟨1815, 1048576⟩, ⟨37, 10⟩, false), (⟨2295, 1048576⟩, ⟨37, 10⟩, true)]), (⟨527, 262144⟩, [(⟨627, 524288⟩, ⟨37, 10⟩, false), (⟨527, 262144⟩, ⟨73, 20⟩, false), (⟨587, 262144⟩, ⟨15, 4⟩, false), (⟨647, 262144⟩, ⟨37, 10⟩, true)]), (⟨2695, 1048576⟩, [(⟨769, 524288⟩, ⟨15, 4⟩, false), (⟨529, 262144⟩, ⟨39, 10⟩, false), (⟨1203, 524288⟩, ⟨15, 4⟩, false), (⟨2695, 1048576⟩, ⟨39, 10⟩, false), (⟨3175, 1048576⟩, ⟨39, 10⟩, false)]), (⟨967, 262144⟩, [(⟨1219, 1048576⟩, ⟨77, 20⟩, false), (⟨1051, 524288⟩, ⟨77, 20⟩, false), (⟨2985, 1048576⟩, ⟨77, 20⟩, false), (⟨1713, 524288⟩, ⟨15, 4⟩, false), (⟨967, 262144⟩, ⟨15, 4⟩, false), (⟨1087, 262144⟩, ⟨15, 4⟩, false)]), (⟨2227, 524288⟩, [(⟨673, 524288⟩, ⟨83, 20⟩, false), (⟨2371, 1048576⟩, ⟨79, 20⟩, false), (⟨849, 262144⟩, ⟨39, 10⟩, false), (⟨1105, 262144⟩, ⟨79, 20⟩, false)]), (⟨315, 65536⟩, [(⟨1039, 524288⟩, ⟨39, 10⟩, false), (⟨1917, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨665, 524288⟩, [(⟨665, 524288⟩, ⟨18, 5⟩, false), (⟨1441, 1048576⟩, ⟨73, 20⟩, true), (⟨97, 65536⟩, ⟨18, 5⟩, true), (⟨887, 524288⟩, ⟨73, 20⟩, true)]), (⟨897, 524288⟩, [(⟨573, 524288⟩, ⟨37, 10⟩, false), (⟨897, 524288⟩, ⟨37, 10⟩, false), (⟨299, 131072⟩, ⟨18, 5⟩, true)]), (⟨1129, 524288⟩, [(⟨343, 262144⟩, ⟨15, 4⟩, false), (⟨1129, 524288⟩, ⟨18, 5⟩, false), (⟨1317, 524288⟩, ⟨37, 10⟩, true), (⟨3011, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1593, 524288⟩, [(⟨57, 32768⟩, ⟨37, 10⟩, false), (⟨2505, 1048576⟩, ⟨15, 4⟩, false), (⟨1593, 524288⟩, ⟨37, 10⟩, false), (⟨897, 262144⟩, ⟨73, 20⟩, true), (⟨1895, 524288⟩, ⟨37, 10⟩, true), (⟨3991, 1048576⟩, ⟨15, 4⟩, true)]), (⟨4113, 1048576⟩, [(⟨1137, 524288⟩, ⟨37, 10⟩, false), (⟨1597, 524288⟩, ⟨77, 20⟩, false), (⟨1827, 524288⟩, ⟨77, 20⟩, false), (⟨4113, 1048576⟩, ⟨77, 20⟩, false), (⟨2459, 524288⟩, ⟨39, 10⟩, false)]), (⟨373, 65536⟩, [(⟨445, 262144⟩, ⟨39, 10⟩, false), (⟨397, 131072⟩, ⟨77, 20⟩, false), (⟨1143, 262144⟩, ⟨77, 20⟩, false), (⟨2635, 524288⟩, ⟨77, 20⟩, false), (⟨373, 65536⟩, ⟨15, 4⟩, false), (⟨6773, 1048576⟩, ⟨15, 4⟩, false)]), (⟨431, 65536⟩, [(⟨1001, 524288⟩, ⟨83, 20⟩, false), (⟨1817, 524288⟩, ⟨79, 20⟩, false), (⟨5265, 1048576⟩, ⟨39, 10⟩, false), (⟨431, 65536⟩, ⟨79, 20⟩, false)]), (⟨489, 65536⟩, [(⟨1585, 524288⟩, ⟨39, 10⟩, false), (⟨373, 65536⟩, ⟨15, 4⟩, false)])],
  [(⟨31, 16384⟩, [(⟨645, 524288⟩, ⟨73, 20⟩, false), (⟨31, 16384⟩, ⟨18, 5⟩, false), (⟨2315, 1048576⟩, ⟨18, 5⟩, true), (⟨1323, 524288⟩, ⟨73, 20⟩, true)]), (⟨1371, 524288⟩, [(⟨831, 524288⟩, ⟨15, 4⟩, false), (⟨1371, 524288⟩, ⟨73, 20⟩, false), (⟨1485, 524288⟩, ⟨15, 4⟩, true), (⟨3199, 1048576⟩, ⟨73, 20⟩, true), (⟨457, 131072⟩, ⟨37, 10⟩, true)]), (⟨875, 262144⟩, [(⟨2033, 1048576⟩, ⟨15, 4⟩, false), (⟨1383, 524288⟩, ⟨15, 4⟩, false), (⟨875, 262144⟩, ⟨37, 10⟩, false), (⟨1021, 262144⟩, ⟨15, 4⟩, true), (⟨4667, 1048576⟩, ⟨37, 10⟩, true)]), (⟨5015, 1048576⟩, [(⟨347, 131072⟩, ⟨37, 10⟩, false), (⟨487, 131072⟩, ⟨15, 4⟩, false), (⟨5015, 1048576⟩, ⟨37, 10⟩, false), (⟨5673, 1048576⟩, ⟨73, 20⟩, true), (⟨3001, 524288⟩, ⟨37, 10⟩, true), (⟨6331, 1048576⟩, ⟨15, 4⟩, true)]), (⟨3265, 524288⟩, [(⟨1759, 524288⟩, ⟨37, 10⟩, false), (⟨157, 32768⟩, ⟨77, 20⟩, false), (⟨5777, 1048576⟩, ⟨77, 20⟩, false), (⟨3265, 524288⟩, ⟨39, 10⟩, false), (⟨3923, 524288⟩, ⟨39, 10⟩, false)]), (⟨9561, 1048576⟩, [(⟨681, 262144⟩, ⟨79, 20⟩, false), (⟨5003, 1048576⟩, ⟨77, 20⟩, false), (⟨3641, 524288⟩, ⟨39, 10⟩, false), (⟨4211, 524288⟩, ⟨15, 4⟩, false), (⟨9561, 1048576⟩, ⟨15, 4⟩, false), (⟨10877, 1048576⟩, ⟨15, 4⟩, false)]), (⟨2769, 262144⟩, [(⟨2821, 524288⟩, ⟨37, 10⟩, false), (⟨1031, 131072⟩, ⟨39, 10⟩, false), (⟨10855, 1048576⟩, ⟨79, 20⟩, false)]), (⟨787, 65536⟩, [(⟨1221, 262144⟩, ⟨79, 20⟩, false), (⟨2335, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨1569, 524288⟩, [(⟨963, 524288⟩, ⟨15, 4⟩, false), (⟨1569, 524288⟩, ⟨18, 5⟩, false), (⟨3661, 1048576⟩, ⟨73, 20⟩, true), (⟨523, 131072⟩, ⟨18, 5⟩, true)]), (⟨5711, 1048576⟩, [(⟨1597, 524288⟩, ⟨37, 10⟩, false), (⟨1113, 262144⟩, ⟨37, 10⟩, false), (⟨5711, 1048576⟩, ⟨18, 5⟩, false), (⟨6663, 1048576⟩, ⟨37, 10⟩, true), (⟨7139, 1048576⟩, ⟨73, 20⟩, true), (⟨7615, 1048576⟩, ⟨37, 10⟩, true)]), (⟨3499, 524288⟩, [(⟨957, 262144⟩, ⟨37, 10⟩, false), (⟨5413, 1048576⟩, ⟨15, 4⟩, false), (⟨3103, 524288⟩, ⟨39, 10⟩, false), (⟨3499, 524288⟩, ⟨37, 10⟩, false), (⟨9117, 1048576⟩, ⟨37, 10⟩, true)]), (⟨2071, 262144⟩, [(⟨2231, 524288⟩, ⟨15, 4⟩, false), (⟨6373, 1048576⟩, ⟨39, 10⟩, false), (⟨2071, 262144⟩, ⟨77, 20⟩, false), (⟨73, 8192⟩, ⟨15, 4⟩, false), (⟨10403, 1048576⟩, ⟨15, 4⟩, true)]), (⟨5429, 524288⟩, [(⟨2865, 524288⟩, ⟨37, 10⟩, false), (⟨4147, 524288⟩, ⟨39, 10⟩, false), (⟨5429, 524288⟩, ⟨15, 4⟩, false), (⟨12977, 1048576⟩, ⟨77, 20⟩, false)]), (⟨1679, 131072⟩, [(⟨945, 262144⟩, ⟨81, 20⟩, false), (⟨3499, 524288⟩, ⟨39, 10⟩, false), (⟨10215, 1048576⟩, ⟨39, 10⟩, false), (⟨1679, 131072⟩, ⟨77, 20⟩, false), (⟨15551, 1048576⟩, ⟨77, 20⟩, false)]), (⟨16005, 1048576⟩, [(⟨8265, 1048576⟩, ⟨15, 4⟩, false), (⟨12135, 1048576⟩, ⟨79, 20⟩, false), (⟨16005, 1048576⟩, ⟨15, 4⟩, false), (⟨4531, 262144⟩, ⟨23, 5⟩, true)]), (⟨9289, 524288⟩, [(⟨4811, 1048576⟩, ⟨21, 5⟩, false), (⟨285, 32768⟩, ⟨4, 1⟩, false), (⟨6715, 524288⟩, ⟨39, 10⟩, false), (⟨17739, 1048576⟩, ⟨79, 20⟩, false)]), (⟨661, 32768⟩, [(⟨3917, 524288⟩, ⟨4, 1⟩, false), (⟨7583, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨333, 65536⟩, [(⟨389, 131072⟩, ⟨15, 4⟩, false), (⟨333, 65536⟩, ⟨73, 20⟩, false), (⟨777, 131072⟩, ⟨37, 10⟩, true), (⟨111, 16384⟩, ⟨73, 20⟩, true)]), (⟨3819, 524288⟩, [(⟨2127, 524288⟩, ⟨77, 20⟩, false), (⟨3819, 524288⟩, ⟨37, 10⟩, false), (⟨1273, 131072⟩, ⟨73, 20⟩, true)]), (⟨2487, 262144⟩, [(⟨1349, 262144⟩, ⟨77, 20⟩, false), (⟨2487, 262144⟩, ⟨73, 20⟩, false), (⟨2897, 262144⟩, ⟨37, 10⟩, true), (⟨3307, 262144⟩, ⟨15, 4⟩, true)]), (⟨6129, 524288⟩, [(⟨6539, 1048576⟩, ⟨15, 4⟩, false), (⟨4699, 524288⟩, ⟨15, 4⟩, false), (⟨6129, 524288⟩, ⟨73, 20⟩, false), (⟨7769, 524288⟩, ⟨37, 10⟩, true)]), (⟨14567, 1048576⟩, [(⟨7681, 1048576⟩, ⟨77, 20⟩, false), (⟨14567, 1048576⟩, ⟨37, 10⟩, false), (⟨16207, 1048576⟩, ⟨15, 4⟩, false), (⟨17847, 1048576⟩, ⟨15, 4⟩, true)]), (⟨9593, 524288⟩, [(⟨4983, 524288⟩, ⟨15, 4⟩, false), (⟨911, 65536⟩, ⟨39, 10⟩, false), (⟨9593, 524288⟩, ⟨77, 20⟩, false), (⟨11233, 524288⟩, ⟨77, 20⟩, false)]), (⟨11903, 524288⟩, [(⟨6125, 524288⟩, ⟨73, 20⟩, false), (⟨4507, 262144⟩, ⟨39, 10⟩, false), (⟨20917, 1048576⟩, ⟨4, 1⟩, false), (⟨11903, 524288⟩, ⟨77, 20⟩, false), (⟨13543, 524288⟩, ⟨15, 4⟩, false)]), (⟨28425, 1048576⟩, [(⟨7267, 524288⟩, ⟨15, 4⟩, false), (⟨2685, 131072⟩, ⟨39, 10⟩, false), (⟨28425, 1048576⟩, ⟨15, 4⟩, false), (⟨31705, 1048576⟩, ⟨24, 5⟩, true)]), (⟨15367, 524288⟩, [(⟨15505, 1048576⟩, ⟨37, 10⟩, false), (⟨5737, 262144⟩, ⟨79, 20⟩, false), (⟨30391, 1048576⟩, ⟨4, 1⟩, false)]), (⟨8261, 262144⟩, [(⟨7171, 524288⟩, ⟨39, 10⟩, false), (⟨5303, 262144⟩, ⟨81, 20⟩, false), (⟨14041, 524288⟩, ⟨81, 20⟩, false)]), (⟨1177, 32768⟩, [(⟨3297, 262144⟩, ⟨81, 20⟩, false), (⟨6443, 262144⟩, ⟨77, 20⟩, false)])],
  [(⟨5025, 524288⟩, [(⟨5025, 524288⟩, ⟨18, 5⟩, false), (⟨1675, 131072⟩, ⟨73, 20⟩, true)]), (⟨9571, 524288⟩, [(⟨1267, 131072⟩, ⟨15, 4⟩, false), (⟨9571, 524288⟩, ⟨73, 20⟩, false), (⟨10785, 524288⟩, ⟨73, 20⟩, true), (⟨23997, 1048576⟩, ⟨37, 10⟩, true)]), (⟨2961, 131072⟩, [(⟨12391, 1048576⟩, ⟨77, 20⟩, false), (⟨2255, 131072⟩, ⟨39, 10⟩, false), (⟨2961, 131072⟩, ⟨15, 4⟩, false), (⟨28543, 1048576⟩, ⟨37, 10⟩, true)]), (⟨14117, 524288⟩, [(⟨7323, 524288⟩, ⟨39, 10⟩, false), (⟨14117, 524288⟩, ⟨15, 4⟩, false), (⟨33089, 1048576⟩, ⟨77, 20⟩, false)]), (⟨37327, 1048576⟩, [(⟨19155, 1048576⟩, ⟨77, 20⟩, false), (⟨28241, 1048576⟩, ⟨39, 10⟩, false), (⟨37327, 1048576⟩, ⟨79, 20⟩, false), (⟨21091, 524288⟩, ⟨77, 20⟩, false)]), (⟨11605, 262144⟩, [(⟨1479, 65536⟩, ⟨37, 10⟩, false), (⟨17521, 524288⟩, ⟨79, 20⟩, false), (⟨40731, 1048576⟩, ⟨39, 10⟩, false), (⟨11605, 262144⟩, ⟨15, 4⟩, false), (⟨51275, 1048576⟩, ⟨15, 4⟩, false)]), (⟨6939, 131072⟩, [(⟨14087, 524288⟩, ⟨37, 10⟩, false), (⟨41843, 1048576⟩, ⟨15, 4⟩, false), (⟨24339, 524288⟩, ⟨39, 10⟩, false), (⟨6939, 131072⟩, ⟨4, 1⟩, false), (⟨60367, 1048576⟩, ⟨26, 5⟩, true)]), (⟨57785, 1048576⟩, [(⟨7083, 262144⟩, ⟨15, 4⟩, false), (⟨21045, 524288⟩, ⟨79, 20⟩, false), (⟨6981, 131072⟩, ⟨79, 20⟩, false)]), (⟨30029, 524288⟩, [(⟨27187, 1048576⟩, ⟨77, 20⟩, false), (⟨40381, 1048576⟩, ⟨81, 20⟩, false), (⟨53575, 1048576⟩, ⟨4, 1⟩, false)]), (⟨16151, 262144⟩, [(⟨1627, 65536⟩, ⟨39, 10⟩, false), (⟨38667, 1048576⟩, ⟨83, 20⟩, false), (⟨25651, 524288⟩, ⟨81, 20⟩, false)]), (⟨2303, 32768⟩, [(⟨23755, 1048576⟩, ⟨81, 20⟩, false), (⟨11689, 262144⟩, ⟨39, 10⟩, false)])],
  [(⟨5209, 131072⟩, [(⟨2711, 131072⟩, ⟨15, 4⟩, false), (⟨5209, 131072⟩, ⟨18, 5⟩, false), (⟨44877, 1048576⟩, ⟨37, 10⟩, true)]), (⟨40941, 524288⟩, [(⟨5209, 131072⟩, ⟨77, 20⟩, false), (⟨61777, 1048576⟩, ⟨15, 4⟩, false), (⟨40941, 524288⟩, ⟨39, 10⟩, false), (⟨85087, 1048576⟩, ⟨39, 10⟩, false)]), (⟨25497, 262144⟩, [(⟨3229, 65536⟩, ⟨39, 10⟩, false), (⟨38413, 524288⟩, ⟨81, 20⟩, false), (⟨25497, 262144⟩, ⟨37, 10⟩, false), (⟨105193, 1048576⟩, ⟨17, 4⟩, true)]), (⟨14005, 131072⟩, [(⟨14165, 262144⟩, ⟨39, 10⟩, false), (⟨42175, 524288⟩, ⟨79, 20⟩, false), (⟨14005, 131072⟩, ⟨39, 10⟩, false), (⟨115245, 1048576⟩, ⟨111, 20⟩, true)]), (⟨58533, 524288⟩, [(⟨29579, 524288⟩, ⟨77, 20⟩, false), (⟨5507, 65536⟩, ⟨4, 1⟩, false), (⟨58533, 524288⟩, ⟨4, 1⟩, false), (⟨120271, 1048576⟩, ⟨6, 1⟩, true)]), (⟨29895, 262144⟩, [(⟨15021, 262144⟩, ⟨39, 10⟩, false), (⟨89509, 1048576⟩, ⟨81, 20⟩, false), (⟨59467, 524288⟩, ⟨79, 20⟩, false)]), (⟨122093, 1048576⟩, [(⟨58819, 1048576⟩, ⟨39, 10⟩, false), (⟨21905, 262144⟩, ⟨81, 20⟩, false), (⟨29105, 262144⟩, ⟨79, 20⟩, false)]), (⟨66073, 524288⟩, [(⟨14383, 262144⟩, ⟨39, 10⟩, false), (⟨10715, 131072⟩, ⟨83, 20⟩, false), (⟨113907, 1048576⟩, ⟨79, 20⟩, false)]), (⟨71099, 524288⟩, [(⟨13119, 262144⟩, ⟨81, 20⟩, false), (⟨51927, 524288⟩, ⟨39, 10⟩, false)]), (⟨317, 2048⟩, [(⟨11851, 262144⟩, ⟨17, 4⟩, false), (⟨46901, 524288⟩, ⟨81, 20⟩, false)])],
  [],
]

def cert17_M108_Bp : List QPair := [⟨1, 23409⟩, ⟨1, 5184⟩, ⟨1, 2025⟩, ⟨4, 3969⟩, ⟨25, 13689⟩, ⟨1, 324⟩, ⟨331, 65536⟩, ⟨33, 4096⟩, ⟨831, 65536⟩, ⟨1305, 65536⟩, ⟨1033, 32768⟩, ⟨3343, 65536⟩, ⟨2809, 32768⟩, ⟨2515, 16384⟩, ⟨25, 81⟩, ⟨64, 81⟩]
def cert17_M108_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨95, 262144⟩, [(⟨413, 1048576⟩, ⟨37, 10⟩, false)]), (⟨123, 262144⟩, [(⟨123, 262144⟩, ⟨37, 10⟩, false), (⟨525, 1048576⟩, ⟨73, 20⟩, true)]), (⟨151, 262144⟩, [(⟨469, 1048576⟩, ⟨77, 20⟩, false), (⟨151, 262144⟩, ⟨37, 10⟩, false), (⟨637, 1048576⟩, ⟨77, 20⟩, true)]), (⟨179, 262144⟩, [(⟨521, 1048576⟩, ⟨37, 10⟩, false), (⟨309, 524288⟩, ⟨77, 20⟩, false), (⟨667, 1048576⟩, ⟨15, 4⟩, false), (⟨173, 262144⟩, ⟨73, 20⟩, false), (⟨179, 262144⟩, ⟨73, 20⟩, false), (⟨749, 1048576⟩, ⟨73, 20⟩, true)]), (⟨207, 262144⟩, [(⟨573, 1048576⟩, ⟨15, 4⟩, false), (⟨159, 262144⟩, ⟨39, 10⟩, false), (⟨175, 262144⟩, ⟨37, 10⟩, false), (⟨207, 262144⟩, ⟨15, 4⟩, false), (⟨861, 1048576⟩, ⟨15, 4⟩, true)]), (⟨221, 262144⟩, [(⟨599, 1048576⟩, ⟨77, 20⟩, false), (⟨221, 262144⟩, ⟨15, 4⟩, false), (⟨917, 1048576⟩, ⟨77, 20⟩, false)]), (⟨235, 262144⟩, [(⟨625, 1048576⟩, ⟨39, 10⟩, false), (⟨391, 524288⟩, ⟨77, 20⟩, false), (⟨235, 262144⟩, ⟨15, 4⟩, false), (⟨973, 1048576⟩, ⟨15, 4⟩, false)]), (⟨291, 262144⟩, [(⟨1, 2048⟩, ⟨39, 10⟩, false), (⟨729, 1048576⟩, ⟨15, 4⟩, false), (⟨473, 524288⟩, ⟨15, 4⟩, false), (⟨291, 262144⟩, ⟨39, 10⟩, false), (⟨1197, 1048576⟩, ⟨81, 20⟩, false)]), (⟨347, 262144⟩, [(⟨833, 1048576⟩, ⟨15, 4⟩, false), (⟨555, 524288⟩, ⟨39, 10⟩, false), (⟨1249, 1048576⟩, ⟨79, 20⟩, false), (⟨347, 262144⟩, ⟨77, 20⟩, false), (⟨1421, 1048576⟩, ⟨39, 10⟩, false)]), (⟨403, 262144⟩, [(⟨75, 131072⟩, ⟨79, 20⟩, false), (⟨937, 1048576⟩, ⟨77, 20⟩, false), (⟨637, 524288⟩, ⟨39, 10⟩, false), (⟨403, 262144⟩, ⟨15, 4⟩, false), (⟨1645, 1048576⟩, ⟨9, 2⟩, true)]), (⟨459, 262144⟩, [(⟨313, 524288⟩, ⟨79, 20⟩, false), (⟨63, 65536⟩, ⟨4, 1⟩, false), (⟨1389, 1048576⟩, ⟨39, 10⟩, false), (⟨885, 524288⟩, ⟨39, 10⟩, false)]), (⟨515, 262144⟩, [(⟨445, 524288⟩, ⟨15, 4⟩, false), (⟨773, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨331, 524288⟩, [(⟨263, 524288⟩, ⟨15, 4⟩, false), (⟨331, 524288⟩, ⟨18, 5⟩, false), (⟨95, 131072⟩, ⟨73, 20⟩, true)]), (⟨105, 131072⟩, [(⟨611, 1048576⟩, ⟨37, 10⟩, false), (⟨363, 524288⟩, ⟨15, 4⟩, false), (⟨105, 131072⟩, ⟨73, 20⟩, false), (⟨469, 524288⟩, ⟨37, 10⟩, true)]), (⟨509, 524288⟩, [(⟨87, 131072⟩, ⟨15, 4⟩, false), (⟨509, 524288⟩, ⟨37, 10⟩, false), (⟨1067, 1048576⟩, ⟨37, 10⟩, true), (⟨273, 262144⟩, ⟨73, 20⟩, true), (⟨279, 262144⟩, ⟨37, 10⟩, true)]), (⟨687, 524288⟩, [(⟨27, 32768⟩, ⟨73, 20⟩, false), (⟨31, 32768⟩, ⟨77, 20⟩, false), (⟨1119, 1048576⟩, ⟨73, 20⟩, false), (⟨687, 524288⟩, ⟨15, 4⟩, false), (⟨23, 16384⟩, ⟨37, 10⟩, false)]), (⟨865, 524288⟩, [(⟨1033, 1048576⟩, ⟨15, 4⟩, false), (⟨691, 524288⟩, ⟨77, 20⟩, false), (⟨865, 524288⟩, ⟨15, 4⟩, false), (⟨457, 262144⟩, ⟨4, 1⟩, false)]), (⟨1043, 524288⟩, [(⟨601, 524288⟩, ⟨37, 10⟩, false), (⟨411, 262144⟩, ⟨77, 20⟩, false), (⟨1043, 524288⟩, ⟨77, 20⟩, false), (⟨273, 131072⟩, ⟨39, 10⟩, false)]), (⟨2441, 1048576⟩, [(⟨685, 524288⟩, ⟨15, 4⟩, false), (⟨953, 524288⟩, ⟨79, 20⟩, false), (⟨2441, 1048576⟩, ⟨15, 4⟩, false), (⟨2539, 1048576⟩, ⟨89, 20⟩, true)]), (⟨699, 262144⟩, [(⟨113, 131072⟩, ⟨4, 1⟩, false), (⟨763, 524288⟩, ⟨79, 20⟩, false), (⟨537, 262144⟩, ⟨39, 10⟩, false), (⟨2771, 1048576⟩, ⟨79, 20⟩, false)]), (⟨197, 65536⟩, [(⟨21, 16384⟩, ⟨15, 4⟩, false), (⟨151, 65536⟩, ⟨15, 4⟩, false)])],
  [(⟨631, 1048576⟩, [(⟨421, 524288⟩, ⟨18, 5⟩, false)]), (⟨57, 65536⟩, [(⟨57, 65536⟩, ⟨18, 5⟩, false), (⟨1123, 1048576⟩, ⟨73, 20⟩, true)]), (⟨737, 524288⟩, [(⟨475, 524288⟩, ⟨18, 5⟩, false), (⟨303, 262144⟩, ⟨73, 20⟩, false), (⟨737, 524288⟩, ⟨18, 5⟩, false), (⟨395, 262144⟩, ⟨37, 10⟩, true), (⟨1685, 1048576⟩, ⟨73, 20⟩, true)]), (⟨509, 262144⟩, [(⟨305, 262144⟩, ⟨73, 20⟩, false), (⟨407, 262144⟩, ⟨37, 10⟩, false), (⟨509, 262144⟩, ⟨37, 10⟩, false), (⟨2247, 1048576⟩, ⟨37, 10⟩, false)]), (⟨2599, 1048576⟩, [(⟨1491, 1048576⟩, ⟨37, 10⟩, false), (⟨2045, 1048576⟩, ⟨77, 20⟩, false), (⟨1161, 524288⟩, ⟨15, 4⟩, false), (⟨2599, 1048576⟩, ⟨77, 20⟩, false), (⟨1405, 524288⟩, ⟨79, 20⟩, false)]), (⟨931, 262144⟩, [(⟨593, 524288⟩, ⟨15, 4⟩, false), (⟨127, 65536⟩, ⟨77, 20⟩, false), (⟨1439, 524288⟩, ⟨77, 20⟩, false), (⟨3301, 1048576⟩, ⟨15, 4⟩, false), (⟨931, 262144⟩, ⟨15, 4⟩, false), (⟨3935, 1048576⟩, ⟨15, 4⟩, false)]), (⟨2143, 524288⟩, [(⟨655, 524288⟩, ⟨81, 20⟩, false), (⟨1149, 524288⟩, ⟨79, 20⟩, false), (⟨3287, 1048576⟩, ⟨39, 10⟩, false), (⟨1069, 262144⟩, ⟨79, 20⟩, false)]), (⟨303, 65536⟩, [(⟨1007, 524288⟩, ⟨39, 10⟩, false), (⟨1857, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨851, 1048576⟩, [(⟨851, 1048576⟩, ⟨73, 20⟩, false), (⟨1135, 1048576⟩, ⟨18, 5⟩, true)]), (⟨325, 262144⟩, [(⟨325, 262144⟩, ⟨18, 5⟩, false), (⟨423, 262144⟩, ⟨18, 5⟩, true)]), (⟨1749, 1048576⟩, [(⟨281, 262144⟩, ⟨37, 10⟩, false), (⟨1749, 1048576⟩, ⟨73, 20⟩, false), (⟨1847, 1048576⟩, ⟨37, 10⟩, true), (⟨1945, 1048576⟩, ⟨18, 5⟩, true), (⟨2141, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1099, 524288⟩, [(⟨671, 524288⟩, ⟨15, 4⟩, false), (⟨885, 524288⟩, ⟨15, 4⟩, false), (⟨1099, 524288⟩, ⟨73, 20⟩, false), (⟨1295, 524288⟩, ⟨73, 20⟩, true)]), (⟨387, 131072⟩, [(⟨445, 262144⟩, ⟨37, 10⟩, false), (⟨1219, 524288⟩, ⟨15, 4⟩, false), (⟨387, 131072⟩, ⟨73, 20⟩, false), (⟨109, 32768⟩, ⟨37, 10⟩, false)]), (⟨3993, 1048576⟩, [(⟨277, 131072⟩, ⟨73, 20⟩, false), (⟨97, 32768⟩, ⟨77, 20⟩, false), (⟨887, 262144⟩, ⟨15, 4⟩, false), (⟨3993, 1048576⟩, ⟨77, 20⟩, false), (⟨4385, 1048576⟩, ⟨79, 20⟩, false)]), (⟨1447, 262144⟩, [(⟨435, 262144⟩, ⟨77, 20⟩, false), (⟨3089, 1048576⟩, ⟨77, 20⟩, false), (⟨2219, 524288⟩, ⟨77, 20⟩, false), (⟨5113, 1048576⟩, ⟨15, 4⟩, false), (⟨1447, 262144⟩, ⟨15, 4⟩, false), (⟨1545, 262144⟩, ⟨15, 4⟩, false)]), (⟨3343, 524288⟩, [(⟨121, 65536⟩, ⟨81, 20⟩, false), (⟨3505, 1048576⟩, ⟨39, 10⟩, false), (⟨2537, 524288⟩, ⟨39, 10⟩, false), (⟨1661, 262144⟩, ⟨79, 20⟩, false)]), (⟨237, 32768⟩, [(⟨763, 262144⟩, ⟨39, 10⟩, false), (⟨2873, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨483, 262144⟩, [(⟨79, 65536⟩, ⟨73, 20⟩, false), (⟨483, 262144⟩, ⟨18, 5⟩, false), (⟨2093, 1048576⟩, ⟨73, 20⟩, true), (⟨1127, 524288⟩, ⟨18, 5⟩, true), (⟨161, 65536⟩, ⟨18, 5⟩, true)]), (⟨333, 131072⟩, [(⟨1623, 1048576⟩, ⟨73, 20⟩, false), (⟨333, 131072⟩, ⟨73, 20⟩, false), (⟨2991, 1048576⟩, ⟨73, 20⟩, true), (⟨1659, 524288⟩, ⟨73, 20⟩, true)]), (⟨849, 262144⟩, [(⟨991, 524288⟩, ⟨15, 4⟩, false), (⟨2689, 1048576⟩, ⟨15, 4⟩, false), (⟨849, 262144⟩, ⟨73, 20⟩, false), (⟨2025, 524288⟩, ⟨73, 20⟩, true)]), (⟨4859, 1048576⟩, [(⟨2699, 1048576⟩, ⟨37, 10⟩, false), (⟨3779, 1048576⟩, ⟨15, 4⟩, false), (⟨4049, 1048576⟩, ⟨37, 10⟩, false), (⟨4319, 1048576⟩, ⟨37, 10⟩, false), (⟨4859, 1048576⟩, ⟨37, 10⟩, false), (⟨5513, 1048576⟩, ⟨37, 10⟩, false)]), (⟨3161, 524288⟩, [(⟨427, 131072⟩, ⟨73, 20⟩, false), (⟨4869, 1048576⟩, ⟨77, 20⟩, false), (⟨1399, 262144⟩, ⟨15, 4⟩, false), (⟨3161, 524288⟩, ⟨77, 20⟩, false), (⟨109, 16384⟩, ⟨79, 20⟩, false)]), (⟨9249, 1048576⟩, [(⟨1325, 524288⟩, ⟨39, 10⟩, false), (⟨2425, 524288⟩, ⟨77, 20⟩, false), (⟨3525, 524288⟩, ⟨77, 20⟩, false), (⟨4075, 524288⟩, ⟨15, 4⟩, false), (⟨9249, 1048576⟩, ⟨37, 10⟩, false), (⟨9903, 1048576⟩, ⟨15, 4⟩, false)]), (⟨1339, 131072⟩, [(⟨23, 8192⟩, ⟨81, 20⟩, false), (⟨2733, 524288⟩, ⟨39, 10⟩, false), (⟨1997, 262144⟩, ⟨39, 10⟩, false), (⟨10511, 1048576⟩, ⟨79, 20⟩, false)]), (⟨761, 65536⟩, [(⟨1183, 262144⟩, ⟨79, 20⟩, false), (⟨1131, 131072⟩, ⟨15, 4⟩, false)])],
  [(⟨381, 131072⟩, [(⟨941, 524288⟩, ⟨37, 10⟩, false), (⟨381, 131072⟩, ⟨18, 5⟩, false), (⟨889, 262144⟩, ⟨73, 20⟩, true), (⟨127, 32768⟩, ⟨18, 5⟩, true)]), (⟨2145, 524288⟩, [(⟨1247, 524288⟩, ⟨15, 4⟩, false), (⟨2145, 524288⟩, ⟨73, 20⟩, false), (⟨2401, 524288⟩, ⟨73, 20⟩, true), (⟨2657, 524288⟩, ⟨73, 20⟩, true)]), (⟨5531, 1048576⟩, [(⟨3105, 1048576⟩, ⟨15, 4⟩, false), (⟨2159, 524288⟩, ⟨15, 4⟩, false), (⟨5531, 1048576⟩, ⟨73, 20⟩, false), (⟨6555, 1048576⟩, ⟨73, 20⟩, true)]), (⟨4007, 524288⟩, [(⟨541, 131072⟩, ⟨37, 10⟩, false), (⟨6171, 1048576⟩, ⟨15, 4⟩, false), (⟨4007, 524288⟩, ⟨73, 20⟩, false), (⟨4519, 524288⟩, ⟨37, 10⟩, false)]), (⟨5249, 524288⟩, [(⟨347, 65536⟩, ⟨73, 20⟩, false), (⟨8025, 1048576⟩, ⟨77, 20⟩, false), (⟨4631, 524288⟩, ⟨15, 4⟩, false), (⟨5249, 524288⟩, ⟨39, 10⟩, false), (⟨5761, 524288⟩, ⟨4, 1⟩, false)]), (⟨6491, 524288⟩, [(⟨3673, 1048576⟩, ⟨4, 1⟩, false), (⟨847, 131072⟩, ⟨77, 20⟩, false), (⟨9879, 1048576⟩, ⟨77, 20⟩, false), (⟨6491, 524288⟩, ⟨15, 4⟩, false), (⟨7003, 524288⟩, ⟨39, 10⟩, false)]), (⟨15465, 1048576⟩, [(⟨7999, 1048576⟩, ⟨37, 10⟩, false), (⟨2933, 262144⟩, ⟨79, 20⟩, false), (⟨15465, 1048576⟩, ⟨15, 4⟩, false), (⟨16489, 1048576⟩, ⟨91, 20⟩, true)]), (⟨4487, 262144⟩, [(⟨2329, 524288⟩, ⟨83, 20⟩, false), (⟨2205, 262144⟩, ⟨79, 20⟩, false), (⟨6491, 524288⟩, ⟨39, 10⟩, false), (⟨17143, 1048576⟩, ⟨79, 20⟩, false)]), (⟨1277, 65536⟩, [(⟨1893, 262144⟩, ⟨79, 20⟩, false), (⟨3665, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨2585, 524288⟩, [(⟨1517, 524288⟩, ⟨37, 10⟩, false), (⟨2585, 524288⟩, ⟨18, 5⟩, false), (⟨1471, 262144⟩, ⟨37, 10⟩, true), (⟨6597, 1048576⟩, ⟨18, 5⟩, true)]), (⟨301, 32768⟩, [(⟨655, 131072⟩, ⟨37, 10⟩, false), (⟨1859, 262144⟩, ⟨37, 10⟩, false), (⟨301, 32768⟩, ⟨18, 5⟩, false), (⟨11059, 1048576⟩, ⟨73, 20⟩, true)]), (⟨14093, 1048576⟩, [(⟨3723, 524288⟩, ⟨37, 10⟩, false), (⟨5385, 524288⟩, ⟨15, 4⟩, false), (⟨14093, 1048576⟩, ⟨15, 4⟩, false), (⟨7403, 524288⟩, ⟨73, 20⟩, true), (⟨485, 32768⟩, ⟨15, 4⟩, false)]), (⟨9277, 524288⟩, [(⟨2413, 262144⟩, ⟨37, 10⟩, false), (⟨14103, 1048576⟩, ⟨39, 10⟩, false), (⟨9277, 524288⟩, ⟨77, 20⟩, false), (⟨19981, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2877, 131072⟩, [(⟨2965, 262144⟩, ⟨73, 20⟩, false), (⟨8719, 524288⟩, ⟨39, 10⟩, false), (⟨20227, 1048576⟩, ⟨4, 1⟩, false), (⟨2877, 131072⟩, ⟨77, 20⟩, false), (⟨24443, 1048576⟩, ⟨77, 20⟩, false)]), (⟨27477, 1048576⟩, [(⟨7033, 524288⟩, ⟨15, 4⟩, false), (⟨5193, 262144⟩, ⟨39, 10⟩, false), (⟨27477, 1048576⟩, ⟨37, 10⟩, false), (⟨3613, 131072⟩, ⟨24, 5⟩, true)]), (⟨7427, 262144⟩, [(⟨7811, 1048576⟩, ⟨17, 4⟩, false), (⟨937, 65536⟩, ⟨81, 20⟩, false), (⟨11087, 524288⟩, ⟨39, 10⟩, false), (⟨29355, 1048576⟩, ⟨79, 20⟩, false)]), (⟨15969, 524288⟩, [(⟨1733, 131072⟩, ⟨77, 20⟩, false), (⟨10247, 524288⟩, ⟨81, 20⟩, false), (⟨6781, 262144⟩, ⟨81, 20⟩, false)]), (⟨2275, 65536⟩, [(⟨6369, 524288⟩, ⟨4, 1⟩, false), (⟨12447, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨4861, 524288⟩, [(⟨5575, 524288⟩, ⟨18, 5⟩, false)]), (⟨9243, 524288⟩, [(⟨9811, 1048576⟩, ⟨15, 4⟩, false), (⟨3537, 262144⟩, ⟨77, 20⟩, false), (⟨9243, 524288⟩, ⟨37, 10⟩, false), (⟨9957, 524288⟩, ⟨15, 4⟩, true)]), (⟨13625, 524288⟩, [(⟨7079, 524288⟩, ⟨77, 20⟩, false), (⟨647, 32768⟩, ⟨37, 10⟩, false), (⟨13625, 524288⟩, ⟨15, 4⟩, false), (⟨14339, 524288⟩, ⟨15, 4⟩, false)]), (⟨36015, 1048576⟩, [(⟨2313, 131072⟩, ⟨77, 20⟩, false), (⟨6815, 262144⟩, ⟨77, 20⟩, false), (⟨36015, 1048576⟩, ⟨79, 20⟩, false), (⟨37443, 1048576⟩, ⟨4, 1⟩, false)]), (⟨11195, 262144⟩, [(⟨5713, 262144⟩, ⟨37, 10⟩, false), (⟨4227, 131072⟩, ⟨79, 20⟩, false), (⟨19649, 524288⟩, ⟨39, 10⟩, false), (⟨11195, 262144⟩, ⟨15, 4⟩, false), (⟨361, 8192⟩, ⟨39, 10⟩, false)]), (⟨6693, 131072⟩, [(⟨13599, 524288⟩, ⟨73, 20⟩, false), (⟨4223, 131072⟩, ⟨83, 20⟩, false), (⟨40371, 1048576⟩, ⟨39, 10⟩, false), (⟨23479, 524288⟩, ⟨39, 10⟩, false), (⟨6693, 131072⟩, ⟨4, 1⟩, false), (⟨13743, 262144⟩, ⟨26, 5⟩, true)]), (⟨3415, 65536⟩, [(⟨13693, 524288⟩, ⟨37, 10⟩, false), (⟨40657, 1048576⟩, ⟨79, 20⟩, false), (⟨6741, 131072⟩, ⟨79, 20⟩, false)]), (⟨55735, 1048576⟩, [(⟨26833, 1048576⟩, ⟨15, 4⟩, false), (⟨4979, 131072⟩, ⟨4, 1⟩, false), (⟨1651, 32768⟩, ⟨79, 20⟩, false)]), (⟨28963, 524288⟩, [(⟨6569, 262144⟩, ⟨15, 4⟩, false), (⟨19503, 524288⟩, ⟨4, 1⟩, false), (⟨51737, 1048576⟩, ⟨4, 1⟩, false)]), (⟨15577, 262144⟩, [(⟨25163, 1048576⟩, ⟨39, 10⟩, false), (⟨18677, 524288⟩, ⟨81, 20⟩, false), (⟨24773, 524288⟩, ⟨81, 20⟩, false)]), (⟨2221, 32768⟩, [(⟨11473, 524288⟩, ⟨81, 20⟩, false), (⟨11291, 262144⟩, ⟨77, 20⟩, false)])],
  [],
  [],
]

def cert18_M1_Bp : List QPair := [⟨1, 29241⟩, ⟨16, 104329⟩, ⟨9, 23104⟩, ⟨64, 81225⟩, ⟨93, 65536⟩, ⟨159, 65536⟩, ⟨257, 65536⟩, ⟨405, 65536⟩, ⟨313, 32768⟩, ⟨15, 1024⟩, ⟨1477, 65536⟩, ⟨2299, 65536⟩, ⟨1833, 32768⟩, ⟨6069, 65536⟩, ⟨1347, 8192⟩, ⟨329, 1024⟩, ⟨289, 361⟩]
def cert18_M1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [(⟨35, 131072⟩, [(⟨71, 262144⟩, ⟨37, 10⟩, false)]), (⟨51, 131072⟩, [(⟨143, 524288⟩, ⟨15, 4⟩, false), (⟨347, 1048576⟩, ⟨39, 10⟩, false), (⟨51, 131072⟩, ⟨15, 4⟩, false), (⟨103, 262144⟩, ⟨77, 20⟩, false)]), (⟨59, 131072⟩, [(⟨157, 524288⟩, ⟨15, 4⟩, false), (⟨393, 1048576⟩, ⟨39, 10⟩, false), (⟨59, 131072⟩, ⟨15, 4⟩, false), (⟨119, 262144⟩, ⟨39, 10⟩, false)]), (⟨535, 1048576⟩, [(⟨85, 262144⟩, ⟨39, 10⟩, false), (⟨219, 524288⟩, ⟨15, 4⟩, false), (⟨535, 1048576⟩, ⟨77, 20⟩, false), (⟨539, 1048576⟩, ⟨99, 20⟩, true)]), (⟨283, 524288⟩, [(⟨343, 1048576⟩, ⟨79, 20⟩, false), (⟨111, 262144⟩, ⟨79, 20⟩, false), (⟨545, 1048576⟩, ⟨79, 20⟩, false)]), (⟨299, 524288⟩, [(⟨325, 1048576⟩, ⟨81, 20⟩, false), (⟨257, 524288⟩, ⟨15, 4⟩, false)]), (⟨331, 524288⟩, [(⟨19, 65536⟩, ⟨83, 20⟩, false), (⟨241, 524288⟩, ⟨77, 20⟩, false)])],
  [(⟨9, 32768⟩, [(⟨165, 524288⟩, ⟨37, 10⟩, false)]), (⟨199, 524288⟩, [(⟨153, 524288⟩, ⟨39, 10⟩, false), (⟨329, 1048576⟩, ⟨15, 4⟩, false), (⟨11, 32768⟩, ⟨37, 10⟩, false), (⟨199, 524288⟩, ⟨15, 4⟩, false), (⟨55, 131072⟩, ⟨37, 10⟩, true)]), (⟨213, 524288⟩, [(⟨213, 524288⟩, ⟨37, 10⟩, false), (⟨117, 262144⟩, ⟨15, 4⟩, false)]), (⟨453, 1048576⟩, [(⟨453, 1048576⟩, ⟨37, 10⟩, false), (⟨237, 524288⟩, ⟨77, 20⟩, false), (⟨495, 1048576⟩, ⟨77, 20⟩, false)]), (⟨127, 262144⟩, [(⟨89, 262144⟩, ⟨15, 4⟩, false), (⟨27, 65536⟩, ⟨79, 20⟩, false), (⟨127, 262144⟩, ⟨15, 4⟩, false), (⟨275, 524288⟩, ⟨79, 20⟩, false)]), (⟨617, 1048576⟩, [(⟨101, 262144⟩, ⟨77, 20⟩, false), (⟨617, 1048576⟩, ⟨77, 20⟩, false), (⟨659, 1048576⟩, ⟨39, 10⟩, false)]), (⟨363, 524288⟩, [(⟨227, 524288⟩, ⟨15, 4⟩, false), (⟨295, 524288⟩, ⟨79, 20⟩, false), (⟨329, 524288⟩, ⟨39, 10⟩, false), (⟨363, 524288⟩, ⟨77, 20⟩, false), (⟨3, 4096⟩, ⟨39, 10⟩, false)]), (⟨209, 262144⟩, [(⟨21, 65536⟩, ⟨4, 1⟩, false), (⟨251, 524288⟩, ⟨79, 20⟩, false), (⟨669, 1048576⟩, ⟨77, 20⟩, false), (⟨209, 262144⟩, ⟨15, 4⟩, false), (⟨439, 524288⟩, ⟨19, 4⟩, true)]), (⟨473, 524288⟩, [(⟨65, 131072⟩, ⟨15, 4⟩, false), (⟨701, 1048576⟩, ⟨39, 10⟩, false), (⟨441, 524288⟩, ⟨79, 20⟩, false)]), (⟨33, 32768⟩, [(⟨463, 1048576⟩, ⟨79, 20⟩, false), (⟨193, 262144⟩, ⟨77, 20⟩, false)])],
  [(⟨187, 524288⟩, [(⟨187, 524288⟩, ⟨15, 4⟩, false), (⟨199, 524288⟩, ⟨73, 20⟩, true), (⟨211, 524288⟩, ⟨73, 20⟩, true), (⟨235, 524288⟩, ⟨37, 10⟩, true)]), (⟨459, 1048576⟩, [(⟨459, 1048576⟩, ⟨73, 20⟩, false), (⟨507, 1048576⟩, ⟨77, 20⟩, true), (⟨555, 1048576⟩, ⟨37, 10⟩, true)]), (⟨17, 32768⟩, [(⟨395, 1048576⟩, ⟨37, 10⟩, false), (⟨17, 32768⟩, ⟨73, 20⟩, false), (⟨5, 8192⟩, ⟨37, 10⟩, true)]), (⟨315, 524288⟩, [(⟨217, 524288⟩, ⟨15, 4⟩, false), (⟨315, 524288⟩, ⟨37, 10⟩, false), (⟨363, 524288⟩, ⟨73, 20⟩, true)]), (⟨715, 1048576⟩, [(⟨237, 524288⟩, ⟨39, 10⟩, false), (⟨715, 1048576⟩, ⟨15, 4⟩, false), (⟨811, 1048576⟩, ⟨15, 4⟩, false)]), (⟨443, 524288⟩, [(⟨97, 262144⟩, ⟨79, 20⟩, false), (⟨277, 524288⟩, ⟨77, 20⟩, false), (⟨45, 65536⟩, ⟨77, 20⟩, false), (⟨443, 524288⟩, ⟨39, 10⟩, false), (⟨491, 524288⟩, ⟨79, 20⟩, false)]), (⟨1227, 1048576⟩, [(⟨89, 131072⟩, ⟨37, 10⟩, false), (⟨485, 524288⟩, ⟨39, 10⟩, false), (⟨549, 524288⟩, ⟨15, 4⟩, false), (⟨1227, 1048576⟩, ⟨15, 4⟩, false), (⟨1323, 1048576⟩, ⟨77, 20⟩, false)]), (⟨699, 524288⟩, [(⟨487, 1048576⟩, ⟨4, 1⟩, false), (⟨395, 524288⟩, ⟨81, 20⟩, false), (⟨547, 524288⟩, ⟨39, 10⟩, false), (⟨1397, 1048576⟩, ⟨79, 20⟩, false)]), (⟨49, 32768⟩, [(⟨11, 16384⟩, ⟨77, 20⟩, false), (⟨613, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨247, 524288⟩, [(⟨49, 131072⟩, ⟨15, 4⟩, false), (⟨247, 524288⟩, ⟨73, 20⟩, false), (⟨9, 16384⟩, ⟨37, 10⟩, true), (⟨309, 524288⟩, ⟨73, 20⟩, true), (⟨659, 1048576⟩, ⟨73, 20⟩, true)]), (⟨157, 262144⟩, [(⟨57, 131072⟩, ⟨37, 10⟩, false), (⟨271, 524288⟩, ⟨77, 20⟩, false), (⟨157, 262144⟩, ⟨73, 20⟩, false), (⟨91, 131072⟩, ⟨37, 10⟩, true), (⟨829, 1048576⟩, ⟨37, 10⟩, true)]), (⟨381, 524288⟩, [(⟨519, 1048576⟩, ⟨15, 4⟩, false), (⟨381, 524288⟩, ⟨37, 10⟩, false), (⟨203, 262144⟩, ⟨37, 10⟩, true), (⟨431, 524288⟩, ⟨37, 10⟩, true), (⟨963, 1048576⟩, ⟨15, 4⟩, true)]), (⟨7, 8192⟩, [(⟨291, 524288⟩, ⟨15, 4⟩, false), (⟨739, 1048576⟩, ⟨77, 20⟩, false), (⟨7, 8192⟩, ⟨37, 10⟩, false), (⟨1097, 1048576⟩, ⟨37, 10⟩, true)]), (⟨515, 524288⟩, [(⟨323, 524288⟩, ⟨37, 10⟩, false), (⟨515, 524288⟩, ⟨37, 10⟩, false), (⟨565, 524288⟩, ⟨15, 4⟩, false), (⟨1231, 1048576⟩, ⟨37, 10⟩, true)]), (⟨649, 524288⟩, [(⟨773, 1048576⟩, ⟨15, 4⟩, false), (⟨259, 262144⟩, ⟨39, 10⟩, false), (⟨649, 524288⟩, ⟨15, 4⟩, false), (⟨1499, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1833, 1048576⟩, [(⟨1027, 1048576⟩, ⟨73, 20⟩, false), (⟨715, 524288⟩, ⟨39, 10⟩, false), (⟨51, 32768⟩, ⟨77, 20⟩, false), (⟨1833, 1048576⟩, ⟨15, 4⟩, false), (⟨1017, 524288⟩, ⟨15, 4⟩, false)]), (⟨37, 16384⟩, [(⟨171, 262144⟩, ⟨81, 20⟩, false), (⟨1157, 1048576⟩, ⟨39, 10⟩, false), (⟨815, 524288⟩, ⟨77, 20⟩, false), (⟨2103, 1048576⟩, ⟨39, 10⟩, false)])],
  [(⟨83, 131072⟩, [(⟨83, 131072⟩, ⟨73, 20⟩, false), (⟨443, 524288⟩, ⟨18, 5⟩, true)]), (⟨869, 1048576⟩, [(⟨869, 1048576⟩, ⟨18, 5⟩, false), (⟨1159, 1048576⟩, ⟨18, 5⟩, true)]), (⟨537, 524288⟩, [(⟨173, 262144⟩, ⟨37, 10⟩, false), (⟨537, 524288⟩, ⟨73, 20⟩, false), (⟨1253, 1048576⟩, ⟨73, 20⟩, true), (⟨179, 131072⟩, ⟨37, 10⟩, true)]), (⟨371, 262144⟩, [(⟨111, 131072⟩, ⟨15, 4⟩, false), (⟨593, 524288⟩, ⟨15, 4⟩, false), (⟨371, 262144⟩, ⟨37, 10⟩, false), (⟨833, 524288⟩, ⟨73, 20⟩, true), (⟨439, 262144⟩, ⟨37, 10⟩, true), (⟨1847, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1895, 1048576⟩, [(⟨543, 524288⟩, ⟨37, 10⟩, false), (⟨745, 524288⟩, ⟨77, 20⟩, false), (⟨423, 262144⟩, ⟨77, 20⟩, false), (⟨1895, 1048576⟩, ⟨77, 20⟩, false), (⟨1129, 524288⟩, ⟨39, 10⟩, false)]), (⟨679, 262144⟩, [(⟨865, 1048576⟩, ⟨15, 4⟩, false), (⟨741, 524288⟩, ⟨77, 20⟩, false), (⟨2099, 1048576⟩, ⟨77, 20⟩, false), (⟨301, 131072⟩, ⟨77, 20⟩, false), (⟨679, 262144⟩, ⟨15, 4⟩, false), (⟨3079, 1048576⟩, ⟨15, 4⟩, false)]), (⟨221, 65536⟩, [(⟨977, 1048576⟩, ⟨81, 20⟩, false), (⟨857, 524288⟩, ⟨39, 10⟩, false), (⟨2451, 1048576⟩, ⟨39, 10⟩, false), (⟨797, 262144⟩, ⟨39, 10⟩, false)])],
  [(⟨459, 524288⟩, [(⟨5, 8192⟩, ⟨73, 20⟩, false), (⟨459, 524288⟩, ⟨18, 5⟩, false), (⟨497, 524288⟩, ⟨37, 10⟩, true), (⟨129, 131072⟩, ⟨73, 20⟩, true), (⟨1071, 1048576⟩, ⟨18, 5⟩, true), (⟨153, 131072⟩, ⟨18, 5⟩, true)]), (⟨617, 524288⟩, [(⟨397, 524288⟩, ⟨37, 10⟩, false), (⟨617, 524288⟩, ⟨73, 20⟩, false), (⟨1337, 1048576⟩, ⟨15, 4⟩, true), (⟨45, 32768⟩, ⟨73, 20⟩, true), (⟨823, 524288⟩, ⟨37, 10⟩, true)]), (⟨775, 524288⟩, [(⟨237, 262144⟩, ⟨15, 4⟩, false), (⟨1249, 1048576⟩, ⟨15, 4⟩, false), (⟨775, 524288⟩, ⟨73, 20⟩, false), (⟨113, 65536⟩, ⟨15, 4⟩, true), (⟨2067, 1048576⟩, ⟨73, 20⟩, true)]), (⟨933, 524288⟩, [(⟨551, 524288⟩, ⟨37, 10⟩, false), (⟨933, 524288⟩, ⟨73, 20⟩, false), (⟨619, 262144⟩, ⟨37, 10⟩, true)]), (⟨1091, 524288⟩, [(⟨157, 131072⟩, ⟨15, 4⟩, false), (⟨1719, 1048576⟩, ⟨77, 20⟩, false), (⟨1091, 524288⟩, ⟨15, 4⟩, false), (⟨2487, 1048576⟩, ⟨37, 10⟩, true), (⟨349, 131072⟩, ⟨15, 4⟩, true)]), (⟨1407, 524288⟩, [(⟨781, 524288⟩, ⟨73, 20⟩, false), (⟨547, 262144⟩, ⟨15, 4⟩, false), (⟨2501, 1048576⟩, ⟨77, 20⟩, false), (⟨1407, 524288⟩, ⟨77, 20⟩, false), (⟨107, 32768⟩, ⟨39, 10⟩, false)]), (⟨4079, 1048576⟩, [(⟨307, 262144⟩, ⟨79, 20⟩, false), (⟨1089, 524288⟩, ⟨77, 20⟩, false), (⟨391, 131072⟩, ⟨77, 20⟩, false), (⟨901, 262144⟩, ⟨39, 10⟩, false), (⟨4079, 1048576⟩, ⟨15, 4⟩, false), (⟨4689, 1048576⟩, ⟨15, 4⟩, false)]), (⟨167, 32768⟩, [(⟨351, 262144⟩, ⟨4, 1⟩, false), (⟨317, 131072⟩, ⟨39, 10⟩, false), (⟨917, 262144⟩, ⟨39, 10⟩, false), (⟨4801, 1048576⟩, ⟨39, 10⟩, false)])],
  [(⟨329, 262144⟩, [(⟨863, 1048576⟩, ⟨73, 20⟩, false), (⟨329, 262144⟩, ⟨18, 5⟩, false), (⟨3, 2048⟩, ⟨73, 20⟩, true), (⟨1755, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1813, 1048576⟩, [(⟨553, 524288⟩, ⟨15, 4⟩, false), (⟨1813, 1048576⟩, ⟨18, 5⟩, false), (⟨529, 262144⟩, ⟨73, 20⟩, true), (⟨1209, 524288⟩, ⟨73, 20⟩, true)]), (⟨1155, 524288⟩, [(⟨675, 524288⟩, ⟨37, 10⟩, false), (⟨915, 524288⟩, ⟨15, 4⟩, false), (⟨1155, 524288⟩, ⟨73, 20⟩, false), (⟨2695, 1048576⟩, ⟨37, 10⟩, true), (⟨361, 131072⟩, ⟨15, 4⟩, true), (⟨385, 131072⟩, ⟨15, 4⟩, true)]), (⟨2807, 1048576⟩, [(⟨797, 524288⟩, ⟨73, 20⟩, false), (⟨2807, 1048576⟩, ⟨37, 10⟩, false), (⟨3743, 1048576⟩, ⟨73, 20⟩, true)]), (⟨413, 131072⟩, [(⟨919, 524288⟩, ⟨15, 4⟩, false), (⟨2571, 1048576⟩, ⟨77, 20⟩, false), (⟨413, 131072⟩, ⟨15, 4⟩, false), (⟨951, 262144⟩, ⟨37, 10⟩, true), (⟨269, 65536⟩, ⟨15, 4⟩, true)]), (⟨4297, 1048576⟩, [(⟨581, 262144⟩, ⟨73, 20⟩, false), (⟨1655, 524288⟩, ⟨15, 4⟩, false), (⟨951, 262144⟩, ⟨77, 20⟩, false), (⟨4297, 1048576⟩, ⟨77, 20⟩, false), (⟨5297, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1571, 262144⟩, [(⟨451, 262144⟩, ⟨39, 10⟩, false), (⟨1649, 524288⟩, ⟨15, 4⟩, false), (⟨4791, 1048576⟩, ⟨77, 20⟩, false), (⟨2769, 524288⟩, ⟨39, 10⟩, false), (⟨1571, 262144⟩, ⟨15, 4⟩, false), (⟨1821, 262144⟩, ⟨15, 4⟩, false)]), (⟨517, 65536⟩, [(⟨1031, 524288⟩, ⟨4, 1⟩, false), (⟨1909, 524288⟩, ⟨39, 10⟩, false), (⟨5575, 1048576⟩, ⟨39, 10⟩, false), (⟨1833, 262144⟩, ⟨39, 10⟩, false)])],
  [(⟨985, 524288⟩, [(⟨1221, 1048576⟩, ⟨37, 10⟩, false), (⟨399, 262144⟩, ⟨73, 20⟩, false), (⟨985, 524288⟩, ⟨18, 5⟩, false), (⟨1149, 524288⟩, ⟨73, 20⟩, true), (⟨1231, 524288⟩, ⟨73, 20⟩, true), (⟨2627, 1048576⟩, ⟨18, 5⟩, true)]), (⟨173, 65536⟩, [(⟨807, 524288⟩, ⟨15, 4⟩, false), (⟨173, 65536⟩, ⟨18, 5⟩, false), (⟨1615, 524288⟩, ⟨37, 10⟩, true), (⟨3691, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3567, 1048576⟩, [(⟨251, 131072⟩, ⟨37, 10⟩, false), (⟨697, 262144⟩, ⟨15, 4⟩, false), (⟨3567, 1048576⟩, ⟨73, 20⟩, false), (⟨2081, 524288⟩, ⟨15, 4⟩, true), (⟨4459, 1048576⟩, ⟨15, 4⟩, true), (⟨1189, 262144⟩, ⟨15, 4⟩, true)]), (⟨2183, 524288⟩, [(⟨1201, 524288⟩, ⟨37, 10⟩, false), (⟨2183, 524288⟩, ⟨37, 10⟩, false), (⟨2911, 524288⟩, ⟨37, 10⟩, true)]), (⟨1291, 262144⟩, [(⟨1397, 524288⟩, ⟨15, 4⟩, false), (⟨3979, 1048576⟩, ⟨77, 20⟩, false), (⟨1291, 262144⟩, ⟨15, 4⟩, false), (⟨1489, 262144⟩, ⟨37, 10⟩, true), (⟨1687, 262144⟩, ⟨15, 4⟩, true)]), (⟨3381, 524288⟩, [(⟨1791, 524288⟩, ⟨73, 20⟩, false), (⟨1293, 262144⟩, ⟨15, 4⟩, false), (⟨5967, 1048576⟩, ⟨77, 20⟩, false), (⟨3381, 524288⟩, ⟨77, 20⟩, false), (⟨4173, 524288⟩, ⟨77, 20⟩, false)]), (⟨9957, 1048576⟩, [(⟨689, 262144⟩, ⟨39, 10⟩, false), (⟨1289, 262144⟩, ⟨77, 20⟩, false), (⟨1889, 262144⟩, ⟨77, 20⟩, false), (⟨2189, 262144⟩, ⟨77, 20⟩, false), (⟨9957, 1048576⟩, ⟨15, 4⟩, false), (⟨11541, 1048576⟩, ⟨15, 4⟩, false)]), (⟨5777, 524288⟩, [(⟨5907, 1048576⟩, ⟨37, 10⟩, false), (⟨8687, 1048576⟩, ⟨39, 10⟩, false), (⟨11467, 1048576⟩, ⟨4, 1⟩, false)]), (⟨411, 32768⟩, [(⟨1277, 262144⟩, ⟨4, 1⟩, false), (⟨4935, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨3121, 1048576⟩, [(⟨115, 65536⟩, ⟨37, 10⟩, false), (⟨3121, 1048576⟩, ⟨18, 5⟩, false), (⟨1821, 524288⟩, ⟨73, 20⟩, true), (⟨2081, 524288⟩, ⟨18, 5⟩, true)]), (⟨1115, 262144⟩, [(⟨2503, 1048576⟩, ⟨15, 4⟩, false), (⟨1115, 262144⟩, ⟨73, 20⟩, false), (⟨1301, 262144⟩, ⟨73, 20⟩, true), (⟨5947, 1048576⟩, ⟨37, 10⟩, true)]), (⟨725, 131072⟩, [(⟨1583, 524288⟩, ⟨37, 10⟩, false), (⟨4483, 1048576⟩, ⟨15, 4⟩, false), (⟨725, 131072⟩, ⟨73, 20⟩, false), (⟨6767, 1048576⟩, ⟨15, 4⟩, true), (⟨3867, 524288⟩, ⟨37, 10⟩, true)]), (⟨4239, 524288⟩, [(⟨2245, 524288⟩, ⟨73, 20⟩, false), (⟨1621, 262144⟩, ⟨15, 4⟩, false), (⟨4239, 524288⟩, ⟨73, 20⟩, false), (⟨607, 65536⟩, ⟨15, 4⟩, false), (⟨10329, 1048576⟩, ⟨37, 10⟩, true), (⟨5473, 524288⟩, ⟨15, 4⟩, true)]), (⟨11157, 1048576⟩, [(⟨5815, 1048576⟩, ⟨73, 20⟩, false), (⟨4243, 524288⟩, ⟨77, 20⟩, false), (⟨4911, 524288⟩, ⟨77, 20⟩, false), (⟨11157, 1048576⟩, ⟨39, 10⟩, false), (⟨13625, 1048576⟩, ⟨77, 20⟩, false)]), (⟨3459, 262144⟩, [(⟨1785, 262144⟩, ⟨37, 10⟩, false), (⟨1311, 131072⟩, ⟨77, 20⟩, false), (⟨3459, 262144⟩, ⟨39, 10⟩, false), (⟨1019, 65536⟩, ⟨15, 4⟩, false)]), (⟨8257, 524288⟩, [(⟨529, 65536⟩, ⟨37, 10⟩, false), (⟨12489, 1048576⟩, ⟨4, 1⟩, false), (⟨8257, 524288⟩, ⟨15, 4⟩, false), (⟨9491, 524288⟩, ⟨91, 20⟩, true)]), (⟨19193, 1048576⟩, [(⟨591, 65536⟩, ⟨37, 10⟩, false), (⟨13983, 1048576⟩, ⟨39, 10⟩, false), (⟨9255, 524288⟩, ⟨4, 1⟩, false)]), (⟨1367, 65536⟩, [(⟨2029, 262144⟩, ⟨4, 1⟩, false), (⟨15831, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨5287, 1048576⟩, [(⟨187, 65536⟩, ⟨37, 10⟩, false), (⟨5287, 1048576⟩, ⟨18, 5⟩, false), (⟨771, 131072⟩, ⟨37, 10⟩, true), (⟨3525, 524288⟩, ⟨73, 20⟩, true)]), (⟨1253, 131072⟩, [(⟨1335, 262144⟩, ⟨37, 10⟩, false), (⟨3841, 524288⟩, ⟨15, 4⟩, false), (⟨1253, 131072⟩, ⟨73, 20⟩, false), (⟨11695, 1048576⟩, ⟨37, 10⟩, true), (⟨6265, 524288⟩, ⟨37, 10⟩, true), (⟨6683, 524288⟩, ⟨37, 10⟩, true)]), (⟨12393, 1048576⟩, [(⟨1629, 262144⟩, ⟨15, 4⟩, false), (⟨4727, 524288⟩, ⟨15, 4⟩, false), (⟨2731, 262144⟩, ⟨39, 10⟩, false), (⟨12393, 1048576⟩, ⟨37, 10⟩, false), (⟨8001, 524288⟩, ⟨37, 10⟩, true)]), (⟨7381, 524288⟩, [(⟨3845, 524288⟩, ⟨77, 20⟩, false), (⟨7381, 524288⟩, ⟨37, 10⟩, false), (⟨8283, 524288⟩, ⟨15, 4⟩, false), (⟨18371, 1048576⟩, ⟨15, 4⟩, true)]), (⟨19499, 1048576⟩, [(⟨1255, 131072⟩, ⟨15, 4⟩, false), (⟨7385, 524288⟩, ⟨39, 10⟩, false), (⟨19499, 1048576⟩, ⟨77, 20⟩, false), (⟨5777, 262144⟩, ⟨77, 20⟩, false)]), (⟨6059, 262144⟩, [(⟨12389, 1048576⟩, ⟨73, 20⟩, false), (⟨2289, 131072⟩, ⟨39, 10⟩, false), (⟨6059, 262144⟩, ⟨15, 4⟩, false), (⟨27845, 1048576⟩, ⟨15, 4⟩, false)]), (⟨14487, 524288⟩, [(⟨7369, 524288⟩, ⟨15, 4⟩, false), (⟨683, 32768⟩, ⟨79, 20⟩, false), (⟨14487, 524288⟩, ⟨15, 4⟩, false), (⟨32583, 1048576⟩, ⟨19, 4⟩, true)]), (⟨33711, 1048576⟩, [(⟨7955, 524288⟩, ⟨37, 10⟩, false), (⟨5907, 262144⟩, ⟨39, 10⟩, false), (⟨15673, 524288⟩, ⟨79, 20⟩, false)]), (⟨2403, 65536⟩, [(⟨6771, 524288⟩, ⟨81, 20⟩, false), (⟨26609, 1048576⟩, ⟨77, 20⟩, false)])],
  [(⟨5029, 524288⟩, [(⟨5029, 524288⟩, ⟨18, 5⟩, false), (⟨13411, 1048576⟩, ⟨18, 5⟩, true)]), (⟨4845, 262144⟩, [(⟨10125, 1048576⟩, ⟨15, 4⟩, false), (⟨461, 32768⟩, ⟨77, 20⟩, false), (⟨4845, 262144⟩, ⟨37, 10⟩, false), (⟨22089, 1048576⟩, ⟨73, 20⟩, true), (⟨12399, 524288⟩, ⟨37, 10⟩, true)]), (⟨24041, 1048576⟩, [(⟨6221, 524288⟩, ⟨77, 20⟩, false), (⟨9121, 524288⟩, ⟨39, 10⟩, false), (⟨24041, 1048576⟩, ⟨15, 4⟩, false), (⟨29459, 1048576⟩, ⟨37, 10⟩, true)]), (⟨14351, 524288⟩, [(⟨7379, 524288⟩, ⟨39, 10⟩, false), (⟨14351, 524288⟩, ⟨15, 4⟩, false), (⟨4265, 131072⟩, ⟨15, 4⟩, false)]), (⟨4753, 131072⟩, [(⟨19391, 1048576⟩, ⟨77, 20⟩, false), (⟨7177, 262144⟩, ⟨39, 10⟩, false), (⟨4753, 131072⟩, ⟨79, 20⟩, false), (⟨21721, 524288⟩, ⟨77, 20⟩, false)]), (⟨23673, 524288⟩, [(⟨3003, 131072⟩, ⟨37, 10⟩, false), (⟨35685, 1048576⟩, ⟨79, 20⟩, false), (⟨10379, 262144⟩, ⟨39, 10⟩, false), (⟨23673, 524288⟩, ⟨15, 4⟩, false), (⟨13191, 262144⟩, ⟨15, 4⟩, false)]), (⟨14167, 262144⟩, [(⟨1791, 65536⟩, ⟨37, 10⟩, false), (⟨21331, 524288⟩, ⟨77, 20⟩, false), (⟨14167, 262144⟩, ⟨15, 4⟩, false), (⟨31043, 524288⟩, ⟨26, 5⟩, true)]), (⟨29499, 524288⟩, [(⟨14431, 524288⟩, ⟨15, 4⟩, false), (⟨42977, 1048576⟩, ⟨79, 20⟩, false), (⟨14273, 262144⟩, ⟨79, 20⟩, false)]), (⟨61329, 1048576⟩, [(⟨13845, 524288⟩, ⟨77, 20⟩, false), (⟨20613, 524288⟩, ⟨81, 20⟩, false), (⟨27381, 524288⟩, ⟨4, 1⟩, false)]), (⟨32995, 524288⟩, [(⟨13255, 524288⟩, ⟨39, 10⟩, false), (⟨19735, 524288⟩, ⟨83, 20⟩, false), (⟨52431, 1048576⟩, ⟨81, 20⟩, false)]), (⟨4707, 65536⟩, [(⟨12089, 524288⟩, ⟨81, 20⟩, false), (⟨23885, 524288⟩, ⟨39, 10⟩, false)])],
  [(⟨10489, 262144⟩, [(⟨21629, 1048576⟩, ⟨15, 4⟩, false), (⟨1987, 65536⟩, ⟨77, 20⟩, false), (⟨10489, 262144⟩, ⟨37, 10⟩, false), (⟨11451, 262144⟩, ⟨73, 20⟩, true)]), (⟨41399, 524288⟩, [(⟨20979, 524288⟩, ⟨77, 20⟩, false), (⟨31189, 524288⟩, ⟨15, 4⟩, false), (⟨41399, 524288⟩, ⟨39, 10⟩, false), (⟨43323, 524288⟩, ⟨39, 10⟩, false)]), (⟨51609, 524288⟩, [(⟨26061, 524288⟩, ⟨39, 10⟩, false), (⟨38835, 524288⟩, ⟨81, 20⟩, false), (⟨51609, 524288⟩, ⟨37, 10⟩, false), (⟨53533, 524288⟩, ⟨17, 4⟩, true)]), (⟨28357, 262144⟩, [(⟨14301, 262144⟩, ⟨39, 10⟩, false), (⟨21329, 262144⟩, ⟨79, 20⟩, false), (⟨28357, 262144⟩, ⟨39, 10⟩, false), (⟨29319, 262144⟩, ⟨11, 2⟩, true)]), (⟨59267, 524288⟩, [(⟨59745, 1048576⟩, ⟨77, 20⟩, false), (⟨22285, 262144⟩, ⟨4, 1⟩, false), (⟨59267, 524288⟩, ⟨4, 1⟩, false), (⟨61191, 524288⟩, ⟨6, 1⟩, true)]), (⟨60543, 524288⟩, [(⟨7627, 131072⟩, ⟨39, 10⟩, false), (⟨91051, 1048576⟩, ⟨81, 20⟩, false), (⟨60543, 524288⟩, ⟨79, 20⟩, false), (⟨60629, 524288⟩, ⟨119, 20⟩, true)]), (⟨123639, 1048576⟩, [(⟨14955, 262144⟩, ⟨39, 10⟩, false), (⟨89263, 1048576⟩, ⟨81, 20⟩, false), (⟨59353, 524288⟩, ⟨79, 20⟩, false)]), (⟨66925, 524288⟩, [(⟨7315, 131072⟩, ⟨39, 10⟩, false), (⟨10917, 131072⟩, ⟨83, 20⟩, false), (⟨116153, 1048576⟩, ⟨79, 20⟩, false)]), (⟨36015, 262144⟩, [(⟨3337, 65536⟩, ⟨81, 20⟩, false), (⟨52971, 524288⟩, ⟨39, 10⟩, false)]), (⟨1285, 8192⟩, [(⟨48255, 1048576⟩, ⟨17, 4⟩, false), (⟨23933, 262144⟩, ⟨81, 20⟩, false)])],
  [],
]

def cert18_M108_Bp : List QPair := [⟨1, 29241⟩, ⟨16, 104329⟩, ⟨9, 23104⟩, ⟨64, 81225⟩, ⟨25, 17689⟩, ⟨144, 61009⟩, ⟨125, 32768⟩, ⟨49, 8192⟩, ⟨303, 32768⟩, ⟨929, 65536⟩, ⟨1429, 65536⟩, ⟨139, 4096⟩, ⟨3543, 65536⟩, ⟨5873, 65536⟩, ⟨10417, 65536⟩, ⟨1024, 3249⟩, ⟨289, 361⟩]
def cert18_M108_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨143, 524288⟩, [(⟨157, 524288⟩, ⟨37, 10⟩, false)]), (⟨23, 65536⟩, [(⟨23, 65536⟩, ⟨37, 10⟩, false), (⟨99, 262144⟩, ⟨73, 20⟩, true)]), (⟨451, 1048576⟩, [(⟨11, 32768⟩, ⟨77, 20⟩, false), (⟨451, 1048576⟩, ⟨37, 10⟩, false), (⟨479, 1048576⟩, ⟨15, 4⟩, true)]), (⟨123, 262144⟩, [(⟨123, 262144⟩, ⟨73, 20⟩, false), (⟨65, 131072⟩, ⟨73, 20⟩, true)]), (⟨267, 524288⟩, [(⟨195, 524288⟩, ⟨37, 10⟩, false), (⟨231, 524288⟩, ⟨77, 20⟩, false), (⟨249, 524288⟩, ⟨15, 4⟩, false), (⟨267, 524288⟩, ⟨37, 10⟩, false), (⟨281, 524288⟩, ⟨73, 20⟩, true)]), (⟨77, 131072⟩, [(⟨107, 262144⟩, ⟨15, 4⟩, false), (⟨475, 1048576⟩, ⟨39, 10⟩, false), (⟨261, 524288⟩, ⟨37, 10⟩, false), (⟨77, 131072⟩, ⟨15, 4⟩, false), (⟨161, 262144⟩, ⟨15, 4⟩, true)]), (⟨329, 524288⟩, [(⟨7, 16384⟩, ⟨77, 20⟩, false), (⟨329, 524288⟩, ⟨15, 4⟩, false), (⟨343, 524288⟩, ⟨77, 20⟩, false)]), (⟨699, 1048576⟩, [(⟨233, 524288⟩, ⟨39, 10⟩, false), (⟨699, 1048576⟩, ⟨37, 10⟩, false), (⟨727, 1048576⟩, ⟨15, 4⟩, false)]), (⟨27, 32768⟩, [(⟨191, 524288⟩, ⟨39, 10⟩, false), (⟨543, 1048576⟩, ⟨15, 4⟩, false), (⟨11, 16384⟩, ⟨15, 4⟩, false), (⟨27, 32768⟩, ⟨77, 20⟩, false), (⟨223, 262144⟩, ⟨81, 20⟩, false)]), (⟨1195, 1048576⟩, [(⟨7, 16384⟩, ⟨39, 10⟩, false), (⟨697, 1048576⟩, ⟨37, 10⟩, false), (⟨473, 524288⟩, ⟨15, 4⟩, false), (⟨535, 524288⟩, ⟨15, 4⟩, false), (⟨1195, 1048576⟩, ⟨37, 10⟩, false), (⟨1223, 1048576⟩, ⟨77, 20⟩, false)]), (⟨85, 65536⟩, [(⟨59, 131072⟩, ⟨79, 20⟩, false), (⟨189, 262144⟩, ⟨4, 1⟩, false), (⟨65, 65536⟩, ⟨39, 10⟩, false), (⟨331, 262144⟩, ⟨79, 20⟩, false)]), (⟨763, 524288⟩, [(⟨167, 262144⟩, ⟨15, 4⟩, false), (⟨1159, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨241, 524288⟩, [(⟨193, 524288⟩, ⟨37, 10⟩, false), (⟨241, 524288⟩, ⟨18, 5⟩, false), (⟨279, 524288⟩, ⟨73, 20⟩, true)]), (⟨305, 524288⟩, [(⟨447, 1048576⟩, ⟨37, 10⟩, false), (⟨33, 65536⟩, ⟨15, 4⟩, false), (⟨305, 524288⟩, ⟨18, 5⟩, false), (⟨343, 524288⟩, ⟨73, 20⟩, true)]), (⟨369, 524288⟩, [(⟨127, 262144⟩, ⟨15, 4⟩, false), (⟨369, 524288⟩, ⟨37, 10⟩, false), (⟨97, 131072⟩, ⟨37, 10⟩, true), (⟨795, 1048576⟩, ⟨37, 10⟩, true), (⟨407, 524288⟩, ⟨73, 20⟩, true)]), (⟨497, 524288⟩, [(⟨629, 1048576⟩, ⟨18, 5⟩, false), (⟨45, 65536⟩, ⟨77, 20⟩, false), (⟨383, 524288⟩, ⟨15, 4⟩, false), (⟨203, 262144⟩, ⟨37, 10⟩, false), (⟨497, 524288⟩, ⟨37, 10⟩, false), (⟨535, 524288⟩, ⟨15, 4⟩, false)]), (⟨625, 524288⟩, [(⟨375, 524288⟩, ⟨15, 4⟩, false), (⟨125, 131072⟩, ⟨39, 10⟩, false), (⟨625, 524288⟩, ⟨15, 4⟩, false), (⟨663, 524288⟩, ⟨4, 1⟩, false)]), (⟨1761, 1048576⟩, [(⟨609, 1048576⟩, ⟨77, 20⟩, false), (⟨993, 1048576⟩, ⟨77, 20⟩, false), (⟨1377, 1048576⟩, ⟨39, 10⟩, false), (⟨1569, 1048576⟩, ⟨15, 4⟩, false), (⟨1761, 1048576⟩, ⟨15, 4⟩, false), (⟨1837, 1048576⟩, ⟨77, 20⟩, false)]), (⟨63, 32768⟩, [(⟨663, 1048576⟩, ⟨81, 20⟩, false), (⟨557, 524288⟩, ⟨79, 20⟩, false), (⟨1565, 1048576⟩, ⟨39, 10⟩, false), (⟨63, 32768⟩, ⟨79, 20⟩, false), (⟨2037, 1048576⟩, ⟨113, 20⟩, true)]), (⟨71, 32768⟩, [(⟨497, 524288⟩, ⟨15, 4⟩, false), (⟨891, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨113, 262144⟩, [(⟨603, 1048576⟩, ⟨18, 5⟩, false)]), (⟨325, 524288⟩, [(⟨325, 524288⟩, ⟨73, 20⟩, false), (⟨821, 1048576⟩, ⟨73, 20⟩, true)]), (⟨53, 65536⟩, [(⟨291, 524288⟩, ⟨15, 4⟩, false), (⟨53, 65536⟩, ⟨37, 10⟩, false), (⟨891, 1048576⟩, ⟨18, 5⟩, true), (⟨467, 524288⟩, ⟨73, 20⟩, true), (⟨1019, 1048576⟩, ⟨73, 20⟩, true)]), (⟨523, 524288⟩, [(⟨339, 524288⟩, ⟨73, 20⟩, false), (⟨431, 524288⟩, ⟨37, 10⟩, false), (⟨523, 524288⟩, ⟨37, 10⟩, false), (⟨283, 262144⟩, ⟨15, 4⟩, true), (⟨1217, 1048576⟩, ⟨73, 20⟩, true)]), (⟨721, 524288⟩, [(⟨217, 262144⟩, ⟨73, 20⟩, false), (⟨1155, 1048576⟩, ⟨15, 4⟩, false), (⟨721, 524288⟩, ⟨73, 20⟩, false), (⟨1613, 1048576⟩, ⟨37, 10⟩, false)]), (⟨1839, 1048576⟩, [(⟨265, 262144⟩, ⟨37, 10⟩, false), (⟨725, 524288⟩, ⟨15, 4⟩, false), (⟨411, 262144⟩, ⟨15, 4⟩, false), (⟨1839, 1048576⟩, ⟨77, 20⟩, false), (⟨1005, 524288⟩, ⟨79, 20⟩, false)]), (⟨329, 131072⟩, [(⟨423, 524288⟩, ⟨15, 4⟩, false), (⟨721, 524288⟩, ⟨77, 20⟩, false), (⟨2037, 1048576⟩, ⟨77, 20⟩, false), (⟨1167, 524288⟩, ⟨77, 20⟩, false), (⟨329, 131072⟩, ⟨15, 4⟩, false), (⟨2803, 1048576⟩, ⟨77, 20⟩, false)]), (⟨107, 32768⟩, [(⟨235, 262144⟩, ⟨4, 1⟩, false), (⟨103, 65536⟩, ⟨39, 10⟩, false), (⟨589, 262144⟩, ⟨77, 20⟩, false), (⟨383, 131072⟩, ⟨39, 10⟩, false)])],
  [(⟨295, 524288⟩, [(⟨295, 524288⟩, ⟨73, 20⟩, false), (⟨787, 1048576⟩, ⟨18, 5⟩, true)]), (⟨7, 8192⟩, [(⟨7, 8192⟩, ⟨18, 5⟩, false), (⟨971, 1048576⟩, ⟨73, 20⟩, true), (⟨523, 524288⟩, ⟨18, 5⟩, true), (⟨1195, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1201, 1048576⟩, [(⟨389, 524288⟩, ⟨73, 20⟩, false), (⟨1201, 1048576⟩, ⟨73, 20⟩, false), (⟨5, 4096⟩, ⟨15, 4⟩, true), (⟨679, 524288⟩, ⟨73, 20⟩, true), (⟨757, 524288⟩, ⟨73, 20⟩, true)]), (⟨753, 524288⟩, [(⟨463, 524288⟩, ⟨15, 4⟩, false), (⟨19, 16384⟩, ⟨15, 4⟩, false), (⟨753, 524288⟩, ⟨73, 20⟩, false), (⟨1819, 1048576⟩, ⟨73, 20⟩, true)]), (⟨529, 262144⟩, [(⟨1223, 1048576⟩, ⟨73, 20⟩, false), (⟨835, 524288⟩, ⟨37, 10⟩, false), (⟨891, 524288⟩, ⟨37, 10⟩, false), (⟨1893, 1048576⟩, ⟨73, 20⟩, false), (⟨529, 262144⟩, ⟨37, 10⟩, false), (⟨2429, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1363, 524288⟩, [(⟨95, 65536⟩, ⟨73, 20⟩, false), (⟨2123, 1048576⟩, ⟨15, 4⟩, false), (⟨303, 131072⟩, ⟨77, 20⟩, false), (⟨1363, 524288⟩, ⟨15, 4⟩, false), (⟨3039, 1048576⟩, ⟨39, 10⟩, false)]), (⟨3947, 1048576⟩, [(⟨599, 524288⟩, ⟨39, 10⟩, false), (⟨1057, 524288⟩, ⟨15, 4⟩, false), (⟨1515, 524288⟩, ⟨77, 20⟩, false), (⟨109, 32768⟩, ⟨77, 20⟩, false), (⟨3947, 1048576⟩, ⟨15, 4⟩, false), (⟨1065, 262144⟩, ⟨77, 20⟩, false)]), (⟨323, 65536⟩, [(⟨679, 524288⟩, ⟨4, 1⟩, false), (⟨1227, 524288⟩, ⟨77, 20⟩, false), (⟨1775, 524288⟩, ⟨77, 20⟩, false), (⟨4645, 1048576⟩, ⟨39, 10⟩, false)])],
  [(⟨401, 524288⟩, [(⟨535, 524288⟩, ⟨18, 5⟩, false)]), (⟨641, 524288⟩, [(⟨423, 524288⟩, ⟨73, 20⟩, false), (⟨641, 524288⟩, ⟨18, 5⟩, false), (⟨187, 131072⟩, ⟨73, 20⟩, true), (⟨855, 524288⟩, ⟨73, 20⟩, true)]), (⟨881, 524288⟩, [(⟨541, 524288⟩, ⟨37, 10⟩, false), (⟨881, 524288⟩, ⟨18, 5⟩, false), (⟨127, 65536⟩, ⟨73, 20⟩, true), (⟨2301, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1121, 524288⟩, [(⟨1317, 1048576⟩, ⟨37, 10⟩, false), (⟨445, 262144⟩, ⟨37, 10⟩, false), (⟨1121, 524288⟩, ⟨18, 5⟩, false), (⟨157, 65536⟩, ⟨37, 10⟩, true), (⟨2781, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1361, 524288⟩, [(⟨97, 65536⟩, ⟨73, 20⟩, false), (⟨1361, 524288⟩, ⟨73, 20⟩, false), (⟨3261, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1601, 524288⟩, [(⟨447, 262144⟩, ⟨37, 10⟩, false), (⟨2495, 1048576⟩, ⟨15, 4⟩, false), (⟨1601, 524288⟩, ⟨37, 10⟩, false), (⟨3741, 1048576⟩, ⟨73, 20⟩, true)]), (⟨4161, 1048576⟩, [(⟨1129, 524288⟩, ⟨18, 5⟩, false), (⟨1605, 524288⟩, ⟨15, 4⟩, false), (⟨1843, 524288⟩, ⟨77, 20⟩, false), (⟨4161, 1048576⟩, ⟨15, 4⟩, false), (⟨1175, 262144⟩, ⟨39, 10⟩, false)]), (⟨95, 16384⟩, [(⟨1757, 1048576⟩, ⟨39, 10⟩, false), (⟨1599, 524288⟩, ⟨15, 4⟩, false), (⟨4639, 1048576⟩, ⟨15, 4⟩, false), (⟨335, 65536⟩, ⟨77, 20⟩, false), (⟨95, 16384⟩, ⟨15, 4⟩, false), (⟨6619, 1048576⟩, ⟨15, 4⟩, false)]), (⟨55, 8192⟩, [(⟨917, 262144⟩, ⟨73, 20⟩, false), (⟨2677, 524288⟩, ⟨39, 10⟩, false), (⟨55, 8192⟩, ⟨79, 20⟩, false), (⟨443, 65536⟩, ⟨23, 4⟩, true)]), (⟨125, 16384⟩, [(⟨803, 262144⟩, ⟨79, 20⟩, false), (⟨383, 65536⟩, ⟨15, 4⟩, false)])],
  [(⟨479, 262144⟩, [(⟨597, 524288⟩, ⟨73, 20⟩, false), (⟨1555, 1048576⟩, ⟨73, 20⟩, false), (⟨479, 262144⟩, ⟨18, 5⟩, false), (⟨559, 262144⟩, ⟨18, 5⟩, true), (⟨599, 262144⟩, ⟨18, 5⟩, true), (⟨2555, 1048576⟩, ⟨18, 5⟩, true)]), (⟨21, 8192⟩, [(⟨1575, 1048576⟩, ⟨37, 10⟩, false), (⟨21, 8192⟩, ⟨18, 5⟩, false), (⟨195, 65536⟩, ⟨73, 20⟩, true), (⟨111, 32768⟩, ⟨73, 20⟩, true)]), (⟨3459, 1048576⟩, [(⟨1955, 1048576⟩, ⟨37, 10⟩, false), (⟨2707, 1048576⟩, ⟨37, 10⟩, false), (⟨3459, 1048576⟩, ⟨18, 5⟩, false), (⟨3891, 1048576⟩, ⟨37, 10⟩, true), (⟨4323, 1048576⟩, ⟨37, 10⟩, true)]), (⟨2115, 524288⟩, [(⟨1167, 524288⟩, ⟨73, 20⟩, false), (⟨2115, 524288⟩, ⟨73, 20⟩, false), (⟨2547, 524288⟩, ⟨73, 20⟩, true)]), (⟨2501, 524288⟩, [(⟨2715, 1048576⟩, ⟨37, 10⟩, false), (⟨1929, 524288⟩, ⟨15, 4⟩, false), (⟨2501, 524288⟩, ⟨37, 10⟩, false), (⟨2933, 524288⟩, ⟨15, 4⟩, false)]), (⟨3273, 524288⟩, [(⟨869, 262144⟩, ⟨18, 5⟩, false), (⟨5011, 1048576⟩, ⟨15, 4⟩, false), (⟨2889, 524288⟩, ⟨15, 4⟩, false), (⟨3273, 524288⟩, ⟨77, 20⟩, false), (⟨3705, 524288⟩, ⟨39, 10⟩, false)]), (⟨9633, 1048576⟩, [(⟨1339, 524288⟩, ⟨39, 10⟩, false), (⟨1249, 262144⟩, ⟨15, 4⟩, false), (⟨3657, 524288⟩, ⟨77, 20⟩, false), (⟨4237, 524288⟩, ⟨15, 4⟩, false), (⟨9633, 1048576⟩, ⟨15, 4⟩, false), (⟨10497, 1048576⟩, ⟨15, 4⟩, false)]), (⟨1397, 131072⟩, [(⟨357, 65536⟩, ⟨73, 20⟩, false), (⟨525, 65536⟩, ⟨39, 10⟩, false), (⟨11087, 1048576⟩, ⟨79, 20⟩, false)]), (⟨795, 65536⟩, [(⟨1235, 262144⟩, ⟨79, 20⟩, false), (⟨1193, 131072⟩, ⟨15, 4⟩, false)])],
  [(⟨3025, 1048576⟩, [(⟨1793, 1048576⟩, ⟨73, 20⟩, false), (⟨2409, 1048576⟩, ⟨73, 20⟩, false), (⟨3025, 1048576⟩, ⟨18, 5⟩, false), (⟨1765, 524288⟩, ⟨18, 5⟩, true), (⟨1891, 524288⟩, ⟨73, 20⟩, true), (⟨2017, 524288⟩, ⟨18, 5⟩, true)]), (⟨1079, 262144⟩, [(⟨19, 8192⟩, ⟨37, 10⟩, false), (⟨1079, 262144⟩, ⟨18, 5⟩, false), (⟨155, 32768⟩, ⟨37, 10⟩, true), (⟨1401, 262144⟩, ⟨73, 20⟩, true)]), (⟨701, 131072⟩, [(⟨1535, 524288⟩, ⟨37, 10⟩, false), (⟨4339, 1048576⟩, ⟨15, 4⟩, false), (⟨701, 131072⟩, ⟨73, 20⟩, false), (⟨431, 65536⟩, ⟨73, 20⟩, true)]), (⟨6899, 1048576⟩, [(⟨3709, 1048576⟩, ⟨73, 20⟩, false), (⟨6899, 1048576⟩, ⟨18, 5⟩, false), (⟨8187, 1048576⟩, ⟨73, 20⟩, true)]), (⟨4095, 524288⟩, [(⟨1087, 262144⟩, ⟨15, 4⟩, false), (⟨6269, 1048576⟩, ⟨77, 20⟩, false), (⟨4095, 524288⟩, ⟨15, 4⟩, false), (⟨4739, 524288⟩, ⟨15, 4⟩, false)]), (⟨10773, 1048576⟩, [(⟨5625, 1048576⟩, ⟨73, 20⟩, false), (⟨8199, 1048576⟩, ⟨15, 4⟩, false), (⟨4743, 524288⟩, ⟨15, 4⟩, false), (⟨10773, 1048576⟩, ⟨77, 20⟩, false), (⟨12061, 1048576⟩, ⟨79, 20⟩, false)]), (⟨3339, 262144⟩, [(⟨3451, 524288⟩, ⟨73, 20⟩, false), (⟨10129, 1048576⟩, ⟨77, 20⟩, false), (⟨3339, 262144⟩, ⟨77, 20⟩, false), (⟨3661, 262144⟩, ⟨77, 20⟩, false)]), (⟨7969, 524288⟩, [(⟨8179, 1048576⟩, ⟨37, 10⟩, false), (⟨6029, 524288⟩, ⟨79, 20⟩, false), (⟨7969, 524288⟩, ⟨15, 4⟩, false), (⟨8613, 524288⟩, ⟨9, 2⟩, true)]), (⟨18521, 1048576⟩, [(⟨2383, 524288⟩, ⟨81, 20⟩, false), (⟨9139, 1048576⟩, ⟨79, 20⟩, false), (⟨1689, 131072⟩, ⟨39, 10⟩, false), (⟨8943, 524288⟩, ⟨79, 20⟩, false)]), (⟨1319, 65536⟩, [(⟨3923, 524288⟩, ⟨4, 1⟩, false), (⟨15303, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨5141, 1048576⟩, [(⟨2919, 1048576⟩, ⟨37, 10⟩, false), (⟨5141, 1048576⟩, ⟨18, 5⟩, false), (⟨2999, 524288⟩, ⟨73, 20⟩, true), (⟨6855, 1048576⟩, ⟨18, 5⟩, true)]), (⟨2433, 262144⟩, [(⟨1299, 262144⟩, ⟨73, 20⟩, false), (⟨933, 131072⟩, ⟨37, 10⟩, false), (⟨4299, 524288⟩, ⟨73, 20⟩, false), (⟨2433, 262144⟩, ⟨73, 20⟩, false), (⟨2865, 262144⟩, ⟨73, 20⟩, true)]), (⟨3581, 262144⟩, [(⟨7473, 1048576⟩, ⟨37, 10⟩, false), (⟨5449, 524288⟩, ⟨15, 4⟩, false), (⟨3581, 262144⟩, ⟨37, 10⟩, false), (⟨3797, 262144⟩, ⟨73, 20⟩, true), (⟨4013, 262144⟩, ⟨37, 10⟩, false)]), (⟨18915, 1048576⟩, [(⟨4875, 524288⟩, ⟨37, 10⟩, false), (⟨3583, 262144⟩, ⟨39, 10⟩, false), (⟨18915, 1048576⟩, ⟨15, 4⟩, false), (⟨20643, 1048576⟩, ⟨4, 1⟩, false)]), (⟨11753, 524288⟩, [(⟨393, 65536⟩, ⟨81, 20⟩, false), (⟨12027, 1048576⟩, ⟨39, 10⟩, false), (⟨8883, 524288⟩, ⟨39, 10⟩, false), (⟨11753, 524288⟩, ⟨15, 4⟩, false), (⟨12617, 524288⟩, ⟨39, 10⟩, false)]), (⟨14049, 524288⟩, [(⟨447, 32768⟩, ⟨15, 4⟩, false), (⟨21201, 1048576⟩, ⟨39, 10⟩, false), (⟨14049, 524288⟩, ⟨15, 4⟩, false), (⟨14913, 524288⟩, ⟨19, 4⟩, true)]), (⟨15197, 524288⟩, [(⟨15389, 1048576⟩, ⟨37, 10⟩, false), (⟨11419, 524288⟩, ⟨39, 10⟩, false), (⟨15143, 524288⟩, ⟨79, 20⟩, false)]), (⟨32689, 1048576⟩, [(⟨1779, 131072⟩, ⟨77, 20⟩, false), (⟨21111, 1048576⟩, ⟨81, 20⟩, false), (⟨13995, 524288⟩, ⟨81, 20⟩, false)]), (⟨1165, 32768⟩, [(⟨13077, 1048576⟩, ⟨4, 1⟩, false), (⟨25695, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨2433, 262144⟩, [(⟨2665, 524288⟩, ⟨15, 4⟩, false), (⟨2433, 262144⟩, ⟨73, 20⟩, false), (⟨1463, 131072⟩, ⟨18, 5⟩, true)]), (⟨2341, 131072⟩, [(⟨9801, 1048576⟩, ⟨15, 4⟩, false), (⟨1783, 131072⟩, ⟨15, 4⟩, false), (⟨2341, 131072⟩, ⟨37, 10⟩, false), (⟨5175, 262144⟩, ⟨37, 10⟩, true)]), (⟨11613, 524288⟩, [(⟨3009, 262144⟩, ⟨15, 4⟩, false), (⟨17631, 1048576⟩, ⟨77, 20⟩, false), (⟨11613, 524288⟩, ⟨37, 10⟩, false), (⟨12599, 524288⟩, ⟨15, 4⟩, true)]), (⟨6931, 262144⟩, [(⟨223, 16384⟩, ⟨39, 10⟩, false), (⟨6931, 262144⟩, ⟨15, 4⟩, false), (⟨29, 1024⟩, ⟨15, 4⟩, false)]), (⟨2295, 65536⟩, [(⟨9371, 524288⟩, ⟨15, 4⟩, false), (⟨27731, 1048576⟩, ⟨77, 20⟩, false), (⟨2295, 65536⟩, ⟨39, 10⟩, false), (⟨9673, 262144⟩, ⟨79, 20⟩, false)]), (⟨11429, 262144⟩, [(⟨11607, 524288⟩, ⟨73, 20⟩, false), (⟨34465, 1048576⟩, ⟨79, 20⟩, false), (⟨20045, 524288⟩, ⟨39, 10⟩, false), (⟨11429, 262144⟩, ⟨15, 4⟩, false), (⟨5961, 131072⟩, ⟨77, 20⟩, false)]), (⟨6839, 131072⟩, [(⟨6921, 262144⟩, ⟨37, 10⟩, false), (⟨34441, 1048576⟩, ⟨83, 20⟩, false), (⟨20599, 524288⟩, ⟨39, 10⟩, false), (⟨47955, 1048576⟩, ⟨39, 10⟩, false), (⟨6839, 131072⟩, ⟨79, 20⟩, false), (⟨14171, 262144⟩, ⟨103, 20⟩, true)]), (⟨13959, 262144⟩, [(⟨27961, 1048576⟩, ⟨15, 4⟩, false), (⟨2601, 65536⟩, ⟨79, 20⟩, false), (⟨6909, 131072⟩, ⟨79, 20⟩, false)]), (⟨56961, 1048576⟩, [(⟨6849, 262144⟩, ⟨15, 4⟩, false), (⟨10193, 262144⟩, ⟨4, 1⟩, false), (⟨13537, 262144⟩, ⟨4, 1⟩, false)]), (⟨29605, 524288⟩, [(⟨13413, 524288⟩, ⟨15, 4⟩, false), (⟨9981, 262144⟩, ⟨4, 1⟩, false), (⟨53023, 1048576⟩, ⟨4, 1⟩, false)]), (⟨15927, 262144⟩, [(⟨3211, 131072⟩, ⟨39, 10⟩, false), (⟨38231, 1048576⟩, ⟨81, 20⟩, false), (⟨25387, 524288⟩, ⟨81, 20⟩, false)]), (⟨71, 1024⟩, [(⟨11711, 524288⟩, ⟨81, 20⟩, false), (⟨11569, 262144⟩, ⟨77, 20⟩, false)])],
  [],
  [],
]


/-! #### Certificate `cert17_M1` (`n = 17`, `k = 18`, `+7.1247 nats (unconditional q_i = 1)`) -/

theorem cert17_M1_valid : ∀ j < 16, (cert17_M1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert17_M1_Bp (by decide) j

theorem cert17_M1_dual_chk : checkDualV2QP 17 (cOfBpQP cert17_M1_Bp) = true := by decide

theorem cert17_M1_B0 : (cert17_M1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 17 1 :=
  toRat_le_flagB_of_leB (by omega) (cert17_M1_valid 0 (by omega)) (by decide)

theorem cert17_M1_Blast : (cert17_M1_Bp.getD 15 (QPair.ofNat 0)).toRat ≤ flagB 17 16 :=
  toRat_le_flagB_of_leB (by omega) (cert17_M1_valid 15 (by omega)) (by decide)

set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_1 : checkL4StepQP 17 1 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 1 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_2 : checkL4StepQP 17 2 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 2 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_3 : checkL4StepQP 17 3 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 3 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_4 : checkL4StepQP 17 4 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 4 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_5 : checkL4StepQP 17 5 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 5 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_6 : checkL4StepQP 17 6 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 6 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_7 : checkL4StepQP 17 7 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 7 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_8 : checkL4StepQP 17 8 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 8 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_9 : checkL4StepQP 17 9 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 9 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_10 : checkL4StepQP 17 10 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 10 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_11 : checkL4StepQP 17 11 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 11 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_12 : checkL4StepQP 17 12 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 12 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_13 : checkL4StepQP 17 13 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 13 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_14 : checkL4StepQP 17 14 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 14 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M1_step_15 : checkL4StepQP 17 15 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD 15 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD 15 []) = true := by decide

theorem cert17_M1_steps : ∀ r : Fin 16, 1 ≤ r.1 → checkL4StepQP 17 r.1 (fun j => cert17_M1_Bp.getD j (QPair.ofNat 0)) (cert17_M1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.ofNat 1) (cert17_M1_slices.getD r.1 []) = true := by
  intro r hr1
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert17_M1_step_1
  | 2 => exact cert17_M1_step_2
  | 3 => exact cert17_M1_step_3
  | 4 => exact cert17_M1_step_4
  | 5 => exact cert17_M1_step_5
  | 6 => exact cert17_M1_step_6
  | 7 => exact cert17_M1_step_7
  | 8 => exact cert17_M1_step_8
  | 9 => exact cert17_M1_step_9
  | 10 => exact cert17_M1_step_10
  | 11 => exact cert17_M1_step_11
  | 12 => exact cert17_M1_step_12
  | 13 => exact cert17_M1_step_13
  | 14 => exact cert17_M1_step_14
  | 15 => exact cert17_M1_step_15
  | _ + 16 => omega

/-- **Certified Unconditional Unit-Weight `L₄ + 2D-Voronoi + DualCap` Flag Bound (`n = 17`, `k = 18`, `+7.1247 nats (unconditional q_i = 1)`):** -/
theorem weighted_flag_bound_l4_seventeen_unit
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    (∑ i : Fin 17, (v i : ℝ) ^ 2) * (flagKL4 17 cert17_M1_Bp : ℝ) < 1 :=
  weighted_flag_bound_l4_unit_of_cert (by omega) cert17_M1_valid cert17_M1_dual_chk cert17_M1_B0 cert17_M1_Blast cert17_M1_steps hprev hv_pos hprim hce


/-! #### Certificate `cert17_M108` (`n = 17`, `k = 18`, `+4.3837 nats (q_i ≥ 1, M₄ = 27/25)`) -/

theorem cert17_M108_valid : ∀ j < 16, (cert17_M108_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert17_M108_Bp (by decide) j

theorem cert17_M108_dual_chk : checkDualV2QP 17 (cOfBpQP cert17_M108_Bp) = true := by decide

theorem cert17_M108_B0 : (cert17_M108_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 17 1 :=
  toRat_le_flagB_of_leB (by omega) (cert17_M108_valid 0 (by omega)) (by decide)

theorem cert17_M108_Blast : (cert17_M108_Bp.getD 15 (QPair.ofNat 0)).toRat ≤ flagB 17 16 :=
  toRat_le_flagB_of_leB (by omega) (cert17_M108_valid 15 (by omega)) (by decide)

set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_1 : checkL4StepQP 17 1 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_2 : checkL4StepQP 17 2 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_3 : checkL4StepQP 17 3 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_4 : checkL4StepQP 17 4 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_5 : checkL4StepQP 17 5 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_6 : checkL4StepQP 17 6 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_7 : checkL4StepQP 17 7 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_8 : checkL4StepQP 17 8 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_9 : checkL4StepQP 17 9 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_10 : checkL4StepQP 17 10 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_11 : checkL4StepQP 17 11 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_12 : checkL4StepQP 17 12 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_13 : checkL4StepQP 17 13 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_14 : checkL4StepQP 17 14 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_M108_step_15 : checkL4StepQP 17 15 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD 15 []) = true := by decide

theorem cert17_M108_steps : ∀ r : Fin 16, 1 ≤ r.1 → checkL4StepQP 17 r.1 (fun j => cert17_M108_Bp.getD j (QPair.ofNat 0)) (cert17_M108_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert17_M108_slices.getD r.1 []) = true := by
  intro r hr1
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert17_M108_step_1
  | 2 => exact cert17_M108_step_2
  | 3 => exact cert17_M108_step_3
  | 4 => exact cert17_M108_step_4
  | 5 => exact cert17_M108_step_5
  | 6 => exact cert17_M108_step_6
  | 7 => exact cert17_M108_step_7
  | 8 => exact cert17_M108_step_8
  | 9 => exact cert17_M108_step_9
  | 10 => exact cert17_M108_step_10
  | 11 => exact cert17_M108_step_11
  | 12 => exact cert17_M108_step_12
  | 13 => exact cert17_M108_step_13
  | 14 => exact cert17_M108_step_14
  | 15 => exact cert17_M108_step_15
  | _ + 16 => omega

/-- **Certified Weighted-Ellipsoid `L₄ + 2D-Voronoi + DualCap` Flag Bound (`n = 17`, `k = 18`, `+4.3837 nats (q_i ≥ 1, M₄ = 27/25)`):** -/
theorem weighted_flag_bound_l4_seventeen_M108
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin 17 → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j → q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    (hpair4 :
      let normV := ∑ k : Fin 17, (v k : ℝ) ^ 2 / q k
      let p : Fin 17 → ℝ := fun i => 1 - ((v i : ℝ) ^ 2 / q i) / normV
      ∀ i j : Fin 17, i ≠ j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        ((v i : ℝ) * Real.sqrt (q j) * x + (v j : ℝ) * Real.sqrt (q i) * y) ^ 4 ≤
          (27 / 25 : ℝ) * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i)) :
    (∏ i : Fin 17, q i) * (∑ i : Fin 17, (v i : ℝ) ^ 2 / q i) * (flagKL4 17 cert17_M108_Bp : ℝ) < 1 :=
  weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 27 25) (by decide) (by unfold QPair.toRat QPair.mkQ; norm_num)
    cert17_M108_valid cert17_M108_dual_chk cert17_M108_B0 cert17_M108_Blast cert17_M108_steps hprev hv_pos hprim hce hq_ge1 hpw
    (by simpa [QPair.toRat, QPair.mkQ] using hpair4)


/-! #### Certificate `cert18_M1` (`n = 18`, `k = 19`, `+8.5721 nats (unconditional q_i = 1)`) -/

theorem cert18_M1_valid : ∀ j < 17, (cert18_M1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert18_M1_Bp (by decide) j

theorem cert18_M1_dual_chk : checkDualV2QP 18 (cOfBpQP cert18_M1_Bp) = true := by decide

theorem cert18_M1_B0 : (cert18_M1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 18 1 :=
  toRat_le_flagB_of_leB (by omega) (cert18_M1_valid 0 (by omega)) (by decide)

theorem cert18_M1_Blast : (cert18_M1_Bp.getD 16 (QPair.ofNat 0)).toRat ≤ flagB 18 17 :=
  toRat_le_flagB_of_leB (by omega) (cert18_M1_valid 16 (by omega)) (by decide)

set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_1 : checkL4StepQP 18 1 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 1 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_2 : checkL4StepQP 18 2 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 2 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_3 : checkL4StepQP 18 3 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 3 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_4 : checkL4StepQP 18 4 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 4 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_5 : checkL4StepQP 18 5 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 5 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_6 : checkL4StepQP 18 6 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 6 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_7 : checkL4StepQP 18 7 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 7 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_8 : checkL4StepQP 18 8 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 8 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_9 : checkL4StepQP 18 9 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 9 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_10 : checkL4StepQP 18 10 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 10 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_11 : checkL4StepQP 18 11 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 11 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_12 : checkL4StepQP 18 12 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 12 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_13 : checkL4StepQP 18 13 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 13 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_14 : checkL4StepQP 18 14 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 14 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_15 : checkL4StepQP 18 15 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 15 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 15 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M1_step_16 : checkL4StepQP 18 16 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD 16 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD 16 []) = true := by decide

theorem cert18_M1_steps : ∀ r : Fin 17, 1 ≤ r.1 → checkL4StepQP 18 r.1 (fun j => cert18_M1_Bp.getD j (QPair.ofNat 0)) (cert18_M1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.ofNat 1) (cert18_M1_slices.getD r.1 []) = true := by
  intro r hr1
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert18_M1_step_1
  | 2 => exact cert18_M1_step_2
  | 3 => exact cert18_M1_step_3
  | 4 => exact cert18_M1_step_4
  | 5 => exact cert18_M1_step_5
  | 6 => exact cert18_M1_step_6
  | 7 => exact cert18_M1_step_7
  | 8 => exact cert18_M1_step_8
  | 9 => exact cert18_M1_step_9
  | 10 => exact cert18_M1_step_10
  | 11 => exact cert18_M1_step_11
  | 12 => exact cert18_M1_step_12
  | 13 => exact cert18_M1_step_13
  | 14 => exact cert18_M1_step_14
  | 15 => exact cert18_M1_step_15
  | 16 => exact cert18_M1_step_16
  | _ + 17 => omega

/-- **Certified Unconditional Unit-Weight `L₄ + 2D-Voronoi + DualCap` Flag Bound (`n = 18`, `k = 19`, `+8.5721 nats (unconditional q_i = 1)`):** -/
theorem weighted_flag_bound_l4_eighteen_unit
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    (∑ i : Fin 18, (v i : ℝ) ^ 2) * (flagKL4 18 cert18_M1_Bp : ℝ) < 1 :=
  weighted_flag_bound_l4_unit_of_cert (by omega) cert18_M1_valid cert18_M1_dual_chk cert18_M1_B0 cert18_M1_Blast cert18_M1_steps hprev hv_pos hprim hce


/-! #### Certificate `cert18_M108` (`n = 18`, `k = 19`, `+5.3657 nats (q_i ≥ 1, M₄ = 27/25)`) -/

theorem cert18_M108_valid : ∀ j < 17, (cert18_M108_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert18_M108_Bp (by decide) j

theorem cert18_M108_dual_chk : checkDualV2QP 18 (cOfBpQP cert18_M108_Bp) = true := by decide

theorem cert18_M108_B0 : (cert18_M108_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 18 1 :=
  toRat_le_flagB_of_leB (by omega) (cert18_M108_valid 0 (by omega)) (by decide)

theorem cert18_M108_Blast : (cert18_M108_Bp.getD 16 (QPair.ofNat 0)).toRat ≤ flagB 18 17 :=
  toRat_le_flagB_of_leB (by omega) (cert18_M108_valid 16 (by omega)) (by decide)

set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_1 : checkL4StepQP 18 1 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_2 : checkL4StepQP 18 2 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_3 : checkL4StepQP 18 3 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_4 : checkL4StepQP 18 4 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_5 : checkL4StepQP 18 5 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_6 : checkL4StepQP 18 6 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_7 : checkL4StepQP 18 7 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_8 : checkL4StepQP 18 8 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_9 : checkL4StepQP 18 9 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_10 : checkL4StepQP 18 10 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_11 : checkL4StepQP 18 11 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_12 : checkL4StepQP 18 12 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_13 : checkL4StepQP 18 13 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_14 : checkL4StepQP 18 14 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_15 : checkL4StepQP 18 15 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 15 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_M108_step_16 : checkL4StepQP 18 16 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD 16 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD 16 []) = true := by decide

theorem cert18_M108_steps : ∀ r : Fin 17, 1 ≤ r.1 → checkL4StepQP 18 r.1 (fun j => cert18_M108_Bp.getD j (QPair.ofNat 0)) (cert18_M108_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 27 25) (cert18_M108_slices.getD r.1 []) = true := by
  intro r hr1
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert18_M108_step_1
  | 2 => exact cert18_M108_step_2
  | 3 => exact cert18_M108_step_3
  | 4 => exact cert18_M108_step_4
  | 5 => exact cert18_M108_step_5
  | 6 => exact cert18_M108_step_6
  | 7 => exact cert18_M108_step_7
  | 8 => exact cert18_M108_step_8
  | 9 => exact cert18_M108_step_9
  | 10 => exact cert18_M108_step_10
  | 11 => exact cert18_M108_step_11
  | 12 => exact cert18_M108_step_12
  | 13 => exact cert18_M108_step_13
  | 14 => exact cert18_M108_step_14
  | 15 => exact cert18_M108_step_15
  | 16 => exact cert18_M108_step_16
  | _ + 17 => omega

/-- **Certified Weighted-Ellipsoid `L₄ + 2D-Voronoi + DualCap` Flag Bound (`n = 18`, `k = 19`, `+5.3657 nats (q_i ≥ 1, M₄ = 27/25)`):** -/
theorem weighted_flag_bound_l4_eighteen_M108
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin 18 → ℝ} (hq_ge1 : ∀ i, (1 : ℝ) ≤ q i)
    (hpw : ∀ i j, i ≠ j → q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    (hpair4 :
      let normV := ∑ k : Fin 18, (v k : ℝ) ^ 2 / q k
      let p : Fin 18 → ℝ := fun i => 1 - ((v i : ℝ) ^ 2 / q i) / normV
      ∀ i j : Fin 18, i ≠ j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        ((v i : ℝ) * Real.sqrt (q j) * x + (v j : ℝ) * Real.sqrt (q i) * y) ^ 4 ≤
          (27 / 25 : ℝ) * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (x ^ 4 / p j + y ^ 4 / p i)) :
    (∏ i : Fin 18, q i) * (∑ i : Fin 18, (v i : ℝ) ^ 2 / q i) * (flagKL4 18 cert18_M108_Bp : ℝ) < 1 :=
  weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 27 25) (by decide) (by unfold QPair.toRat QPair.mkQ; norm_num)
    cert18_M108_valid cert18_M108_dual_chk cert18_M108_B0 cert18_M108_Blast cert18_M108_steps hprev hv_pos hprim hce hq_ge1 hpw
    (by simpa [QPair.toRat, QPair.mkQ] using hpair4)

end CertifiedL4Instances

end LonelyRunner
