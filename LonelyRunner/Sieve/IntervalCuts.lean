module

public import LonelyRunner.Sieve.ProductBound

@[expose] public section

/-!
# Extra Elementary Interval Cuts (`C2`)

`ProductBound.counterexample_interval_cut` (`C1`) says any counterexample satisfies
`uₙ < u₂ / (n - 2 u₂)`, proved by packing the cluster `[vₙ, v₂]` into `[δ, 1-δ]`
on a time interval long enough to bump the fastest runner.

That construction does not use the actual cluster time `τ = (1-δ) / v₂`.  The two
witnesses below fire on a large subset of the `C1` region — in particular on the
two-scale shape-factor minimizer, where `(1-δ)/u₂` is near an integer:

1. **`hasLR_of_midRight`:** if `n vₙ ≥ v₂` and `δ ≤ ‖(1-δ) v₁ / v₂‖`, then
   `τ = (1-δ) / v₂` is a lonely time.
2. **`hasLR_of_fastBumpDown`:** if `‖(1-δ) v₁ / v₂‖ < δ` and the slowest runner
   still clears `δ` at the down-bump `τ = (k - δ) / v₁`
   (`k = round((1-δ) v₁ / v₂)`), then that bump is a lonely time.

`counterexample_C2` packages (1) as a necessary condition on any counterexample.
Empirically (`scripts/c2_cut.py`) this kills the `Q+C1` two-scale minimizer, but
the AM-GM + pair-bound slack that sets `H₀` only moves by `≪ 1` nat — not enough
to drop a prime at `k ≥ 10`.  These lemmas are the cut; they are not a new `H₀`
certificate (`ProductBoundExt` is left untouched).
-/

namespace LonelyRunner

open scoped BigOperators

/-- Gap `δ = 1 / (n + 1)` appearing in `HasLR`. -/
noncomputable def lrcDelta (n : ℕ) : ℝ :=
  (1 : ℝ) / (n + 1)

theorem lrcDelta_pos {n : ℕ} : 0 < lrcDelta n :=
  div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)

theorem lrcDelta_lt_one {n : ℕ} (hn : 1 ≤ n) : lrcDelta n < 1 := by
  unfold lrcDelta
  rw [div_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)]
  have : (1 : ℝ) < n + 1 := by exact_mod_cast (show 1 < n + 1 by omega)
  linarith

theorem one_sub_lrcDelta {n : ℕ} :
    1 - lrcDelta n = (n : ℝ) / (n + 1) := by
  unfold lrcDelta
  have hne : ((n : ℝ) + 1) ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
  field_simp [hne]
  ring

theorem lrcDelta_le_half {n : ℕ} (hn : 1 ≤ n) : lrcDelta n ≤ 1 / 2 := by
  unfold lrcDelta
  rw [div_le_div_iff₀
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
    (by positivity : (0 : ℝ) < 2)]
  have : (2 : ℝ) ≤ n + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
  linarith

theorem one_sub_lrcDelta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 1 - lrcDelta n :=
  sub_pos.mpr (lrcDelta_lt_one hn)

/-- If `x ∈ [δ, 1 - δ]`, then `δ ≤ distToInt x`. -/
theorem distToInt_ge_lrcDelta {n : ℕ} {x : ℝ}
    (hlo : lrcDelta n ≤ x) (hhi : x ≤ 1 - lrcDelta n) :
    lrcDelta n ≤ distToInt x := by
  have hx0 : 0 ≤ x := le_trans (le_of_lt lrcDelta_pos) hlo
  have hx1 : x ≤ 1 := le_trans hhi (sub_le_self 1 (le_of_lt lrcDelta_pos))
  rw [distToInt_of_mem_Icc hx0 hx1]
  exact le_min hlo (by linarith)

/-- `round x ≥ 1` as soon as `x ≥ 1/2`. -/
theorem one_le_round_of_one_half_le {x : ℝ} (hx : (1 : ℝ) / 2 ≤ x) :
    (1 : ℤ) ≤ round x := by
  rw [round_eq]
  exact Int.le_floor.mpr (by linarith)

/-- For `n ≥ 1` and `0 < v₂ ≤ v₁`, the cluster-right time in units of `1/v₁`
is at least `1 - δ ≥ 1/2`. -/
theorem one_half_le_midRight_fast {n : ℕ} (hn : 1 ≤ n)
    {v₁ v₂ : ℝ} (_hv1 : 0 < v₁) (hv2 : 0 < v₂) (h21 : v₂ ≤ v₁) :
    (1 : ℝ) / 2 ≤ (1 - lrcDelta n) * v₁ / v₂ := by
  have h1δ_ge : (1 : ℝ) / 2 ≤ 1 - lrcDelta n := by
    linarith [lrcDelta_le_half hn]
  have hscale : 1 - lrcDelta n ≤ (1 - lrcDelta n) * v₁ / v₂ := by
    have hone : (1 : ℝ) ≤ v₁ / v₂ := (one_le_div hv2).mpr h21
    have hmul := mul_le_mul_of_nonneg_left hone
      (le_of_lt (one_sub_lrcDelta_pos hn))
    calc 1 - lrcDelta n
        = (1 - lrcDelta n) * 1 := (mul_one _).symm
      _ ≤ (1 - lrcDelta n) * (v₁ / v₂) := hmul
      _ = (1 - lrcDelta n) * v₁ / v₂ := by ring
  exact le_trans h1δ_ge hscale

/-- **Cluster-right witness (`C2-a`):**
if the slowest speed is at least `v₂ / n` and the fastest runner is already
`δ`-lonely at `τ = (1-δ)/v₂`, then `τ` is a lonely time for every runner. -/
theorem hasLR_of_midRight {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (i₁ i₂ iₙ : Fin n)
    (_hall_max : ∀ j : Fin n, v j ≤ v i₁)
    (hall_mid : ∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂)
    (hun : (n : ℝ) * (v iₙ : ℝ) ≥ (v i₂ : ℝ))
    (hdist : lrcDelta n ≤
      distToInt ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ))) :
    HasLR v := by
  have hv2 : (0 : ℝ) < (v i₂ : ℝ) := Nat.cast_pos.mpr (hv_pos i₂)
  have h1δ : 0 < 1 - lrcDelta n := one_sub_lrcDelta_pos (by omega)
  let τ : ℝ := (1 - lrcDelta n) / (v i₂ : ℝ)
  have hτ_pos : 0 < τ := div_pos h1δ hv2
  refine ⟨τ, hτ_pos, fun j => ?_⟩
  by_cases hj : j = i₁
  · rw [hj]
    have hmul : (v i₁ : ℝ) * τ =
        (1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ) := by
      dsimp only [τ]; ring
    rwa [hmul]
  · obtain ⟨hlo_j, hhi_j⟩ := hall_mid j hj
    have hloR : (v iₙ : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hlo_j
    have hhiR : (v j : ℝ) ≤ (v i₂ : ℝ) := by exact_mod_cast hhi_j
    have hhi_tau : (v j : ℝ) * τ ≤ 1 - lrcDelta n := by
      dsimp only [τ]
      have hle := mul_le_mul_of_nonneg_right hhiR (le_of_lt hτ_pos)
      have hcancel : (v i₂ : ℝ) * ((1 - lrcDelta n) / (v i₂ : ℝ)) =
          1 - lrcDelta n :=
        mul_div_cancel₀ _ (ne_of_gt hv2)
      linarith
    have hlo_tau : lrcDelta n ≤ (v j : ℝ) * τ := by
      have hslow : lrcDelta n ≤ (v iₙ : ℝ) * τ := by
        dsimp only [τ]
        rw [one_sub_lrcDelta]
        unfold lrcDelta
        have hn1pos : (0 : ℝ) < (n : ℝ) + 1 :=
          add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
        field_simp [ne_of_gt hn1pos, ne_of_gt hv2]
        nlinarith
      have hmono : (v iₙ : ℝ) * τ ≤ (v j : ℝ) * τ :=
        mul_le_mul_of_nonneg_right hloR (le_of_lt hτ_pos)
      linarith
    exact distToInt_ge_lrcDelta hlo_tau hhi_tau

/-- **Fast down-bump witness (`C2-b`):**
if the cluster-right time is within `δ` of an integer `k` and the slowest
runner still sits at least `δ` from `0` after bumping the fastest down to
`k - δ`, then that bump is a lonely time. -/
theorem hasLR_of_fastBumpDown {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (i₁ i₂ iₙ : Fin n)
    (hall_max : ∀ j : Fin n, v j ≤ v i₁)
    (hall_mid : ∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂)
    (hdist : distToInt ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) <
      lrcDelta n)
    (hun : (v iₙ : ℝ) *
        ((round ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) : ℝ) -
          lrcDelta n) ≥
      lrcDelta n * (v i₁ : ℝ)) :
    HasLR v := by
  have hv1 : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  have hv2 : (0 : ℝ) < (v i₂ : ℝ) := Nat.cast_pos.mpr (hv_pos i₂)
  let α : ℝ := (1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)
  let k : ℤ := round α
  have hα_ge : (1 : ℝ) / 2 ≤ α :=
    one_half_le_midRight_fast (n := n) (by omega) hv1 hv2
      (by exact_mod_cast hall_max i₂)
  have hk1 : (1 : ℤ) ≤ k := one_le_round_of_one_half_le hα_ge
  have hkδ_pos : 0 < (k : ℝ) - lrcDelta n := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith [lrcDelta_lt_one (show 1 ≤ n by omega)]
  let τ : ℝ := ((k : ℝ) - lrcDelta n) / (v i₁ : ℝ)
  have hτ_pos : 0 < τ := div_pos hkδ_pos hv1
  have hα_close : |α - (k : ℝ)| < lrcDelta n := by
    dsimp only [α, k] at *
    rwa [← distToInt_eq_abs_sub_round]
  have hα_gt : (k : ℝ) - lrcDelta n < α := by
    have := abs_lt.mp hα_close
    linarith
  refine ⟨τ, hτ_pos, fun j => ?_⟩
  by_cases hj : j = i₁
  · rw [hj]
    have hmul : (v i₁ : ℝ) * τ = (k : ℝ) - lrcDelta n := by
      dsimp only [τ]
      field_simp [ne_of_gt hv1]
    rw [hmul, sub_eq_add_neg, distToInt_intCast_add, distToInt_neg]
    have hδ0 : 0 ≤ lrcDelta n := le_of_lt lrcDelta_pos
    have hδ1 : lrcDelta n ≤ 1 := le_of_lt (lrcDelta_lt_one (by omega))
    rw [distToInt_of_mem_Icc hδ0 hδ1]
    have hhalf : lrcDelta n ≤ 1 / 2 := lrcDelta_le_half (show 1 ≤ n by omega)
    have hδδ : lrcDelta n ≤ 1 - lrcDelta n := by
      unfold lrcDelta at hhalf ⊢
      linarith
    exact le_min le_rfl hδδ
  · obtain ⟨hlo_j, hhi_j⟩ := hall_mid j hj
    have hloR : (v iₙ : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hlo_j
    have hhiR : (v j : ℝ) ≤ (v i₂ : ℝ) := by exact_mod_cast hhi_j
    have hhi_tau : (v j : ℝ) * τ ≤ 1 - lrcDelta n := by
      have hle := mul_le_mul_of_nonneg_right hhiR (le_of_lt hτ_pos)
      have hcap : (v i₂ : ℝ) * τ ≤ 1 - lrcDelta n := by
        dsimp only [τ]
        rw [← mul_div_assoc, div_le_iff₀ hv1]
        have hαeq : α * (v i₂ : ℝ) = (1 - lrcDelta n) * (v i₁ : ℝ) := by
          dsimp only [α]
          field_simp [ne_of_gt hv2]
        have hlt : (v i₂ : ℝ) * ((k : ℝ) - lrcDelta n) <
            (1 - lrcDelta n) * (v i₁ : ℝ) := by
          have := mul_lt_mul_of_pos_right hα_gt hv2
          rw [mul_comm] at this
          rwa [hαeq] at this
        linarith
      linarith
    have hlo_tau : lrcDelta n ≤ (v j : ℝ) * τ := by
      have hslow : lrcDelta n ≤ (v iₙ : ℝ) * τ := by
        dsimp only [τ]
        rw [← mul_div_assoc, le_div_iff₀ hv1]
        simpa [α, k] using hun
      have hmono : (v iₙ : ℝ) * τ ≤ (v j : ℝ) * τ :=
        mul_le_mul_of_nonneg_right hloR (le_of_lt hτ_pos)
      linarith
    exact distToInt_ge_lrcDelta hlo_tau hhi_tau

/-- **`C2` necessary condition:** a counterexample cannot satisfy both
`n vₙ ≥ v₂` and `δ ≤ ‖(1-δ) v₁ / v₂‖`. -/
theorem counterexample_C2 {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    ∃ i₁ i₂ iₙ : Fin n,
      i₁ ≠ i₂ ∧ i₁ ≠ iₙ ∧ i₂ ≠ iₙ ∧
      (∀ j : Fin n, v j ≤ v i₁) ∧
      (∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂) ∧
      ((n : ℝ) * (v iₙ : ℝ) < (v i₂ : ℝ) ∨
        distToInt ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) <
          lrcDelta n) := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, _hC1⟩ :=
    counterexample_interval_cut hn hv_pos hce
  refine ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  have hun : (n : ℝ) * (v iₙ : ℝ) ≥ (v i₂ : ℝ) := le_of_not_gt hnot.1
  have hdist : lrcDelta n ≤
      distToInt ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) :=
    le_of_not_gt hnot.2
  exact hce (hasLR_of_midRight hn hv_pos i₁ i₂ iₙ hall_max hall_mid hun hdist)

/-- If the cluster-right time is within `δ` of an integer, a counterexample
cannot also satisfy the down-bump slow-clearance `vₙ (k - δ) ≥ δ v₁`. -/
theorem counterexample_C2_bump {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    (i₁ i₂ iₙ : Fin n)
    (hall_max : ∀ j : Fin n, v j ≤ v i₁)
    (hall_mid : ∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂)
    (hdist : distToInt ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) <
      lrcDelta n) :
    (v iₙ : ℝ) *
        ((round ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) : ℝ) -
          lrcDelta n) <
      lrcDelta n * (v i₁ : ℝ) := by
  by_contra hge
  exact hce (hasLR_of_fastBumpDown hn hv_pos i₁ i₂ iₙ hall_max hall_mid hdist
    (le_of_not_gt hge))

/-- **`C2` cap:** on a counterexample, either `n vₙ < v₂` or the cluster-right
time is within `δ` of an integer *and* the slowest runner fails the down-bump
clearance.  Substituting this piecewise cap into the `C1` pair polynomial does
not move certified `H₀` (`scripts/c2_cut.py`: Lean pair-inf sits in the leftover
band; `H₀` stays `316` at `n = 9`). -/
theorem counterexample_C2_cap {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    ∃ i₁ i₂ iₙ : Fin n,
      i₁ ≠ i₂ ∧ i₁ ≠ iₙ ∧ i₂ ≠ iₙ ∧
      (∀ j : Fin n, v j ≤ v i₁) ∧
      (∀ j : Fin n, j ≠ i₁ → v iₙ ≤ v j ∧ v j ≤ v i₂) ∧
      ((n : ℝ) * (v iₙ : ℝ) < (v i₂ : ℝ) ∨
        distToInt ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) <
            lrcDelta n ∧
          (v iₙ : ℝ) *
              ((round ((1 - lrcDelta n) * (v i₁ : ℝ) / (v i₂ : ℝ)) : ℝ) -
                lrcDelta n) <
            lrcDelta n * (v i₁ : ℝ)) := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, hC2⟩ :=
    counterexample_C2 hn hv_pos hce
  refine ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, ?_⟩
  rcases hC2 with hlt | hdist
  · exact Or.inl hlt
  · exact Or.inr ⟨hdist,
      counterexample_C2_bump hn hv_pos hce i₁ i₂ iₙ hall_max hall_mid hdist⟩

/-- Algebraic identity for the mid-right cap `y = x / n`, analogue of
`shapeQ_C1_pow_eq`. -/
theorem shapeQ_div_n_pow_eq {n K : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) :
    let y : ℝ := x / (n : ℝ)
    ((shapeQ y) ^ n / y ^ 2) ^ K =
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) * x - x ^ 2) ^ (n * K) /
        (x ^ (2 * K) * (n : ℝ) ^ (2 * K * (n - 1))) := by
  intro y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_y : shapeQ y =
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) * x - x ^ 2) / (n : ℝ) ^ 2 := by
    dsimp only [shapeQ, y]
    field_simp [ne_of_gt hn_pos]
  have h2Kn : 2 * (n * K) = 2 * K * (n - 1) + 2 * K := by
    have : n = (n - 1) + 1 := by omega
    calc 2 * (n * K) = 2 * (((n - 1) + 1) * K) := by rw [← this]
      _ = 2 * K * (n - 1) + 2 * K := by ring
  have hne_x : x ^ (2 * K) ≠ 0 := pow_ne_zero _ (ne_of_gt hx0)
  have hne_n1 : (n : ℝ) ^ (2 * K) ≠ 0 := pow_ne_zero _ (ne_of_gt hn_pos)
  have hne_n2 : (n : ℝ) ^ (2 * K * (n - 1)) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hn_pos)
  have hy_pow : (y ^ 2) ^ K = x ^ (2 * K) / (n : ℝ) ^ (2 * K) := by
    dsimp only [y]; rw [← pow_mul, div_pow]
  have hnum_pow : ((shapeQ y) ^ n) ^ K =
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) * x - x ^ 2) ^ (n * K) /
        (n : ℝ) ^ (2 * (n * K)) := by
    rw [← pow_mul, hq_y, div_pow, ← pow_mul]
  rw [div_pow, hnum_pow, hy_pow, div_div_div_eq, h2Kn, pow_add]
  field_simp [hne_x, hne_n1, hne_n2]

end LonelyRunner
