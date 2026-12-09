module

public import LonelyRunner.Sieve.TorusRppClosure
public import LonelyRunner.Sieve.BudgetTablesExt

@[expose] public section

/-!
# Total-Weight-Sliced Lemma R++ (`W ≤ W_hi`) & Pure-`ℕ` Decision Procedure

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), extending
`LonelyRunner.TorusRpp` and `LonelyRunner.BudgetTablesExt` by parametrizing the trace-subtraction
bound `g(t)` on a slice upper bound `W := ∑ i, rppW (u i) ≤ W_hi`:

1. **`rppGW` and `rppGWQ`:**
   For `w = t^2 / speedWeight t` and `w_F = k * w`,
   `rppGW n k W_hi t = if W_hi ≤ 0 then 0 else w_F / min W_hi (w_F + (n - k) / 2)`.
   Proves `rppGW_nonneg`, `rppGW_le_one`, `rppGW_mono_on_Icc`, `weightShare_ge_rppGW`, and
   `weightShare_ge_rppGW_of_le`.
2. **Discretized Sliced Cell & Radical Bounds (`phiCellWQ`, `phiUpWQ`, `rppRadWQ`, `withinRppWQ`,
   `RppAllOKW`):**
   Skips impossible cells where `k * w(m/M) > W_hi` (`(k : ℚ) * a^2 > W_hi * speedWeightQ a`),
   and proves unconditional kernel bridges:
   - `rpp_continuous_le_phiUpWQ`
   - `rpp_sum_sqrt_cost_sq_le_continuousW`
   - `sum_sqrt_cost_le_rppW`
   - `flagMargin_indep_polytope_of_rppAllOKW` (`_one`, `_speeds`)
   - `theorem_G_T1_flagFdelta_lt_of_rppAllOKW` (`_margin`, `_of_base`, `_of_convex`)
3. **Pure-`ℕ` Evaluator (`rppAllOKWNat`, `rppAllOKWNatRatio`, `rppPassTableFastW`):**
   Cross-multiplied integer evaluator with an `O(1)` `withinQ` fast-path and `(s, a)`-compression,
   proved equivalent/sound against `RppAllOKW` for fast `decide +kernel` verification.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.RppWSlice

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp
open LonelyRunner.BudgetTablesExt

/-! ## §1  Sliced Trace-Subtraction Function `rppGW` & Dominance Lemmas -/

section SlicedRppG

/-- Sliced trace-subtraction fraction:
for `w = rppW t = t² / speedWeight t` and `wF = k * w`,
`rppGW n k W_hi t = if W_hi ≤ 0 then 0 else wF / min W_hi (wF + (n - k) / 2)`. -/
noncomputable def rppGW (n k : ℕ) (W_hi t : ℝ) : ℝ :=
  if W_hi ≤ 0 then 0
  else
    let wF : ℝ := (k : ℝ) * rppW t
    wF / min W_hi (wF + ((n : ℝ) - (k : ℝ)) / 2)

/-- Exact rational counterpart of `rppGW`. -/
def rppGWQ (n k : ℕ) (W_hi t : ℚ) : ℚ :=
  if W_hi ≤ 0 then 0
  else
    let wF : ℚ := (k : ℚ) * (t ^ 2 / speedWeightQ t)
    wF / min W_hi (wF + ((n : ℚ) - (k : ℚ)) / 2)

private theorem speedWeightQ_cast_eq (t : ℚ) :
    ((speedWeightQ t : ℚ) : ℝ) = speedWeight (t : ℝ) := by
  unfold speedWeightQ speedWeight
  push_cast
  ring

theorem rppGWQ_cast (n k : ℕ) (W_hi t : ℚ) :
    ((rppGWQ n k W_hi t : ℚ) : ℝ) = rppGW n k (W_hi : ℝ) (t : ℝ) := by
  unfold rppGWQ rppGW rppW
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
      speedWeightQ_cast_eq, Rat.cast_min, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat]

theorem rppGW_den_pos {n k : ℕ} (hkn : k < n) {W_hi t : ℝ} (hW : 0 < W_hi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < min W_hi ((k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ)) / 2) := by
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hw0 : 0 ≤ rppW t := (rppW_bounds ht0 ht1).1
  have hwF : 0 ≤ (k : ℝ) * rppW t := mul_nonneg (Nat.cast_nonneg k) hw0
  exact lt_min hW (by linarith)

theorem rppGW_nonneg {n k : ℕ} (hkn : k < n) (W_hi : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rppGW n k W_hi t := by
  unfold rppGW
  split_ifs with hW
  · exact le_rfl
  · have hW_pos : 0 < W_hi := lt_of_not_ge hW
    have hw0 : 0 ≤ (k : ℝ) * rppW t := mul_nonneg (Nat.cast_nonneg k) (rppW_bounds ht0 ht1).1
    exact div_nonneg hw0 (rppGW_den_pos hkn hW_pos ht0 ht1).le

theorem rppGW_le_one {n k : ℕ} (hkn : k < n) {W_hi t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hWF_le : (k : ℝ) * rppW t ≤ W_hi) :
    rppGW n k W_hi t ≤ 1 := by
  unfold rppGW
  split_ifs with hW
  · norm_num
  · have hW_pos : 0 < W_hi := lt_of_not_ge hW
    have hden_pos := rppGW_den_pos hkn hW_pos ht0 ht1
    rw [div_le_one hden_pos]
    have hnk : (0 : ℝ) ≤ ((n : ℝ) - (k : ℝ)) / 2 := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
      linarith
    exact le_min hWF_le (by linarith)

theorem rppGW_mono_on_Icc {n k : ℕ} (hkn : k < n) (W_hi : ℝ) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a ≤ b) :
    rppGW n k W_hi a ≤ rppGW n k W_hi b := by
  unfold rppGW
  split_ifs with hW
  · exact le_rfl
  · have hW_pos : 0 < W_hi := lt_of_not_ge hW
    set wa : ℝ := (k : ℝ) * rppW a
    set wb : ℝ := (k : ℝ) * rppW b
    set c : ℝ := ((n : ℝ) - (k : ℝ)) / 2
    have hwa0 : 0 ≤ wa := mul_nonneg (Nat.cast_nonneg k) (rppW_bounds ha0 ha1).1
    have hwab : wa ≤ wb := mul_le_mul_of_nonneg_left (rppW_mono_on_Icc ha0 ha1 hb0 hb1 hab)
      (Nat.cast_nonneg k)
    have hc0 : 0 < c := by
      have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      dsimp only [c]; linarith
    have hma_pos : 0 < min W_hi (wa + c) := lt_min hW_pos (by linarith)
    have hmb_pos : 0 < min W_hi (wb + c) := lt_min hW_pos (by linarith)
    rw [div_le_div_iff₀ hma_pos hmb_pos]
    rcases le_total W_hi (wa + c) with hWa | haW
    · have hWb : W_hi ≤ wb + c := hWa.trans (by linarith)
      rw [min_eq_left hWa, min_eq_left hWb]
      exact mul_le_mul_of_nonneg_right hwab hW_pos.le
    · rcases le_total W_hi (wb + c) with hWb | hbW
      · rw [min_eq_right haW, min_eq_left hWb]
        calc
          wa * W_hi ≤ wa * (wb + c) := mul_le_mul_of_nonneg_left hWb hwa0
          _ = wa * wb + wa * c := by ring
          _ ≤ wa * wb + wb * c := by
            have : wa * c ≤ wb * c := mul_le_mul_of_nonneg_right hwab hc0.le
            linarith
          _ = wb * (wa + c) := by ring
      · rw [min_eq_right haW, min_eq_right hbW]
        have : wa * c ≤ wb * c := mul_le_mul_of_nonneg_right hwab hc0.le
        linarith

/-- **Key Sliced Weight-Share Dominance Lemma (`weightShare_ge_rppGW`):**
When `F.Nonempty`, `F.card < n`, `u : Fin n → ℝ` has `0 ≤ u i ≤ 1`, `0 < W`, and `W ≤ W_hi`,
letting `t₀ := rppT ((∑ i ∈ F, rppW (u i)) / F.card)`, we have
`(F.card : ℝ) * rppW t₀ ≤ W_hi` and `rppGW n F.card W_hi t₀ ≤ (∑ i ∈ F, rppW (u i)) / W`. -/
theorem weightShare_ge_rppGW {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    {W_hi : ℝ} (hW_pos : 0 < ∑ i : Fin n, rppW (u i))
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ W_hi) :
    let t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
    (F.card : ℝ) * rppW t₀ ≤ W_hi ∧
      rppGW n F.card W_hi t₀ ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
  intro t₀
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu i)
  set wbar : ℝ := (∑ i ∈ F, rppW (u i)) / (F.card : ℝ)
  have hw₀_eq : rppW t₀ = wbar := hjensen.2.1
  set WF : ℝ := ∑ i ∈ F, rppW (u i)
  set WFc : ℝ := ∑ i ∈ Fᶜ, rppW (u i)
  set W : ℝ := ∑ i : Fin n, rppW (u i)
  have hWF0 : 0 ≤ WF := Finset.sum_nonneg fun i _ => (rppW_bounds (hu i).1 (hu i).2).1
  have hW_split : W = WF + WFc := by
    dsimp only [W, WF, WFc]
    rw [add_comm, Finset.sum_compl_add_sum F]
  have hWF_le_W : WF ≤ W := by
    have hWFc0 : 0 ≤ WFc := Finset.sum_nonneg fun i _ => (rppW_bounds (hu i).1 (hu i).2).1
    linarith
  have hk_w_eq : (F.card : ℝ) * rppW t₀ = WF := by
    rw [hw₀_eq]
    dsimp only [wbar, WF]
    field_simp [hcard_pos.ne']
  have hk_w_le : (F.card : ℝ) * rppW t₀ ≤ W_hi := by
    rw [hk_w_eq]
    exact hWF_le_W.trans hW_hi
  refine ⟨hk_w_le, ?_⟩
  have hW_hi_pos : 0 < W_hi := hW_pos.trans_le hW_hi
  have hWFc_le : WFc ≤ ((n : ℝ) - (F.card : ℝ)) / 2 := by
    have hsum : WFc ≤ ∑ _i ∈ Fᶜ, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => sq_div_speedWeight_le_half (hu i).1 (hu i).2
    have hcard_c : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_c, Nat.cast_sub hFn.le] at hsum
    linarith
  have hW_le_min : W ≤ min W_hi (WF + ((n : ℝ) - (F.card : ℝ)) / 2) :=
    le_min hW_hi (by linarith)
  unfold rppGW
  simp only [not_le.mpr hW_hi_pos, ↓reduceIte]
  rw [hk_w_eq]
  exact div_le_div_of_nonneg_left hWF0 hW_pos hW_le_min

/-- Pointwise-floor variant of `weightShare_ge_rppGW`: if `∀ i ∈ F, t ≤ u i` (`0 ≤ t ≤ 1`),
then `(F.card : ℝ) * rppW t ≤ W_hi` and `rppGW n F.card W_hi t ≤ (∑ i ∈ F, rppW (u i)) / W`. -/
theorem weightShare_ge_rppGW_of_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    {W_hi t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hFt : ∀ i ∈ F, t ≤ u i)
    (hW_pos : 0 < ∑ i : Fin n, rppW (u i))
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ W_hi) :
    (F.card : ℝ) * rppW t ≤ W_hi ∧
      rppGW n F.card W_hi t ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hsum_ge : (F.card : ℝ) * rppW t ≤ ∑ i ∈ F, rppW (u i) := by
    have hpt : ∀ i ∈ F, rppW t ≤ rppW (u i) := fun i hi =>
      rppW_mono_on_Icc ht0 ht1 (hu i).1 (hu i).2 (hFt i hi)
    calc (F.card : ℝ) * rppW t
        = ∑ _i ∈ F, rppW t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, rppW (u i) := Finset.sum_le_sum hpt
  have hwbar_ge : rppW t ≤ (∑ i ∈ F, rppW (u i)) / (F.card : ℝ) :=
    (le_div_iff₀ hcard_pos).mpr (by linarith)
  have hmain := weightShare_ge_rppGW u hu F hF hFn hW_pos hW_hi
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu i)
  set t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
  have ht₀_b := hjensen.1
  have hw₀_eq : rppW t₀ = (∑ i ∈ F, rppW (u i)) / (F.card : ℝ) := hjensen.2.1
  have ht_le_t₀ : t ≤ t₀ := by
    by_contra hlt
    push Not at hlt
    have hlt_w := rppW_strictMono_on_Icc ht₀_b.1 ht₀_b.2 ht0 ht1 hlt
    rw [hw₀_eq] at hlt_w
    linarith
  have hk_w_le : (F.card : ℝ) * rppW t ≤ W_hi := by
    have hk_le : (F.card : ℝ) * rppW t ≤ (F.card : ℝ) * rppW t₀ :=
      mul_le_mul_of_nonneg_left (rppW_mono_on_Icc ht0 ht1 ht₀_b.1 ht₀_b.2 ht_le_t₀)
        hcard_pos.le
    exact hk_le.trans hmain.1
  have hg_le : rppGW n F.card W_hi t ≤ rppGW n F.card W_hi t₀ :=
    rppGW_mono_on_Icc hFn W_hi ht0 ht1 ht₀_b.1 ht₀_b.2 ht_le_t₀
  exact ⟨hk_w_le, hg_le.trans hmain.2⟩

end SlicedRppG

/-! ## §2  Continuous & Discretized Sliced Lemma R++ (`phiUpWQ`, `rppRadWQ`, `RppAllOKW`) -/

section SlicedBounds

/-- One grid cell `[m/M, (m+1)/M]` upper bound for sliced Lemma R++ `Φ`, returning `0` on
impossible cells where `k * w(m/M) > W_hi`. -/
def phiCellWQ (n j k ρ M : ℕ) (W_hi : ℚ) (m : ℕ) : ℚ :=
  let a : ℚ := (m : ℚ) / (M : ℚ)
  let b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
  if (k : ℚ) * a ^ 2 > W_hi * speedWeightQ a then 0
  else (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ)

/-- Computable exact rational upper bound `Φ_up(n, j, k, ρ; M, W_hi)` of sliced Lemma R++. -/
def phiUpWQ (n j k ρ M : ℕ) (W_hi : ℚ) : ℚ :=
  if n ≤ k then 2 * (k : ℚ) * (min ρ j : ℚ)
  else (List.range M).foldl (fun acc m => max acc (phiCellWQ n j k ρ M W_hi m)) 0

/-- Sharpened sliced R++ radical bound `min (2 * k * min ρ j) (phiUpWQ n j k ρ M W_hi)` in `ℚ`. -/
def rppRadWQ (n j k ρ M : ℕ) (W_hi : ℚ) : ℚ :=
  min (2 * (k : ℚ) * (min ρ j : ℚ)) (phiUpWQ n j k ρ M W_hi)

/-- Sharpened sliced R++ exact rational budget check for one flat of size `k` and rank `ρ`. -/
def withinRppWQ (n j : ℕ) (g R : ℚ) (k ρ M : ℕ) (W_hi : ℚ) : Bool :=
  decide (2 * g * (k : ℚ) ≤ (ρ : ℚ) ∧
    4 * R ^ 2 * rppRadWQ n j k ρ M W_hi ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2)

private theorem init_le_foldl_maxW {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init (f a)).trans (ih (max init (f a)))

private theorem mem_le_foldl_maxW {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right init (f x)).trans (init_le_foldl_maxW f l _)
    · exact ih (max init (f a)) hx'

private theorem foldl_max_le_of_allW {α : Type*} (f : α → ℚ) (l : List α) (init B : ℚ)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih (max init (f a)) (max_le hinit (hall a (by simp))) (fun y hy => hall y (by simp [hy]))

theorem phiUpWQ_nonneg (n j k ρ M : ℕ) (W_hi : ℚ) : 0 ≤ phiUpWQ n j k ρ M W_hi := by
  unfold phiUpWQ
  split_ifs with hnk
  · positivity
  · exact init_le_foldl_maxW _ _ 0

theorem rppRadWQ_nonneg (n j k ρ M : ℕ) (W_hi : ℚ) : 0 ≤ rppRadWQ n j k ρ M W_hi :=
  le_min (by positivity) (phiUpWQ_nonneg n j k ρ M W_hi)

/-- Every sliced grid cell bound is at most `2 * k * min ρ j`, so `phiUpWQ ≤ 2 * k * min ρ j`. -/
theorem phiUpWQ_le_old (n j k ρ M : ℕ) (hM : 0 < M) (W_hi : ℚ) :
    phiUpWQ n j k ρ M W_hi ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
  unfold phiUpWQ
  split_ifs with hnk
  · exact le_rfl
  · refine foldl_max_le_of_allW _ _ 0 _ (by positivity) fun m hm => ?_
    have hm_lt : m < M := List.mem_range.mp hm
    have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
    set a : ℚ := (m : ℚ) / (M : ℚ)
    set b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
    have ha1 : a ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast hm_lt.le
    have hb0 : 0 ≤ b := div_nonneg (by positivity) hM_pos.le
    have hb1 : b ≤ 1 := by
      rw [div_le_one hM_pos]
      have : m + 1 ≤ M := hm_lt
      exact_mod_cast this
    have hkn : k < n := not_le.mp hnk
    have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
    have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
    have hga0R : 0 ≤ rppGW n k (W_hi : ℝ) (a : ℝ) := rppGW_nonneg hkn (W_hi : ℝ) ha0R ha1R
    have hga0 : 0 ≤ rppGWQ n k W_hi a := by
      rw [← rppGWQ_cast] at hga0R
      exact_mod_cast hga0R
    have hqb_le : speedWeightQ b ≤ 2 := by
      unfold speedWeightQ
      nlinarith [sq_nonneg (1 - b)]
    have hqb0 : 0 ≤ speedWeightQ b := by
      unfold speedWeightQ
      nlinarith
    have hmin_le : min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ) ≤ (min ρ j : ℚ) :=
      min_le_min (by linarith) le_rfl
    have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    unfold phiCellWQ
    dsimp only
    split_ifs with himp
    · positivity
    · by_cases hmin0 : 0 ≤ min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ)
      · calc
          (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ)
              ≤ (k : ℚ) * 2 * min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqb_le hk_nonneg) hmin0
          _ ≤ (k : ℚ) * 2 * (min ρ j : ℚ) :=
                mul_le_mul_of_nonneg_left hmin_le (by positivity)
          _ = 2 * (k : ℚ) * (min ρ j : ℚ) := by ring
      · push Not at hmin0
        have hcell_le0 : (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk_nonneg hqb0) hmin0.le
        exact hcell_le0.trans (by positivity)

/-- **Continuous Sliced Lemma R++ `Φ` Bound (`rpp_sum_sqrt_cost_sq_le_continuousW`):**
Under `∑ i, rppW (u i) ≤ W_hi`, letting `t₀ = rppT ((∑_{i ∈ F} rppW (u i)) / k) ∈ [0, 1]`:
`k * rppW t₀ ≤ W_hi`, `0 ≤ min (ρ - rppGW n k W_hi t₀) j`, and
`(∑_{i ∈ F} √(q_i * h_i))² ≤ k * speedWeight t₀ * min (ρ - rppGW n k W_hi t₀) j`. -/
theorem rpp_sum_sqrt_cost_sq_le_continuousW {n j ρ : ℕ} {W_hi : ℝ}
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M : ℝ} (hM : 0 < M)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M • u)) ≤ j)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ W_hi) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M • u)
    let t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
    (F.card : ℝ) * rppW t₀ ≤ W_hi ∧
      0 ≤ min ((ρ : ℝ) - rppGW n F.card W_hi t₀) (j : ℝ) ∧
      (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
        (F.card : ℝ) * speedWeight t₀ * min ((ρ : ℝ) - rppGW n F.card W_hi t₀) (j : ℝ) := by
  intro q hq L t₀
  have hu01 : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => ⟨(hu i).1.le, (hu i).2⟩
  have hv0 : M • u ≠ 0 := by
    intro h0
    rcases hF with ⟨i0, _⟩
    have hi0 := congrFun h0 i0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    rcases hi0 with hM0 | hu0'
    · exact hM.ne' hM0
    · exact (hu i0).1.ne' hu0'
  have hW_pos : 0 < ∑ i : Fin n, rppW (u i) := by
    rcases hF with ⟨i0, _⟩
    exact Finset.sum_pos (fun i _ => rppW_pos (hu i).1 (hu i).2) ⟨i0, Finset.mem_univ i0⟩
  have hW_share_eq :
      (∑ i ∈ F, ((M • u) i) ^ 2 / q i) / ∑ i : Fin n, ((M • u) i) ^ 2 / q i =
        (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
    simpa [rppW, q] using weightShare_smul q hM.ne' u F
  have htrace_sub :
      ∑ i ∈ F, leverageScore q hq L i ≤
        (ρ : ℝ) - (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
    have h1 := sum_leverageScore_projOff_subset_le q hq V hvV hv0 F
    have h2 : (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast hF_rank
    rw [hW_share_eq] at h1
    linarith
  have hj_le : ∑ i ∈ F, leverageScore q hq L i ≤ (j : ℝ) := by
    calc
      ∑ i ∈ F, leverageScore q hq L i
          ≤ ∑ i : Fin n, leverageScore q hq L i :=
            Finset.sum_le_univ_sum_of_nonneg fun i => leverageScore_nonneg q hq L i
      _ = (Module.finrank ℝ L : ℝ) := sum_leverageScore q hq L
      _ ≤ (j : ℝ) := by exact_mod_cast hL_rank
  have hshare := weightShare_ge_rppGW u hu01 F hF hFn hW_pos hW_hi
  have hk_w_le : (F.card : ℝ) * rppW t₀ ≤ W_hi := hshare.1
  have hshare_ge : rppGW n F.card W_hi t₀ ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) :=
    hshare.2
  have hsum_h_nonneg : 0 ≤ ∑ i ∈ F, leverageScore q hq L i :=
    Finset.sum_nonneg fun i _ => leverageScore_nonneg q hq L i
  have hsum_h_le :
      ∑ i ∈ F, leverageScore q hq L i ≤ min ((ρ : ℝ) - rppGW n F.card W_hi t₀) (j : ℝ) :=
    le_min (by linarith) hj_le
  have hmin_nonneg : 0 ≤ min ((ρ : ℝ) - rppGW n F.card W_hi t₀) (j : ℝ) :=
    hsum_h_nonneg.trans hsum_h_le
  refine ⟨hk_w_le, hmin_nonneg, ?_⟩
  have hcs := sum_sqrt_cost_sq_le_mul F q (leverageScore q hq L)
    (fun i _ => (hq i).le) (fun i _ => leverageScore_nonneg q hq L i)
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu01 i)
  have hsum_q_le : ∑ i ∈ F, q i ≤ (F.card : ℝ) * speedWeight t₀ := hjensen.2.2
  have ht0_pos : 0 ≤ (F.card : ℝ) * speedWeight t₀ :=
    mul_nonneg (Nat.cast_nonneg _) (speedWeight_pos_of_nonneg hjensen.1.1 hjensen.1.2).le
  calc
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2
        ≤ (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) := hcs
    _ ≤ ((F.card : ℝ) * speedWeight t₀) * min ((ρ : ℝ) - rppGW n F.card W_hi t₀) (j : ℝ) :=
        mul_le_mul hsum_q_le hsum_h_le hsum_h_nonneg ht0_pos
    _ = (F.card : ℝ) * speedWeight t₀ * min ((ρ : ℝ) - rppGW n F.card W_hi t₀) (j : ℝ) := by ring

/-- Sliced discretization soundness: for any `t ∈ [0, 1]` with `k * rppW t ≤ W_hi`,
`k < n`, `0 < M`, and `0 ≤ min (ρ - rppGW n k W_hi t) j`:
`k * q(t) * min(ρ - rppGW(t), j) ≤ phiUpWQ n j k ρ M W_hi`. -/
theorem rpp_continuous_le_phiUpWQ {n j k ρ M : ℕ} {W_hi : ℚ} (hkn : k < n) (hM : 0 < M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hW_le : (k : ℝ) * rppW t ≤ (W_hi : ℝ))
    (hmin0 : 0 ≤ min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) t) (j : ℝ)) :
    (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) t) (j : ℝ) ≤
      ((phiUpWQ n j k ρ M W_hi : ℚ) : ℝ) := by
  set m : ℕ := min (Nat.floor (t * (M : ℝ))) (M - 1)
  have hm_lt : m < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM Nat.one_pos)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set a : ℝ := (m : ℝ) / (M : ℝ)
  set b : ℝ := ((m : ℝ) + 1) / (M : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
  have hb1 : b ≤ 1 := by
    rw [div_le_one hM_pos]
    have : m + 1 ≤ M := hm_lt
    exact_mod_cast this
  have hat : a ≤ t := by
    rw [div_le_iff₀ hM_pos]
    have hm_le : (m : ℝ) ≤ (Nat.floor (t * (M : ℝ)) : ℝ) := by exact_mod_cast min_le_left _ _
    exact hm_le.trans (Nat.floor_le (mul_nonneg ht0 hM_pos.le))
  have htb : t ≤ b := by
    rw [le_div_iff₀ hM_pos]
    by_cases hfl : Nat.floor (t * (M : ℝ)) ≤ M - 1
    · have hm_eq : m = Nat.floor (t * (M : ℝ)) := min_eq_left hfl
      rw [hm_eq]
      exact (Nat.lt_floor_add_one (t * (M : ℝ))).le
    · push Not at hfl
      have hm_eq : m = M - 1 := min_eq_right hfl.le
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        have : 1 ≤ M := hM
        rw [Nat.cast_sub this, Nat.cast_one]
        ring
      rw [hm_eq, hcast]
      exact mul_le_of_le_one_left hM_pos.le ht1
  have ha1 : a ≤ 1 := hat.trans ht1
  have hb0 : 0 ≤ b := ht0.trans htb
  have hwa_le : (k : ℝ) * rppW a ≤ (W_hi : ℝ) := by
    have hkwa := mul_le_mul_of_nonneg_left (rppW_mono_on_Icc ha0 ha1 ht0 ht1 hat) (Nat.cast_nonneg k)
    exact hkwa.trans hW_le
  have hqa_pos : 0 < speedWeight a := speedWeight_pos_of_nonneg ha0 ha1
  have hka2_le : (k : ℝ) * a ^ 2 ≤ (W_hi : ℝ) * speedWeight a := by
    have hmul := mul_le_mul_of_nonneg_right hwa_le hqa_pos.le
    have hcancel : (k : ℝ) * rppW a * speedWeight a = (k : ℝ) * a ^ 2 := by
      unfold rppW
      rw [mul_assoc, div_mul_cancel₀ _ hqa_pos.ne']
    rwa [hcancel] at hmul
  set aq : ℚ := (m : ℚ) / (M : ℚ)
  set bq : ℚ := ((m : ℚ) + 1) / (M : ℚ)
  have haq_cast : (aq : ℝ) = a := by simp only [aq, a]; push_cast; rfl
  have hbq_cast : (bq : ℝ) = b := by simp only [bq, b]; push_cast; rfl
  have hnot_gt : ¬ ((k : ℚ) * aq ^ 2 > W_hi * speedWeightQ aq) := by
    intro hgt
    have hgtR : (W_hi : ℝ) * speedWeight a < (k : ℝ) * a ^ 2 := by
      have h1 : ((W_hi * speedWeightQ aq : ℚ) : ℝ) < (((k : ℚ) * aq ^ 2 : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hgt
      push_cast [speedWeightQ_cast_eq, haq_cast] at h1
      exact h1
    linarith
  have hcell_cast :
      ((phiCellWQ n j k ρ M W_hi m : ℚ) : ℝ) =
        (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) a) (j : ℝ) := by
    unfold phiCellWQ
    dsimp only
    change ((if (k : ℚ) * aq ^ 2 > W_hi * speedWeightQ aq then (0 : ℚ)
      else (k : ℚ) * speedWeightQ bq * min ((ρ : ℚ) - rppGWQ n k W_hi aq) (j : ℚ) : ℚ) : ℝ) = _
    simp only [hnot_gt, ↓reduceIte]
    push_cast [speedWeightQ_cast_eq, rppGWQ_cast, haq_cast, hbq_cast]
    rfl
  have hq_mono : speedWeight t ≤ speedWeight b := speedWeight_mono_on_Icc htb hb1
  have hg_mono : rppGW n k (W_hi : ℝ) a ≤ rppGW n k (W_hi : ℝ) t :=
    rppGW_mono_on_Icc hkn (W_hi : ℝ) ha0 ha1 ht0 ht1 hat
  have hmin_mono :
      min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) t) (j : ℝ) ≤
        min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) a) (j : ℝ) :=
    min_le_min (by linarith) le_rfl
  have hq_nonneg : 0 ≤ speedWeight t := (speedWeight_pos_of_nonneg ht0 ht1).le
  have hcell_le :
      (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) t) (j : ℝ) ≤
        ((phiCellWQ n j k ρ M W_hi m : ℚ) : ℝ) := by
    rw [hcell_cast]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) t) (j : ℝ)
          ≤ (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) t) (j : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_mono hk0) hmin0
      _ ≤ (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppGW n k (W_hi : ℝ) a) (j : ℝ) :=
            mul_le_mul_of_nonneg_left hmin_mono (mul_nonneg hk0 (hq_nonneg.trans hq_mono))
  have hphi_ge : phiCellWQ n j k ρ M W_hi m ≤ phiUpWQ n j k ρ M W_hi := by
    unfold phiUpWQ
    split_ifs with hnk
    · exact absurd hnk (not_le.mpr hkn)
    · exact mem_le_foldl_maxW _ _ 0 (List.mem_range.mpr hm_lt)
  exact hcell_le.trans (Rat.cast_le.mpr hphi_ge)

/-- **Sliced Lemma R++ Rational `Φ` Upper Bound (`rpp_sum_sqrt_cost_sq_le_phiUpWQ`).** -/
theorem rpp_sum_sqrt_cost_sq_le_phiUpWQ {n j ρ M : ℕ} {W_hi : ℚ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      ((phiUpWQ n j F.card ρ M W_hi : ℚ) : ℝ) := by
  intro q hq L
  by_cases hFn : F.card < n
  · by_cases hFne : F.Nonempty
    · have hcont := rpp_sum_sqrt_cost_sq_le_continuousW u hu hM_scale V hvV hL_rank F hFne hFn
        hF_rank hW_hi
      have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (rppW_bounds (hu i).1.le (hu i).2).2
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hwbar0 : 0 ≤ (∑ i ∈ F, rppW (u i)) / (F.card : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun i _ => (rppW_bounds (hu i).1.le (hu i).2).1)
          hcard_pos.le
      have hwbar1 : (∑ i ∈ F, rppW (u i)) / (F.card : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hcard_pos]
        linarith
      have ht_b := rppT_bounds hwbar0 hwbar1
      exact hcont.2.2.trans (rpp_continuous_le_phiUpWQ hFn hM_grid ht_b.1 ht_b.2
        hcont.1 hcont.2.1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
      simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact_mod_cast phiUpWQ_nonneg n j 0 ρ M W_hi
  · have _hnk : n ≤ F.card := not_lt.mp hFn
    have hphi_eq : ((phiUpWQ n j F.card ρ M W_hi : ℚ) : ℝ) = 2 * (F.card : ℝ) * (min ρ j : ℝ) := by
      unfold phiUpWQ
      split_ifs
      push_cast
      ring
    rw [hphi_eq]
    have hV_mono : L ≤ V := inf_le_left
    have hq2 : ∀ i, q i ≤ 2 := fun i => speedWeight_le_two (hu i).1 (hu i).2
    have hsqrt := sum_sqrt_cost_le q hq hq2 hV_mono hL_rank F hF_rank
    have hsum_nonneg : 0 ≤ ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have hrad_nonneg : 0 ≤ 2 * (F.card : ℝ) * (min ρ j : ℝ) := by positivity
    calc
      (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2
          ≤ (Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hsum_nonneg hsqrt 2
      _ = 2 * (F.card : ℝ) * (min ρ j : ℝ) := Real.sq_sqrt hrad_nonneg

theorem rpp_sum_sqrt_cost_sq_le_rppRadWQ {n j ρ M : ℕ} {W_hi : ℚ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) := by
  intro q hq L
  have h1 := rpp_sum_sqrt_cost_sq_le_phiUpWQ hM_grid u hu hM_scale V hvV hL_rank F hF_rank hW_hi
  have h2 : phiUpWQ n j F.card ρ M W_hi ≤ 2 * (F.card : ℚ) * (min ρ j : ℚ) :=
    phiUpWQ_le_old n j F.card ρ M hM_grid W_hi
  have hrad : rppRadWQ n j F.card ρ M W_hi = phiUpWQ n j F.card ρ M W_hi := min_eq_right h2
  rw [hrad]
  exact h1

/-- **Sliced Lemma R++ Square-Root Cost Bound (`sum_sqrt_cost_le_rppW`):**
Under `∑ i, rppW (u i) ≤ W_hi`,
`∑ i ∈ F, √(q_i * h_i) ≤ √(rppRadWQ n j F.card ρ M W_hi)`. -/
theorem sum_sqrt_cost_le_rppW {n j ρ M : ℕ} {W_hi : ℚ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) ≤
      Real.sqrt ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) :=
  Real.le_sqrt_of_sq_le
    (rpp_sum_sqrt_cost_sq_le_rppRadWQ hM_grid u hu hM_scale V hvV hL_rank F hF_rank hW_hi)

/-- Sliced R++ margin sum bound from `withinRppWQ`. -/
theorem margin_sum_le_of_withinRppWQ {n j ρ M : ℕ} {W_hi : ℚ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ))
    {g R : ℚ} (hR : 0 ≤ R) (hw : withinRppWQ n j g R F.card ρ M W_hi = true) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    ∑ i ∈ F, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q i * leverageScore q hq L i)) ≤ (ρ : ℝ) := by
  intro q hq L
  unfold withinRppWQ at hw
  rcases decide_eq_true_eq.mp hw with ⟨hgk, hrad⟩
  have hgk_R : 2 * (g : ℝ) * (F.card : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hgk
  have hrad_R : 4 * (R : ℝ) ^ 2 * ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) ≤
      ((ρ : ℝ) - 2 * (g : ℝ) * (F.card : ℝ)) ^ 2 := by exact_mod_cast hrad
  have hR_R : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrad_nonneg : (0 : ℝ) ≤ ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) := by
    exact_mod_cast rppRadWQ_nonneg n j F.card ρ M W_hi
  have hbud : 2 * (g : ℝ) * (F.card : ℝ) +
      2 * (R : ℝ) * Real.sqrt ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) ≤ (ρ : ℝ) :=
    (Budget.sqrt_budget_iff (2 * (g : ℝ) * (F.card : ℝ)) (R : ℝ)
      ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) (ρ : ℝ) hR_R hrad_nonneg).mpr ⟨hgk_R, hrad_R⟩
  have hsqrt_le := sum_sqrt_cost_le_rppW hM_grid u hu hM_scale V hvV hL_rank F hF_rank hW_hi
  have hsum_eq :
      ∑ i ∈ F, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q i * leverageScore q hq L i)) =
        2 * (g : ℝ) * (F.card : ℝ) +
          2 * (R : ℝ) * ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  have hmul :
      2 * (R : ℝ) * ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) ≤
        2 * (R : ℝ) * Real.sqrt ((rppRadWQ n j F.card ρ M W_hi : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
  linarith

end SlicedBounds

/-! ## §3  Sliced `RppAllOKW`, Polytope Domination & `Theorem G` Bridges -/

section SlicedAllOK

/-- Sliced R++ budget condition at level `j` for a flat of size `k` and rank `ρ`:
`2 * g * k + 2 * R * √(rppRadWQ n j k ρ M W_hi) ≤ ρ`. -/
def RppWithinBudgetW (n j : ℕ) (g R : ℝ) (k ρ M : ℕ) (W_hi : ℚ) : Prop :=
  2 * g * (k : ℝ) + 2 * R * Real.sqrt ((rppRadWQ n j k ρ M W_hi : ℚ) : ℝ) ≤ (ρ : ℝ)

theorem withinRppWQ_iff (n j : ℕ) (g R : ℚ) (hR : 0 ≤ R) (k ρ M : ℕ) (W_hi : ℚ) :
    withinRppWQ n j g R k ρ M W_hi = true ↔
      RppWithinBudgetW n j (g : ℝ) (R : ℝ) k ρ M W_hi := by
  unfold withinRppWQ RppWithinBudgetW
  rw [decide_eq_true_eq]
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrad' : (0 : ℝ) ≤ ((rppRadWQ n j k ρ M W_hi : ℚ) : ℝ) := by
    exact_mod_cast rppRadWQ_nonneg n j k ρ M W_hi
  rw [Budget.sqrt_budget_iff _ _ _ _ hR' hrad']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Exact rational sliced Lemma R++ budget test for `(n, j, s)` at `σ = a/8`, resolution `M`,
non-coloop rank threshold `ρmin`, and total-weight upper bound `W_hi`. -/
def RppAllOKW (ρmin n j s a M : ℕ) (W_hi : ℚ) : Prop :=
  0 < M ∧
  2 < Budget.den n j a ∧
  (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
      withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M W_hi = true) ∧
  withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M W_hi = true ∧
  (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2)

instance (ρmin n j s a M : ℕ) (W_hi : ℚ) : Decidable (RppAllOKW ρmin n j s a M W_hi) := by
  unfold RppAllOKW; infer_instance

theorem RppAllOKW_iff (ρmin n j s a M : ℕ) (W_hi : ℚ) (hn : 1 ≤ n) :
    RppAllOKW ρmin n j s a M W_hi ↔
      (0 < M ∧
       2 < Budget.den n j a ∧
       (∀ ρ k : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 → 1 ≤ k → k ≤ n - j - 2 + ρ →
          RppWithinBudgetW n j ((Budget.gq n : ℚ) : ℝ) ((Budget.Rq n j a : ℚ) : ℝ) k ρ M W_hi) ∧
       RppWithinBudgetW n j ((Budget.gq n : ℚ) : ℝ) ((Budget.Rq n j a : ℚ) : ℝ)
          (n - s) (j - s + 1) M W_hi ∧
       (1 ≤ s → Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ) ≤
          1 / 2 - ((Budget.gq n : ℚ) : ℝ))) := by
  constructor
  · rintro ⟨hM, h0, h1, h2, h3⟩
    have hR := Budget.Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨hM, h0, ?_, (withinRppWQ_iff n j _ _ hR _ _ M W_hi).mp h2, ?_⟩
    · intro ρ k hρ1 hρ2 hk1 hk2
      exact (withinRppWQ_iff n j _ _ hR _ _ M W_hi).mp
        (h1 ρ (Finset.mem_Icc.mpr ⟨hρ1, hρ2⟩) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
    · intro hs
      rw [Budget.sqrt2_iff _ _ hR' (Budget.half_sub_gq_nonneg hn)]
      have h4 := h3 hs
      simpa using (Rat.cast_le (K := ℝ)).mpr h4
  · rintro ⟨hM, h0, h1, h2, h3⟩
    have hR := Budget.Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨hM, h0, ?_, (withinRppWQ_iff n j _ _ hR _ _ M W_hi).mpr h2, ?_⟩
    · intro ρ hρ k hk
      rw [Finset.mem_Icc] at hρ hk
      exact (withinRppWQ_iff n j _ _ hR _ _ M W_hi).mpr (h1 ρ k hρ.1 hρ.2 hk.1 hk.2)
    · intro hs
      have h4 := (Budget.sqrt2_iff _ _ hR' (Budget.half_sub_gq_nonneg hn)).mp (h3 hs)
      exact (Rat.cast_le (K := ℝ)).mp (by simpa using h4)

theorem withinRppWQ_of_withinQ (n j : ℕ) (g R : ℚ) (k ρ M : ℕ) (W_hi : ℚ)
    (hw : Budget.withinQ g R k ρ (min ρ j)) :
    withinRppWQ n j g R k ρ M W_hi = true := by
  unfold Budget.withinQ at hw
  unfold withinRppWQ
  rw [decide_eq_true_eq]
  refine ⟨hw.1, ?_⟩
  have hrad_le : rppRadWQ n j k ρ M W_hi ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
    unfold rppRadWQ
    exact min_le_left _ _
  have h4R2 : 0 ≤ 4 * R ^ 2 := by positivity
  calc
    4 * R ^ 2 * rppRadWQ n j k ρ M W_hi
        ≤ 4 * R ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) := mul_le_mul_of_nonneg_left hrad_le h4R2
    _ = 8 * R ^ 2 * (k : ℚ) * (min ρ j : ℚ) := by ring
    _ ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2 := by simpa only [Nat.cast_min] using hw.2

theorem rppAllOKW_of_allOK (ρmin n j s a M : ℕ) (W_hi : ℚ) (hM : 0 < M)
    (hok : Budget.AllOK ρmin n j s a) :
    RppAllOKW ρmin n j s a M W_hi := by
  rcases hok with ⟨hden, hinter, hedge, hcol⟩
  refine ⟨hM, hden, ?_, withinRppWQ_of_withinQ n j _ _ _ _ M W_hi hedge, hcol⟩
  intro ρ hρ k hk
  exact withinRppWQ_of_withinQ n j _ _ _ _ M W_hi (hinter ρ hρ k hk)

theorem withinRppWQ_mono_R {n j : ℕ} {g R₁ R₂ : ℚ} (hR1 : 0 ≤ R₁) (hR12 : R₁ ≤ R₂)
    {k ρ M : ℕ} {W_hi : ℚ} (hw : withinRppWQ n j g R₂ k ρ M W_hi = true) :
    withinRppWQ n j g R₁ k ρ M W_hi = true := by
  unfold withinRppWQ at hw ⊢
  rw [decide_eq_true_eq] at hw ⊢
  refine ⟨hw.1, ?_⟩
  have hsq : R₁ ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ hR1 hR12 2
  have hrad0 : 0 ≤ rppRadWQ n j k ρ M W_hi := rppRadWQ_nonneg n j k ρ M W_hi
  have hmul : 4 * R₁ ^ 2 * rppRadWQ n j k ρ M W_hi ≤ 4 * R₂ ^ 2 * rppRadWQ n j k ρ M W_hi :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hrad0
  exact hmul.trans hw.2

theorem rppAllOKW_mono_s_a {ρmin n j s₁ s₂ a₁ a₂ M : ℕ} {W_hi : ℚ}
    (hok : RppAllOKW ρmin n j s₁ a₁ M W_hi) (hs : s₁ ≤ s₂) (ha : a₂ ≤ a₁)
    (hedge : withinRppWQ n j (Budget.gq n) (Budget.Rq n j a₂) (n - s₂) (j - s₂ + 1) M W_hi = true)
    (hcol : 1 ≤ s₂ → 2 * Budget.Rq n j a₂ ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) :
    RppAllOKW ρmin n j s₂ a₂ M W_hi := by
  rcases hok with ⟨hM, hden₁, hinter, _, _⟩
  rcases den_and_Rq_mono_a ha hden₁ with ⟨hden₂, hR2_0, hR_le⟩
  refine ⟨hM, hden₂, ?_, hedge, hcol⟩
  intro ρ hρ k hk
  rw [Finset.mem_Icc] at hρ
  have hρ_sub : ρ ∈ Finset.Icc ρmin (j - s₁ + 1) :=
    Finset.mem_Icc.mpr ⟨hρ.1, hρ.2.trans (by omega)⟩
  exact withinRppWQ_mono_R hR2_0 hR_le (hinter ρ hρ_sub k hk)

theorem rppAllOKW_mono_a {ρmin n j s a₁ a₂ M : ℕ} {W_hi : ℚ}
    (hok : RppAllOKW ρmin n j s a₁ M W_hi) (ha : a₂ ≤ a₁) :
    RppAllOKW ρmin n j s a₂ M W_hi := by
  rcases hok with ⟨hM, hden₁, hinter, hedge, hcol⟩
  rcases den_and_Rq_mono_a ha hden₁ with ⟨hden₂, hR2_0, hR_le⟩
  refine ⟨hM, hden₂, ?_, withinRppWQ_mono_R hR2_0 hR_le hedge, ?_⟩
  · intro ρ hρ k hk
    exact withinRppWQ_mono_R hR2_0 hR_le (hinter ρ hρ k hk)
  · intro hs
    have hsq : Budget.Rq n j a₂ ^ 2 ≤ Budget.Rq n j a₁ ^ 2 := pow_le_pow_left₀ hR2_0 hR_le 2
    have h1 := hcol hs
    linarith

theorem rppGW_anti_W_hi {n k : ℕ} (hkn : k < n) {W₁ W₂ t : ℝ}
    (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppGW n k W₂ t ≤ rppGW n k W₁ t := by
  have hW2 : 0 < W₂ := hW1.trans_le hW12
  unfold rppGW
  simp only [not_le.mpr hW1, not_le.mpr hW2, ↓reduceIte]
  have hwF0 : 0 ≤ (k : ℝ) * rppW t := mul_nonneg (Nat.cast_nonneg k) (rppW_bounds ht0 ht1).1
  have hden1 : 0 < min W₁ ((k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ)) / 2) :=
    rppGW_den_pos hkn hW1 ht0 ht1
  have hmin : min W₁ ((k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ)) / 2) ≤
      min W₂ ((k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ)) / 2) :=
    min_le_min hW12 le_rfl
  exact div_le_div_of_nonneg_left hwF0 hden1 hmin

theorem rppGWQ_anti_W_hi {n k : ℕ} (hkn : k < n) {W₁ W₂ t : ℚ}
    (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppGWQ n k W₂ t ≤ rppGWQ n k W₁ t := by
  have hW1R : (0 : ℝ) < (W₁ : ℝ) := by exact_mod_cast hW1
  have hW12R : (W₁ : ℝ) ≤ (W₂ : ℝ) := by exact_mod_cast hW12
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
  have ht1R : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hR := rppGW_anti_W_hi hkn hW1R hW12R ht0R ht1R
  rw [← rppGWQ_cast, ← rppGWQ_cast] at hR
  exact_mod_cast hR

private theorem foldl_max_mono_nonneg {α : Type*} (f₁ f₂ : α → ℚ) (l : List α)
    (init₁ init₂ : ℚ) (hinit0 : 0 ≤ init₁) (hinit12 : init₁ ≤ init₂)
    (hf : ∀ x ∈ l, max 0 (f₁ x) ≤ max 0 (f₂ x)) :
    l.foldl (fun acc x => max acc (f₁ x)) init₁ ≤
      l.foldl (fun acc x => max acc (f₂ x)) init₂ := by
  induction l generalizing init₁ init₂ with
  | nil => exact hinit12
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := hf x List.mem_cons_self
    have hxs : ∀ y ∈ xs, max 0 (f₁ y) ≤ max 0 (f₂ y) :=
      fun y hy => hf y (List.mem_cons_of_mem x hy)
    have h0' : 0 ≤ max init₁ (f₁ x) := hinit0.trans (le_max_left _ _)
    have hle' : max init₁ (f₁ x) ≤ max init₂ (f₂ x) := by
      have h1 : max init₁ (f₁ x) = max init₁ (max 0 (f₁ x)) := by
        rcases le_total 0 (f₁ x) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, max_eq_left (h.trans hinit0), max_eq_left hinit0]
      have h2 : max init₂ (f₂ x) = max init₂ (max 0 (f₂ x)) := by
        have hinit02 : 0 ≤ init₂ := hinit0.trans hinit12
        rcases le_total 0 (f₂ x) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, max_eq_left (h.trans hinit02), max_eq_left hinit02]
      rw [h1, h2]
      exact max_le_max hinit12 hx
    exact ih _ _ h0' hle' hxs

theorem phiUpWQ_mono_W_hi (n j k ρ M : ℕ) {W₁ W₂ : ℚ}
    (hM : 0 < M) (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂) :
    phiUpWQ n j k ρ M W₁ ≤ phiUpWQ n j k ρ M W₂ := by
  unfold phiUpWQ
  split_ifs with hnk
  · exact le_rfl
  · have hkn : k < n := Nat.lt_of_not_le hnk
    refine foldl_max_mono_nonneg _ _ (List.range M) 0 0 le_rfl le_rfl fun m hm => ?_
    have hm_lt : m < M := List.mem_range.mp hm
    have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
    set a : ℚ := (m : ℚ) / (M : ℚ)
    set b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
    have ha1 : a ≤ 1 := by rw [div_le_one hM_pos]; exact_mod_cast hm_lt.le
    have hb0 : 0 ≤ b := div_nonneg (by positivity) hM_pos.le
    have hb1 : b ≤ 1 := by
      rw [div_le_one hM_pos]
      have : m + 1 ≤ M := hm_lt
      exact_mod_cast this
    have hqa_pos : 0 < speedWeightQ a := by
      have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
      have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
      have hpos := speedWeight_pos_of_nonneg ha0R ha1R
      rw [← speedWeightQ_cast_eq] at hpos
      exact_mod_cast hpos
    have hqb_nn : 0 ≤ speedWeightQ b := by
      have hb0R : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
      have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
      have hpos := speedWeight_pos_of_nonneg hb0R hb1R
      rw [← speedWeightQ_cast_eq] at hpos
      exact_mod_cast hpos.le
    unfold phiCellWQ
    change max 0 (if (k : ℚ) * a ^ 2 > W₁ * speedWeightQ a then 0
        else (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W₁ a) (j : ℚ)) ≤
      max 0 (if (k : ℚ) * a ^ 2 > W₂ * speedWeightQ a then 0
        else (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W₂ a) (j : ℚ))
    by_cases h1 : (k : ℚ) * a ^ 2 > W₁ * speedWeightQ a
    · simp only [h1, ↓reduceIte, max_self, le_max_left]
    · have h1' : (k : ℚ) * a ^ 2 ≤ W₁ * speedWeightQ a := le_of_not_gt h1
      have h2' : (k : ℚ) * a ^ 2 ≤ W₂ * speedWeightQ a :=
        h1'.trans (mul_le_mul_of_nonneg_right hW12 hqa_pos.le)
      have h2 : ¬ ((k : ℚ) * a ^ 2 > W₂ * speedWeightQ a) := not_lt.mpr h2'
      simp only [h1, h2, ↓reduceIte]
      have hg : rppGWQ n k W₂ a ≤ rppGWQ n k W₁ a := rppGWQ_anti_W_hi hkn hW1 hW12 ha0 ha1
      have hmin : min ((ρ : ℚ) - rppGWQ n k W₁ a) (j : ℚ) ≤
          min ((ρ : ℚ) - rppGWQ n k W₂ a) (j : ℚ) :=
        min_le_min (by linarith) le_rfl
      have hcell_le :
          (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W₁ a) (j : ℚ) ≤
            (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W₂ a) (j : ℚ) :=
        mul_le_mul_of_nonneg_left hmin (mul_nonneg (Nat.cast_nonneg k) hqb_nn)
      exact max_le_max le_rfl hcell_le

theorem rppRadWQ_mono_W_hi (n j k ρ M : ℕ) {W₁ W₂ : ℚ}
    (hM : 0 < M) (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂) :
    rppRadWQ n j k ρ M W₁ ≤ rppRadWQ n j k ρ M W₂ :=
  min_le_min le_rfl (phiUpWQ_mono_W_hi n j k ρ M hM hW1 hW12)

theorem withinRppWQ_mono_W_hi {n j : ℕ} {g R : ℚ} {k ρ M : ℕ} {W₁ W₂ : ℚ}
    (hM : 0 < M) (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂)
    (hw : withinRppWQ n j g R k ρ M W₂ = true) :
    withinRppWQ n j g R k ρ M W₁ = true := by
  unfold withinRppWQ at hw ⊢
  rw [decide_eq_true_eq] at hw ⊢
  refine ⟨hw.1, ?_⟩
  have hrad := rppRadWQ_mono_W_hi n j k ρ M hM hW1 hW12
  exact (mul_le_mul_of_nonneg_left hrad (by positivity)).trans hw.2

/-- Monotonicity of `RppAllOKW` downward in `W_hi`: if `0 < W₁ ≤ W₂` and `RppAllOKW ... W₂`
holds, then `RppAllOKW ... W₁` holds automatically. -/
theorem rppAllOKW_mono_W_hi {ρmin n j s a M : ℕ} {W₁ W₂ : ℚ}
    (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂) (hok : RppAllOKW ρmin n j s a M W₂) :
    RppAllOKW ρmin n j s a M W₁ := by
  rcases hok with ⟨hM, hden, hinter, hedge, hcol⟩
  refine ⟨hM, hden, ?_, withinRppWQ_mono_W_hi hM hW1 hW12 hedge, hcol⟩
  intro ρ hρ k hk
  exact withinRppWQ_mono_W_hi hM hW1 hW12 (hinter ρ hρ k hk)

/-- Sliced R++ margin sum bound with coloops. -/
theorem margin_with_coloops_sum_le_of_withinRppWQ {n j ρ M : ℕ} {W_hi : ℚ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (S E : Finset (Fin n))
    (hES : Module.finrank ℝ (V.map (restrictToF (E \ S))) ≤ ρ)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ))
    {g R : ℚ} (hR : 0 ≤ R)
    (hw : withinRppWQ n j g R (E \ S).card ρ M W_hi = true) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    ∑ k ∈ E, flagMargin q hq L S (g : ℝ) (R : ℝ) k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := by
  intro q hq L
  have hsplit :
      ∑ k ∈ E, flagMargin q hq L S (g : ℝ) (R : ℝ) k =
        (∑ k ∈ E ∩ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k) +
          ∑ k ∈ E \ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k := by
    have hcov : (E ∩ S) ∪ (E \ S) = E := by
      ext k
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (E ∩ S) (E \ S) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2
    rw [← Finset.sum_union hdisj, hcov]
  have hon : ∑ k ∈ E ∩ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k = ((E ∩ S).card : ℝ) := by
    have hcongr : ∀ k ∈ E ∩ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k = 1 := by
      intro k hk
      unfold flagMargin
      simp [(Finset.mem_inter.mp hk).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hoff_eq :
      ∑ k ∈ E \ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k =
        ∑ k ∈ E \ S, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q k * leverageScore q hq L k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold flagMargin
    simp [(Finset.mem_sdiff.mp hk).2]
  have hoff := margin_sum_le_of_withinRppWQ hM_grid u hu hM_scale V hvV hL_rank (E \ S) hES
    hW_hi hR hw
  rw [hsplit, hon, hoff_eq, Nat.cast_add]
  linarith

/-- **Sliced R++ + `RppAllOKW` + Edmonds Independence-Polytope Bridge (`flagMargin_indep_polytope_of_rppAllOKW`).** -/
theorem flagMargin_indep_polytope_of_rppAllOKW {n j ρmin a M : ℕ} {W_hi : ℚ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ))
    (hok : RppAllOKW ρmin n j (coloopSet V).card a M W_hi) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i := by
  intro q hq L S g R_δ
  rcases hok with ⟨hM, hden, hinter, hedge, _⟩
  have hRq_nonneg_q : 0 ≤ Budget.Rq n j a := Budget.Rq_nonneg hden
  have hRq_nonneg : 0 ≤ R_δ := by
    dsimp only [R_δ]
    exact_mod_cast hRq_nonneg_q
  have hg_nonneg : 0 ≤ g := by
    dsimp only [g, Budget.gq]
    positivity
  have hmu0 : M_scale • u ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 ⟨0, hn⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    rcases hi0 with hM0 | hu0
    · exact hM_scale.ne' hM0
    · exact (hu ⟨0, hn⟩).1.ne' hu0
  have hL_dim : Module.finrank ℝ L ≤ j :=
    finrank_inf_wOrthogonal_le q hq V hvV hmu0 hV_dim
  have hj_le_n : j + 2 ≤ n := by
    unfold Budget.den at hden
    have ha0 : (0 : ℚ) ≤ (a : ℚ) / 8 := by positivity
    have hqn : ((j + 1 : ℕ) : ℚ) < (n : ℚ) := by push_cast; linarith
    have hjn : j + 1 < n := Nat.cast_lt.mp hqn
    omega
  refine indep_polytope_le_convex_bases V (flagMargin q hq L S g R_δ)
    (fun k => flagMargin_nonneg q hq L S hg_nonneg hRq_nonneg k) ?_
  intro E
  set F : Finset (Fin n) := E \ S
  set ρ : ℕ := matroidRank V F
  have hFE : F ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hrank_E : matroidRank V E = (E ∩ S).card + ρ := matroidRank_union_coloops V E
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by
    dsimp only [S] at *
    rw [hV_dim] at hcr
    omega
  have hρ_le : ρ ≤ j - S.card + 1 := by
    rw [← hcompl_rk]
    exact matroidRank_mono V hFE
  by_cases hFne : F.Nonempty
  · have hF_pos : 1 ≤ F.card := hFne.card_pos
    have hw_F : withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) F.card ρ M W_hi = true := by
      rcases lt_or_eq_of_le hρ_le with hlt | heq
      · have ht7 := subspace_proper_flat_card_le V hV_dim rfl hsj hFE rfl hlt
        exact hinter ρ (Finset.mem_Icc.mpr ⟨hmin_rk F hFE hFne, hlt.le⟩)
          F.card (Finset.mem_Icc.mpr ⟨hF_pos, ht7.2⟩)
      · have hcard_le : F.card ≤ n - S.card := by
          calc
            F.card ≤ Sᶜ.card := Finset.card_le_card hFE
            _ = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
        · rw [heq, hcard_eq]
          exact hedge
        · have hcard_sub : F.card ≤ n - j - 2 + ρ := by
            rw [heq]
            omega
          exact hinter ρ (Finset.mem_Icc.mpr ⟨hmin_rk F hFE hFne, heq.le⟩)
            F.card (Finset.mem_Icc.mpr ⟨hF_pos, hcard_sub⟩)
    have hsum_le := margin_with_coloops_sum_le_of_withinRppWQ hM u hu hM_scale V hvV hL_dim S E
      (le_of_eq rfl) hW_hi hRq_nonneg_q hw_F
    have hsum_le' :
        ∑ k ∈ E, flagMargin q hq L S g R_δ k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := hsum_le
    rwa [← hrank_E] at hsum_le'
  · have hF_empty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
    have hES_eq : E ∩ S = E := by
      ext k
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hkE
      by_contra hkS
      have hkF : k ∈ F := Finset.mem_sdiff.mpr ⟨hkE, hkS⟩
      rw [hF_empty] at hkF
      exact Finset.notMem_empty k hkF
    have hρ0 : ρ = 0 := by
      change matroidRank V F = 0
      rw [hF_empty]
      exact matroidRank_empty V
    have hcongr : ∀ k ∈ E, flagMargin q hq L S g R_δ k = 1 := by
      intro k hkE
      have hkS : k ∈ S := (Finset.mem_inter.mp (hES_eq.symm ▸ hkE)).2
      unfold flagMargin
      simp [hkS]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
      hrank_E, hES_eq, hρ0, add_zero]

/-- Specialization of `flagMargin_indep_polytope_of_rppAllOKW` for `ρmin = 1`. -/
theorem flagMargin_indep_polytope_of_rppAllOKW_one {n j a M : ℕ} {W_hi : ℚ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ))
    (hok : RppAllOKW 1 n j (coloopSet V).card a M W_hi) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i :=
  flagMargin_indep_polytope_of_rppAllOKW hn u hu hM_scale V hvV hV_dim hsj
    (fun _ _ hF => one_le_matroidRank_of_pos_real_mem V
      (fun i => mul_pos hM_scale (hu i).1) hvV hF)
    hW_hi hok

/-- Natural-speed wrapper for `flagMargin_indep_polytope_of_rppAllOKW`. -/
theorem flagMargin_indep_polytope_of_rppAllOKW_speeds {n j ρmin a M : ℕ} {W_hi : ℚ} (hn : 1 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hW_hi :
      let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
      ∑ i : Fin n, rppW ((v i : ℝ) / M_scale) ≤ (W_hi : ℝ))
    (hok : RppAllOKW ρmin n j (coloopSet V).card a M W_hi) :
    let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
    let u : Fin n → ℝ := fun i => (v i : ℝ) / M_scale
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i =>
      speedWeight_pos
        (div_pos (Nat.cast_pos.mpr (hv_pos i))
          (Nat.cast_pos.mpr (lt_of_lt_of_le (hv_pos ⟨0, hn⟩)
            (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩)))))
        ((div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le (hv_pos ⟨0, hn⟩)
            (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩))))).mpr
          (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ i))))
    let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i := by
  intro M_scale u q hq L S g R_δ
  have hM_nat_pos : 0 < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v :=
    lt_of_lt_of_le (hv_pos ⟨0, hn⟩) (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩))
  have hM_pos : 0 < M_scale := Nat.cast_pos.mpr hM_nat_pos
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv_pos i)) hM_pos,
     (div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ i)))⟩
  have hsmul : M_scale • u = fun i => (v i : ℝ) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, u]
    field_simp [hM_pos.ne']
  have hvV' : (M_scale • u) ∈ V := by rwa [hsmul]
  have hmain := flagMargin_indep_polytope_of_rppAllOKW hn u hu hM_pos V hvV' hV_dim hsj hmin_rk
    hW_hi hok
  rcases hmain with ⟨ℓ', hℓ'_mem, hℓ'_le⟩
  refine ⟨ℓ', hℓ'_mem, fun i => ?_⟩
  have hLeq : V ⊓ wOrthogonal q (M_scale • u) = L := by rw [hsmul]
  convert hℓ'_le i using 2
  · exact hLeq.symm

/-- **Nearest-plane `RppAllOKW` → `Staged.flagFdelta` (Explicit Margin Form).** -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOKW_margin {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a M : ℕ} {W_hi : ℚ} (hok : RppAllOKW ρmin n j S.card a M W_hi)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          ((Budget.Rq n j a : ℚ) : ℝ) *
            Real.sqrt (q k * leverageScore q hq
              (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k))) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) := by
  rcases hok with ⟨_, hden, _, _, hcol⟩
  have hRq_nonneg : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast Budget.Rq_nonneg hden
  have hRq_eq :
      ((Budget.Rq n j a : ℚ) : ℝ) =
        ((Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1) := by
    unfold Budget.Rq Budget.gq
    push_cast
    ring
  have hgq_eq : ((Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold Budget.gq
    push_cast
    ring
  have hgδ : 1 / ((n : ℝ) + 1) ≤ ((Budget.deltaq n j a : ℚ) : ℝ) := by linarith
  rw [flagFdelta_cast_eq_budget]
  refine theorem_G_T1_tSum_gt_of_gs hv q hq hq2 z V hV bStar horth hgs S hgδ
    ?_ ?_
  · rwa [← hRq_eq]
  · intro hSne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hcoloop := (Budget.sqrt2_iff _ _ hRq_nonneg (Budget.half_sub_gq_nonneg hn)).mpr (by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hcol hcard))
    rwa [hRq_eq, hgq_eq] at hcoloop

/-- **Nearest-plane `RppAllOKW` + `HasTorusMargins` → `Staged.flagFdelta`.** -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOKW {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a M : ℕ} {W_hi : ℚ} (hok : RppAllOKW ρmin n j S.card a M W_hi)
    (htorus : HasTorusMargins V
      (flagMargin q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) S
        (1 / ((n : ℝ) + 1)) ((Budget.Rq n j a : ℚ) : ℝ))) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) :=
  theorem_G_T1_flagFdelta_lt_of_rppAllOKW_margin hn hv q hq hq2 z V hV bStar horth hgs S hok
    (exists_margin_of_hasTorusMargins V q hq _ S _ _ htorus)

/-- Unconditional matroid-base discharge for `RppAllOKW`. -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOKW_of_base {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a M : ℕ} {W_hi : ℚ} (hok : RppAllOKW ρmin n j S.card a M W_hi)
    {b : Fin n → ℝ} (hb : b ∈ matroidBases V)
    (hdom : ∀ k : Fin n,
      flagMargin q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) S
        (1 / ((n : ℝ) + 1)) ((Budget.Rq n j a : ℚ) : ℝ) k ≤ b k) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) :=
  theorem_G_T1_flagFdelta_lt_of_rppAllOKW hn hv q hq hq2 z V hV bStar horth hgs S hok
    ((hasTorusMargins_of_matroid_base V hb).mono hdom)

/-- **Full Sliced Polytope + Lemma W+ Bridge (`theorem_G_T1_flagFdelta_lt_of_rppAllOKW_of_convex`):**
Combines `flagMargin_indep_polytope_of_rppAllOKW_speeds` with Lemma W+ over `convexHull ℝ (matroidBases V)`,
the slice condition `∑ i, rppW (v_i / max v) ≤ W_hi`, and `RppAllOKW` to prove
`((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i, wNormSq q (bStar i)`. -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOKW_of_convex {n j ρmin a M : ℕ} {W_hi : ℚ}
    (hn : 1 ≤ n) {v : Fin n → ℕ} (hv : IsCounterexample v)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hW_hi :
      let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
      ∑ i : Fin n, rppW ((v i : ℝ) / M_scale) ≤ (W_hi : ℝ))
    (hok : RppAllOKW ρmin n j (coloopSet V).card a M W_hi)
    (hWplus : ∀ ℓ ∈ convexHull ℝ (matroidBases V), HasTorusMargins V ℓ)
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
      let q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / M_scale)
      wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
      let q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / M_scale)
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k})) :
    let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
    let q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / M_scale)
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) := by
  intro M_scale q
  have hM_pos : 0 < M_scale :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (hv.1 ⟨0, hn⟩) (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩)))
  have hq : ∀ m, 0 < q m := fun m =>
    speedWeight_pos
      (div_pos (Nat.cast_pos.mpr (hv.1 m)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ m))))
  have hq2 : ∀ m, q m ≤ 2 := fun m =>
    speedWeight_le_two
      (div_pos (Nat.cast_pos.mpr (hv.1 m)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ m))))
  have hvV : (fun i => (v i : ℝ)) ∈ V := by
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert _ _)
  rcases flagMargin_indep_polytope_of_rppAllOKW_speeds hn hv.1 V hvV hV_dim hsj hmin_rk
    hW_hi hok with ⟨ℓ', hℓ'_mem, hℓ'_dom⟩
  have htorus_ℓ' : HasTorusMargins V ℓ' := hWplus ℓ' hℓ'_mem
  have hgq_eq : ((Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold Budget.gq
    push_cast
    ring
  have htorus_margin :
      HasTorusMargins V
        (flagMargin q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) (coloopSet V)
          (1 / ((n : ℝ) + 1)) ((Budget.Rq n j a : ℚ) : ℝ)) := by
    refine htorus_ℓ'.mono (fun i => ?_)
    have h := hℓ'_dom i
    simpa only [hgq_eq] using h
  exact theorem_G_T1_flagFdelta_lt_of_rppAllOKW hn hv q hq hq2 z V hV bStar horth hgs
    (coloopSet V) hok htorus_margin

end SlicedAllOK

/-! ## §4  Pure-`ℕ` Kernel Decision Procedure (`rppAllOKWNat`, `rppPassTableFastW`) -/

section FastKernelDecisionW

private theorem ball_Icc_iff_range_ascW {a b : ℕ} {P : ℕ → Prop} :
    (∀ x ∈ Finset.Icc a b, P x) ↔ ∀ i ∈ List.range (b + 1 - a), P (a + i) := by
  simp only [Finset.mem_Icc, List.mem_range]
  constructor
  · intro h i hi
    exact h (a + i) ⟨by omega, by omega⟩
  · intro h x hx
    have hxi := h (x - a) (by omega)
    have hax : a + (x - a) = x := by omega
    rwa [hax] at hxi

private theorem ball_Icc_iff_range_descW {a b : ℕ} {P : ℕ → Prop} :
    (∀ x ∈ Finset.Icc a b, P x) ↔ ∀ i ∈ List.range (b + 1 - a), P (b - i) := by
  simp only [Finset.mem_Icc, List.mem_range]
  constructor
  · intro h i hi
    exact h (b - i) ⟨by omega, by omega⟩
  · intro h x hx
    have hxi := h (b - x) (by omega)
    have hbx : b - (b - x) = x := by omega
    rwa [hbx] at hxi

private theorem ball_Icc_one_iff_range_ascW {u : ℕ} {P : ℕ → Prop} :
    (∀ k ∈ Finset.Icc 1 u, P k) ↔ ∀ k0 ∈ List.range u, P (1 + k0) := by
  simpa using (ball_Icc_iff_range_ascW (a := 1) (b := u) (P := P))

private theorem ball_Icc_one_iff_range_descW {u : ℕ} {P : ℕ → Prop} :
    (∀ k ∈ Finset.Icc 1 u, P k) ↔ ∀ k0 ∈ List.range u, P (u - k0) := by
  simpa using (ball_Icc_iff_range_descW (a := 1) (b := u) (P := P))

private theorem den_eq_of_gt_twoW {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) :
    Budget.den n j a = ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ) / 8 := by
  have hle : 8 * j + a ≤ 8 * (n + 1) := by omega
  unfold Budget.den
  rw [Nat.cast_sub hle]
  push_cast
  ring

private theorem Rq_eq_of_gt_twoW {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) :
    Budget.Rq n j a =
      ((8 * j + a : ℕ) : ℚ) /
        (((n + 1 : ℕ) : ℚ) * ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ)) := by
  have hle : 8 * j + a ≤ 8 * (n + 1) := by omega
  have hd8_pos : (0 : ℚ) < ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < 8 * (n + 1) - (8 * j + a))
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  unfold Budget.Rq Budget.deltaq Budget.gq
  rw [den_eq_of_gt_twoW h]
  have hd_cast : ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ) =
      8 * ((n + 1 : ℕ) : ℚ) - ((8 * j + a : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  field_simp [hd8_pos.ne', hn1_pos.ne']
  rw [hd_cast]
  push_cast
  ring

private theorem coloop_iff_natW {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) :
    2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 ↔
      8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  set d8 : ℕ := 8 * (n + 1) - (8 * j + a)
  have hd8_pos : (0 : ℚ) < (d8 : ℚ) := by exact_mod_cast (by omega : 0 < d8)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hden_pos : (0 : ℚ) < 4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 := by positivity
  have hhalf_sub : 1 / 2 - Budget.gq n = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
    unfold Budget.gq
    rw [Nat.cast_sub hn1]
    field_simp [hn1_pos.ne']
    push_cast
    ring
  rw [Rq_eq_of_gt_twoW h, hhalf_sub]
  change 2 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 ≤
      (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 ↔ _
  have h1 :
      2 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 =
        ((8 * (8 * j + a) ^ 2 : ℕ) : ℚ) / (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
    field_simp [hd8_pos.ne', hn1_pos.ne']
    push_cast; ring
  have h2 :
      (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 =
        (((n - 1) ^ 2 * d8 ^ 2 : ℕ) : ℚ) / (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
    push_cast
    field_simp [hd8_pos.ne', hn1_pos.ne']
    norm_num
  rw [h1, h2, div_le_div_iff_of_pos_right hden_pos]
  exact Nat.cast_le

/-- Natural numerator of `max 0 (phiCellWQ n j k ρ M (wp / wq) m)`. -/
def phiCellWNum (n j k ρ M m wp wq : ℕ) : ℕ :=
  let swA := swN M m
  if wp * swA < wq * k * m ^ 2 then 0
  else if ρ = 0 then 0
  else
    let swB := swN M (m + 1)
    let denG := 2 * k * m ^ 2 + (n - k) * swA
    let (gN, gD) :=
      if 2 * wp * swA ≤ wq * denG then (wq * k * m ^ 2, wp * swA)
      else (2 * k * m ^ 2, denG)
    if ρ ≤ j then k * swB * (ρ * gD - gN)
    else k * swB * j

/-- Natural denominator of `max 0 (phiCellWQ n j k ρ M (wp / wq) m)`. -/
def phiCellWDen (n j k ρ M m wp wq : ℕ) : ℕ :=
  let swA := swN M m
  if wp * swA < wq * k * m ^ 2 then 1
  else if ρ = 0 then 1
  else
    let denG := 2 * k * m ^ 2 + (n - k) * swA
    let gD := if 2 * wp * swA ≤ wq * denG then wp * swA else denG
    if ρ ≤ j then M ^ 2 * gD else M ^ 2

/-- Pure-`ℕ` `(num, den)` representation of `phiUpWQ n j k ρ M (wp / wq)`. -/
def phiCellMaxW (n j k ρ M wp wq : ℕ) : ℕ × ℕ :=
  if n ≤ k then (2 * k * min ρ j, 1)
  else
    (List.range M).foldl (fun (acc : ℕ × ℕ) m =>
      let cn := phiCellWNum n j k ρ M m wp wq
      let cd := phiCellWDen n j k ρ M m wp wq
      if acc.1 * cd ≤ cn * acc.2 then (cn, cd) else acc) (0, 1)

/-- Pure-`ℕ` `(num, den)` representation of `rppRadWQ n j k ρ M (wp / wq)`. -/
def rppRadWNat (n j k ρ M wp wq : ℕ) : ℕ × ℕ :=
  let p := phiCellMaxW n j k ρ M wp wq
  let old := 2 * k * min ρ j
  if old * p.2 ≤ p.1 then (old, 1) else p

private theorem swN_posW {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) :
    0 < swN M m ∧ ((swN M m : ℕ) : ℚ) = (M : ℚ) ^ 2 + 2 * (M : ℚ) * (m : ℚ) - (m : ℚ) ^ 2 := by
  have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm 2
  have hM2 : 0 < M ^ 2 := pow_pos hM 2
  have hle : m ^ 2 ≤ M ^ 2 + 2 * M * m := le_trans hm2 (Nat.le_add_right _ _)
  have hlt : m ^ 2 < M ^ 2 + 2 * M * m := by
    by_cases hm0 : m = 0
    · subst hm0; simpa using hM2
    · have hpos : 0 < 2 * M * m := Nat.mul_pos (Nat.mul_pos (by omega) hM) (Nat.pos_of_ne_zero hm0)
      omega
  unfold swN
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  rw [Nat.cast_sub hle]
  push_cast
  ring

private theorem speedWeightQ_div_eqW {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) :
    speedWeightQ ((m : ℚ) / (M : ℚ)) = ((swN M m : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  unfold speedWeightQ
  rw [(swN_posW hM hm).2]
  field_simp [hM_pos.ne']
  push_cast
  ring

private theorem max_zero_phiCellWQ_eq {n j k ρ M m wp wq : ℕ}
    (hkn : k < n) (hM : 0 < M) (hm : m < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    0 < phiCellWDen n j k ρ M m wp wq ∧
      max (0 : ℚ) (phiCellWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) m) =
        ((phiCellWNum n j k ρ M m wp wq : ℕ) : ℚ) /
          ((phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) := by
  have hm_le : m ≤ M := hm.le
  have hm1_le : m + 1 ≤ M := hm
  have hswA := swN_posW hM hm_le
  have hswB := swN_posW hM hm1_le
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hM2_pos : (0 : ℚ) < ((M ^ 2 : ℕ) : ℚ) := by positivity
  have hwp_pos : (0 : ℚ) < (wp : ℚ) := Nat.cast_pos.mpr hwp
  have hwq_pos : (0 : ℚ) < (wq : ℚ) := Nat.cast_pos.mpr hwq
  have hswA_pos : (0 : ℚ) < (swN M m : ℚ) := Nat.cast_pos.mpr hswA.1
  set W_hi : ℚ := (wp : ℚ) / (wq : ℚ)
  have hW_hi_pos : 0 < W_hi := div_pos hwp_pos hwq_pos
  have hgt_iff :
      ((k : ℚ) * ((m : ℚ) / (M : ℚ)) ^ 2 > W_hi * speedWeightQ ((m : ℚ) / (M : ℚ))) ↔
        wp * swN M m < wq * k * m ^ 2 := by
    rw [speedWeightQ_div_eqW hM hm_le]
    have h1 : (k : ℚ) * ((m : ℚ) / (M : ℚ)) ^ 2 =
        ((k * m ^ 2 : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
      push_cast; field_simp [hM_pos.ne']
    have h2 : W_hi * (((swN M m : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) =
        ((wp * swN M m : ℕ) : ℚ) / (((wq * M ^ 2 : ℕ) : ℚ)) := by
      dsimp only [W_hi]; push_cast; field_simp [hwq_pos.ne', hM_pos.ne']
    have h1' : ((k * m ^ 2 : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) =
        ((wq * k * m ^ 2 : ℕ) : ℚ) / ((wq * M ^ 2 : ℕ) : ℚ) := by
      push_cast; field_simp [hwq_pos.ne', hM_pos.ne']
    have hden_pos : (0 : ℚ) < ((wq * M ^ 2 : ℕ) : ℚ) := by positivity
    change W_hi * (((swN M m : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) <
        (k : ℚ) * ((m : ℚ) / (M : ℚ)) ^ 2 ↔ _
    rw [h1, h1', h2, div_lt_div_iff_of_pos_right hden_pos]
    exact Nat.cast_lt
  by_cases himp : wp * swN M m < wq * k * m ^ 2
  · have himp' : (k : ℚ) * ((m : ℚ) / (M : ℚ)) ^ 2 > W_hi * speedWeightQ ((m : ℚ) / (M : ℚ)) :=
      hgt_iff.mpr himp
    simp only [phiCellWNum, phiCellWDen, phiCellWQ, himp, himp', ↓reduceIte, Nat.zero_lt_one,
      Nat.cast_zero, Nat.cast_one, zero_div, max_self, and_self]
  · have hnot_imp : ¬ ((k : ℚ) * ((m : ℚ) / (M : ℚ)) ^ 2 >
        W_hi * speedWeightQ ((m : ℚ) / (M : ℚ))) :=
      fun hc => himp (hgt_iff.mp hc)
    have hkm2_le : wq * k * m ^ 2 ≤ wp * swN M m := Nat.le_of_not_lt himp
    by_cases hρ0 : ρ = 0
    · have hcell_le0 : phiCellWQ n j k 0 M W_hi m ≤ 0 := by
        unfold phiCellWQ
        dsimp only
        simp only [hnot_imp, ↓reduceIte]
        have hmin_le0 : min ((0 : ℚ) - rppGWQ n k W_hi ((m : ℚ) / (M : ℚ))) (j : ℚ) ≤ 0 := by
          have ha0 : (0 : ℝ) ≤ (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by positivity
          have ha1 : (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) ≤ 1 := by
            push_cast; rw [div_le_one (by exact_mod_cast hM_pos)]; exact_mod_cast hm_le
          have hr := rppGW_nonneg hkn (W_hi : ℝ) ha0 ha1
          rw [← rppGWQ_cast] at hr
          have hgw_nn : 0 ≤ rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) := by exact_mod_cast hr
          exact (min_le_left _ _).trans (by linarith)
        have hb_cast : (((m : ℚ) + 1) / (M : ℚ)) = (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
          push_cast; rfl
        have hqb_nn : 0 ≤ speedWeightQ (((m : ℚ) + 1) / (M : ℚ)) := by
          rw [hb_cast, speedWeightQ_div_eqW hM hm1_le]; positivity
        simpa using mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg k) hqb_nn) hmin_le0
      simp only [phiCellWNum, phiCellWDen, himp, hρ0, ↓reduceIte, Nat.zero_lt_one, Nat.cast_zero,
        Nat.cast_one, zero_div, true_and]
      exact max_eq_left hcell_le0
    · have hρ1 : 1 ≤ ρ := Nat.one_le_iff_ne_zero.mpr hρ0
      set swA := swN M m
      set denG := 2 * k * m ^ 2 + (n - k) * swA
      have hnk : 0 < n - k := by omega
      have hdenG_pos : 0 < denG := by
        have : 0 < (n - k) * swA := Nat.mul_pos hnk hswA.1
        dsimp only [denG]; omega
      have hg_lt_denG : 2 * k * m ^ 2 < denG := by
        have : 0 < (n - k) * swA := Nat.mul_pos hnk hswA.1
        dsimp only [denG]; omega
      have hwF_eq :
          (k : ℚ) * (((m : ℚ) / (M : ℚ)) ^ 2 / speedWeightQ ((m : ℚ) / (M : ℚ))) =
            ((k * m ^ 2 : ℕ) : ℚ) / (swA : ℚ) := by
        rw [speedWeightQ_div_eqW hM hm_le]
        push_cast [swA]
        field_simp [hM_pos.ne', hswA_pos.ne']
      have hwFc_eq :
          ((k * m ^ 2 : ℕ) : ℚ) / (swA : ℚ) + ((n : ℚ) - (k : ℚ)) / 2 =
            (denG : ℚ) / (2 * (swA : ℚ)) := by
        have hnk_cast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hkn.le).symm
        rw [hnk_cast]
        dsimp only [denG]
        push_cast
        field_simp [hswA_pos.ne']
      have hcmp_W :
          (W_hi ≤ (denG : ℚ) / (2 * (swA : ℚ))) ↔ 2 * wp * swA ≤ wq * denG := by
        dsimp only [W_hi]
        rw [div_le_div_iff₀ hwq_pos (by positivity)]
        norm_cast
        constructor <;> intro h <;> linarith
      set gN := if 2 * wp * swA ≤ wq * denG then wq * k * m ^ 2 else 2 * k * m ^ 2
      set gD := if 2 * wp * swA ≤ wq * denG then wp * swA else denG
      have hgD_pos : 0 < gD := by
        dsimp only [gD]
        split_ifs
        · exact Nat.mul_pos hwp hswA.1
        · exact hdenG_pos
      have hgN_le_gD : gN ≤ gD := by
        dsimp only [gN, gD]
        split_ifs
        · exact hkm2_le
        · exact hg_lt_denG.le
      have hgD_q_pos : (0 : ℚ) < (gD : ℚ) := Nat.cast_pos.mpr hgD_pos
      have hrppGWQ_eq : rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) = (gN : ℚ) / (gD : ℚ) := by
        unfold rppGWQ
        simp only [not_le.mpr hW_hi_pos, ↓reduceIte]
        rw [hwF_eq, hwFc_eq]
        by_cases hle : 2 * wp * swA ≤ wq * denG
        · have hle_q : W_hi ≤ (denG : ℚ) / (2 * (swA : ℚ)) := hcmp_W.mpr hle
          rw [min_eq_left hle_q]
          dsimp only [gN, gD]
          simp only [hle, ↓reduceIte]
          dsimp only [W_hi]
          push_cast
          field_simp [hswA_pos.ne', hwp_pos.ne', hwq_pos.ne']
        · have hgt_q : (denG : ℚ) / (2 * (swA : ℚ)) < W_hi := lt_of_not_ge (mt hcmp_W.mp hle)
          rw [min_eq_right hgt_q.le]
          dsimp only [gN, gD]
          simp only [hle, ↓reduceIte]
          have hdenG_q_pos : (0 : ℚ) < (denG : ℚ) := Nat.cast_pos.mpr hdenG_pos
          push_cast
          field_simp [hswA_pos.ne', hdenG_q_pos.ne']
      have hgw_le_one : rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) ≤ 1 := by
        rw [hrppGWQ_eq, div_le_one hgD_q_pos]
        exact Nat.cast_le.mpr hgN_le_gD
      have hb_cast : (((m : ℚ) + 1) / (M : ℚ)) = (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
        push_cast; rfl
      have hcell_rw :
          phiCellWQ n j k ρ M W_hi m =
            (k : ℚ) * (((swN M (m + 1) : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) *
              min ((ρ : ℚ) - rppGWQ n k W_hi ((m : ℚ) / (M : ℚ))) (j : ℚ) := by
        unfold phiCellWQ
        dsimp only
        simp only [hnot_imp, ↓reduceIte]
        rw [hb_cast, speedWeightQ_div_eqW hM hm1_le]
      have himp_sw : ¬ (wp * swA < wq * k * m ^ 2) := himp
      by_cases hρj : ρ ≤ j
      · have hsub_ge : gN ≤ ρ * gD := by
          calc gN ≤ gD := hgN_le_gD
            _ = 1 * gD := (one_mul _).symm
            _ ≤ ρ * gD := Nat.mul_le_mul_right gD hρ1
        have hsub_eq :
            (ρ : ℚ) - rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) =
              ((ρ * gD - gN : ℕ) : ℚ) / (gD : ℚ) := by
          rw [hrppGWQ_eq, Nat.cast_sub hsub_ge]
          push_cast
          field_simp [hgD_q_pos.ne']
        have hle_j : (ρ : ℚ) - rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) ≤ (j : ℚ) := by
          have hρj_q : (ρ : ℚ) ≤ (j : ℚ) := Nat.cast_le.mpr hρj
          have hgw_nn : 0 ≤ rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) := by
            rw [hrppGWQ_eq]; positivity
          linarith
        have hnonneg :
            0 ≤ (k : ℚ) * (((swN M (m + 1) : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) *
              (((ρ * gD - gN : ℕ) : ℚ) / (gD : ℚ)) := by positivity
        have hnum_eq : phiCellWNum n j k ρ M m wp wq = k * swN M (m + 1) * (ρ * gD - gN) := by
          unfold phiCellWNum
          change (if wp * swA < wq * k * m ^ 2 then 0 else if ρ = 0 then 0 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
          dsimp only [gN, gD]
          split_ifs <;> rfl
        have hden_eq : phiCellWDen n j k ρ M m wp wq = M ^ 2 * gD := by
          unfold phiCellWDen
          change (if wp * swA < wq * k * m ^ 2 then 1 else if ρ = 0 then 1 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
          rfl
        rw [hnum_eq, hden_eq]
        refine ⟨mul_pos (pow_pos hM 2) hgD_pos, ?_⟩
        rw [hcell_rw, min_eq_left hle_j, hsub_eq, max_eq_right hnonneg]
        push_cast
        ring
      · have hj1 : j + 1 ≤ ρ := Nat.lt_of_not_le hρj
        have hgt_j : (j : ℚ) ≤ (ρ : ℚ) - rppGWQ n k W_hi ((m : ℚ) / (M : ℚ)) := by
          have hj1_q : (j : ℚ) + 1 ≤ (ρ : ℚ) := by exact_mod_cast hj1
          linarith
        have hnonneg :
            0 ≤ (k : ℚ) * (((swN M (m + 1) : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) * (j : ℚ) := by
          positivity
        have hnum_eq : phiCellWNum n j k ρ M m wp wq = k * swN M (m + 1) * j := by
          unfold phiCellWNum
          change (if wp * swA < wq * k * m ^ 2 then 0 else if ρ = 0 then 0 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
        have hden_eq : phiCellWDen n j k ρ M m wp wq = M ^ 2 := by
          unfold phiCellWDen
          change (if wp * swA < wq * k * m ^ 2 then 1 else if ρ = 0 then 1 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
        rw [hnum_eq, hden_eq]
        refine ⟨pow_pos hM 2, ?_⟩
        rw [hcell_rw, min_eq_right hgt_j, max_eq_right hnonneg]
        push_cast
        ring

private theorem foldl_max_natW_eq (g : ℕ → ℚ) (f : ℕ → ℕ × ℕ) (l : List ℕ)
    (hf : ∀ m ∈ l, 0 < (f m).2 ∧ max (0 : ℚ) (g m) = ((f m).1 : ℚ) / ((f m).2 : ℚ)) :
    ∀ (init : ℕ × ℕ) (accQ : ℚ),
      0 < init.2 → 0 ≤ accQ → accQ = (init.1 : ℚ) / (init.2 : ℚ) →
      let res := l.foldl (fun (acc : ℕ × ℕ) m =>
        let p := f m
        if acc.1 * p.2 ≤ p.1 * acc.2 then p else acc) init
      0 < res.2 ∧
        l.foldl (fun acc m => max acc (g m)) accQ = (res.1 : ℚ) / (res.2 : ℚ) := by
  induction l with
  | nil =>
    intro init accQ hinit _ hacc
    exact ⟨hinit, hacc⟩
  | cons m rest ih =>
    intro init accQ hinit hacc0 hacc
    have hm := hf m List.mem_cons_self
    have hrest : ∀ x ∈ rest, 0 < (f x).2 ∧ max (0 : ℚ) (g x) = ((f x).1 : ℚ) / ((f x).2 : ℚ) :=
      fun x hx => hf x (List.mem_cons_of_mem m hx)
    simp only [List.foldl_cons]
    have hmax_zero : max accQ (g m) = max accQ (max (0 : ℚ) (g m)) := by
      rcases le_total (0 : ℚ) (g m) with hg | hg
      · rw [max_eq_right hg]
      · rw [max_eq_left hg, max_eq_left (hg.trans hacc0), max_eq_left hacc0]
    have hinit_pos : (0 : ℚ) < (init.2 : ℚ) := Nat.cast_pos.mpr hinit
    have hfm_pos : (0 : ℚ) < ((f m).2 : ℚ) := Nat.cast_pos.mpr hm.1
    have hcmp :
        accQ ≤ max (0 : ℚ) (g m) ↔ init.1 * (f m).2 ≤ (f m).1 * init.2 := by
      rw [hacc, hm.2, div_le_div_iff₀ hinit_pos hfm_pos]
      rw [← Nat.cast_mul (α := ℚ), ← Nat.cast_mul (α := ℚ)]
      exact Nat.cast_le
    split_ifs with hle
    · have hle_q : accQ ≤ max (0 : ℚ) (g m) := hcmp.mpr hle
      have hnew_eq : max accQ (g m) = ((f m).1 : ℚ) / ((f m).2 : ℚ) := by
        rw [hmax_zero, max_eq_right hle_q, hm.2]
      exact ih hrest (f m) (max accQ (g m)) hm.1 (hacc0.trans (le_max_left _ _)) hnew_eq
    · have hgt_q : max (0 : ℚ) (g m) ≤ accQ := le_of_not_ge (fun h => hle (hcmp.mp h))
      have hnew_eq : max accQ (g m) = (init.1 : ℚ) / (init.2 : ℚ) := by
        rw [hmax_zero, max_eq_left hgt_q, hacc]
      exact ih hrest init (max accQ (g m)) hinit (hacc0.trans (le_max_left _ _)) hnew_eq

theorem phiUpWQ_eq_phiCellMaxW {n j k ρ M wp wq : ℕ}
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    0 < (phiCellMaxW n j k ρ M wp wq).2 ∧
      phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) =
        ((phiCellMaxW n j k ρ M wp wq).1 : ℚ) / ((phiCellMaxW n j k ρ M wp wq).2 : ℚ) := by
  unfold phiUpWQ phiCellMaxW
  split_ifs with hnk
  · exact ⟨Nat.one_pos, by push_cast; simp⟩
  · have hkn : k < n := Nat.lt_of_not_le hnk
    exact foldl_max_natW_eq (phiCellWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)))
      (fun m => (phiCellWNum n j k ρ M m wp wq, phiCellWDen n j k ρ M m wp wq))
      (List.range M)
      (fun m hm => max_zero_phiCellWQ_eq hkn hM (List.mem_range.mp hm) hwp hwq)
      (0, 1) 0 Nat.one_pos le_rfl (by simp)

theorem rppRadWQ_eq_rppRadWNat {n j k ρ M wp wq : ℕ}
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    0 < (rppRadWNat n j k ρ M wp wq).2 ∧
      rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) =
        ((rppRadWNat n j k ρ M wp wq).1 : ℚ) / ((rppRadWNat n j k ρ M wp wq).2 : ℚ) := by
  have hp := phiUpWQ_eq_phiCellMaxW (n := n) (j := j) (k := k) (ρ := ρ) hM hwp hwq
  unfold rppRadWQ rppRadWNat
  dsimp only
  have hp2_pos : (0 : ℚ) < ((phiCellMaxW n j k ρ M wp wq).2 : ℚ) := Nat.cast_pos.mpr hp.1
  have hcmp :
      2 * (k : ℚ) * (min ρ j : ℚ) ≤ phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ↔
        2 * k * min ρ j * (phiCellMaxW n j k ρ M wp wq).2 ≤ (phiCellMaxW n j k ρ M wp wq).1 := by
    rw [hp.2, le_div_iff₀ hp2_pos]
    exact_mod_cast Iff.rfl
  split_ifs with hle
  · refine ⟨Nat.one_pos, ?_⟩
    rw [min_eq_left (hcmp.mpr hle)]
    push_cast
    simp
  · refine ⟨hp.1, ?_⟩
    have hgt : phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ 2 * (k : ℚ) * (min ρ j : ℚ) :=
      le_of_not_ge (fun h => hle (hcmp.mp h))
    rw [min_eq_right hgt, hp.2]

/-- Structural universal quantifier over `m < M` without list allocation. -/
def natAllLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | m + 1, p => p m && natAllLt m p

theorem natAllLt_eq_true (M : ℕ) (p : ℕ → Bool) :
    natAllLt M p = true ↔ ∀ m < M, p m = true := by
  induction M with
  | zero => simp [natAllLt]
  | succ M ih =>
    simp only [natAllLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hM, hlt⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
      · exact hlt m hm'
      · exact hM
    · intro h
      exact ⟨h M (Nat.lt_succ_self M), fun m hm => h m (Nat.lt_succ_of_lt hm)⟩

/-- Pure-`ℕ` evaluator for `withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M (wp / wq)`
with an `O(1)` `Budget.withinQ` fast-path and allocation-free `natAllLt` cell check. -/
def withinRppWNat (n j a k ρ M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if ρ * n1 < 2 * k then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    let rNum := 8 * j + a
    let lhsCoeff := 4 * rNum ^ 2
    let rhsBase := (ρ * n1 - 2 * k) ^ 2 * d8 ^ 2
    if lhsCoeff * (2 * k * min ρ j) ≤ rhsBase then true
    else if n ≤ k then false
    else
      natAllLt M fun m =>
        decide (lhsCoeff * phiCellWNum n j k ρ M m wp wq ≤
          rhsBase * phiCellWDen n j k ρ M m wp wq)

theorem withinRppWQ_eq_withinRppWNat {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1))
    {M wp wq : ℕ} (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) (k ρ : ℕ) :
    withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M ((wp : ℚ) / (wq : ℚ)) =
      withinRppWNat n j a k ρ M wp wq := by
  apply Bool.eq_iff_iff.mpr
  unfold withinRppWQ withinRppWNat
  rw [decide_eq_true_eq]
  dsimp only
  set d8 : ℕ := 8 * (n + 1) - (8 * j + a)
  have hd8_pos : (0 : ℚ) < (d8 : ℚ) := by exact_mod_cast (by omega : 0 < d8)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hcond1 :
      (2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ)) ↔ 2 * k ≤ ρ * (n + 1) := by
    unfold Budget.gq
    have h1 : 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ) = ((2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; ring
    have h2 : (ρ : ℚ) = ((ρ * (n + 1) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; field_simp [hn1_pos.ne']
    rw [h1, h2, div_le_div_iff_of_pos_right hn1_pos]
    exact Nat.cast_le
  by_cases hlt : ρ * (n + 1) < 2 * k
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, iff_false]
    intro ⟨h2k, _⟩
    have h2k' := hcond1.mp h2k
    omega
  · have hk_le : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt hlt
    have hcond1_true : 2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ) := hcond1.mpr hk_le
    simp only [hlt, ↓reduceIte, hcond1_true, true_and]
    have hsub : (ρ : ℚ) - 2 * Budget.gq n * (k : ℚ) =
        ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      unfold Budget.gq
      rw [Nat.cast_sub hk_le]
      field_simp [hn1_pos.ne']
      push_cast; ring
    have h1_old :
        4 * Budget.Rq n j a ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) =
          ((4 * (8 * j + a) ^ 2 * (2 * k * min ρ j) : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
      rw [Rq_eq_of_gt_twoW h]
      dsimp only [d8]
      field_simp [hn1_pos.ne', hd8_pos.ne']
      push_cast; ring
    have h2_rhs :
        ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 =
          (((ρ * (n + 1) - 2 * k) ^ 2 * d8 ^ 2 : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
      rw [hsub]
      push_cast; field_simp [hn1_pos.ne', hd8_pos.ne']
    have hden_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 := by positivity
    by_cases hfast : 4 * (8 * j + a) ^ 2 * (2 * k * min ρ j) ≤ (ρ * (n + 1) - 2 * k) ^ 2 * d8 ^ 2
    · simp only [hfast, ↓reduceIte, iff_true]
      have hrad_le : rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
        unfold rppRadWQ
        exact min_le_left _ _
      have h4R2 : 0 ≤ 4 * Budget.Rq n j a ^ 2 := by positivity
      have hfast_q :
          ((4 * (8 * j + a) ^ 2 * (2 * k * min ρ j) : ℕ) : ℚ) /
              (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) ≤
            (((ρ * (n + 1) - 2 * k) ^ 2 * d8 ^ 2 : ℕ) : ℚ) /
              (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hfast) hden_pos.le
      calc
        4 * Budget.Rq n j a ^ 2 * rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ))
            ≤ 4 * Budget.Rq n j a ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) :=
              mul_le_mul_of_nonneg_left hrad_le h4R2
        _ ≤ ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 := by
              rw [h1_old, h2_rhs]; exact hfast_q
    · have hnot_old :
          ¬ (4 * Budget.Rq n j a ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) ≤
              ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2) := by
        rw [h1_old, h2_rhs, div_le_div_iff_of_pos_right hden_pos]
        intro hle_q
        exact hfast (Nat.cast_le.mp hle_q)
      by_cases hnk : n ≤ k
      · simp only [hfast, hnk, ↓reduceIte, Bool.false_eq_true, iff_false]
        have hrad_eq : rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) = 2 * (k : ℚ) * (min ρ j : ℚ) := by
          unfold rppRadWQ phiUpWQ
          simp [hnk]
        rwa [hrad_eq]
      · have hkn : k < n := Nat.lt_of_not_le hnk
        simp only [hfast, hnk, ↓reduceIte, natAllLt_eq_true, decide_eq_true_eq]
        have h4R2_pos : 0 < 4 * Budget.Rq n j a ^ 2 := by
          by_contra hle0
          have h0 : 4 * Budget.Rq n j a ^ 2 = 0 :=
            le_antisymm (le_of_not_gt hle0) (by positivity)
          exact hnot_old (by rw [h0, zero_mul]; exact sq_nonneg _)
        set B : ℚ := ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 / (4 * Budget.Rq n j a ^ 2)
        have hB_nonneg : 0 ≤ B := div_nonneg (sq_nonneg _) h4R2_pos.le
        have hrad_iff_phi :
            4 * Budget.Rq n j a ^ 2 * rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤
                ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 ↔
              phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ B := by
          rw [← le_div_iff₀' h4R2_pos]
          change rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ B ↔ _
          unfold rppRadWQ
          constructor
          · intro hmin
            rcases min_choice (2 * (k : ℚ) * (min ρ j : ℚ))
                (phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ))) with hL | hR
            · rw [hL] at hmin
              exfalso
              exact hnot_old ((le_div_iff₀' h4R2_pos).mp hmin)
            · rwa [← hR]
          · intro hphi
            exact (min_le_right _ _).trans hphi
        have hphi_iff_all :
            phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ B ↔
              ∀ m < M,
                max (0 : ℚ) (phiCellWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) m) ≤ B := by
          unfold phiUpWQ
          simp only [hnk, ↓reduceIte]
          constructor
          · intro hup m hm
            refine max_le hB_nonneg ?_
            exact (mem_le_foldl_maxW _ _ 0 (List.mem_range.mpr hm)).trans hup
          · intro hall
            refine foldl_max_le_of_allW _ _ 0 B hB_nonneg fun m hm => ?_
            exact (le_max_right (0 : ℚ) _).trans (hall m (List.mem_range.mp hm))
        rw [hrad_iff_phi, hphi_iff_all]
        refine forall₂_congr fun m hm => ?_
        have hm_eq := max_zero_phiCellWQ_eq (j := j) (ρ := ρ) hkn hM hm hwp hwq
        have hcd_pos : (0 : ℚ) < ((phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) :=
          Nat.cast_pos.mpr hm_eq.1
        have hden_prod_pos :
            (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 *
              ((phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) := by positivity
        rw [hm_eq.2]
        dsimp only [B]
        rw [le_div_iff₀' h4R2_pos, Rq_eq_of_gt_twoW h, hsub]
        set cn := phiCellWNum n j k ρ M m wp wq
        set cd := phiCellWDen n j k ρ M m wp wq
        have h1 :
            4 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 *
                ((cn : ℚ) / (cd : ℚ)) =
              ((4 * (8 * j + a) ^ 2 * cn : ℕ) : ℚ) /
                (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 * (cd : ℚ)) := by
          dsimp only [d8]
          field_simp [hn1_pos.ne', hd8_pos.ne', hcd_pos.ne']
          push_cast; ring
        have h2 :
            (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 =
              (((ρ * (n + 1) - 2 * k) ^ 2 * d8 ^ 2 * cd : ℕ) : ℚ) /
                (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 * (cd : ℚ)) := by
          push_cast; field_simp [hn1_pos.ne', hd8_pos.ne', hcd_pos.ne']
        change 4 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 *
            ((cn : ℚ) / (cd : ℚ)) ≤
            (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 ↔ _
        rw [h1, h2, div_le_div_iff_of_pos_right hden_prod_pos]
        exact Nat.cast_le

/-- Pure-`ℕ` evaluator for `RppAllOKW ρmin n j s a M (wp / wq)`. -/
def rppAllOKWNatRatio (ρmin n j s a M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if 8 * n1 ≤ 8 * j + a + 16 then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    decide (0 < M) &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := ρmin + i
      (List.range (n - j - 2 + ρ)).all fun k0 =>
        withinRppWNat n j a (1 + k0) ρ M wp wq) &&
    withinRppWNat n j a (n - s) (j - s + 1) M wp wq &&
    (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2))

/-- Rational-argument wrapper around `rppAllOKWNatRatio`. -/
def rppAllOKWNat (ρmin n j s a M : ℕ) (W_hi : ℚ) : Bool :=
  if W_hi ≤ 0 then false
  else rppAllOKWNatRatio ρmin n j s a M W_hi.num.natAbs W_hi.den

def rppMinRhoHintW (ρmin n j s a M wp wq : ℕ) : Bool :=
  if ρmin ≤ j - s + 1 then
    let kmax0 := n - j - 2 + ρmin
    (List.range kmax0).all fun k0 => withinRppWNat n j a (kmax0 - k0) ρmin M wp wq
  else true

/-- Fast-fail pure-`ℕ` evaluator for `¬ RppAllOKW`. -/
def rppAllOKWNatMaxCheck (ρmin n j s a M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if 8 * n1 ≤ 8 * j + a + 16 then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    decide (0 < M) &&
    (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2)) &&
    withinRppWNat n j a (n - s) (j - s + 1) M wp wq &&
    rppMinRhoHintW ρmin n j s a M wp wq &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := j - s + 1 - i
      let kmax := n - j - 2 + ρ
      (List.range kmax).all fun k0 =>
        withinRppWNat n j a (kmax - k0) ρ M wp wq)

theorem rppAllOKW_iff_rppAllOKWNatRatio (ρmin n j s a : ℕ) {M wp wq : ℕ}
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    RppAllOKW ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) ↔
      rppAllOKWNatRatio ρmin n j s a M wp wq = true := by
  unfold RppAllOKW rppAllOKWNatRatio
  dsimp only
  rw [den_gt_two_iff]
  split_ifs with hlt
  · constructor
    · intro ⟨_, hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : 8 * j + a + 16 < 8 * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hM, hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M ((wp : ℚ) / (wq : ℚ)) = true) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (ρmin + i)),
            withinRppWNat n j a (1 + k0) (ρmin + i) M wp wq = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_ascW, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_ascW]
      refine forall₂_congr fun k0 _ => ?_
      rw [withinRppWQ_eq_withinRppWNat hgt hM hwp hwq]
    have hedge :
        withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M
            ((wp : ℚ) / (wq : ℚ)) = true ↔
          withinRppWNat n j a (n - s) (j - s + 1) M wp wq = true := by
      rw [withinRppWQ_eq_withinRppWNat hgt hM hwp hwq]
    have hcol :
        (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2) := by
      rw [coloop_iff_natW hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol, and_assoc]

theorem rppAllOKW_iff_rppAllOKWNat (ρmin n j s a : ℕ) {M : ℕ} {W_hi : ℚ}
    (hM : 0 < M) (hW : 0 < W_hi) :
    RppAllOKW ρmin n j s a M W_hi ↔ rppAllOKWNat ρmin n j s a M W_hi = true := by
  have hwp : 0 < W_hi.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hW).ne'
  have hnum_eq : (W_hi.num.natAbs : ℤ) = W_hi.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hW).le
  have hW_eq : ((W_hi.num.natAbs : ℚ) / (W_hi.den : ℚ)) = W_hi := by
    have hnum : (W_hi.num.natAbs : ℚ) = (W_hi.num : ℚ) := by
      have : ((W_hi.num.natAbs : ℤ) : ℚ) = (W_hi.num : ℚ) := by exact_mod_cast hnum_eq
      simpa using this
    rw [hnum, Rat.num_div_den]
  unfold rppAllOKWNat
  simp only [not_le.mpr hW, ↓reduceIte]
  conv_lhs => rw [← hW_eq]
  exact rppAllOKW_iff_rppAllOKWNatRatio ρmin n j s a hM hwp W_hi.den_pos

theorem rppAllOKW_iff_rppAllOKWNatMaxCheck (ρmin n j s a : ℕ) {M wp wq : ℕ}
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    RppAllOKW ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) ↔
      rppAllOKWNatMaxCheck ρmin n j s a M wp wq = true := by
  unfold RppAllOKW rppAllOKWNatMaxCheck
  dsimp only
  rw [den_gt_two_iff]
  split_ifs with hlt
  · constructor
    · intro ⟨_, hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : 8 * j + a + 16 < 8 * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hM, hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M ((wp : ℚ) / (wq : ℚ)) = true) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (j - s + 1 - i)),
            withinRppWNat n j a (n - j - 2 + (j - s + 1 - i) - k0) (j - s + 1 - i) M wp wq = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_descW, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_descW]
      refine forall₂_congr fun k0 _ => ?_
      rw [withinRppWQ_eq_withinRppWNat hgt hM hwp hwq]
    have hedge :
        withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M
            ((wp : ℚ) / (wq : ℚ)) = true ↔
          withinRppWNat n j a (n - s) (j - s + 1) M wp wq = true := by
      rw [withinRppWQ_eq_withinRppWNat hgt hM hwp hwq]
    have hcol :
        (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2) := by
      rw [coloop_iff_natW hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol]
    constructor
    · rintro ⟨hL, hE, hC⟩
      refine ⟨⟨⟨hC, hE⟩, ?_⟩, hL⟩
      unfold rppMinRhoHintW
      split_ifs with hρmin
      · rw [List.all_eq_true]
        intro k0 hk0
        have hi_mem : j - s + 1 - ρmin ∈ List.range (j - s + 2 - ρmin) := by
          rw [List.mem_range]; omega
        have hsub : j - s + 1 - (j - s + 1 - ρmin) = ρmin := by omega
        have hL' := hL (j - s + 1 - ρmin) hi_mem k0 (by rwa [hsub])
        simpa only [hsub] using hL'
      · rfl
    · rintro ⟨⟨⟨hC, hE⟩, _⟩, hL⟩
      exact ⟨hL, hE, hC⟩

/-- `(s, a)`-compressed pure-`ℕ` checker for `RppAllOKW` pass lists at `W_hi = wp / wq`. -/
def rppPassTableFastW (ρmin M wp wq : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKWNatRatio ρmin n j s a M wp wq &&
      rppPassTableFastW ρmin M wp wq (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let n1 := n + 1
      let d8 := 8 * n1 - (8 * j + a)
      withinRppWNat n j a (n - s) (j - s + 1) M wp wq &&
      (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2)) &&
      rppPassTableFastW ρmin M wp wq (some (pn, pj, ps, pa)) rest
    else
      rppAllOKWNatRatio ρmin n j s a M wp wq &&
        rppPassTableFastW ρmin M wp wq (some (n, j, s, a)) rest

private theorem rppPassTableFastW_sound_aux (ρmin M wp wq : ℕ)
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOKW ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M ((wp : ℚ) / (wq : ℚ))) →
      rppPassTableFastW ρmin M wp wq prev l = true →
      ∀ e ∈ l, RppAllOKW ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M ((wp : ℚ) / (wq : ℚ)) := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ _ e he
    cases he
  | cons hd tl ih =>
    rcases hd with ⟨n, j, s, a⟩
    intro hprev hfast e he
    rcases prev with _ | ⟨pn, pj, ps, pa⟩
    · simp only [rppPassTableFastW, Bool.and_eq_true] at hfast
      have hhd : RppAllOKW ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) :=
        (rppAllOKW_iff_rppAllOKWNatRatio ρmin n j s a hM hwp hwq).mpr hfast.1
      have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hhd
      · exact htl e hmem
    · dsimp only [rppPassTableFastW] at hfast
      split_ifs at hfast with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hfast
        rcases hcond with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        have hprev_ok := hprev (n, j, ps, pa) rfl
        have hgt : 8 * j + a + 16 < 8 * (n + 1) := by
          have hden_pa : 8 * j + pa + 16 < 8 * (n + 1) := (den_gt_two_iff n j pa).mp hprev_ok.2.1
          omega
        have hedge :
            withinRppWQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M
              ((wp : ℚ) / (wq : ℚ)) = true := by
          rw [withinRppWQ_eq_withinRppWNat hgt hM hwp hwq]
          exact hfast.1.1
        have hcol : 1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 := by
          intro hs
          rw [coloop_iff_natW hgt]
          have h1 := hfast.1.2
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          rcases h1 with rfl | hle
          · omega
          · exact hle
        have hhd := rppAllOKW_mono_s_a hprev_ok hps hpa hedge hcol
        have htl := ih (some (n, j, ps, pa)) hprev hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem
      · simp only [Bool.and_eq_true] at hfast
        have hhd : RppAllOKW ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) :=
          (rppAllOKW_iff_rppAllOKWNatRatio ρmin n j s a hM hwp hwq).mpr hfast.1
        have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem

theorem rppPassTableFastW_sound (ρmin M wp wq : ℕ)
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFastW ρmin M wp wq none l = true) :
    ∀ e ∈ l, RppAllOKW ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M ((wp : ℚ) / (wq : ℚ)) :=
  rppPassTableFastW_sound_aux ρmin M wp wq hM hwp hwq none l (fun _ hp => by cases hp) h

theorem rppAllOKW_max_sound (ρmin M wp wq : ℕ)
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : l.all (fun e =>
      e.2.2.2 == 24 || !rppAllOKWNatMaxCheck ρmin e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) M wp wq) = true) :
    ∀ e ∈ l,
      e.2.2.2 = 24 ∨ ¬ RppAllOKW ρmin e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) M ((wp : ℚ) / (wq : ℚ)) := by
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
  rcases h1 with h24 | hfalse
  · exact Or.inl h24
  · right
    rw [rppAllOKW_iff_rppAllOKWNatMaxCheck _ _ _ _ _ hM hwp hwq]
    simp [hfalse]

theorem rppAllOKW_none_sound (ρmin M wp wq : ℕ)
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (l : List (ℕ × ℕ × ℕ))
    (h : l.all (fun e => !rppAllOKWNatMaxCheck ρmin e.1 e.2.1 e.2.2 0 M wp wq) = true) :
    ∀ e ∈ l, ¬ RppAllOKW ρmin e.1 e.2.1 e.2.2 0 M ((wp : ℚ) / (wq : ℚ)) := by
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  simp only [Bool.not_eq_true'] at h1
  rw [rppAllOKW_iff_rppAllOKWNatMaxCheck _ _ _ _ _ hM hwp hwq]
  simp [h1]

/-- Fast certification of a slice `slice` at `W_hi` from already-certified `(W_max, rows)` tables
via `rppAllOKW_mono_W_hi`. -/
def checkSliceFromCert (W_hi : ℚ) (slice : List (ℕ × ℕ × ℕ × ℕ))
    (certs : List (ℚ × List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  let active := certs.filter (fun p => decide (W_hi ≤ p.1))
  slice.all fun e => active.any fun p => p.2.contains e

theorem checkSliceFromCert_sound {ρmin M : ℕ} {W_hi : ℚ} (hW : 0 < W_hi)
    {slice : List (ℕ × ℕ × ℕ × ℕ)} {certs : List (ℚ × List (ℕ × ℕ × ℕ × ℕ))}
    (hcerts : ∀ p ∈ certs, ∀ e ∈ p.2, RppAllOKW ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M p.1)
    (hchk : checkSliceFromCert W_hi slice certs = true) :
    ∀ e ∈ slice, RppAllOKW ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M W_hi := by
  unfold checkSliceFromCert at hchk
  dsimp only at hchk
  rw [List.all_eq_true] at hchk
  intro e he
  have hany := hchk e he
  rw [List.any_eq_true] at hany
  rcases hany with ⟨p, hp_act, hp_mem⟩
  rw [List.mem_filter, decide_eq_true_eq] at hp_act
  have he_in : e ∈ p.2 := by simpa [List.contains_iff_mem] using hp_mem
  exact rppAllOKW_mono_W_hi hW hp_act.2 (hcerts p hp_act.1 e he_in)

end FastKernelDecisionW

/-! ## §5  General Shift Denominator (`Q ≥ 1`, `σ = a / Q`) Extension -/

section GeneralShiftQ

/-- Exact rational sliced Lemma R++ budget test for `(n, j, s)` at `σ = a / Q`, resolution `M`,
non-coloop rank threshold `ρmin`, and total-weight upper bound `W_hi`. -/
def RppAllOKWQ (Q ρmin n j s a M : ℕ) (W_hi : ℚ) : Prop :=
  0 < M ∧
  2 < Staged.denQ Q n j a ∧
  (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
      withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) k ρ M W_hi = true) ∧
  withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) (n - s) (j - s + 1) M W_hi = true ∧
  (1 ≤ s → 2 * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2)

instance (Q ρmin n j s a M : ℕ) (W_hi : ℚ) : Decidable (RppAllOKWQ Q ρmin n j s a M W_hi) := by
  unfold RppAllOKWQ; infer_instance

private theorem denQ_and_RqQ_mono_a {Q n j a₁ a₂ : ℕ} (ha : a₂ ≤ a₁)
    (hden₁ : 2 < Staged.denQ Q n j a₁) :
    2 < Staged.denQ Q n j a₂ ∧ 0 ≤ Staged.RqQ Q n j a₂ ∧
      Staged.RqQ Q n j a₂ ≤ Staged.RqQ Q n j a₁ := by
  have haq : (a₂ : ℚ) / (Q : ℚ) ≤ (a₁ : ℚ) / (Q : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (Nat.cast_nonneg Q)
  have hden_le : Staged.denQ Q n j a₁ ≤ Staged.denQ Q n j a₂ := by
    unfold Staged.denQ
    linarith
  have hden₂ : 2 < Staged.denQ Q n j a₂ := lt_of_lt_of_le hden₁ hden_le
  have hpos₁ : 0 < Staged.denQ Q n j a₁ := by linarith
  have hdelta_le : Staged.deltaqQ Q n j a₂ ≤ Staged.deltaqQ Q n j a₁ := by
    unfold Staged.deltaqQ
    exact one_div_le_one_div_of_le hpos₁ hden_le
  have hRq_le : Staged.RqQ Q n j a₂ ≤ Staged.RqQ Q n j a₁ := by
    unfold Staged.RqQ
    linarith
  exact ⟨hden₂, Staged.RqQ_nonneg hden₂, hRq_le⟩

theorem rppAllOKWQ_mono_W_hi {Q ρmin n j s a M : ℕ} {W₁ W₂ : ℚ}
    (hW1 : 0 < W₁) (hW12 : W₁ ≤ W₂) (hok : RppAllOKWQ Q ρmin n j s a M W₂) :
    RppAllOKWQ Q ρmin n j s a M W₁ := by
  rcases hok with ⟨hM, hden, hinter, hedge, hcol⟩
  refine ⟨hM, hden, ?_, withinRppWQ_mono_W_hi hM hW1 hW12 hedge, hcol⟩
  intro ρ hρ k hk
  exact withinRppWQ_mono_W_hi hM hW1 hW12 (hinter ρ hρ k hk)

theorem rppAllOKWQ_mono_s_a {Q ρmin n j s₁ s₂ a₁ a₂ M : ℕ} {W_hi : ℚ}
    (hok : RppAllOKWQ Q ρmin n j s₁ a₁ M W_hi) (hs : s₁ ≤ s₂) (ha : a₂ ≤ a₁)
    (hedge : withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a₂) (n - s₂) (j - s₂ + 1) M W_hi = true)
    (hcol : 1 ≤ s₂ → 2 * (Staged.RqQ Q n j a₂) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) :
    RppAllOKWQ Q ρmin n j s₂ a₂ M W_hi := by
  rcases hok with ⟨hM, hden₁, hinter, _, _⟩
  rcases denQ_and_RqQ_mono_a ha hden₁ with ⟨hden₂, hR2_0, hR_le⟩
  refine ⟨hM, hden₂, ?_, hedge, hcol⟩
  intro ρ hρ k hk
  rw [Finset.mem_Icc] at hρ
  have hρ_sub : ρ ∈ Finset.Icc ρmin (j - s₁ + 1) :=
    Finset.mem_Icc.mpr ⟨hρ.1, hρ.2.trans (by omega)⟩
  exact withinRppWQ_mono_R hR2_0 hR_le (hinter ρ hρ_sub k hk)

theorem flagMargin_indep_polytope_of_rppAllOKWQ {Q n j ρmin a M : ℕ} {W_hi : ℚ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hW_hi : ∑ i : Fin n, rppW (u i) ≤ (W_hi : ℝ))
    (hok : RppAllOKWQ Q ρmin n j (coloopSet V).card a M W_hi) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Staged.RqQ Q n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i := by
  intro q hq L S g R_δ
  rcases hok with ⟨hM, hden, hinter, hedge, _⟩
  have hRq_nonneg_q : 0 ≤ Staged.RqQ Q n j a := Staged.RqQ_nonneg hden
  have hRq_nonneg : 0 ≤ R_δ := by
    dsimp only [R_δ]
    exact_mod_cast hRq_nonneg_q
  have hg_nonneg : 0 ≤ g := by
    dsimp only [g, Budget.gq]
    positivity
  have hmu0 : M_scale • u ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 ⟨0, hn⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    rcases hi0 with hM0 | hu0
    · exact hM_scale.ne' hM0
    · exact (hu ⟨0, hn⟩).1.ne' hu0
  have hL_dim : Module.finrank ℝ L ≤ j :=
    finrank_inf_wOrthogonal_le q hq V hvV hmu0 hV_dim
  have hj_le_n : j + 2 ≤ n := by
    unfold Staged.denQ at hden
    have ha0 : (0 : ℚ) ≤ (a : ℚ) / (Q : ℚ) := by positivity
    have hqn : ((j + 1 : ℕ) : ℚ) < (n : ℚ) := by push_cast; linarith
    have hjn : j + 1 < n := Nat.cast_lt.mp hqn
    omega
  refine indep_polytope_le_convex_bases V (flagMargin q hq L S g R_δ)
    (fun k => flagMargin_nonneg q hq L S hg_nonneg hRq_nonneg k) ?_
  intro E
  set F : Finset (Fin n) := E \ S
  set ρ : ℕ := matroidRank V F
  have hFE : F ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hrank_E : matroidRank V E = (E ∩ S).card + ρ := matroidRank_union_coloops V E
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by
    dsimp only [S] at *
    rw [hV_dim] at hcr
    omega
  have hρ_le : ρ ≤ j - S.card + 1 := by
    rw [← hcompl_rk]
    exact matroidRank_mono V hFE
  by_cases hFne : F.Nonempty
  · have hF_pos : 1 ≤ F.card := hFne.card_pos
    have hw_F : withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) F.card ρ M W_hi = true := by
      rcases lt_or_eq_of_le hρ_le with hlt | heq
      · have ht7 := subspace_proper_flat_card_le V hV_dim rfl hsj hFE rfl hlt
        exact hinter ρ (Finset.mem_Icc.mpr ⟨hmin_rk F hFE hFne, hlt.le⟩)
          F.card (Finset.mem_Icc.mpr ⟨hF_pos, ht7.2⟩)
      · have hcard_le : F.card ≤ n - S.card := by
          calc
            F.card ≤ Sᶜ.card := Finset.card_le_card hFE
            _ = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
        · rw [heq, hcard_eq]
          exact hedge
        · have hcard_sub : F.card ≤ n - j - 2 + ρ := by
            rw [heq]
            omega
          exact hinter ρ (Finset.mem_Icc.mpr ⟨hmin_rk F hFE hFne, heq.le⟩)
            F.card (Finset.mem_Icc.mpr ⟨hF_pos, hcard_sub⟩)
    have hsum_le := margin_with_coloops_sum_le_of_withinRppWQ hM u hu hM_scale V hvV hL_dim S E
      (le_of_eq rfl) hW_hi hRq_nonneg_q hw_F
    have hsum_le' :
        ∑ k ∈ E, flagMargin q hq L S g R_δ k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := hsum_le
    rwa [← hrank_E] at hsum_le'
  · have hF_empty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
    have hES_eq : E ∩ S = E := by
      ext k
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hkE
      by_contra hkS
      have hkF : k ∈ F := Finset.mem_sdiff.mpr ⟨hkE, hkS⟩
      rw [hF_empty] at hkF
      exact Finset.notMem_empty k hkF
    have hρ0 : ρ = 0 := by
      change matroidRank V F = 0
      rw [hF_empty]
      exact matroidRank_empty V
    have hcongr : ∀ k ∈ E, flagMargin q hq L S g R_δ k = 1 := by
      intro k hkE
      have hkS : k ∈ S := (Finset.mem_inter.mp (hES_eq.symm ▸ hkE)).2
      unfold flagMargin
      simp [hkS]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
      hrank_E, hES_eq, hρ0, add_zero]

private theorem denQ_gt_two_iff (Q n j a : ℕ) (hQ : 0 < Q) :
    2 < Staged.denQ Q n j a ↔ Q * j + a + 2 * Q < Q * (n + 1) := by
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  unfold Staged.denQ
  have h1 : (2 : ℚ) < (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / (Q : ℚ) ↔
      (2 : ℚ) * (Q : ℚ) < ((n : ℚ) + 1 - (j : ℚ)) * (Q : ℚ) - (a : ℚ) := by
    have hmul : ((n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / (Q : ℚ)) * (Q : ℚ) =
        ((n : ℚ) + 1 - (j : ℚ)) * (Q : ℚ) - (a : ℚ) := by
      field_simp [hQ_pos.ne']
    rw [← mul_lt_mul_iff_left₀ hQ_pos, hmul]
  rw [h1]
  have h2 : (2 : ℚ) * (Q : ℚ) < ((n : ℚ) + 1 - (j : ℚ)) * (Q : ℚ) - (a : ℚ) ↔
      ((Q * j + a + 2 * Q : ℕ) : ℚ) < ((Q * (n + 1) : ℕ) : ℚ) := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [h2, Nat.cast_lt]

private theorem denQ_eq_of_gt_twoW {Q n j a : ℕ} (hQ : 0 < Q) (h : Q * j + a + 2 * Q < Q * (n + 1)) :
    Staged.denQ Q n j a = ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) / (Q : ℚ) := by
  have hle : Q * j + a ≤ Q * (n + 1) := by omega
  unfold Staged.denQ
  rw [Nat.cast_sub hle]
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  field_simp [hQ_pos.ne']
  push_cast
  ring

private theorem RqQ_eq_of_gt_twoW {Q n j a : ℕ} (hQ : 0 < Q) (h : Q * j + a + 2 * Q < Q * (n + 1)) :
    Staged.RqQ Q n j a =
      ((Q * j + a : ℕ) : ℚ) /
        (((n + 1 : ℕ) : ℚ) * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ)) := by
  have hle : Q * j + a ≤ Q * (n + 1) := by omega
  have hdQ_pos : (0 : ℚ) < ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < Q * (n + 1) - (Q * j + a))
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  unfold Staged.RqQ Staged.deltaqQ Staged.gq
  rw [denQ_eq_of_gt_twoW hQ h]
  have hd_cast : ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) =
      (Q : ℚ) * ((n + 1 : ℕ) : ℚ) - ((Q * j + a : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  field_simp [hdQ_pos.ne', hn1_pos.ne']
  rw [hd_cast]
  push_cast
  ring

private theorem coloop_iff_natWQ {Q n j a : ℕ} (hQ : 0 < Q) (h : Q * j + a + 2 * Q < Q * (n + 1)) :
    2 * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 ↔
      8 * (Q * j + a) ^ 2 ≤ (n - 1) ^ 2 * (Q * (n + 1) - (Q * j + a)) ^ 2 := by
  have hQn_gt : 2 * Q < Q * (n + 1) := by omega
  have hn1 : 1 ≤ n := by nlinarith
  set dQ : ℕ := Q * (n + 1) - (Q * j + a)
  have hdQ_pos : (0 : ℚ) < (dQ : ℚ) := by exact_mod_cast (by omega : 0 < dQ)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hden_pos : (0 : ℚ) < 4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2 := by positivity
  have hhalf_sub : 1 / 2 - Budget.gq n = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
    unfold Budget.gq
    rw [Nat.cast_sub hn1]
    field_simp [hn1_pos.ne']
    push_cast
    ring
  rw [RqQ_eq_of_gt_twoW hQ h, hhalf_sub]
  change 2 * (((Q * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (dQ : ℚ))) ^ 2 ≤
      (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 ↔ _
  have h1 :
      2 * (((Q * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (dQ : ℚ))) ^ 2 =
        ((8 * (Q * j + a) ^ 2 : ℕ) : ℚ) / (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2) := by
    field_simp [hdQ_pos.ne', hn1_pos.ne']
    push_cast; ring
  have h2 :
      (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 =
        (((n - 1) ^ 2 * dQ ^ 2 : ℕ) : ℚ) / (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2) := by
    push_cast
    field_simp [hdQ_pos.ne', hn1_pos.ne']
    norm_num
  rw [h1, h2, div_le_div_iff_of_pos_right hden_pos]
  exact Nat.cast_le

/-- Pure-`ℕ` evaluator for `withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) k ρ M (wp / wq)`. -/
def withinRppWNatQ (Q n j a k ρ M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if ρ * n1 < 2 * k then false
  else
    let dQ := Q * n1 - (Q * j + a)
    let rNum := Q * j + a
    let lhsCoeff := 4 * rNum ^ 2
    let rhsBase := (ρ * n1 - 2 * k) ^ 2 * dQ ^ 2
    if lhsCoeff * (2 * k * min ρ j) ≤ rhsBase then true
    else if n ≤ k then false
    else
      natAllLt M fun m =>
        decide (lhsCoeff * phiCellWNum n j k ρ M m wp wq ≤
          rhsBase * phiCellWDen n j k ρ M m wp wq)

theorem withinRppWQ_eq_withinRppWNatQ {Q n j a : ℕ} (hQ : 0 < Q)
    (h : Q * j + a + 2 * Q < Q * (n + 1))
    {M wp wq : ℕ} (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) (k ρ : ℕ) :
    withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) k ρ M ((wp : ℚ) / (wq : ℚ)) =
      withinRppWNatQ Q n j a k ρ M wp wq := by
  apply Bool.eq_iff_iff.mpr
  unfold withinRppWQ withinRppWNatQ
  rw [decide_eq_true_eq]
  dsimp only
  set dQ : ℕ := Q * (n + 1) - (Q * j + a)
  have hdQ_pos : (0 : ℚ) < (dQ : ℚ) := by exact_mod_cast (by omega : 0 < dQ)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hcond1 :
      (2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ)) ↔ 2 * k ≤ ρ * (n + 1) := by
    unfold Budget.gq
    have h1 : 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ) = ((2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; ring
    have h2 : (ρ : ℚ) = ((ρ * (n + 1) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; field_simp [hn1_pos.ne']
    rw [h1, h2, div_le_div_iff_of_pos_right hn1_pos]
    exact Nat.cast_le
  by_cases hlt : ρ * (n + 1) < 2 * k
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, iff_false]
    intro ⟨h2k, _⟩
    have h2k' := hcond1.mp h2k
    omega
  · have hk_le : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt hlt
    have hcond1_true : 2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ) := hcond1.mpr hk_le
    simp only [hlt, ↓reduceIte, hcond1_true, true_and]
    have hsub : (ρ : ℚ) - 2 * Budget.gq n * (k : ℚ) =
        ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      unfold Budget.gq
      rw [Nat.cast_sub hk_le]
      field_simp [hn1_pos.ne']
      push_cast; ring
    have h1_old :
        4 * (Staged.RqQ Q n j a) ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) =
          ((4 * (Q * j + a) ^ 2 * (2 * k * min ρ j) : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2) := by
      rw [RqQ_eq_of_gt_twoW hQ h]
      dsimp only [dQ]
      field_simp [hn1_pos.ne', hdQ_pos.ne']
      push_cast; ring
    have h2_rhs :
        ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 =
          (((ρ * (n + 1) - 2 * k) ^ 2 * dQ ^ 2 : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2) := by
      rw [hsub]
      push_cast; field_simp [hn1_pos.ne', hdQ_pos.ne']
    have hden_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2 := by positivity
    by_cases hfast : 4 * (Q * j + a) ^ 2 * (2 * k * min ρ j) ≤ (ρ * (n + 1) - 2 * k) ^ 2 * dQ ^ 2
    · simp only [hfast, ↓reduceIte, iff_true]
      have hrad_le : rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
        unfold rppRadWQ
        exact min_le_left _ _
      have h4R2 : 0 ≤ 4 * (Staged.RqQ Q n j a) ^ 2 := by positivity
      have hfast_q :
          ((4 * (Q * j + a) ^ 2 * (2 * k * min ρ j) : ℕ) : ℚ) /
              (((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2) ≤
            (((ρ * (n + 1) - 2 * k) ^ 2 * dQ ^ 2 : ℕ) : ℚ) /
              (((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hfast) hden_pos.le
      calc
        4 * (Staged.RqQ Q n j a) ^ 2 * rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ))
            ≤ 4 * (Staged.RqQ Q n j a) ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) :=
              mul_le_mul_of_nonneg_left hrad_le h4R2
        _ ≤ ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 := by
              rw [h1_old, h2_rhs]; exact hfast_q
    · have hnot_old :
          ¬ (4 * (Staged.RqQ Q n j a) ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) ≤
              ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2) := by
        rw [h1_old, h2_rhs, div_le_div_iff_of_pos_right hden_pos]
        intro hle_q
        exact hfast (Nat.cast_le.mp hle_q)
      by_cases hnk : n ≤ k
      · simp only [hfast, hnk, ↓reduceIte, Bool.false_eq_true, iff_false]
        have hrad_eq : rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) = 2 * (k : ℚ) * (min ρ j : ℚ) := by
          unfold rppRadWQ phiUpWQ
          simp [hnk]
        rwa [hrad_eq]
      · have hkn : k < n := Nat.lt_of_not_le hnk
        simp only [hfast, hnk, ↓reduceIte, natAllLt_eq_true, decide_eq_true_eq]
        have h4R2_pos : 0 < 4 * (Staged.RqQ Q n j a) ^ 2 := by
          by_contra hle0
          have h0 : 4 * (Staged.RqQ Q n j a) ^ 2 = 0 :=
            le_antisymm (le_of_not_gt hle0) (by positivity)
          exact hnot_old (by rw [h0, zero_mul]; exact sq_nonneg _)
        set B : ℚ := ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 / (4 * (Staged.RqQ Q n j a) ^ 2)
        have hB_nonneg : 0 ≤ B := div_nonneg (sq_nonneg _) h4R2_pos.le
        have hrad_iff_phi :
            4 * (Staged.RqQ Q n j a) ^ 2 * rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤
                ((ρ : ℚ) - 2 * Budget.gq n * (k : ℚ)) ^ 2 ↔
              phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ B := by
          rw [← le_div_iff₀' h4R2_pos]
          change rppRadWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ B ↔ _
          unfold rppRadWQ
          constructor
          · intro hmin
            rcases min_choice (2 * (k : ℚ) * (min ρ j : ℚ))
                (phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ))) with hL | hR
            · rw [hL] at hmin
              exfalso
              exact hnot_old ((le_div_iff₀' h4R2_pos).mp hmin)
            · rwa [← hR]
          · intro hphi
            exact (min_le_right _ _).trans hphi
        have hphi_iff_all :
            phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ B ↔
              ∀ m < M,
                max (0 : ℚ) (phiCellWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) m) ≤ B := by
          unfold phiUpWQ
          simp only [hnk, ↓reduceIte]
          constructor
          · intro hup m hm
            refine max_le hB_nonneg ?_
            exact (mem_le_foldl_maxW _ _ 0 (List.mem_range.mpr hm)).trans hup
          · intro hall
            refine foldl_max_le_of_allW _ _ 0 B hB_nonneg fun m hm => ?_
            exact (le_max_right (0 : ℚ) _).trans (hall m (List.mem_range.mp hm))
        rw [hrad_iff_phi, hphi_iff_all]
        refine forall₂_congr fun m hm => ?_
        have hm_eq := max_zero_phiCellWQ_eq (j := j) (ρ := ρ) hkn hM hm hwp hwq
        have hcd_pos : (0 : ℚ) < ((phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) :=
          Nat.cast_pos.mpr hm_eq.1
        have hden_prod_pos :
            (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2 *
              ((phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) := by positivity
        rw [hm_eq.2]
        dsimp only [B]
        rw [le_div_iff₀' h4R2_pos, RqQ_eq_of_gt_twoW hQ h, hsub]
        set cn := phiCellWNum n j k ρ M m wp wq
        set cd := phiCellWDen n j k ρ M m wp wq
        have h1 :
            4 * (((Q * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (dQ : ℚ))) ^ 2 *
                ((cn : ℚ) / (cd : ℚ)) =
              ((4 * (Q * j + a) ^ 2 * cn : ℕ) : ℚ) /
                (((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2 * (cd : ℚ)) := by
          dsimp only [dQ]
          field_simp [hn1_pos.ne', hdQ_pos.ne', hcd_pos.ne']
          push_cast; ring
        have h2 :
            (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 =
              (((ρ * (n + 1) - 2 * k) ^ 2 * dQ ^ 2 * cd : ℕ) : ℚ) /
                (((n + 1 : ℕ) : ℚ) ^ 2 * (dQ : ℚ) ^ 2 * (cd : ℚ)) := by
          push_cast; field_simp [hn1_pos.ne', hdQ_pos.ne', hcd_pos.ne']
        change 4 * (((Q * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (dQ : ℚ))) ^ 2 *
            ((cn : ℚ) / (cd : ℚ)) ≤
            (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 ↔ _
        rw [h1, h2, div_le_div_iff_of_pos_right hden_prod_pos]
        exact Nat.cast_le

/-- Pure-`ℕ` evaluator for `RppAllOKWQ Q ρmin n j s a M (wp / wq)`. -/
def rppAllOKWNatRatioQ (Q ρmin n j s a M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if Q * n1 ≤ Q * j + a + 2 * Q then false
  else
    let dQ := Q * n1 - (Q * j + a)
    decide (0 < M) &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := ρmin + i
      (List.range (n - j - 2 + ρ)).all fun k0 =>
        withinRppWNatQ Q n j a (1 + k0) ρ M wp wq) &&
    withinRppWNatQ Q n j a (n - s) (j - s + 1) M wp wq &&
    (s == 0 || decide (8 * (Q * j + a) ^ 2 ≤ (n - 1) ^ 2 * dQ ^ 2))

theorem rppAllOKWQ_iff_rppAllOKWNatRatioQ (Q ρmin n j s a : ℕ) {M wp wq : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    RppAllOKWQ Q ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) ↔
      rppAllOKWNatRatioQ Q ρmin n j s a M wp wq = true := by
  unfold RppAllOKWQ rppAllOKWNatRatioQ
  dsimp only
  rw [denQ_gt_two_iff Q n j a hQ]
  split_ifs with hlt
  · constructor
    · intro ⟨_, hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hM, hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) k ρ M ((wp : ℚ) / (wq : ℚ)) = true) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (ρmin + i)),
            withinRppWNatQ Q n j a (1 + k0) (ρmin + i) M wp wq = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_ascW, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_ascW]
      refine forall₂_congr fun k0 _ => ?_
      rw [withinRppWQ_eq_withinRppWNatQ hQ hgt hM hwp hwq]
    have hedge :
        withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) (n - s) (j - s + 1) M
            ((wp : ℚ) / (wq : ℚ)) = true ↔
          withinRppWNatQ Q n j a (n - s) (j - s + 1) M wp wq = true := by
      rw [withinRppWQ_eq_withinRppWNatQ hQ hgt hM hwp hwq]
    have hcol :
        (1 ≤ s → 2 * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (Q * j + a) ^ 2 ≤ (n - 1) ^ 2 * (Q * (n + 1) - (Q * j + a)) ^ 2) := by
      rw [coloop_iff_natWQ hQ hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol, and_assoc]

/-- `(s, a)`-compressed pure-`ℕ` checker for `RppAllOKWQ Q` pass lists at `W_hi = wp / wq`. -/
def rppPassTableFastWQ (Q ρmin M wp wq : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKWNatRatioQ Q ρmin n j s a M wp wq &&
      rppPassTableFastWQ Q ρmin M wp wq (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let n1 := n + 1
      let dQ := Q * n1 - (Q * j + a)
      withinRppWNatQ Q n j a (n - s) (j - s + 1) M wp wq &&
      (s == 0 || decide (8 * (Q * j + a) ^ 2 ≤ (n - 1) ^ 2 * dQ ^ 2)) &&
      rppPassTableFastWQ Q ρmin M wp wq (some (pn, pj, ps, pa)) rest
    else
      rppAllOKWNatRatioQ Q ρmin n j s a M wp wq &&
        rppPassTableFastWQ Q ρmin M wp wq (some (n, j, s, a)) rest

private theorem rppPassTableFastWQ_sound_aux (Q ρmin M wp wq : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOKWQ Q ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M ((wp : ℚ) / (wq : ℚ))) →
      rppPassTableFastWQ Q ρmin M wp wq prev l = true →
      ∀ e ∈ l, RppAllOKWQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M ((wp : ℚ) / (wq : ℚ)) := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ _ e he
    cases he
  | cons hd tl ih =>
    rcases hd with ⟨n, j, s, a⟩
    intro hprev hfast e he
    rcases prev with _ | ⟨pn, pj, ps, pa⟩
    · simp only [rppPassTableFastWQ, Bool.and_eq_true] at hfast
      have hhd : RppAllOKWQ Q ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) :=
        (rppAllOKWQ_iff_rppAllOKWNatRatioQ Q ρmin n j s a hQ hM hwp hwq).mpr hfast.1
      have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hhd
      · exact htl e hmem
    · dsimp only [rppPassTableFastWQ] at hfast
      split_ifs at hfast with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hfast
        rcases hcond with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        have hprev_ok := hprev (n, j, ps, pa) rfl
        have hgt : Q * j + a + 2 * Q < Q * (n + 1) := by
          have hden_pa : Q * j + pa + 2 * Q < Q * (n + 1) :=
            (denQ_gt_two_iff Q n j pa hQ).mp hprev_ok.2.1
          omega
        have hedge :
            withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) (n - s) (j - s + 1) M
              ((wp : ℚ) / (wq : ℚ)) = true := by
          rw [withinRppWQ_eq_withinRppWNatQ hQ hgt hM hwp hwq]
          exact hfast.1.1
        have hcol : 1 ≤ s → 2 * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 := by
          intro hs
          rw [coloop_iff_natWQ hQ hgt]
          have h1 := hfast.1.2
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          rcases h1 with rfl | hle
          · omega
          · exact hle
        have hhd := rppAllOKWQ_mono_s_a hprev_ok hps hpa hedge hcol
        have htl := ih (some (n, j, ps, pa)) hprev hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem
      · simp only [Bool.and_eq_true] at hfast
        have hhd : RppAllOKWQ Q ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) :=
          (rppAllOKWQ_iff_rppAllOKWNatRatioQ Q ρmin n j s a hQ hM hwp hwq).mpr hfast.1
        have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem

theorem rppPassTableFastWQ_sound (Q ρmin M wp wq : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFastWQ Q ρmin M wp wq none l = true) :
    ∀ e ∈ l, RppAllOKWQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M ((wp : ℚ) / (wq : ℚ)) :=
  rppPassTableFastWQ_sound_aux Q ρmin M wp wq hQ hM hwp hwq none l (fun _ hp => by cases hp) h

theorem checkSliceFromCert_soundQ {Q ρmin M : ℕ} {W_hi : ℚ} (hW : 0 < W_hi)
    {slice : List (ℕ × ℕ × ℕ × ℕ)} {certs : List (ℚ × List (ℕ × ℕ × ℕ × ℕ))}
    (hcerts : ∀ p ∈ certs, ∀ e ∈ p.2, RppAllOKWQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M p.1)
    (hchk : checkSliceFromCert W_hi slice certs = true) :
    ∀ e ∈ slice, RppAllOKWQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M W_hi := by
  unfold checkSliceFromCert at hchk
  dsimp only at hchk
  rw [List.all_eq_true] at hchk
  intro e he
  have hany := hchk e he
  rw [List.any_eq_true] at hany
  rcases hany with ⟨p, hp_act, hp_mem⟩
  rw [List.mem_filter, decide_eq_true_eq] at hp_act
  have he_in : e ∈ p.2 := by simpa [List.contains_iff_mem] using hp_mem
  exact rppAllOKWQ_mono_W_hi hW hp_act.2 (hcerts p hp_act.1 e he_in)

/-! ## §5  Dyadic Coarse-to-Fine Kernel Checker (`M ≤ 65536`) -/

section DyadicFastQ

/-- Coarse block rational upper bound on `[lo / M, hi / M]` for sliced Lemma R++ `Φ`. -/
def phiBlockWQ (n j k ρ M : ℕ) (W_hi : ℚ) (lo hi : ℕ) : ℚ :=
  let a : ℚ := (lo : ℚ) / (M : ℚ)
  let b : ℚ := (hi : ℚ) / (M : ℚ)
  if (k : ℚ) * a ^ 2 > W_hi * speedWeightQ a then 0
  else (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGWQ n k W_hi a) (j : ℚ)

/-- Pure-`ℕ` numerator for `max 0 (phiBlockWQ n j k ρ M (wp / wq) lo hi)`. -/
def phiBlockWNum (n j k ρ M lo hi wp wq : ℕ) : ℕ :=
  let swA := swN M lo
  if wp * swA < wq * k * lo ^ 2 then 0
  else if ρ = 0 then 0
  else if ρ ≤ j then
    let denG := 2 * k * lo ^ 2 + (n - k) * swA
    let gN := if 2 * wp * swA ≤ wq * denG then wq * k * lo ^ 2 else 2 * k * lo ^ 2
    let gD := if 2 * wp * swA ≤ wq * denG then wp * swA else denG
    k * swN M hi * (ρ * gD - gN)
  else
    k * swN M hi * j

/-- Pure-`ℕ` denominator for `max 0 (phiBlockWQ n j k ρ M (wp / wq) lo hi)`. -/
def phiBlockWDen (n j k ρ M lo wp wq : ℕ) : ℕ :=
  let swA := swN M lo
  if wp * swA < wq * k * lo ^ 2 then 1
  else if ρ = 0 then 1
  else if ρ ≤ j then
    let denG := 2 * k * lo ^ 2 + (n - k) * swA
    let gD := if 2 * wp * swA ≤ wq * denG then wp * swA else denG
    M ^ 2 * gD
  else
    M ^ 2

private theorem speedWeightQ_mono_on_Icc {a b : ℚ} (hb1 : b ≤ 1) (hab : a ≤ b) :
    speedWeightQ a ≤ speedWeightQ b := by
  unfold speedWeightQ
  have h1 : 0 ≤ b - a := by linarith
  have h2 : 0 ≤ 2 - a - b := by linarith
  have hprod : 0 ≤ (b - a) * (2 - a - b) := mul_nonneg h1 h2
  linarith

private theorem phiCellWQ_le_phiBlockWQ {n j k ρ M lo hi m : ℕ} {W_hi : ℚ}
    (hkn : k < n) (hM : 0 < M) (hlo_m : lo ≤ m) (hm_hi : m + 1 ≤ hi) (hhi_M : hi ≤ M) :
    max (0 : ℚ) (phiCellWQ n j k ρ M W_hi m) ≤
      max (0 : ℚ) (phiBlockWQ n j k ρ M W_hi lo hi) := by
  have hM_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set aLo : ℚ := (lo : ℚ) / (M : ℚ)
  set aM : ℚ := (m : ℚ) / (M : ℚ)
  set bM : ℚ := ((m : ℚ) + 1) / (M : ℚ)
  set bHi : ℚ := (hi : ℚ) / (M : ℚ)
  have haLo0 : (0 : ℝ) ≤ (aLo : ℝ) := by dsimp only [aLo]; positivity
  have haLo1 : (aLo : ℝ) ≤ 1 := by
    dsimp only [aLo]; push_cast; rw [div_le_one hM_r]; exact_mod_cast (by omega : lo ≤ M)
  have haM0 : (0 : ℝ) ≤ (aM : ℝ) := by dsimp only [aM]; positivity
  have haM1 : (aM : ℝ) ≤ 1 := by
    dsimp only [aM]; push_cast; rw [div_le_one hM_r]; exact_mod_cast (by omega : m ≤ M)
  have haLo_le_aM : (aLo : ℝ) ≤ (aM : ℝ) := by
    dsimp only [aLo, aM]; push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo_m) hM_r.le
  have hswLo_pos : (0 : ℚ) < speedWeightQ aLo := by
    have hlo_M : lo ≤ M := by omega
    rw [speedWeightQ_div_eqW hM hlo_M]
    exact div_pos (Nat.cast_pos.mpr (swN_posW hM hlo_M).1) (by positivity)
  have hswM_pos : (0 : ℚ) < speedWeightQ aM := by
    have hm_M : m ≤ M := by omega
    rw [speedWeightQ_div_eqW hM hm_M]
    exact div_pos (Nat.cast_pos.mpr (swN_posW hM hm_M).1) (by positivity)
  unfold phiCellWQ phiBlockWQ
  dsimp only
  change max (0 : ℚ) (if (k : ℚ) * aM ^ 2 > W_hi * speedWeightQ aM then 0
      else (k : ℚ) * speedWeightQ bM * min ((ρ : ℚ) - rppGWQ n k W_hi aM) (j : ℚ)) ≤
    max (0 : ℚ) (if (k : ℚ) * aLo ^ 2 > W_hi * speedWeightQ aLo then 0
      else (k : ℚ) * speedWeightQ bHi * min ((ρ : ℚ) - rppGWQ n k W_hi aLo) (j : ℚ))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact le_max_left _ _
  · exfalso
    -- Impossible: lo/M ≤ m/M implies w(lo/M) ≤ w(m/M), so k * aLo^2 / sw(aLo) ≤ k * aM^2 / sw(aM).
    have hw_mono := rppW_mono_on_Icc haLo0 haLo1 haM0 haM1 haLo_le_aM
    have hswLo_r : (0 : ℝ) < speedWeight (aLo : ℝ) := by
      rw [← speedWeightQ_cast_eq]; exact_mod_cast hswLo_pos
    have hswM_r : (0 : ℝ) < speedWeight (aM : ℝ) := by
      rw [← speedWeightQ_cast_eq]; exact_mod_cast hswM_pos
    have h2_r : (W_hi : ℝ) * speedWeight (aLo : ℝ) < (k : ℝ) * (aLo : ℝ) ^ 2 := by
      rw [← speedWeightQ_cast_eq]; exact_mod_cast h2
    have h1_r : (k : ℝ) * (aM : ℝ) ^ 2 ≤ (W_hi : ℝ) * speedWeight (aM : ℝ) := by
      rw [← speedWeightQ_cast_eq]; exact_mod_cast (le_of_not_gt h1)
    have hlt_w : (W_hi : ℝ) < (k : ℝ) * rppW (aLo : ℝ) := by
      unfold rppW
      rw [mul_div_assoc', lt_div_iff₀ hswLo_r]
      exact h2_r
    have hle_w : (k : ℝ) * rppW (aM : ℝ) ≤ (W_hi : ℝ) := by
      unfold rppW
      rw [mul_div_assoc', div_le_iff₀ hswM_r]
      exact h1_r
    have hkm : (k : ℝ) * rppW (aLo : ℝ) ≤ (k : ℝ) * rppW (aM : ℝ) :=
      mul_le_mul_of_nonneg_left hw_mono (Nat.cast_nonneg k)
    linarith
  · have hgw_r : rppGW n k (W_hi : ℝ) (aLo : ℝ) ≤ rppGW n k (W_hi : ℝ) (aM : ℝ) :=
      rppGW_mono_on_Icc hkn (W_hi : ℝ) haLo0 haLo1 haM0 haM1 haLo_le_aM
    have hgw_q : rppGWQ n k W_hi aLo ≤ rppGWQ n k W_hi aM := by
      have : ((rppGWQ n k W_hi aLo : ℚ) : ℝ) ≤ ((rppGWQ n k W_hi aM : ℚ) : ℝ) := by
        rw [rppGWQ_cast, rppGWQ_cast]; exact hgw_r
      exact_mod_cast this
    have hmin_le : min ((ρ : ℚ) - rppGWQ n k W_hi aM) (j : ℚ) ≤
        min ((ρ : ℚ) - rppGWQ n k W_hi aLo) (j : ℚ) :=
      min_le_min_right (j : ℚ) (by linarith)
    have hbHi1 : bHi ≤ 1 := by
      dsimp only [bHi]; rw [div_le_one hM_q]; exact_mod_cast hhi_M
    have hb_le : bM ≤ bHi := by
      dsimp only [bM, bHi]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm_hi) hM_q.le
    have hsw_le : speedWeightQ bM ≤ speedWeightQ bHi := speedWeightQ_mono_on_Icc hbHi1 hb_le
    have hswM_nn : (0 : ℚ) ≤ speedWeightQ bM := by
      have hm1_M : m + 1 ≤ M := by omega
      have hbM_eq : bM = ((m + 1 : ℕ) : ℚ) / (M : ℚ) := by dsimp only [bM]; push_cast; rfl
      rw [hbM_eq, speedWeightQ_div_eqW hM hm1_M]; positivity
    have hswHi_nn : (0 : ℚ) ≤ speedWeightQ bHi := hswM_nn.trans hsw_le
    rcases le_total (0 : ℚ) (min ((ρ : ℚ) - rppGWQ n k W_hi aM) (j : ℚ)) with hterm | hterm
    · apply max_le_max_left (0 : ℚ)
      calc
        (k : ℚ) * speedWeightQ bM * min ((ρ : ℚ) - rppGWQ n k W_hi aM) (j : ℚ)
            ≤ (k : ℚ) * speedWeightQ bHi * min ((ρ : ℚ) - rppGWQ n k W_hi aM) (j : ℚ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsw_le (Nat.cast_nonneg k)) hterm
        _ ≤ (k : ℚ) * speedWeightQ bHi * min ((ρ : ℚ) - rppGWQ n k W_hi aLo) (j : ℚ) :=
              mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (Nat.cast_nonneg k) hswHi_nn)
    · have hcell_le0 :
          (k : ℚ) * speedWeightQ bM * min ((ρ : ℚ) - rppGWQ n k W_hi aM) (j : ℚ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg k) hswM_nn) hterm
      rw [max_eq_left hcell_le0]
      exact le_max_left _ _

private theorem max_zero_phiBlockWQ_eq {n j k ρ M lo hi wp wq : ℕ}
    (hkn : k < n) (hM : 0 < M) (hlo_M : lo ≤ M) (hhi_M : hi ≤ M) (hwp : 0 < wp) (hwq : 0 < wq) :
    0 < phiBlockWDen n j k ρ M lo wp wq ∧
      max (0 : ℚ) (phiBlockWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) lo hi) =
        ((phiBlockWNum n j k ρ M lo hi wp wq : ℕ) : ℚ) /
          ((phiBlockWDen n j k ρ M lo wp wq : ℕ) : ℚ) := by
  set W_hi : ℚ := (wp : ℚ) / (wq : ℚ)
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hwp_pos : (0 : ℚ) < (wp : ℚ) := Nat.cast_pos.mpr hwp
  have hwq_pos : (0 : ℚ) < (wq : ℚ) := Nat.cast_pos.mpr hwq
  have hW_hi_pos : (0 : ℚ) < W_hi := div_pos hwp_pos hwq_pos
  have hswA := swN_posW hM hlo_M
  have hswA_pos : (0 : ℚ) < (swN M lo : ℚ) := Nat.cast_pos.mpr hswA.1
  have hgt_iff :
      ((k : ℚ) * ((lo : ℚ) / (M : ℚ)) ^ 2 > W_hi * speedWeightQ ((lo : ℚ) / (M : ℚ))) ↔
        wp * swN M lo < wq * k * lo ^ 2 := by
    rw [speedWeightQ_div_eqW hM hlo_M]
    have h1 : (k : ℚ) * ((lo : ℚ) / (M : ℚ)) ^ 2 =
        ((k * lo ^ 2 : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
      push_cast; field_simp [hM_pos.ne']
    have h2 : W_hi * (((swN M lo : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) =
        ((wp * swN M lo : ℕ) : ℚ) / (((wq * M ^ 2 : ℕ) : ℚ)) := by
      dsimp only [W_hi]; push_cast; field_simp [hwq_pos.ne', hM_pos.ne']
    have h1' : ((k * lo ^ 2 : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) =
        ((wq * k * lo ^ 2 : ℕ) : ℚ) / ((wq * M ^ 2 : ℕ) : ℚ) := by
      push_cast; field_simp [hwq_pos.ne', hM_pos.ne']
    have hden_pos : (0 : ℚ) < ((wq * M ^ 2 : ℕ) : ℚ) := by positivity
    change W_hi * (((swN M lo : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) <
        (k : ℚ) * ((lo : ℚ) / (M : ℚ)) ^ 2 ↔ _
    rw [h1, h1', h2, div_lt_div_iff_of_pos_right hden_pos]
    exact Nat.cast_lt
  by_cases himp : wp * swN M lo < wq * k * lo ^ 2
  · have himp' : (k : ℚ) * ((lo : ℚ) / (M : ℚ)) ^ 2 > W_hi * speedWeightQ ((lo : ℚ) / (M : ℚ)) :=
      hgt_iff.mpr himp
    simp only [phiBlockWNum, phiBlockWDen, phiBlockWQ, himp, himp', ↓reduceIte, Nat.zero_lt_one,
      Nat.cast_zero, Nat.cast_one, zero_div, max_self, and_self]
  · have hnot_imp : ¬ ((k : ℚ) * ((lo : ℚ) / (M : ℚ)) ^ 2 >
        W_hi * speedWeightQ ((lo : ℚ) / (M : ℚ))) :=
      fun hc => himp (hgt_iff.mp hc)
    have hkm2_le : wq * k * lo ^ 2 ≤ wp * swN M lo := Nat.le_of_not_lt himp
    by_cases hρ0 : ρ = 0
    · have hcell_le0 : phiBlockWQ n j k 0 M W_hi lo hi ≤ 0 := by
        unfold phiBlockWQ
        dsimp only
        simp only [hnot_imp, ↓reduceIte]
        have hmin_le0 : min ((0 : ℚ) - rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ))) (j : ℚ) ≤ 0 := by
          have ha0 : (0 : ℝ) ≤ (((lo : ℚ) / (M : ℚ) : ℚ) : ℝ) := by positivity
          have ha1 : (((lo : ℚ) / (M : ℚ) : ℚ) : ℝ) ≤ 1 := by
            push_cast; rw [div_le_one (by exact_mod_cast hM_pos)]; exact_mod_cast hlo_M
          have hr := rppGW_nonneg hkn (W_hi : ℝ) ha0 ha1
          rw [← rppGWQ_cast] at hr
          have hgw_nn : 0 ≤ rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) := by exact_mod_cast hr
          exact (min_le_left _ _).trans (by linarith)
        have hqb_nn : 0 ≤ speedWeightQ ((hi : ℚ) / (M : ℚ)) := by
          rw [speedWeightQ_div_eqW hM hhi_M]; positivity
        simpa using mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg k) hqb_nn) hmin_le0
      simp only [phiBlockWNum, phiBlockWDen, himp, hρ0, ↓reduceIte, Nat.zero_lt_one, Nat.cast_zero,
        Nat.cast_one, zero_div, true_and]
      exact max_eq_left hcell_le0
    · have hρ1 : 1 ≤ ρ := Nat.one_le_iff_ne_zero.mpr hρ0
      set swA := swN M lo
      set denG := 2 * k * lo ^ 2 + (n - k) * swA
      have hnk : 0 < n - k := by omega
      have hdenG_pos : 0 < denG := by
        have : 0 < (n - k) * swA := Nat.mul_pos hnk hswA.1
        dsimp only [denG]; omega
      have hg_lt_denG : 2 * k * lo ^ 2 < denG := by
        have : 0 < (n - k) * swA := Nat.mul_pos hnk hswA.1
        dsimp only [denG]; omega
      have hwF_eq :
          (k : ℚ) * (((lo : ℚ) / (M : ℚ)) ^ 2 / speedWeightQ ((lo : ℚ) / (M : ℚ))) =
            ((k * lo ^ 2 : ℕ) : ℚ) / (swA : ℚ) := by
        rw [speedWeightQ_div_eqW hM hlo_M]
        push_cast [swA]
        field_simp [hM_pos.ne', hswA_pos.ne']
      have hwFc_eq :
          ((k * lo ^ 2 : ℕ) : ℚ) / (swA : ℚ) + ((n : ℚ) - (k : ℚ)) / 2 =
            (denG : ℚ) / (2 * (swA : ℚ)) := by
        have hnk_cast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hkn.le).symm
        rw [hnk_cast]
        dsimp only [denG]
        push_cast
        field_simp [hswA_pos.ne']
      have hcmp_W :
          (W_hi ≤ (denG : ℚ) / (2 * (swA : ℚ))) ↔ 2 * wp * swA ≤ wq * denG := by
        dsimp only [W_hi]
        rw [div_le_div_iff₀ hwq_pos (by positivity)]
        norm_cast
        constructor <;> intro h <;> linarith
      set gN := if 2 * wp * swA ≤ wq * denG then wq * k * lo ^ 2 else 2 * k * lo ^ 2
      set gD := if 2 * wp * swA ≤ wq * denG then wp * swA else denG
      have hgD_pos : 0 < gD := by
        dsimp only [gD]
        split_ifs
        · exact Nat.mul_pos hwp hswA.1
        · exact hdenG_pos
      have hgN_le_gD : gN ≤ gD := by
        dsimp only [gN, gD]
        split_ifs
        · exact hkm2_le
        · exact hg_lt_denG.le
      have hgD_q_pos : (0 : ℚ) < (gD : ℚ) := Nat.cast_pos.mpr hgD_pos
      have hrppGWQ_eq : rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) = (gN : ℚ) / (gD : ℚ) := by
        unfold rppGWQ
        simp only [not_le.mpr hW_hi_pos, ↓reduceIte]
        rw [hwF_eq, hwFc_eq]
        by_cases hle : 2 * wp * swA ≤ wq * denG
        · have hle_q : W_hi ≤ (denG : ℚ) / (2 * (swA : ℚ)) := hcmp_W.mpr hle
          rw [min_eq_left hle_q]
          dsimp only [gN, gD]
          simp only [hle, ↓reduceIte]
          dsimp only [W_hi]
          push_cast
          field_simp [hswA_pos.ne', hwp_pos.ne', hwq_pos.ne']
        · have hgt_q : (denG : ℚ) / (2 * (swA : ℚ)) < W_hi := lt_of_not_ge (mt hcmp_W.mp hle)
          rw [min_eq_right hgt_q.le]
          dsimp only [gN, gD]
          simp only [hle, ↓reduceIte]
          have hdenG_q_pos : (0 : ℚ) < (denG : ℚ) := Nat.cast_pos.mpr hdenG_pos
          push_cast
          field_simp [hswA_pos.ne', hdenG_q_pos.ne']
      have hgw_le_one : rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) ≤ 1 := by
        rw [hrppGWQ_eq, div_le_one hgD_q_pos]
        exact Nat.cast_le.mpr hgN_le_gD
      have hcell_rw :
          phiBlockWQ n j k ρ M W_hi lo hi =
            (k : ℚ) * (((swN M hi : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) *
              min ((ρ : ℚ) - rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ))) (j : ℚ) := by
        unfold phiBlockWQ
        dsimp only
        simp only [hnot_imp, ↓reduceIte]
        rw [speedWeightQ_div_eqW hM hhi_M]
      have himp_sw : ¬ (wp * swA < wq * k * lo ^ 2) := himp
      by_cases hρj : ρ ≤ j
      · have hsub_ge : gN ≤ ρ * gD := by
          calc gN ≤ gD := hgN_le_gD
            _ = 1 * gD := (one_mul _).symm
            _ ≤ ρ * gD := Nat.mul_le_mul_right gD hρ1
        have hsub_eq :
            (ρ : ℚ) - rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) =
              ((ρ * gD - gN : ℕ) : ℚ) / (gD : ℚ) := by
          rw [hrppGWQ_eq, Nat.cast_sub hsub_ge]
          push_cast
          field_simp [hgD_q_pos.ne']
        have hle_j : (ρ : ℚ) - rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) ≤ (j : ℚ) := by
          have hρj_q : (ρ : ℚ) ≤ (j : ℚ) := Nat.cast_le.mpr hρj
          have hgw_nn : 0 ≤ rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) := by
            rw [hrppGWQ_eq]; positivity
          linarith
        have hnonneg :
            0 ≤ (k : ℚ) * (((swN M hi : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) *
              (((ρ * gD - gN : ℕ) : ℚ) / (gD : ℚ)) := by positivity
        have hnum_eq : phiBlockWNum n j k ρ M lo hi wp wq = k * swN M hi * (ρ * gD - gN) := by
          unfold phiBlockWNum
          change (if wp * swA < wq * k * lo ^ 2 then 0 else if ρ = 0 then 0 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
          rfl
        have hden_eq : phiBlockWDen n j k ρ M lo wp wq = M ^ 2 * gD := by
          unfold phiBlockWDen
          change (if wp * swA < wq * k * lo ^ 2 then 1 else if ρ = 0 then 1 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
          rfl
        rw [hnum_eq, hden_eq]
        refine ⟨mul_pos (pow_pos hM 2) hgD_pos, ?_⟩
        rw [hcell_rw, min_eq_left hle_j, hsub_eq, max_eq_right hnonneg]
        push_cast
        ring
      · have hj1 : j + 1 ≤ ρ := Nat.lt_of_not_le hρj
        have hgt_j : (j : ℚ) ≤ (ρ : ℚ) - rppGWQ n k W_hi ((lo : ℚ) / (M : ℚ)) := by
          have hj1_q : (j : ℚ) + 1 ≤ (ρ : ℚ) := by exact_mod_cast hj1
          linarith
        have hnonneg :
            0 ≤ (k : ℚ) * (((swN M hi : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) * (j : ℚ) := by
          positivity
        have hnum_eq : phiBlockWNum n j k ρ M lo hi wp wq = k * swN M hi * j := by
          unfold phiBlockWNum
          change (if wp * swA < wq * k * lo ^ 2 then 0 else if ρ = 0 then 0 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
        have hden_eq : phiBlockWDen n j k ρ M lo wp wq = M ^ 2 := by
          unfold phiBlockWDen
          change (if wp * swA < wq * k * lo ^ 2 then 1 else if ρ = 0 then 1 else _) = _
          simp only [himp_sw, hρ0, hρj, ↓reduceIte]
        rw [hnum_eq, hden_eq]
        refine ⟨pow_pos hM 2, ?_⟩
        rw [hcell_rw, min_eq_right hgt_j, max_eq_right hnonneg]
        push_cast
        ring

/-- Coarse-to-fine dyadic pure-`ℕ` block checker over `[lo, hi)`. Checks the coarse bound
on `[lo/M, hi/M]` first; only subdivides into `[lo, mid)` and `[mid, hi)` when needed. -/
def checkPhiBlockDyadic (n j k ρ M wp wq lhsCoeff rhsBase : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi =>
    if hi ≤ lo then true
    else decide (lhsCoeff * phiBlockWNum n j k ρ M lo hi wp wq ≤
      rhsBase * phiBlockWDen n j k ρ M lo wp wq)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if lhsCoeff * phiBlockWNum n j k ρ M lo hi wp wq ≤
        rhsBase * phiBlockWDen n j k ρ M lo wp wq then true
    else if hi ≤ lo + 1 then false
    else
      let mid := (lo + hi) / 2
      checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase fuel lo mid &&
      checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase fuel mid hi

private theorem cell_le_of_block_le {n j k ρ M lo hi m wp wq lhsCoeff rhsBase : ℕ}
    (hkn : k < n) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (hlo_m : lo ≤ m) (hm_hi : m + 1 ≤ hi) (hhi_M : hi ≤ M)
    (hblk : lhsCoeff * phiBlockWNum n j k ρ M lo hi wp wq ≤
      rhsBase * phiBlockWDen n j k ρ M lo wp wq) :
    lhsCoeff * phiCellWNum n j k ρ M m wp wq ≤
      rhsBase * phiCellWDen n j k ρ M m wp wq := by
  by_cases hlhs0 : lhsCoeff = 0
  · simp [hlhs0]
  have hlhs_pos : (0 : ℚ) < (lhsCoeff : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlhs0)
  have hcell := max_zero_phiCellWQ_eq (j := j) (ρ := ρ) hkn hM (by omega : m < M) hwp hwq
  have hblock := max_zero_phiBlockWQ_eq (j := j) (ρ := ρ) hkn hM (by omega : lo ≤ M) hhi_M hwp hwq
  have hcd_pos : (0 : ℚ) < (phiCellWDen n j k ρ M m wp wq : ℚ) := Nat.cast_pos.mpr hcell.1
  have hbd_pos : (0 : ℚ) < (phiBlockWDen n j k ρ M lo wp wq : ℚ) := Nat.cast_pos.mpr hblock.1
  have hle_q := phiCellWQ_le_phiBlockWQ (j := j) (ρ := ρ) (W_hi := (wp : ℚ) / (wq : ℚ)) hkn hM hlo_m hm_hi hhi_M
  rw [hcell.2, hblock.2] at hle_q
  have hblk_q :
      ((phiBlockWNum n j k ρ M lo hi wp wq : ℕ) : ℚ) /
          ((phiBlockWDen n j k ρ M lo wp wq : ℕ) : ℚ) ≤
        (rhsBase : ℚ) / (lhsCoeff : ℚ) := by
    rw [div_le_div_iff₀ hbd_pos hlhs_pos]
    have hblk' : ((lhsCoeff * phiBlockWNum n j k ρ M lo hi wp wq : ℕ) : ℚ) ≤
        ((rhsBase * phiBlockWDen n j k ρ M lo wp wq : ℕ) : ℚ) := Nat.cast_le.mpr hblk
    push_cast at hblk'
    linarith
  have htrans := hle_q.trans hblk_q
  rw [div_le_div_iff₀ hcd_pos hlhs_pos] at htrans
  have hcast : ((lhsCoeff * phiCellWNum n j k ρ M m wp wq : ℕ) : ℚ) ≤
      ((rhsBase * phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) := by
    push_cast; linarith
  exact Nat.cast_le.mp hcast

private theorem checkPhiBlockDyadic_sound {n j k ρ M wp wq lhsCoeff rhsBase : ℕ}
    (hkn : k < n) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    ∀ (fuel lo hi : ℕ), hi ≤ M →
      checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase fuel lo hi = true →
      ∀ m, lo ≤ m → m < hi →
        lhsCoeff * phiCellWNum n j k ρ M m wp wq ≤
          rhsBase * phiCellWDen n j k ρ M m wp wq := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hhi_M hchk m hlo_m hm_hi
    unfold checkPhiBlockDyadic at hchk
    have hnot : ¬ hi ≤ lo := by omega
    simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hchk
    exact cell_le_of_block_le hkn hM hwp hwq hlo_m (by omega) hhi_M hchk
  | succ fuel ih =>
    intro lo hi hhi_M hchk m hlo_m hm_hi
    unfold checkPhiBlockDyadic at hchk
    have hnot : ¬ hi ≤ lo := by omega
    simp only [hnot, ↓reduceIte] at hchk
    by_cases hblk : lhsCoeff * phiBlockWNum n j k ρ M lo hi wp wq ≤
        rhsBase * phiBlockWDen n j k ρ M lo wp wq
    · exact cell_le_of_block_le hkn hM hwp hwq hlo_m (by omega) hhi_M hblk
    · simp only [hblk, ↓reduceIte] at hchk
      by_cases hunit : hi ≤ lo + 1
      · simp only [hunit, ↓reduceIte] at hchk
        cases hchk
      · simp only [hunit, ↓reduceIte, Bool.and_eq_true] at hchk
        set mid : ℕ := (lo + hi) / 2
        have hmid_le : mid ≤ M := by omega
        by_cases hm_mid : m < mid
        · exact ih lo mid hmid_le hchk.1 m hlo_m hm_mid
        · exact ih mid hi hhi_M hchk.2 m (Nat.le_of_not_lt hm_mid) hm_hi

/-- Dyadic coarse-to-fine pure-`ℕ` evaluator for `withinRppWQ` at arbitrary grid `M ≤ 65536`. -/
def withinRppWNatQDyadic (Q n j a k ρ M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if ρ * n1 < 2 * k then false
  else
    let dQ := Q * n1 - (Q * j + a)
    let rNum := Q * j + a
    let lhsCoeff := 4 * rNum ^ 2
    let rhsBase := (ρ * n1 - 2 * k) ^ 2 * dQ ^ 2
    if lhsCoeff * (2 * k * min ρ j) ≤ rhsBase then true
    else if n ≤ k then false
    else checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase 16 0 M

theorem withinRppWNatQ_of_dyadic {Q n j a k ρ M wp wq : ℕ}
    (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (h : withinRppWNatQDyadic Q n j a k ρ M wp wq = true) :
    withinRppWNatQ Q n j a k ρ M wp wq = true := by
  unfold withinRppWNatQDyadic at h
  unfold withinRppWNatQ
  dsimp only at h ⊢
  by_cases h1 : ρ * (n + 1) < 2 * k
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : 4 * (Q * j + a) ^ 2 * (2 * k * min ρ j) ≤
        (ρ * (n + 1) - 2 * k) ^ 2 * (Q * (n + 1) - (Q * j + a)) ^ 2
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases h3 : n ≤ k
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h ⊢
        have hkn : k < n := Nat.lt_of_not_le h3
        rw [natAllLt_eq_true]
        intro m hm
        rw [decide_eq_true_eq]
        exact checkPhiBlockDyadic_sound hkn hM hwp hwq 16 0 M le_rfl h m (Nat.zero_le m) hm

/-- Dyadic pure-`ℕ` evaluator for `RppAllOKWQ Q ρmin n j s a M (wp / wq)`. -/
def rppAllOKWNatRatioQDyadic (Q ρmin n j s a M wp wq : ℕ) : Bool :=
  let n1 := n + 1
  if Q * n1 ≤ Q * j + a + 2 * Q then false
  else
    let dQ := Q * n1 - (Q * j + a)
    decide (0 < M) &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := ρmin + i
      (List.range (n - j - 2 + ρ)).all fun k0 =>
        withinRppWNatQDyadic Q n j a (1 + k0) ρ M wp wq) &&
    withinRppWNatQDyadic Q n j a (n - s) (j - s + 1) M wp wq &&
    (s == 0 || decide (8 * (Q * j + a) ^ 2 ≤ (n - 1) ^ 2 * dQ ^ 2))

theorem rppAllOKWQ_of_dyadic (Q ρmin n j s a : ℕ) {M wp wq : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (h : rppAllOKWNatRatioQDyadic Q ρmin n j s a M wp wq = true) :
    RppAllOKWQ Q ρmin n j s a M ((wp : ℚ) / (wq : ℚ)) := by
  rw [rppAllOKWQ_iff_rppAllOKWNatRatioQ Q ρmin n j s a hQ hM hwp hwq]
  unfold rppAllOKWNatRatioQDyadic at h
  unfold rppAllOKWNatRatioQ
  dsimp only at h ⊢
  by_cases hlt : Q * (n + 1) ≤ Q * j + a + 2 * Q
  · simp only [hlt, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨⟨h.1.1.1, fun i hi k0 hk0 =>
      withinRppWNatQ_of_dyadic hM hwp hwq (h.1.1.2 i hi k0 hk0)⟩,
      withinRppWNatQ_of_dyadic hM hwp hwq h.1.2⟩, h.2⟩

/-- `(s, a)`-compressed dyadic coarse-to-fine pure-`ℕ` checker for `RppAllOKWQ Q` pass lists. -/
def rppPassTableFastWQD (Q ρmin M wp wq : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKWNatRatioQDyadic Q ρmin n j s a M wp wq &&
      rppPassTableFastWQD Q ρmin M wp wq (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let n1 := n + 1
      let dQ := Q * n1 - (Q * j + a)
      withinRppWNatQDyadic Q n j a (n - s) (j - s + 1) M wp wq &&
      (s == 0 || decide (8 * (Q * j + a) ^ 2 ≤ (n - 1) ^ 2 * dQ ^ 2)) &&
      rppPassTableFastWQD Q ρmin M wp wq (some (pn, pj, ps, pa)) rest
    else
      rppAllOKWNatRatioQDyadic Q ρmin n j s a M wp wq &&
        rppPassTableFastWQD Q ρmin M wp wq (some (n, j, s, a)) rest

private theorem rppPassTableFastWQD_sound_aux (Q ρmin M wp wq : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOKWQ Q ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M ((wp : ℚ) / (wq : ℚ))) →
      rppPassTableFastWQD Q ρmin M wp wq prev l = true →
      ∀ e ∈ l, RppAllOKWQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M ((wp : ℚ) / (wq : ℚ)) := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ _ e he
    cases he
  | cons hd tl ih =>
    rcases hd with ⟨n, j, s, a⟩
    intro hprev hfast e he
    rcases prev with _ | ⟨pn, pj, ps, pa⟩
    · simp only [rppPassTableFastWQD, Bool.and_eq_true] at hfast
      have hhd := rppAllOKWQ_of_dyadic Q ρmin n j s a hQ hM hwp hwq hfast.1
      have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hhd
      · exact htl e hmem
    · dsimp only [rppPassTableFastWQD] at hfast
      split_ifs at hfast with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hfast
        rcases hcond with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        have hprev_ok := hprev (n, j, ps, pa) rfl
        have hgt : Q * j + a + 2 * Q < Q * (n + 1) := by
          have hden_pa : Q * j + pa + 2 * Q < Q * (n + 1) :=
            (denQ_gt_two_iff Q n j pa hQ).mp hprev_ok.2.1
          omega
        have hedge :
            withinRppWQ n j (Budget.gq n) (Staged.RqQ Q n j a) (n - s) (j - s + 1) M
              ((wp : ℚ) / (wq : ℚ)) = true := by
          rw [withinRppWQ_eq_withinRppWNatQ hQ hgt hM hwp hwq]
          exact withinRppWNatQ_of_dyadic hM hwp hwq hfast.1.1
        have hcol : 1 ≤ s → 2 * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 := by
          intro hs
          rw [coloop_iff_natWQ hQ hgt]
          have h1 := hfast.1.2
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          rcases h1 with rfl | hle
          · omega
          · exact hle
        have hhd := rppAllOKWQ_mono_s_a hprev_ok hps hpa hedge hcol
        have htl := ih (some (n, j, ps, pa)) hprev hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem
      · simp only [Bool.and_eq_true] at hfast
        have hhd := rppAllOKWQ_of_dyadic Q ρmin n j s a hQ hM hwp hwq hfast.1
        have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem

theorem rppPassTableFastWQD_sound (Q ρmin M wp wq : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFastWQD Q ρmin M wp wq none l = true) :
    ∀ e ∈ l, RppAllOKWQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M ((wp : ℚ) / (wq : ℚ)) :=
  rppPassTableFastWQD_sound_aux Q ρmin M wp wq hQ hM hwp hwq none l (fun _ hp => by cases hp) h

/-- General soundness bridge from `checkPhiBlockDyadic` directly to `phiUpWQ`:
if `checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase fuel 0 M = true` (with `k < n`,
`0 < M`, `0 < wp`, `0 < wq`), then
`(lhsCoeff : ℚ) * phiUpWQ n j k ρ M (wp / wq) ≤ (rhsBase : ℚ)`. -/
theorem lhsCoeff_mul_phiUpWQ_le_of_checkPhiBlockDyadic
    {n j k ρ M wp wq lhsCoeff rhsBase fuel : ℕ}
    (hkn : k < n) (hM : 0 < M) (hwp : 0 < wp) (hwq : 0 < wq)
    (hchk : checkPhiBlockDyadic n j k ρ M wp wq lhsCoeff rhsBase fuel 0 M = true) :
    (lhsCoeff : ℚ) * phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ (rhsBase : ℚ) := by
  by_cases hlhs0 : lhsCoeff = 0
  · simp [hlhs0]
  have hlhs_pos : (0 : ℚ) < (lhsCoeff : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlhs0)
  have hphi_le : phiUpWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) ≤ (rhsBase : ℚ) / (lhsCoeff : ℚ) := by
    unfold phiUpWQ
    simp only [not_le.mpr hkn, ↓reduceIte]
    refine foldl_max_le_of_allW _ _ 0 _ (by positivity) fun m hm => ?_
    have hm_lt : m < M := List.mem_range.mp hm
    have hcell_nat := checkPhiBlockDyadic_sound hkn hM hwp hwq fuel 0 M le_rfl hchk m (Nat.zero_le m) hm_lt
    have hcell := max_zero_phiCellWQ_eq (j := j) (ρ := ρ) hkn hM hm_lt hwp hwq
    have hcd_pos : (0 : ℚ) < (phiCellWDen n j k ρ M m wp wq : ℚ) := Nat.cast_pos.mpr hcell.1
    have hle_max : phiCellWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) m ≤
        max (0 : ℚ) (phiCellWQ n j k ρ M ((wp : ℚ) / (wq : ℚ)) m) := le_max_right _ _
    rw [hcell.2] at hle_max
    refine hle_max.trans ?_
    rw [div_le_div_iff₀ hcd_pos hlhs_pos]
    have hnat_q : ((lhsCoeff * phiCellWNum n j k ρ M m wp wq : ℕ) : ℚ) ≤
        ((rhsBase * phiCellWDen n j k ρ M m wp wq : ℕ) : ℚ) := Nat.cast_le.mpr hcell_nat
    push_cast at hnat_q
    linarith
  have hmul := mul_le_mul_of_nonneg_left hphi_le hlhs_pos.le
  rwa [mul_div_cancel₀ _ hlhs_pos.ne'] at hmul

end DyadicFastQ

end GeneralShiftQ

end LonelyRunner.RppWSlice
