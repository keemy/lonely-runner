module

public import Mathlib
public import LonelyRunner.Sieve.CubeRootMetricW
public import LonelyRunner.Sieve.Voronoi2DPooling

@[expose] public section

/-!
# Campaign A Wave 14 (W14-A): Universal (`∀ n`) Sharp `R++` (`k = n`), Exact Calculus `H_W`, `W`-Coupled `PddWaste` & Stacked `Vor2D` Closure

Formalizes the three zero-enumeration universal (`∀ n`) upgrades on top of `CubeRootMetricW.lean`
(`Mix(.60, 1/3)`, `q_cube(u) = 1 + (2/3) u^{1/3}`, `Q_max = 5/3`, `w_max = 3/5`) and
`Voronoi2DPooling.lean` (`checkCellRowVor2D`, `ρ = 1`):

1. **§1  Binary-Search Rational `q_cube(w^{-1}(w_target))` Ceiling (`qCubeOfWUpQ`, `findTCeilWCube`):**
   - Pure-`ℕ` `O(log M)` binary search `findTCeilWCube` finding the smallest `m ≤ M` with
     `wNum / wDen ≤ rppWCubeTQ (m / M)`, scale-invariance `findTCeilWCube_congr_rat`, and
     unconditional upper bound `speedWeightCubeT_le_qCubeOfWUpQ`.
2. **§2  Lever 2B — `R++` `k = n` Concavity Fix (`rppRadWCubeSharpQ`, `rppPassTableFastWCubeSharpQ_sound`):**
   - Replaces the legacy `if k = n then cap` shortcut in `CubeRootMetricW.rppRadWCubeQ` with
     `min cap (phiUpNWCubeQ n ρ j M W_hi)` proved via `sum_speedWeightCube_le_card_mul_of_avg` on
     `Finset.univ.erase k₀` (`u k₀ = 1`, `w = 3/5`, `q = 5/3`, `∑ leverageScore ≤ min (ρ - 1) j`).
   - Pure-`ℕ` dyadic (`fuel = 14`, supporting `M ≤ 8192`) + `(s, a)`-compressed table verifier
     `rppPassTableFastWCubeSharpQ` and soundness `rppPassTableFastWCubeSharpQ_sound`, plus the
     unconditional bridge `sum_sqrt_cost_sq_le_rppWCubeSharp`.
3. **§3  Lever 2A — Exact 1-Variable Calculus `H_W` (`checkCubeBotCalculusPos/Neg`):**
   - Degree-4/5 Taylor rational exponential brackets (`taylorExpLoQ`, `taylorExpNegLoStepQ`) giving
     `O(1)` kernel-checked `< 10⁻⁷` bounds on `exp(x)` using only 8th/16th powers.
   - Exact calculus monotonicity & stationary-point certificates `CubeCalcPosCert` and
     `CubeCalcNegCert` eliminating the `g = 40` piecewise-constant grid slack (`botCoordCubeCalcPos_ge`,
     `botCoordCubeCalcNeg_ge`, `direct_W_cube_pos_of_calc`, `direct_W_cube_neg_of_calc`,
     `schur_W_jensen_cube_pos_of_calc`, `schur_W_jensen_cube_neg_of_calc`).
4. **§4  Lever 5C — `W`-Coupled `PddWaste` (`rankPrefPowN_W`, `checkPddWitnessRowCubeSharpQ`) & Stacked `Vor2D` Closure:**
   - Unconditional `W`-coupled `q`-product bounds `prod_qCube_subset_le_of_totalW` and
     `prod_qCube_subset_not_mem_le_of_totalW` via AM-GM + `sum_speedWeightCube_le_card_mul_of_avg`.
   - Sound `W`-coupled AM-GM (`prod_u_sq_div_q_W_le_cell_amgm_cube_W`), sharp
     (`prod_u_sq_div_q_W_le_cell_sharp_cube_W`), and `r = 0` sharp
     (`prod_u_sq_div_q_W_le_cell_r0_sharp_cube_W`) Stage-2 inequalities with `1 / W_lo^e` and
     `qProdCapW` / `qProdNoK0CapW`, powering `rankPrefPowN_W`, `checkDmaxWitnessCellRowCubeSharpQ`,
     and `checkPddWitnessRowCubeSharpQ`.
   - Direct-W `Mix(.60, 1/3) + Vor2D` bridge `sectionBoundHoldsVor2D_of_projected_covol_directWCube`
     and universal end-to-end closure `lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.CubeSharpCore

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp
open LonelyRunner.FlagGeometry
open LonelyRunner.Staged
open LonelyRunner.PddWaste
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCapsExtra
open LonelyRunner.CubeRootMetricW
open LonelyRunner.Voronoi2DPooling

set_option exponentiation.threshold 8192

/-! ## §1  Binary-Search Rational Ceiling `qCubeOfWUpQ` (`O(log M)` Pure-`ℕ`) -/

section QOfWCeiling

/-- Pure-`ℕ` binary search for the smallest `m ∈ [lo, hi]` with `wNum / wDen ≤ rppWCubeTQ (m / M)`.
Maintains the upper-bound invariant `hi ≤ M ∧ (hi = M ∨ wNum / wDen ≤ rppWCubeTQ (hi / M))`. -/
def findTCeilWCubeAux (M wNum wDen : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo then hi
    else
      let mid := (lo + hi) / 2
      let m2 := M * M
      let m5 := m2 * m2 * M
      let mid3 := mid * mid * mid
      if wNum * m5 * (3 * M + 2 * mid) ≤ 3 * mid3 * mid3 * wDen then
        findTCeilWCubeAux M wNum wDen fuel lo mid
      else
        findTCeilWCubeAux M wNum wDen fuel (mid + 1) hi

/-- Pure-`ℕ` grid ceiling `m ≤ M` (fuel `15`, exact for all `M ≤ 32768`) with
`wNum / wDen ≤ rppWCubeTQ (m / M)` (or `m = M` when `wNum / wDen ≥ 3/5`). -/
def findTCeilWCube (M wNum wDen : ℕ) : ℕ :=
  if 3 * wDen ≤ 5 * wNum then M
  else findTCeilWCubeAux M wNum wDen 15 0 M

/-- Computable rational upper bound on `q_cube(w_cube^{-1}(wTarget))` on the `t = m / M` grid. -/
def qCubeOfWUpQ (M : ℕ) (wTarget : ℚ) : ℚ :=
  if M = 0 then 5 / 3
  else if wTarget ≤ 0 then 1
  else
    let m := findTCeilWCube M wTarget.num.toNat wTarget.den
    speedWeightCubeTQ ((m : ℚ) / (M : ℚ))

private theorem rppWCubeTQ_grid_eq_sharp (M m : ℕ) (hM : 0 < M) :
    rppWCubeTQ ((m : ℚ) / (M : ℚ)) =
      ((3 * (m * m * m) * (m * m * m) : ℕ) : ℚ) /
        ((((M * M) * (M * M) * M) * (3 * M + 2 * m) : ℕ) : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hden0 : (3 * (M : ℚ) + 2 * (m : ℚ)) ≠ 0 := by positivity
  unfold rppWCubeTQ speedWeightCubeTQ
  push_cast
  field_simp [hM0, hden0]

private theorem speedWeightCubeTQ_grid_eq_sharp (M m : ℕ) (hM : 0 < M) :
    speedWeightCubeTQ ((m : ℚ) / (M : ℚ)) =
      ((3 * M + 2 * m : ℕ) : ℚ) / ((3 * M : ℕ) : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  unfold speedWeightCubeTQ
  push_cast
  field_simp [hM0]

private theorem findTCeilWCubeAux_spec {M wNum wDen : ℕ} (hM : 0 < M) (hwD : 0 < wDen) :
    ∀ fuel lo hi,
      hi ≤ M →
      (hi = M ∨ (wNum : ℚ) / (wDen : ℚ) ≤ rppWCubeTQ ((hi : ℚ) / (M : ℚ))) →
      let res := findTCeilWCubeAux M wNum wDen fuel lo hi
      res ≤ M ∧ (res = M ∨ (wNum : ℚ) / (wDen : ℚ) ≤ rppWCubeTQ ((res : ℚ) / (M : ℚ))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hhiM hinv
    exact ⟨hhiM, hinv⟩
  | succ fuel ih =>
    intro lo hi hhiM hinv
    unfold findTCeilWCubeAux
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceIte]
      exact ⟨hhiM, hinv⟩
    · simp only [hle, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hmid_le : mid ≤ M := by omega
      by_cases hchk : wNum * (M * M * (M * M) * M) * (3 * M + 2 * mid) ≤
          3 * (mid * mid * mid) * (mid * mid * mid) * wDen
      · simp only [hchk, ↓reduceIte]
        refine ih lo mid hmid_le (Or.inr ?_)
        rw [rppWCubeTQ_grid_eq_sharp M mid hM]
        have hden_pos : (0 : ℚ) < (((M * M) * (M * M) * M * (3 * M + 2 * mid) : ℕ) : ℚ) := by
          positivity
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwD) hden_pos]
        have hnat : wNum * ((M * M) * (M * M) * M * (3 * M + 2 * mid)) ≤
            (3 * (mid * mid * mid) * (mid * mid * mid)) * wDen := by
          simpa [Nat.mul_assoc] using hchk
        exact_mod_cast hnat
      · simp only [hchk, ↓reduceIte]
        exact ih (mid + 1) hi hhiM hinv

theorem findTCeilWCube_spec {M wNum wDen : ℕ} (hM : 0 < M) (hwD : 0 < wDen) :
    let m := findTCeilWCube M wNum wDen
    m ≤ M ∧ (m = M ∨ (wNum : ℚ) / (wDen : ℚ) ≤ rppWCubeTQ ((m : ℚ) / (M : ℚ))) := by
  unfold findTCeilWCube
  split_ifs with h
  · exact ⟨le_rfl, Or.inl rfl⟩
  · exact findTCeilWCubeAux_spec hM hwD 15 0 M le_rfl (Or.inl rfl)

private theorem findTCeilWCubeAux_congr_rat {M wN1 wD1 wN2 wD2 : ℕ}
    (hD1 : 0 < wD1) (hD2 : 0 < wD2) (heq : wN1 * wD2 = wN2 * wD1) :
    ∀ fuel lo hi,
      findTCeilWCubeAux M wN1 wD1 fuel lo hi = findTCeilWCubeAux M wN2 wD2 fuel lo hi := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro lo hi
    unfold findTCeilWCubeAux
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      set mid := (lo + hi) / 2
      set m5 := (M * M) * (M * M) * M
      set mid3 := mid * mid * mid
      set A := m5 * (3 * M + 2 * mid)
      set B := 3 * mid3 * mid3
      have hiff : (wN1 * m5 * (3 * M + 2 * mid) ≤ B * wD1) ↔
          (wN2 * m5 * (3 * M + 2 * mid) ≤ B * wD2) := by
        have hL1 : wN1 * m5 * (3 * M + 2 * mid) = wN1 * A := by
          dsimp [A]; ring
        have hL2 : wN2 * m5 * (3 * M + 2 * mid) = wN2 * A := by
          dsimp [A]; ring
        rw [hL1, hL2]
        constructor
        · intro h
          have h1 : wN1 * A * wD2 ≤ B * wD1 * wD2 := Nat.mul_le_mul_right wD2 h
          have h2 : wN2 * A * wD1 ≤ B * wD2 * wD1 := by
            calc wN2 * A * wD1 = (wN2 * wD1) * A := by ring
              _ = (wN1 * wD2) * A := by rw [heq]
              _ = wN1 * A * wD2 := by ring
              _ ≤ B * wD1 * wD2 := h1
              _ = B * wD2 * wD1 := by ring
          exact Nat.le_of_mul_le_mul_right h2 hD1
        · intro h
          have h1 : wN2 * A * wD1 ≤ B * wD2 * wD1 := Nat.mul_le_mul_right wD1 h
          have h2 : wN1 * A * wD2 ≤ B * wD1 * wD2 := by
            calc wN1 * A * wD2 = (wN1 * wD2) * A := by ring
              _ = (wN2 * wD1) * A := by rw [heq]
              _ = wN2 * A * wD1 := by ring
              _ ≤ B * wD2 * wD1 := h1
              _ = B * wD1 * wD2 := by ring
          exact Nat.le_of_mul_le_mul_right h2 hD2
      by_cases h1 : wN1 * m5 * (3 * M + 2 * mid) ≤ B * wD1
      · have h2 := hiff.mp h1
        change (if wN1 * m5 * (3 * M + 2 * mid) ≤ B * wD1 then
            findTCeilWCubeAux M wN1 wD1 fuel lo mid
          else findTCeilWCubeAux M wN1 wD1 fuel (mid + 1) hi) =
          (if wN2 * m5 * (3 * M + 2 * mid) ≤ B * wD2 then
            findTCeilWCubeAux M wN2 wD2 fuel lo mid
          else findTCeilWCubeAux M wN2 wD2 fuel (mid + 1) hi)
        simp only [h1, h2, ↓reduceIte]
        exact ih lo mid
      · have h2 : ¬ (wN2 * m5 * (3 * M + 2 * mid) ≤ B * wD2) :=
          fun hc => h1 (hiff.mpr hc)
        change (if wN1 * m5 * (3 * M + 2 * mid) ≤ B * wD1 then
            findTCeilWCubeAux M wN1 wD1 fuel lo mid
          else findTCeilWCubeAux M wN1 wD1 fuel (mid + 1) hi) =
          (if wN2 * m5 * (3 * M + 2 * mid) ≤ B * wD2 then
            findTCeilWCubeAux M wN2 wD2 fuel lo mid
          else findTCeilWCubeAux M wN2 wD2 fuel (mid + 1) hi)
        simp only [h1, h2, ↓reduceIte]
        exact ih (mid + 1) hi

/-- Scale-invariance of `findTCeilWCube`: unreduced and reduced rational fractions produce the exact
same grid index `m : ℕ`. -/
theorem findTCeilWCube_congr_rat {M wN1 wD1 wN2 wD2 : ℕ}
    (hD1 : 0 < wD1) (hD2 : 0 < wD2) (heq : wN1 * wD2 = wN2 * wD1) :
    findTCeilWCube M wN1 wD1 = findTCeilWCube M wN2 wD2 := by
  unfold findTCeilWCube
  have hiff : 3 * wD1 ≤ 5 * wN1 ↔ 3 * wD2 ≤ 5 * wN2 := by
    constructor
    · intro h
      have h1 : 3 * wD1 * wD2 ≤ 5 * wN1 * wD2 := Nat.mul_le_mul_right wD2 h
      have h2 : 3 * wD2 * wD1 ≤ 5 * wN2 * wD1 := by nlinarith
      exact Nat.le_of_mul_le_mul_right h2 hD1
    · intro h
      have h1 : 3 * wD2 * wD1 ≤ 5 * wN2 * wD1 := Nat.mul_le_mul_right wD1 h
      have h2 : 3 * wD1 * wD2 ≤ 5 * wN1 * wD2 := by nlinarith
      exact Nat.le_of_mul_le_mul_right h2 hD2
  by_cases h1 : 3 * wD1 ≤ 5 * wN1
  · simp only [h1, hiff.mp h1, ↓reduceIte]
  · have h2 : ¬ 3 * wD2 ≤ 5 * wN2 := fun hc => h1 (hiff.mpr hc)
    simp only [h1, h2, ↓reduceIte]
    exact findTCeilWCubeAux_congr_rat hD1 hD2 heq 15 0 M

/-- Unconditional soundness of `qCubeOfWUpQ`: for any `t₀ ∈ [0, 1]` with `rppWCubeT t₀ ≤ wTarget`,
`speedWeightCubeT t₀ ≤ qCubeOfWUpQ M wTarget`. -/
theorem speedWeightCubeT_le_qCubeOfWUpQ {M : ℕ} (hM : 0 < M) {wTarget : ℚ} {t₀ : ℝ}
    (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1) (hw : rppWCubeT t₀ ≤ (wTarget : ℝ)) :
    speedWeightCubeT t₀ ≤ (qCubeOfWUpQ M wTarget : ℝ) := by
  unfold qCubeOfWUpQ
  simp only [hM.ne', ↓reduceIte]
  by_cases hw0 : wTarget ≤ 0
  · simp only [hw0, ↓reduceIte, Rat.cast_one]
    have hwR : (wTarget : ℝ) ≤ 0 := by exact_mod_cast hw0
    have hnn : 0 ≤ rppWCubeT t₀ := rppWCubeT_nonneg ht₀0
    have hzero : rppWCubeT t₀ = 0 := le_antisymm (hw.trans hwR) hnn
    unfold rppWCubeT at hzero
    have hqpos := (speedWeightCubeT_pos ht₀0).ne'
    have hpow0 : t₀ ^ 6 = 0 := (div_eq_zero_iff.mp hzero).resolve_right hqpos
    have ht0 : t₀ = 0 := (pow_eq_zero_iff (by norm_num : 6 ≠ 0)).mp hpow0
    rw [ht0]; unfold speedWeightCubeT; norm_num
  · simp only [hw0, ↓reduceIte]
    push Not at hw0
    have hrat_eq : ((wTarget.num.toNat : ℚ) / (wTarget.den : ℚ)) = wTarget := by
      have hnum : (wTarget.num.toNat : ℤ) = wTarget.num :=
        Int.toNat_of_nonneg (Rat.num_nonneg.mpr hw0.le)
      conv_rhs => rw [← Rat.num_div_den wTarget, ← hnum, Int.cast_natCast]
    set m := findTCeilWCube M wTarget.num.toNat wTarget.den
    rcases findTCeilWCube_spec hM wTarget.pos with ⟨hmM, hm_case⟩
    rw [speedWeightCubeTQ_cast]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have ht_le_m : t₀ ≤ (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by
      rcases hm_case with hm_eq | hwm
      · have hm_eq' : m = M := hm_eq
        rw [hm_eq', Rat.cast_div, Rat.cast_natCast, div_self hMposR.ne']
        exact ht₀1
      · rw [hrat_eq] at hwm
        have hwmR : (wTarget : ℝ) ≤ rppWCubeT (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by
          rw [← rppWCubeTQ_cast]; exact_mod_cast hwm
        by_contra hlt
        push Not at hlt
        have hm_nn : (0 : ℝ) ≤ (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by positivity
        have hstrict := rppWCubeT_strictMono hm_nn hlt
        linarith
    exact speedWeightCubeT_mono ht_le_m

theorem one_le_qCubeOfWUpQ (M : ℕ) (wTarget : ℚ) : (1 : ℚ) ≤ qCubeOfWUpQ M wTarget := by
  unfold qCubeOfWUpQ
  split_ifs
  · norm_num
  · exact le_rfl
  · unfold speedWeightCubeTQ
    have : (0 : ℚ) ≤ ((findTCeilWCube M wTarget.num.toNat wTarget.den : ℚ) / (M : ℚ)) := by positivity
    linarith

theorem qCubeOfWUpQ_pos (M : ℕ) (wTarget : ℚ) : (0 : ℚ) < qCubeOfWUpQ M wTarget :=
  lt_of_lt_of_le zero_lt_one (one_le_qCubeOfWUpQ M wTarget)

end QOfWCeiling

/-! ## §2  Lever 2B: `R++` `k = n` Concavity Fix (`rppRadWCubeSharpQ`, `rppPassTableFastWCubeSharpQ_sound`) -/

section RppKeqNSharp

/-- Sharp `k = n` `R++` radical bound via concavity of `q_cube(w)` on `Finset.univ.erase k₀`:
`Q_F(k = n) ≤ 5/3 + (n - 1) * q_cube(w^{-1}(min(3/5, (W_hi - 3/5)/(n - 1))))` and
`∑ leverageScore ≤ min (ρ - 1) j`. -/
def phiUpNWCubeQ (n ρ j M : ℕ) (W_hi : ℚ) : ℚ :=
  if n ≤ 1 then (5 / 3 : ℚ) * (n : ℚ) * (min ρ j : ℚ)
  else
    let wAvg : ℚ := max 0 (min (3 / 5 : ℚ) ((W_hi - 3 / 5 : ℚ) / ((n - 1 : ℕ) : ℚ)))
    let qF : ℚ := (5 / 3 : ℚ) + ((n - 1 : ℕ) : ℚ) * qCubeOfWUpQ M wAvg
    qF * ((min (ρ - 1) j : ℕ) : ℚ)

/-- Sharp exact rational `W`-sliced radical bound for `q_cube(u)` (`Q_max = 5/3`), fixing `k = n`. -/
def rppRadWCubeSharpQ (n j k ρ M : ℕ) (W_lo W_hi : ℚ) : ℚ :=
  let cap : ℚ := (5 / 3 : ℚ) * (k : ℚ) * (min ρ j : ℚ)
  if k = n then min cap (phiUpNWCubeQ n ρ j M W_hi)
  else min cap (phiUpWCubeQ n k ρ j M W_lo W_hi)

/-- Sharp `withinRppWCubeSharpQ`: `4 * R_Q² * rppRadWCubeSharpQ ≤ (ρ - 2k/(n+1))²`. -/
def withinRppWCubeSharpQ (Q n j k ρ a M : ℕ) (W_lo W_hi : ℚ) : Prop :=
  2 * k ≤ ρ * (n + 1) ∧
  4 * (Staged.RqQ Q n j a) ^ 2 * rppRadWCubeSharpQ n j k ρ M W_lo W_hi ≤
    ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2

/-- Sharp full `W`-sliced Lemma R++ certificate predicate for `q_cube(u)`. -/
def RppAllOKWCubeSharpQ (Q ρmin n j s a M : ℕ) (W_lo W_hi : ℚ) : Prop :=
  0 < Q ∧ 0 < M ∧
  2 < Staged.denQ Q n j a ∧
  (∀ ρ : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 →
    ∀ k : ℕ, 1 ≤ k → k + j + 2 ≤ n + ρ →
      withinRppWCubeSharpQ Q n j k ρ a M W_lo W_hi) ∧
  withinRppWCubeSharpQ Q n j (n - s) (j - s + 1) a M W_lo W_hi ∧
  (1 ≤ s → (5 / 3 : ℚ) * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2)

/-- Pure-`ℕ` sharp `(k, ρ)` checker: handles `k = n` via `findTCeilWCube` (`O(log M)`) and
`k < n` via dyadic coarse-to-fine subdivision (`fuel = 14`, supporting `M ≤ 8192`). -/
def checkWithinNatWCubeSharp (Q n j k ρ a M wlNum wlDen whNum whDen : ℕ) : Bool :=
  let rNum := Q * j + a
  let n1 := n + 1
  if 2 * k > ρ * n1 then false
  else if rNum + 2 * Q ≥ Q * n1 then false
  else
    let dNum := Q * n1 - rNum
    let rhs1 := ρ * n1 - 2 * k
    let rhsSq := rhs1 * rhs1 * dNum * dNum
    let lhs0 := 4 * rNum * rNum
    let rmin := min ρ j
    if lhs0 * 5 * k * rmin ≤ 3 * rhsSq then true
    else if k == n then
      if n ≤ 1 then false
      else
        let qnNum :=
          if 5 * whNum ≤ 3 * whDen then (3 * n + 2) * M
          else
            let m := findTCeilWCube M (5 * whNum - 3 * whDen) (5 * whDen * (n - 1))
            5 * M + (n - 1) * (3 * M + 2 * m)
        let rminN := min (ρ - 1) j
        decide (lhs0 * qnNum * rminN ≤ 3 * M * rhsSq)
    else
      let okA :=
        if k == 1 then
          checkCellBlockWCube n 1 ρ j M wlNum wlDen whNum whDen rNum dNum true 0 1
        else
          checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum true 14 0 M
      if !okA then false
      else
        checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum false 14 0 M

/-- Pure-`ℕ` sharp single-row checker for `RppAllOKWCubeSharpQ`. -/
def rppAllOKWCubeSharpNat (Q ρmin n j s a M wlNum wlDen whNum whDen : ℕ) : Bool :=
  let rNum := Q * j + a
  let n1 := n + 1
  if Q == 0 || M == 0 || wlDen == 0 || whDen == 0 || whNum == 0 then false
  else if rNum + 2 * Q ≥ Q * n1 then false
  else
    let dNum := Q * n1 - rNum
    let okRho := (List.range (j - s + 2 - ρmin)).all fun dr =>
      let ρ := ρmin + dr
      let kHi := (n + ρ) - (j + 2)
      (List.range kHi).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          checkWithinNatWCubeSharp Q n j k ρ a M wlNum wlDen whNum whDen
        else true
    let okEdge := checkWithinNatWCubeSharp Q n j (n - s) (j - s + 1) a M wlNum wlDen whNum whDen
    let okS :=
      if 1 ≤ s then
        decide (20 * rNum * rNum ≤ 3 * (n - 1) * (n - 1) * dNum * dNum)
      else true
    okRho && okEdge && okS

/-- `(s, a)`-compressed pure-`ℕ` sharp table checker auxiliary for `RppAllOKWCubeSharpQ`. -/
def rppPassTableFastWCubeSharpQAux (Q ρmin M wlNum wlDen whNum whDen : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKWCubeSharpNat Q ρmin n j s a M wlNum wlDen whNum whDen &&
      rppPassTableFastWCubeSharpQAux Q ρmin M wlNum wlDen whNum whDen (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let rNum := Q * j + a
      let n1 := n + 1
      if rNum + 2 * Q ≥ Q * n1 then false
      else
        let dNum := Q * n1 - rNum
        let okEdge := checkWithinNatWCubeSharp Q n j (n - s) (j - s + 1) a M wlNum wlDen whNum whDen
        let okS :=
          if 1 ≤ s then
            decide (20 * rNum * rNum ≤ 3 * (n - 1) * (n - 1) * dNum * dNum)
          else true
        okEdge && okS &&
          rppPassTableFastWCubeSharpQAux Q ρmin M wlNum wlDen whNum whDen (some (pn, pj, ps, pa)) rest
    else
      rppAllOKWCubeSharpNat Q ρmin n j s a M wlNum wlDen whNum whDen &&
        rppPassTableFastWCubeSharpQAux Q ρmin M wlNum wlDen whNum whDen (some (n, j, s, a)) rest

/-- Pure-`ℕ` dyadic (`M ≤ 8192`) + `(s, a)`-compressed + sharp `k = n` table verifier. -/
def rppPassTableFastWCubeSharpQ (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  rppPassTableFastWCubeSharpQAux Q ρmin M wlNum wlDen whNum whDen none rows

private theorem rQ_eq_nat_div_sharp {Q n j a : ℕ} (hQ : 0 < Q)
    (hden : Q * j + a + 2 * Q < Q * (n + 1)) :
    Staged.RqQ Q n j a =
      ((Q * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ)) := by
  have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hden_pos : (0 : ℚ) < ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) =
      (Q : ℚ) * ((n : ℚ) + 1) - ((Q : ℚ) * (j : ℚ) + (a : ℚ)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hden_ne : (Q : ℚ) * ((n : ℚ) + 1) - ((Q : ℚ) * (j : ℚ) + (a : ℚ)) ≠ 0 := by
    rw [← hsub]; exact hden_pos.ne'
  unfold Staged.RqQ Staged.deltaqQ Staged.gq Staged.denQ
  rw [hsub]; push_cast
  have hden_eq : (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / (Q : ℚ) =
      ((Q : ℚ) * ((n : ℚ) + 1) - ((Q : ℚ) * (j : ℚ) + (a : ℚ))) / (Q : ℚ) := by
    field_simp [hQ0]; ring
  rw [hden_eq]; field_simp [hQ0, hden_ne]; ring

private theorem denQ_gt_two_of_nat_sharp {Q n j a : ℕ} (hQ : 0 < Q)
    (hden : Q * j + a + 2 * Q < Q * (n + 1)) :
    (2 : ℚ) < Staged.denQ Q n j a := by
  unfold Staged.denQ
  have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hcast : ((Q * j + a + 2 * Q : ℕ) : ℚ) < ((Q * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hden
  push_cast at hcast
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt]
  have hdiv : ((j : ℚ) + (a : ℚ) / (Q : ℚ)) + 2 < (n : ℚ) + 1 := by
    have := (div_lt_div_iff_of_pos_right hQpos).mpr hcast
    field_simp [hQpos.ne'] at this ⊢
    linarith
  linarith

private theorem coloop_ok_of_nat_sharp {Q n j a : ℕ} (hQ : 0 < Q)
    (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (hokS : 20 * (Q * j + a) * (Q * j + a) ≤
      3 * (n - 1) * (n - 1) * (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) :
    (5 / 3 : ℚ) * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2 := by
  rw [rQ_eq_nat_div_sharp hQ hden_lt]
  have hn_ge1 : 1 ≤ n := by nlinarith
  have hsub1 : (1 / 2 : ℚ) - 1 / ((n : ℚ) + 1) = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
    rw [Nat.cast_sub hn_ge1]; push_cast; field_simp; ring
  rw [hsub1, div_pow, div_pow]
  set rN := Q * j + a
  set dN := Q * (n + 1) - rN
  have hdN_pos : 0 < dN := by omega
  have hq : ((20 * rN * rN : ℕ) : ℚ) ≤ ((3 * (n - 1) * (n - 1) * dN * dN : ℕ) : ℚ) := by
    exact_mod_cast hokS
  push_cast at hq
  have hden1 : (0 : ℚ) < 3 * (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2 := by positivity
  have hden2 : (0 : ℚ) < (2 * ((n + 1 : ℕ) : ℚ)) ^ 2 := by positivity
  rw [show (5 / 3 : ℚ) * ((rN : ℚ) ^ 2 / (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2) =
        (5 * (rN : ℚ) ^ 2) / (3 * (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2) by ring,
      div_le_div_iff₀ hden1 hden2]
  nlinarith [sq_nonneg ((n + 1 : ℕ) : ℚ)]

private theorem phiUpNWCubeQ_eq_nat {n ρ j M whNum whDen : ℕ}
    (hM : 0 < M) (hwhD : 0 < whDen) (hn2 : 2 ≤ n) :
    phiUpNWCubeQ n ρ j M ((whNum : ℚ) / (whDen : ℚ)) =
      (((if 5 * whNum ≤ 3 * whDen then (3 * n + 2) * M
         else 5 * M + (n - 1) * (3 * M + 2 * findTCeilWCube M (5 * whNum - 3 * whDen) (5 * whDen * (n - 1))) : ℕ) : ℚ) /
        ((3 * M : ℕ) : ℚ)) * ((min (ρ - 1) j : ℕ) : ℚ) := by
  have hn1_not : ¬ n ≤ 1 := by omega
  unfold phiUpNWCubeQ
  simp only [hn1_not, ↓reduceIte]
  congr 1
  set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
  set wAvg : ℚ := max 0 (min (3 / 5 : ℚ) ((W_hi - 3 / 5 : ℚ) / ((n - 1 : ℕ) : ℚ)))
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hwhD_pos : (0 : ℚ) < (whDen : ℚ) := Nat.cast_pos.mpr hwhD
  have hn1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  by_cases hle : 5 * whNum ≤ 3 * whDen
  · simp only [hle, ↓reduceIte]
    have hW_le : W_hi ≤ 3 / 5 := by
      dsimp [W_hi]
      rw [div_le_div_iff₀ hwhD_pos (by norm_num)]
      have hq : ((5 * whNum : ℕ) : ℚ) ≤ ((3 * whDen : ℕ) : ℚ) := by exact_mod_cast hle
      push_cast at hq; linarith
    have havg0 : wAvg ≤ 0 := by
      dsimp [wAvg]
      refine max_le le_rfl ((min_le_right _ _).trans ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn1_pos.le
    have hq1 : qCubeOfWUpQ M wAvg = 1 := by
      unfold qCubeOfWUpQ; simp [hM.ne', havg0]
    rw [hq1, mul_one]
    have hnsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hnsub]; push_cast; field_simp [hM0]; ring
  · simp only [hle, ↓reduceIte]
    have hgt : 3 * whDen < 5 * whNum := Nat.lt_of_not_ge hle
    set wN : ℕ := 5 * whNum - 3 * whDen
    set wD : ℕ := 5 * whDen * (n - 1)
    have hwN_pos : 0 < wN := by omega
    have hn1_nat : 0 < n - 1 := by omega
    have hwD_pos : 0 < wD := by dsimp [wD]; positivity
    have hrem_eq : (W_hi - 3 / 5 : ℚ) / ((n - 1 : ℕ) : ℚ) = (wN : ℚ) / (wD : ℚ) := by
      dsimp [W_hi, wN, wD]
      rw [Nat.cast_sub (by omega : 3 * whDen ≤ 5 * whNum)]
      push_cast
      field_simp [hwhD_pos.ne', hn1_pos.ne']
    have hrem_pos : (0 : ℚ) < (wN : ℚ) / (wD : ℚ) := by positivity
    have hwAvg_pos : (0 : ℚ) < wAvg := by
      dsimp [wAvg]; rw [hrem_eq]
      exact lt_max_of_lt_right (lt_min (by norm_num) hrem_pos)
    have hm_eq : findTCeilWCube M wAvg.num.toNat wAvg.den = findTCeilWCube M wN wD := by
      have havg_rat : ((wAvg.num.toNat : ℚ) / (wAvg.den : ℚ)) = wAvg := by
        have hnum : (wAvg.num.toNat : ℤ) = wAvg.num :=
          Int.toNat_of_nonneg (Rat.num_nonneg.mpr hwAvg_pos.le)
        conv_rhs => rw [← Rat.num_div_den wAvg, ← hnum, Int.cast_natCast]
      by_cases hcap : 3 * wD ≤ 5 * wN
      · have hw_ge : (3 / 5 : ℚ) ≤ (wN : ℚ) / (wD : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hwD_pos)]
          have hq : ((3 * wD : ℕ) : ℚ) ≤ ((5 * wN : ℕ) : ℚ) := by exact_mod_cast hcap
          push_cast at hq; linarith
        have hwAvg_eq : wAvg = 3 / 5 := by
          dsimp [wAvg]; rw [hrem_eq, min_eq_left hw_ge, max_eq_right (by norm_num)]
        have h1 : findTCeilWCube M wAvg.num.toNat wAvg.den = M := by
          rw [hwAvg_eq]; unfold findTCeilWCube; norm_num
        have h2 : findTCeilWCube M wN wD = M := by
          unfold findTCeilWCube; simp [hcap]
        rw [h1, h2]
      · have hw_lt : (wN : ℚ) / (wD : ℚ) < 3 / 5 := by
          rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hwD_pos) (by norm_num)]
          have hq : ((5 * wN : ℕ) : ℚ) < ((3 * wD : ℕ) : ℚ) := by exact_mod_cast (Nat.lt_of_not_ge hcap)
          push_cast at hq; linarith
        have hwAvg_eq : wAvg = (wN : ℚ) / (wD : ℚ) := by
          dsimp [wAvg]; rw [hrem_eq, min_eq_right hw_lt.le, max_eq_right hrem_pos.le]
        have hcrossQ : ((wAvg.num.toNat : ℚ) / (wAvg.den : ℚ)) = (wN : ℚ) / (wD : ℚ) :=
          havg_rat.trans hwAvg_eq
        have hcross : wAvg.num.toNat * wD = wN * wAvg.den := by
          have hq := (div_eq_div_iff (Nat.cast_ne_zero.mpr wAvg.pos.ne')
            (Nat.cast_ne_zero.mpr hwD_pos.ne')).mp hcrossQ
          exact_mod_cast hq
        exact findTCeilWCube_congr_rat wAvg.pos hwD_pos hcross
    have hq_eq : qCubeOfWUpQ M wAvg =
        ((3 * M + 2 * findTCeilWCube M wN wD : ℕ) : ℚ) / ((3 * M : ℕ) : ℚ) := by
      unfold qCubeOfWUpQ
      simp only [hM.ne', not_le.mpr hwAvg_pos, ↓reduceIte, hm_eq]
      exact speedWeightCubeTQ_grid_eq_sharp M _ hM
    rw [hq_eq]
    push_cast
    field_simp [hM0]

private def checkCellBlockBranch (Q n j k ρ a whNum whDen wfaN wfaD qfbN qfbD : ℕ) : Bool :=
  let rNum := Q * j + a
  let n1 := n + 1
  let dNum := Q * n1 - rNum
  let rhs1 := ρ * n1 - 2 * k
  let rhsSq := rhs1 * rhs1 * dNum * dNum
  let lhs0 := 4 * rNum * rNum
  if (ρ == j + 1) = true then decide (lhs0 * qfbN * j ≤ rhsSq * qfbD)
  else
    let tailN := 5 * wfaN + 3 * (n - k) * wfaD
    let tailD := 5 * wfaD
    let (denN, denD) :=
      if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
    let gNum := wfaN * denD
    let gDen := wfaD * denN
    if ρ * gDen ≤ gNum then true
    else decide (lhs0 * qfbN * (ρ * gDen - gNum) ≤ rhsSq * qfbD * gDen)

private theorem checkCellBlockWCube_finish_branch {Q n j k ρ a whNum whDen : ℕ}
    (hQ : 0 < Q) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hlt : k < n) (h2k_le : 2 * k ≤ ρ * (n + 1)) (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (wfaN wfaD qfbN qfbD : ℕ) (hwfaD : 0 < wfaD) (hqfbD : 0 < qfbD)
    (hb : checkCellBlockBranch Q n j k ρ a whNum whDen wfaN wfaD qfbN qfbD = true) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      (if ρ = j + 1 then ((qfbN : ℚ) / (qfbD : ℚ)) * (j : ℚ)
       else ((qfbN : ℚ) / (qfbD : ℚ)) *
         ((ρ : ℚ) - rppGWCubeQ n k ((whNum : ℚ) / (whDen : ℚ)) ((wfaN : ℚ) / (wfaD : ℚ)))) ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  unfold checkCellBlockBranch at hb
  set rNum := Q * j + a
  set n1 := n + 1
  set dNum := Q * n1 - rNum
  set rhs1 := ρ * n1 - 2 * k
  set rhsSq := rhs1 * rhs1 * dNum * dNum
  set lhs0 := 4 * rNum * rNum
  set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
  have hdNum_pos : 0 < dNum := by omega
  have hrQ_eq := rQ_eq_nat_div_sharp hQ hden_lt
  have hrhs_eq : ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 =
      (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 := by
    have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_sub h2k_le]; dsimp [n1]; push_cast; field_simp [hn1_ne]
  have hWhi_pos : (0 : ℚ) < W_hi := div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
  have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := sq_nonneg _
  have finish_rat : ∀ (qN qD mN mD : ℕ), 0 < qD → 0 < mD →
      lhs0 * qN * mN ≤ rhsSq * qD * mD →
      4 * (Staged.RqQ Q n j a) ^ 2 * (((qN : ℚ) / (qD : ℚ)) * ((mN : ℚ) / (mD : ℚ))) ≤
        ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
    intro qN qD mN mD hqD hmD hnat
    rw [hrQ_eq, hrhs_eq]
    have hq : ((lhs0 * qN * mN : ℕ) : ℚ) ≤ ((rhsSq * qD * mD : ℕ) : ℚ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg ((n + 1 : ℕ) : ℚ))
    rw [div_pow, div_pow]
    have hrew : 4 * ((rNum : ℚ) ^ 2 / (((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2) *
          (((qN : ℚ) / (qD : ℚ)) * ((mN : ℚ) / (mD : ℚ))) =
        (4 * (rNum : ℚ) ^ 2 * (qN : ℚ) * (mN : ℚ)) /
          ((((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2 * (qD : ℚ) * (mD : ℚ)) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have hL : 4 * (rNum : ℚ) ^ 2 * (qN : ℚ) * (mN : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 =
        ((lhs0 * qN * mN : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 := by dsimp [lhs0]; push_cast; ring
    have hR : ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 *
          ((((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2 * (qD : ℚ) * (mD : ℚ)) =
        ((rhsSq * qD * mD : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 := by
      dsimp [rhsSq, rhs1, n1]; push_cast; ring
    rw [hL, hR]; exact hmul
  by_cases hρj : ρ = j + 1
  · simp only [hρj, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hb ⊢
    have hb_nat : lhs0 * qfbN * j ≤ rhsSq * qfbD * 1 := by
      simpa [hρj, mul_one, lhs0, rhsSq, rhs1, dNum, n1, rNum] using hb
    simpa [hρj] using finish_rat qfbN qfbD j 1 hqfbD one_pos hb_nat
  · have hbeq : (ρ == j + 1) = false := beq_false_of_ne hρj
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hρj] at hb ⊢
    set tailN := 5 * wfaN + 3 * (n - k) * wfaD
    set tailD := 5 * wfaD
    have htailD_pos : 0 < tailD := by positivity
    have htailQ : ((wfaN : ℚ) / (wfaD : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) =
        (tailN : ℚ) / (tailD : ℚ) := by
      dsimp [tailN, tailD]; push_cast; field_simp [(Nat.cast_pos.mpr hwfaD).ne']
    set denN := if whNum * tailD ≤ tailN * whDen then whNum else tailN
    set denD := if whNum * tailD ≤ tailN * whDen then whDen else tailD
    have hdenN_pos : 0 < denN := by
      dsimp [denN]; split_ifs
      · exact hwhPos
      · have : 0 < n - k := Nat.sub_pos_of_lt hlt
        have : 0 < 3 * (n - k) * wfaD := by positivity
        dsimp [tailN]; omega
    have hdenD_pos : 0 < denD := by dsimp [denD]; split_ifs <;> assumption
    have hmin_eq : min W_hi (((wfaN : ℚ) / (wfaD : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)) =
        (denN : ℚ) / (denD : ℚ) := by
      rw [htailQ]; dsimp [denN, denD]
      by_cases hcmp : whNum * tailD ≤ tailN * whDen
      · simp only [hcmp, ↓reduceIte]
        apply min_eq_left
        dsimp [W_hi]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwhDen) (Nat.cast_pos.mpr htailD_pos)]
        exact_mod_cast hcmp
      · simp only [hcmp, ↓reduceIte]
        apply min_eq_right
        dsimp [W_hi]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr htailD_pos) (Nat.cast_pos.mpr hwhDen)]
        exact_mod_cast (Nat.lt_of_not_ge hcmp).le
    have hgW_eq : rppGWCubeQ n k W_hi ((wfaN : ℚ) / (wfaD : ℚ)) =
        ((wfaN * denD : ℕ) : ℚ) / ((wfaD * denN : ℕ) : ℚ) := by
      unfold rppGWCubeQ; simp only [not_le.mpr hWhi_pos, ↓reduceIte]; rw [hmin_eq]
      push_cast
      field_simp [(Nat.cast_pos.mpr hwfaD).ne', (Nat.cast_pos.mpr hdenN_pos).ne',
        (Nat.cast_pos.mpr hdenD_pos).ne']
    set gNum := wfaN * denD
    set gDen := wfaD * denN
    have hgDen_pos : 0 < gDen := Nat.mul_pos hwfaD hdenN_pos
    rw [hgW_eq]
    by_cases hneg : ρ * gDen ≤ gNum
    · have hdiff_le : (ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (Nat.cast_pos.mpr hgDen_pos)]; exact_mod_cast hneg
      have h1 : 0 ≤ 4 * (Staged.RqQ Q n j a) ^ 2 * ((qfbN : ℚ) / (qfbD : ℚ)) := by positivity
      have h2 : 4 * (Staged.RqQ Q n j a) ^ 2 *
          (((qfbN : ℚ) / (qfbD : ℚ)) * ((ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ))) =
          (4 * (Staged.RqQ Q n j a) ^ 2 * ((qfbN : ℚ) / (qfbD : ℚ))) *
            ((ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ)) := by ring
      rw [h2]; exact (mul_nonpos_of_nonneg_of_nonpos h1 hdiff_le).trans hrhs_nn
    · have hb' : lhs0 * qfbN * (ρ * gDen - gNum) ≤ rhsSq * qfbD * gDen := by
        by_cases hcmp : whNum * tailD ≤ tailN * whDen
        · simp only [hcmp, ↓reduceIte] at hb
          have hdn : denN = whNum := by simp [denN, hcmp]
          have hdd : denD = whDen := by simp [denD, hcmp]
          have hneg' : ¬ ρ * (wfaD * whNum) ≤ wfaN * whDen := by simpa [gNum, gDen, hdn, hdd] using hneg
          simp only [hneg', ↓reduceIte, decide_eq_true_eq] at hb
          simpa [gNum, gDen, hdn, hdd] using hb
        · simp only [hcmp, ↓reduceIte] at hb
          have hdn : denN = tailN := by simp [denN, hcmp]
          have hdd : denD = tailD := by simp [denD, hcmp]
          have hneg' : ¬ ρ * (wfaD * tailN) ≤ wfaN * tailD := by simpa [gNum, gDen, hdn, hdd] using hneg
          simp only [hneg', ↓reduceIte, decide_eq_true_eq] at hb
          simpa [gNum, gDen, hdn, hdd] using hb
      have hdiff_eq : (ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ) =
          ((ρ * gDen - gNum : ℕ) : ℚ) / (gDen : ℚ) := by
        rw [Nat.cast_sub (Nat.le_of_not_ge hneg)]; push_cast
        field_simp [(Nat.cast_pos.mpr hgDen_pos).ne']
      rw [hdiff_eq]
      exact finish_rat qfbN qfbD (ρ * gDen - gNum) gDen hqfbD hgDen_pos hb'

private theorem checkCellBlockWCube_val_le {Q n j k ρ a : ℕ} {W_hi q1 q2 w1 w2 : ℚ}
    (hlt : k < n) (hWhi_pos : 0 < W_hi)
    (hq1 : 0 ≤ q1) (hq12 : q1 ≤ q2) (hw1 : 0 ≤ w1) (hw12 : w1 ≤ w2)
    (hbound : 4 * (Staged.RqQ Q n j a) ^ 2 *
      (if ρ = j + 1 then q2 * (j : ℚ) else q2 * ((ρ : ℚ) - rppGWCubeQ n k W_hi w1)) ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      (if ρ = j + 1 then q1 * (j : ℚ) else q1 * ((ρ : ℚ) - rppGWCubeQ n k W_hi w2)) ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := sq_nonneg _
  by_cases hρj : ρ = j + 1
  · simp only [hρj, ↓reduceIte] at hbound ⊢
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq12 (Nat.cast_nonneg j)) (by positivity)).trans hbound
  · simp only [hρj, ↓reduceIte] at hbound ⊢
    have hg : rppGWCubeQ n k W_hi w1 ≤ rppGWCubeQ n k W_hi w2 := by
      have hR := rppGWCube_mono_wF hlt (W_hi := (W_hi : ℝ)) (a := (w1 : ℝ)) (b := (w2 : ℝ))
        (by exact_mod_cast hWhi_pos) (by exact_mod_cast hw1) (by exact_mod_cast hw12)
      rw [← rppGWCubeQ_cast hlt.le, ← rppGWCubeQ_cast hlt.le] at hR
      exact_mod_cast hR
    by_cases hd : (ρ : ℚ) - rppGWCubeQ n k W_hi w2 ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hq1 hd)).trans hrhs_nn
    · push Not at hd
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hq12 (by linarith) hd.le (le_trans hq1 hq12)) (by positivity)).trans hbound

private theorem checkCellBlockWCube_false_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hlt : k < n) (h2k_le : 2 * k ≤ ρ * (n + 1)) (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (lo hi : ℕ)
    (hblk : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) false lo hi = true)
    (m : ℕ) (hlo : lo ≤ m) (hm_hi : m < hi) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      phiCellWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) false m ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  set W_lo : ℚ := (wlNum : ℚ) / (wlDen : ℚ)
  set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
  have hWhi_pos : (0 : ℚ) < W_hi := div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hloQ : (lo : ℚ) / (M : ℚ) ≤ (m : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hM_pos.le
  have hhiQ : ((m + 1 : ℕ) : ℚ) / (M : ℚ) ≤ (hi : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ hi)) hM_pos.le
  have hw_mono : ∀ {x y : ℚ}, 0 ≤ x → x ≤ y → rppWCubeTQ x ≤ rppWCubeTQ y := fun {x y} hx hxy => by
    have hR := rppWCubeT_mono (a := (x : ℝ)) (b := (y : ℝ)) (by exact_mod_cast hx) (by exact_mod_cast hxy)
    rw [← rppWCubeTQ_cast, ← rppWCubeTQ_cast] at hR
    exact_mod_cast hR
  have hwa_le := hw_mono (by positivity) hloQ
  have hwb_le := hw_mono (by positivity) hhiQ
  have hqb_le : speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) := by
    unfold speedWeightCubeTQ; linarith
  have hwa_eq := rppWCubeTQ_grid_eq_sharp M lo hM
  have hwb_eq := rppWCubeTQ_grid_eq_sharp M hi hM
  have hqb_eq := speedWeightCubeTQ_grid_eq_sharp M hi hM
  have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := sq_nonneg _
  unfold checkCellBlockWCube at hblk
  unfold phiCellWCubeQ
  simp only [Bool.false_eq_true, ↓reduceIte] at hblk ⊢
  set waN := 3 * (lo * lo * lo) * (lo * lo * lo)
  set waD := ((M * M) * (M * M) * M) * (3 * M + 2 * lo)
  set wbN := 3 * (hi * hi * hi) * (hi * hi * hi)
  set wbD := ((M * M) * (M * M) * M) * (3 * M + 2 * hi)
  set qbN := 3 * M + 2 * hi
  have hwaD_pos : 0 < waD := by positivity
  have hwbD_pos : 0 < wbD := by positivity
  have hqD_pos : 0 < 3 * M := by positivity
  have hwfa_eq : (k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) = ((k * waN : ℕ) : ℚ) / (waD : ℚ) := by
    rw [hwa_eq]; push_cast; ring
  have hwfb_eq : (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) = ((k * wbN : ℕ) : ℚ) / (wbD : ℚ) := by
    rw [hwb_eq]; push_cast; ring
  have hqfb_eq : (k : ℚ) * speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) =
      ((k * qbN : ℕ) : ℚ) / ((3 * M : ℕ) : ℚ) := by
    rw [hqb_eq]; push_cast; ring
  by_cases hfeas :
      (k : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) + 3 / 5 ≤ W_hi ∧
      W_lo ≤ (k : ℚ) * rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)
  · simp only [hfeas, and_self, ↓reduceIte]
    have hm1 : (k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤ (k : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) :=
      mul_le_mul_of_nonneg_left hwa_le (Nat.cast_nonneg k)
    have hm2 : (k : ℚ) * rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) :=
      mul_le_mul_of_nonneg_left hwb_le (Nat.cast_nonneg k)
    have hfeas_blk :
        (k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) + 3 / 5 ≤ W_hi ∧
        W_lo ≤ (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) :=
      ⟨by linarith [hfeas.1, hm1], by linarith [hfeas.2, hm2]⟩
    have hfnat : (5 * (k * waN) + 3 * waD) * whDen ≤ whNum * (5 * waD) ∧
        wlNum * (5 * wbD) ≤ (5 * k * wbN + 3 * (n - k) * wbD) * wlDen := by
      rw [hwfa_eq, hwfb_eq] at hfeas_blk; dsimp [W_lo, W_hi] at hfeas_blk
      have hL1 : ((k * waN : ℕ) : ℚ) / (waD : ℚ) + 3 / 5 =
          ((5 * (k * waN) + 3 * waD : ℕ) : ℚ) / ((5 * waD : ℕ) : ℚ) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hwaD_pos).ne']
      have hL2 : ((k * wbN : ℕ) : ℚ) / (wbD : ℚ) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) =
          ((5 * k * wbN + 3 * (n - k) * wbD : ℕ) : ℚ) / ((5 * wbD : ℕ) : ℚ) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hwbD_pos).ne']
      rw [hL1, hL2, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hwhDen),
          div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (by positivity)] at hfeas_blk
      exact ⟨by exact_mod_cast hfeas_blk.1, by exact_mod_cast hfeas_blk.2⟩
    have hblk' : checkCellBlockBranch Q n j k ρ a whNum whDen (k * waN) waD (k * qbN) (3 * M) = true := by
      have hft : decide ((5 * (k * waN) + 3 * waD) * whDen ≤ whNum * (5 * waD) ∧
          wlNum * (5 * wbD) ≤ (5 * k * wbN + 3 * (n - k) * wbD) * wlDen) = true := decide_eq_true hfnat
      change (if !decide ((5 * (k * waN) + 3 * waD) * whDen ≤ whNum * (5 * waD) ∧
          wlNum * (5 * wbD) ≤ (5 * k * wbN + 3 * (n - k) * wbD) * wlDen) then true
        else checkCellBlockBranch Q n j k ρ a whNum whDen (k * waN) waD (k * qbN) (3 * M)) = true at hblk
      rw [hft] at hblk
      exact hblk
    have hfb := checkCellBlockWCube_finish_branch hQ hwhDen hwhPos hlt h2k_le hden_lt
      (k * waN) waD (k * qbN) (3 * M) hwaD_pos hqD_pos hblk'
    rw [← hwfa_eq, ← hqfb_eq] at hfb
    have hwa_nn : (0 : ℚ) ≤ rppWCubeTQ ((lo : ℚ) / (M : ℚ)) := by
      unfold rppWCubeTQ speedWeightCubeTQ; positivity
    have hqb_nn : (0 : ℚ) ≤ speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
      unfold speedWeightCubeTQ; positivity
    exact checkCellBlockWCube_val_le hlt hWhi_pos (by positivity)
      (mul_le_mul_of_nonneg_left hqb_le (Nat.cast_nonneg k))
      (by positivity) (mul_le_mul_of_nonneg_left hwa_le (Nat.cast_nonneg k)) hfb
  · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn

private theorem checkCellBlockWCube_true_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hlt : k < n) (h2k_le : 2 * k ≤ ρ * (n + 1)) (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (lo hi : ℕ)
    (hblk : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) true lo hi = true)
    (m : ℕ) (hlo : lo ≤ m) (hm_hi : m < hi) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      phiCellWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) true m ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  set W_lo : ℚ := (wlNum : ℚ) / (wlDen : ℚ)
  set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
  have hWhi_pos : (0 : ℚ) < W_hi := div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hloQ : (lo : ℚ) / (M : ℚ) ≤ (m : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hM_pos.le
  have hhiQ : ((m + 1 : ℕ) : ℚ) / (M : ℚ) ≤ (hi : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ hi)) hM_pos.le
  have hw_mono : ∀ {x y : ℚ}, 0 ≤ x → x ≤ y → rppWCubeTQ x ≤ rppWCubeTQ y := fun {x y} hx hxy => by
    have hR := rppWCubeT_mono (a := (x : ℝ)) (b := (y : ℝ)) (by exact_mod_cast hx) (by exact_mod_cast hxy)
    rw [← rppWCubeTQ_cast, ← rppWCubeTQ_cast] at hR
    exact_mod_cast hR
  have hwa_le := hw_mono (by positivity) hloQ
  have hwb_le := hw_mono (by positivity) hhiQ
  have hqb_le : speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) := by
    unfold speedWeightCubeTQ; linarith
  have hwa_eq := rppWCubeTQ_grid_eq_sharp M lo hM
  have hwb_eq := rppWCubeTQ_grid_eq_sharp M hi hM
  have hqb_eq := speedWeightCubeTQ_grid_eq_sharp M hi hM
  have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := sq_nonneg _
  unfold checkCellBlockWCube at hblk
  unfold phiCellWCubeQ
  simp only [↓reduceIte] at hblk ⊢
  by_cases hk1 : k = 1
  · subst hk1; simp only [beq_self_eq_true, ↓reduceIte] at hblk ⊢
    by_cases hfeas : (3 / 5 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (3 / 5 : ℚ)
    · simp only [hfeas, and_self, ↓reduceIte]
      have hfnat : 3 * whDen ≤ 5 * whNum ∧ 5 * wlNum ≤ 3 * n * wlDen := by
        dsimp [W_lo, W_hi] at hfeas
        have h1 : ((3 * whDen : ℕ) : ℚ) ≤ ((5 * whNum : ℕ) : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hwhDen)] at hfeas; push_cast; linarith [hfeas.1]
        have h2 : ((5 * wlNum : ℕ) : ℚ) ≤ ((3 * n * wlDen : ℕ) : ℚ) := by
          have h2' := hfeas.2
          rw [show (n : ℚ) * (3 / 5 : ℚ) = ((3 * n : ℕ) : ℚ) / (5 : ℚ) by push_cast; ring,
              div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (by norm_num)] at h2'
          push_cast at h2' ⊢; linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hblk' : checkCellBlockBranch Q n j 1 ρ a whNum whDen 3 5 5 3 = true := by
        have hft : decide (3 * whDen ≤ 5 * whNum ∧ 5 * wlNum ≤ 3 * n * wlDen) = true := decide_eq_true hfnat
        change (if !decide (3 * whDen ≤ 5 * whNum ∧ 5 * wlNum ≤ 3 * n * wlDen) then true
          else checkCellBlockBranch Q n j 1 ρ a whNum whDen 3 5 5 3) = true at hblk
        rw [hft] at hblk
        exact hblk
      simpa using checkCellBlockWCube_finish_branch hQ hwhDen hwhPos hlt h2k_le hden_lt
        3 5 5 3 (by norm_num) (by norm_num) hblk'
    · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn
  · have hk1b : (k == 1) = false := beq_false_of_ne hk1
    simp only [hk1, hk1b, Bool.false_eq_true, ↓reduceIte] at hblk ⊢
    set waN := 3 * (lo * lo * lo) * (lo * lo * lo)
    set waD := ((M * M) * (M * M) * M) * (3 * M + 2 * lo)
    set wbN := 3 * (hi * hi * hi) * (hi * hi * hi)
    set wbD := ((M * M) * (M * M) * M) * (3 * M + 2 * hi)
    set qbN := 3 * M + 2 * hi
    set wfaN := 3 * waD + 5 * (k - 1) * waN
    set wfaD := 5 * waD
    set wfbN := 3 * wbD + 5 * (k - 1) * wbN
    set wfbD := 5 * wbD
    set tbN := wfbN + 3 * (n - k) * wbD
    set qfbN := 5 * M + (k - 1) * qbN
    have hwaD_pos : 0 < waD := by positivity
    have hwbD_pos : 0 < wbD := by positivity
    have hwfaD_pos : 0 < wfaD := by positivity
    have hwfbD_pos : 0 < wfbD := by positivity
    have hqD_pos : 0 < 3 * M := by positivity
    have hwfa_eq : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) =
        (wfaN : ℚ) / (wfaD : ℚ) := by
      rw [hwa_eq]; dsimp [wfaN, wfaD]; push_cast; field_simp [(Nat.cast_pos.mpr hwaD_pos).ne']
    have htb_eq : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) +
        ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) = (tbN : ℚ) / (wfbD : ℚ) := by
      rw [hwb_eq]; dsimp [tbN, wfbN, wfbD]; push_cast; field_simp [(Nat.cast_pos.mpr hwbD_pos).ne']
    have hqfb_eq : (5 / 3 : ℚ) + ((k - 1 : ℕ) : ℚ) * speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) =
        (qfbN : ℚ) / ((3 * M : ℕ) : ℚ) := by
      rw [hqb_eq]; dsimp [qfbN]; push_cast; field_simp [(Nat.cast_pos.mpr hM).ne']
    by_cases hfeas :
        (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) ≤ W_hi ∧
        W_lo ≤ (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) +
          ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)
    · simp only [hfeas, and_self, ↓reduceIte]
      have hm1 : ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤
          ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) :=
        mul_le_mul_of_nonneg_left hwa_le (Nat.cast_nonneg (k - 1))
      have hm2 : ((k - 1 : ℕ) : ℚ) * rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤
          ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) :=
        mul_le_mul_of_nonneg_left hwb_le (Nat.cast_nonneg (k - 1))
      have hfeas_blk :
          (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
          W_lo ≤ (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) +
            ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) :=
        ⟨by linarith [hfeas.1, hm1], by linarith [hfeas.2, hm2]⟩
      have hfnat : wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen := by
        rw [hwfa_eq, htb_eq] at hfeas_blk; dsimp [W_lo, W_hi] at hfeas_blk
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwfaD_pos) (Nat.cast_pos.mpr hwhDen),
            div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (Nat.cast_pos.mpr hwfbD_pos)] at hfeas_blk
        exact ⟨by exact_mod_cast hfeas_blk.1, by exact_mod_cast hfeas_blk.2⟩
      have hblk' : checkCellBlockBranch Q n j k ρ a whNum whDen wfaN wfaD qfbN (3 * M) = true := by
        have hft : decide (wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen) = true := decide_eq_true hfnat
        change (if !decide (wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen) then true
          else checkCellBlockBranch Q n j k ρ a whNum whDen wfaN wfaD qfbN (3 * M)) = true at hblk
        rw [hft] at hblk
        exact hblk
      have hfb := checkCellBlockWCube_finish_branch hQ hwhDen hwhPos hlt h2k_le hden_lt
        wfaN wfaD qfbN (3 * M) hwfaD_pos hqD_pos hblk'
      rw [← hwfa_eq, ← hqfb_eq] at hfb
      have hwa_nn : (0 : ℚ) ≤ rppWCubeTQ ((lo : ℚ) / (M : ℚ)) := by
        unfold rppWCubeTQ speedWeightCubeTQ; positivity
      have hqb_nn : (0 : ℚ) ≤ speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
        unfold speedWeightCubeTQ; positivity
      have hq_le' : (5 / 3 : ℚ) + ((k - 1 : ℕ) : ℚ) * speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤
          (5 / 3 : ℚ) + ((k - 1 : ℕ) : ℚ) * speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) := by
        have := mul_le_mul_of_nonneg_left hqb_le (Nat.cast_nonneg (k - 1)); linarith
      have hw_le' : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤
          (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) := by linarith [hm1]
      exact checkCellBlockWCube_val_le hlt hWhi_pos (by positivity) hq_le' (by positivity) hw_le' hfb
    · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn

private theorem checkCellBlockWCube_sound_sharp {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hlt : k < n) (h2k_le : 2 * k ≤ ρ * (n + 1)) (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (isCaseA : Bool) (lo hi : ℕ)
    (hblk : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = true)
    (m : ℕ) (hlo : lo ≤ m) (hm_hi : m < hi) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      phiCellWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA m ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  cases isCaseA
  · exact checkCellBlockWCube_false_sound hQ hM hwlDen hwhDen hwhPos hlt h2k_le hden_lt lo hi hblk m hlo hm_hi
  · exact checkCellBlockWCube_true_sound hQ hM hwlDen hwhDen hwhPos hlt h2k_le hden_lt lo hi hblk m hlo hm_hi

private theorem checkCellDyadicWCube_sound_sharp {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hlt : k < n) (h2k_le : 2 * k ≤ ρ * (n + 1)) (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (isCaseA : Bool) (fuel : ℕ) :
    ∀ lo hi,
      checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen
        (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA fuel lo hi = true →
      ∀ m, lo ≤ m → m < hi →
        4 * (Staged.RqQ Q n j a) ^ 2 *
          phiCellWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA m ≤
          ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  induction fuel with
  | zero => intro _ _ hc; simp [checkCellDyadicWCube] at hc
  | succ fuel ih =>
    intro lo hi hc m hlo hm_hi
    unfold checkCellDyadicWCube at hc
    have hnot : ¬ hi ≤ lo := by omega
    simp only [hnot, ↓reduceIte] at hc
    by_cases hblk : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
        (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = true
    · exact checkCellBlockWCube_sound_sharp hQ hM hwlDen hwhDen hwhPos hlt h2k_le hden_lt
        isCaseA lo hi hblk m hlo hm_hi
    · have hbf : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
          (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = false :=
        Bool.eq_false_iff.mpr hblk
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hunit : hi ≤ lo + 1
      · simp only [hunit, ↓reduceIte] at hc; cases hc
      · simp only [hunit, ↓reduceIte, Bool.and_eq_true] at hc
        set mid := (lo + hi) / 2
        by_cases hltm : m < mid
        · exact ih lo mid hc.1 m hlo hltm
        · exact ih mid hi hc.2 m (Nat.le_of_not_lt hltm) hm_hi

private theorem checkWithinNatWCubeSharp_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn_le : k ≤ n)
    (hchk : checkWithinNatWCubeSharp Q n j k ρ a M wlNum wlDen whNum whDen = true) :
    withinRppWCubeSharpQ Q n j k ρ a M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  unfold checkWithinNatWCubeSharp at hchk
  set rNum := Q * j + a
  set n1 := n + 1
  by_cases h2k : 2 * k > ρ * n1
  · simp [n1, h2k] at hchk
  · have h2k_le : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt h2k
    by_cases hden : rNum + 2 * Q ≥ Q * n1
    · simp [rNum, n1, h2k, hden] at hchk
    · have hden_lt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_ge hden
      simp only [h2k, hden, ↓reduceIte] at hchk
      refine ⟨h2k_le, ?_⟩
      set dNum := Q * n1 - rNum
      set rhs1 := ρ * n1 - 2 * k
      set rhsSq := rhs1 * rhs1 * dNum * dNum
      set lhs0 := 4 * rNum * rNum
      set rmin := min ρ j
      have hdNum_pos : 0 < dNum := by omega
      have hrQ_eq := rQ_eq_nat_div_sharp hQ hden_lt
      have hrhs_eq : ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 =
          (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 := by
        have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
        rw [Nat.cast_sub h2k_le]; push_cast; field_simp [hn1_ne]
      have hcap_le : lhs0 * 5 * k * rmin ≤ 3 * rhsSq →
          4 * (Staged.RqQ Q n j a) ^ 2 * ((5 / 3 : ℚ) * (k : ℚ) * (min ρ j : ℚ)) ≤
            ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
        intro h
        rw [hrQ_eq, hrhs_eq]
        dsimp [lhs0, rhsSq, rhs1, dNum, n1, rNum, rmin] at h
        have h1 : 4 * ((Q * j + a : ℕ) / (((n + 1 : ℕ) : ℚ) * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ))) ^ 2 *
            ((5 / 3 : ℚ) * (k : ℚ) * ((min ρ j : ℕ) : ℚ)) =
            ((4 * (Q * j + a) * (Q * j + a) * 5 * k * min ρ j : ℕ) : ℚ) /
              (3 * (((n + 1 : ℕ) : ℚ) ^ 2 *
                ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) ^ 2)) := by
          push_cast; field_simp
        rw [show (min ρ j : ℚ) = ((min ρ j : ℕ) : ℚ) by exact (Nat.cast_min ρ j).symm,
            h1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq : ((4 * (Q * j + a) * (Q * j + a) * 5 * k * min ρ j : ℕ) : ℚ) ≤
            ((3 * ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) *
              (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) : ℕ) : ℚ) := by
          exact_mod_cast h
        have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg ((n + 1 : ℕ) : ℚ))
        have hR_eq : ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 *
              (3 * (((n + 1 : ℕ) : ℚ) ^ 2 * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) ^ 2)) =
            ((3 * ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) *
              (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) : ℕ) : ℚ) *
              ((n + 1 : ℕ) : ℚ) ^ 2 := by push_cast; ring
        rw [hR_eq]
        exact hmul
      by_cases hfast : lhs0 * 5 * k * rmin ≤ 3 * rhsSq
      · have hc := hcap_le hfast
        unfold rppRadWCubeSharpQ
        split_ifs <;> exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hc
      · simp only [hfast, ↓reduceIte] at hchk
        by_cases hkn : k = n
        · subst k
          simp only [beq_self_eq_true, ↓reduceIte] at hchk
          by_cases hn1 : n ≤ 1
          · simp [hn1] at hchk
          · have hn2 : 2 ≤ n := by omega
            simp only [hn1, ↓reduceIte, decide_eq_true_eq] at hchk
            unfold rppRadWCubeSharpQ
            simp only [↓reduceIte]
            refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
            rw [phiUpNWCubeQ_eq_nat hM hwhDen hn2, hrQ_eq, hrhs_eq]
            set qnNum :=
              if 5 * whNum ≤ 3 * whDen then (3 * n + 2) * M
              else 5 * M + (n - 1) * (3 * M + 2 * findTCeilWCube M (5 * whNum - 3 * whDen) (5 * whDen * (n - 1)))
            set rminN := min (ρ - 1) j
            have hL1 : 4 * ((rNum : ℚ) / (((n + 1 : ℕ) : ℚ) * (dNum : ℚ))) ^ 2 *
                (((qnNum : ℚ) / ((3 * M : ℕ) : ℚ)) * (rminN : ℚ)) =
                ((lhs0 * qnNum * rminN : ℕ) : ℚ) /
                  (((3 * M : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) ^ 2 * (dNum : ℚ) ^ 2)) := by
              dsimp [lhs0]; push_cast; field_simp
            rw [hL1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            have hq : ((lhs0 * qnNum * rminN : ℕ) : ℚ) ≤ ((3 * M * rhsSq : ℕ) : ℚ) := by
              exact_mod_cast hchk
            have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg ((n + 1 : ℕ) : ℚ))
            have hR_eq : ((ρ * (n + 1) - 2 * n : ℕ) : ℚ) ^ 2 *
                  (((3 * M : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) ^ 2 * (dNum : ℚ) ^ 2)) =
                ((3 * M * rhsSq : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 := by
              dsimp [rhsSq, rhs1, n1]; push_cast; ring
            rw [hR_eq]
            exact hmul
        · have hknb : (k == n) = false := beq_false_of_ne hkn
          simp only [hknb, Bool.false_eq_true, ↓reduceIte] at hchk
          have hlt : k < n := lt_of_le_of_ne hkn_le hkn
          set okA := if (k == 1) = true then
            checkCellBlockWCube n 1 ρ j M wlNum wlDen whNum whDen rNum dNum true 0 1
          else checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum true 14 0 M
          have hokA : okA = true := by
            by_contra h0
            have h0' : okA = false := Bool.eq_false_iff.mpr h0
            simp [okA, h0'] at hchk
          have hokB : checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum false 14 0 M = true := by
            simpa [okA, hokA] using hchk
          unfold rppRadWCubeSharpQ
          simp only [hkn, ↓reduceIte]
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
          set W_lo : ℚ := (wlNum : ℚ) / (wlDen : ℚ)
          set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
          set R_sq : ℚ := 4 * (Staged.RqQ Q n j a) ^ 2
          set RHS : ℚ := ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2
          have foldl_max_le' : ∀ (l : List ℕ) (f : ℕ → ℚ) (init B : ℚ),
              init ≤ B → (∀ x ∈ l, f x ≤ B) →
              l.foldl (fun acc x => max acc (f x)) init ≤ B := by
            intro l f init B hinit hmem
            induction l generalizing init with
            | nil => exact hinit
            | cons x xs ih =>
              simp only [List.foldl_cons]
              exact ih (max init (f x)) (max_le hinit (hmem x List.mem_cons_self))
                (fun y hy => hmem y (List.mem_cons_of_mem x hy))
          by_cases hR0 : R_sq = 0
          · rw [hR0, zero_mul]; exact sq_nonneg _
          · have hR_pos : 0 < R_sq := lt_of_le_of_ne (by positivity) (Ne.symm hR0)
            rw [mul_comm R_sq, ← le_div_iff₀ hR_pos]
            unfold phiUpWCubeQ
            apply max_le
            · by_cases hk1 : k = 1
              · subst hk1
                simp only [↓reduceIte]
                simp only [okA, beq_self_eq_true, ↓reduceIte] at hokA
                have hc := checkCellBlockWCube_sound_sharp hQ hM hwlDen hwhDen hwhPos hlt h2k_le hden_lt
                  true 0 1 hokA 0 (le_refl 0) (by omega)
                exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)
              · simp only [hk1, ↓reduceIte]
                have hk1b : (k == 1) = false := beq_false_of_ne hk1
                simp only [okA, hk1b, Bool.false_eq_true, ↓reduceIte] at hokA
                refine foldl_max_le' (List.range M) _ 0 (RHS / R_sq) (by positivity) fun m hm => ?_
                have hc := checkCellDyadicWCube_sound_sharp hQ hM hwlDen hwhDen hwhPos hlt h2k_le hden_lt
                  true 14 0 M hokA m (Nat.zero_le m) (List.mem_range.mp hm)
                exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)
            · refine foldl_max_le' (List.range M) _ 0 (RHS / R_sq) (by positivity) fun m hm => ?_
              have hc := checkCellDyadicWCube_sound_sharp hQ hM hwlDen hwhDen hwhPos hlt h2k_le hden_lt
                false 14 0 M hokB m (Nat.zero_le m) (List.mem_range.mp hm)
              exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)

private theorem withinRppWCubeSharpQ_mono_a {Q n j k ρ a₁ a₂ M : ℕ} {W_lo W_hi : ℚ}
    (hQ : 0 < Q) (hden2 : 2 < Staged.denQ Q n j a₂) (ha : a₁ ≤ a₂)
    (hw : withinRppWCubeSharpQ Q n j k ρ a₂ M W_lo W_hi) :
    withinRppWCubeSharpQ Q n j k ρ a₁ M W_lo W_hi := by
  refine ⟨hw.1, ?_⟩
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hden_ge : Staged.denQ Q n j a₂ ≤ Staged.denQ Q n j a₁ := by
    unfold Staged.denQ
    have : (a₁ : ℚ) / (Q : ℚ) ≤ (a₂ : ℚ) / (Q : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha) hQ_pos.le
    linarith
  have hden2_pos : 0 < Staged.denQ Q n j a₂ := by linarith
  have hden1_pos : 0 < Staged.denQ Q n j a₁ := lt_of_lt_of_le hden2_pos hden_ge
  have hR_le : Staged.RqQ Q n j a₁ ≤ Staged.RqQ Q n j a₂ := by
    unfold Staged.RqQ Staged.deltaqQ
    have : 1 / Staged.denQ Q n j a₁ ≤ 1 / Staged.denQ Q n j a₂ :=
      one_div_le_one_div_of_le hden2_pos hden_ge
    linarith
  have hR1_nn : 0 ≤ Staged.RqQ Q n j a₁ := by
    unfold Staged.RqQ Staged.deltaqQ Staged.gq Staged.denQ
    have hle : (n : ℚ) + 1 - (j : ℚ) - (a₁ : ℚ) / (Q : ℚ) ≤ (n : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (j : ℚ) + (a₁ : ℚ) / (Q : ℚ) := by positivity
      linarith
    have := one_div_le_one_div_of_le hden1_pos hle
    unfold Staged.denQ at this
    linarith
  have hRsq : (Staged.RqQ Q n j a₁) ^ 2 ≤ (Staged.RqQ Q n j a₂) ^ 2 :=
    pow_le_pow_left₀ hR1_nn hR_le 2
  have hrad_nn : 0 ≤ rppRadWCubeSharpQ n j k ρ M W_lo W_hi := by
    unfold rppRadWCubeSharpQ
    split_ifs
    · refine le_min (by positivity) ?_
      unfold phiUpNWCubeQ
      split_ifs
      · positivity
      · have hq := (qCubeOfWUpQ_pos M
          (max 0 (min (3 / 5 : ℚ) ((W_hi - 3 / 5 : ℚ) / ((n - 1 : ℕ) : ℚ))))).le
        positivity
    · refine le_min (by positivity) ?_
      unfold phiUpWCubeQ
      exact le_trans (by
        have hmono : ∀ (l : List ℕ) (acc : ℚ),
            acc ≤ l.foldl (fun x y => max x (phiCellWCubeQ n k ρ j M W_lo W_hi false y)) acc := by
          intro l; induction l with
          | nil => intro acc; exact le_rfl
          | cons x xs ih => intro acc; simp only [List.foldl_cons]; exact (le_max_left acc _).trans (ih _)
        exact hmono (List.range M) 0) (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRsq (by norm_num)) hrad_nn).trans hw.2

private theorem rppAllOKWCubeSharpNat_sound {Q ρmin n j s a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hchk : rppAllOKWCubeSharpNat Q ρmin n j s a M wlNum wlDen whNum whDen = true) :
    RppAllOKWCubeSharpQ Q ρmin n j s a M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  unfold rppAllOKWCubeSharpNat at hchk
  have hzero_f : (Q == 0 || M == 0 || wlDen == 0 || whDen == 0 || whNum == 0) = false := by
    simp [hQ.ne', hM.ne', hwlDen.ne', hwhDen.ne', hwhPos.ne']
  simp only [hzero_f, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hden : Q * j + a + 2 * Q ≥ Q * (n + 1)
  · simp [hden] at hchk
  · have hden_lt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_ge hden
    simp only [hden, ↓reduceIte, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hokRho, hokEdge⟩, hokS⟩
    refine ⟨hQ, hM, denQ_gt_two_of_nat_sharp hQ hden_lt, ?_, ?_, ?_⟩
    · intro ρ hρlo hρhi k hk1 hkj
      have hdr : ρ - ρmin ∈ List.range (j - s + 2 - ρmin) := List.mem_range.mpr (by omega)
      have hρ_ok := List.all_eq_true.mp hokRho (ρ - ρmin) hdr
      have hρ_eq : ρmin + (ρ - ρmin) = ρ := by omega
      rw [hρ_eq] at hρ_ok
      have hdk : k - 1 ∈ List.range ((n + ρ) - (j + 2)) := List.mem_range.mpr (by omega)
      have hk_ok := List.all_eq_true.mp hρ_ok (k - 1) hdk
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq] at hk_ok
      simp only [hkj, ↓reduceIte] at hk_ok
      exact checkWithinNatWCubeSharp_sound hQ hM hwlDen hwhDen hwhPos (by omega) hk_ok
    · exact checkWithinNatWCubeSharp_sound hQ hM hwlDen hwhDen hwhPos (Nat.sub_le n s) hokEdge
    · intro hs1
      simp only [hs1, ↓reduceIte, decide_eq_true_eq] at hokS
      exact coloop_ok_of_nat_sharp hQ hden_lt hokS

private theorem rppPassTableFastWCubeSharpQAux_sound (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (rows : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOKWCubeSharpQ Q ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M
        ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ))) →
      rppPassTableFastWCubeSharpQAux Q ρmin M wlNum wlDen whNum whDen prev rows = true →
      ∀ e ∈ rows, RppAllOKWCubeSharpQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M
        ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  intro prev rows
  induction rows generalizing prev with
  | nil => intro _ _ e he; cases he
  | cons row rest ih =>
    rcases row with ⟨n, j, s, a⟩
    intro hprev hchk e he
    cases prev with
    | none =>
      unfold rppPassTableFastWCubeSharpQAux at hchk
      simp only [Bool.and_eq_true] at hchk
      have hrow := rppAllOKWCubeSharpNat_sound hQ hM hwlDen hwhDen hwhPos hchk.1
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hrow
      · exact ih (some (n, j, s, a)) (fun q hq => by cases hq; exact hrow) hchk.2 e hrest
    | some prevRow =>
      rcases prevRow with ⟨pn, pj, ps, pa⟩
      unfold rppPassTableFastWCubeSharpQAux at hchk
      by_cases hcomp : (n == pn && j == pj && decide (ps ≤ s) && decide (a ≤ pa)) = true
      · simp only [hcomp, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcomp
        rcases hcomp with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        by_cases hden : Q * j + a + 2 * Q ≥ Q * (n + 1)
        · simp [hden] at hchk
        · have hden_lt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_ge hden
          simp only [hden, ↓reduceIte, Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hokEdge, hokS⟩, hrest_chk⟩
          have hp_ok := hprev (n, j, ps, pa) rfl
          dsimp only at hp_ok
          have hrow : RppAllOKWCubeSharpQ Q ρmin n j s a M
              ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
            refine ⟨hQ, hM, denQ_gt_two_of_nat_sharp hQ hden_lt, ?_, ?_, ?_⟩
            · intro ρ hρlo hρhi k hk1 hkj
              exact withinRppWCubeSharpQ_mono_a hQ hp_ok.2.2.1 hpa
                (hp_ok.2.2.2.1 ρ hρlo (by omega) k hk1 hkj)
            · exact checkWithinNatWCubeSharp_sound hQ hM hwlDen hwhDen hwhPos (Nat.sub_le n s) hokEdge
            · intro hs1
              simp only [hs1, ↓reduceIte, decide_eq_true_eq] at hokS
              exact coloop_ok_of_nat_sharp hQ hden_lt hokS
          rcases List.mem_cons.mp he with rfl | hrest
          · exact hrow
          · exact ih (some (n, j, ps, pa)) hprev hrest_chk e hrest
      · simp only [hcomp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hrow := rppAllOKWCubeSharpNat_sound hQ hM hwlDen hwhDen hwhPos hchk.1
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hrow
        · exact ih (some (n, j, s, a)) (fun q hq => by cases hq; exact hrow) hchk.2 e hrest

/-- **Soundness of `rppPassTableFastWCubeSharpQ` (`rppPassTableFastWCubeSharpQ_sound`):**
Pure-`ℕ` dyadic (`M ≤ 8192`) + `(s, a)`-compressed + sharp `k = n` verification implies
`RppAllOKWCubeSharpQ` for every row. -/
theorem rppPassTableFastWCubeSharpQ_sound (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (rows : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFastWCubeSharpQ Q ρmin M wlNum wlDen whNum whDen rows = true) :
    ∀ e ∈ rows, RppAllOKWCubeSharpQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M
      ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) :=
  rppPassTableFastWCubeSharpQAux_sound Q ρmin M wlNum wlDen whNum whDen hQ hM hwlDen hwhDen hwhPos
    none rows (fun _ hp => by cases hp) h

/-- **Sharp `k = n` Leverage-Cost Bound (`sum_sqrt_cost_sq_le_rppWCubeSharp`):**
Upgrades `CubeRootMetricW.sum_sqrt_cost_sq_le_rppWCube` by replacing `if k = n then cap` with
`min cap (phiUpNWCubeQ n ρ j M W_hi)` via `sum_speedWeightCube_le_card_mul_of_avg` on
`Finset.univ.erase k₀`. -/
theorem sum_sqrt_cost_sq_le_rppWCubeSharp {n j k ρ M : ℕ} (hM : 0 < M)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hρ1 : 1 ≤ ρ) (hρj : ρ ≤ j + 1)
    {W_lo W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWCube u) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeightCube (u i)) u) ≤ j)
    (F : Finset (Fin n)) (hF_card : F.card = k)
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeightCube (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightCube_pos (u i)
    let L := V ⊓ wOrthogonal q u
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      (rppRadWCubeSharpQ n j k ρ M W_lo W_hi : ℝ) := by
  intro q hq L
  by_cases hkeq : k = n
  · obtain rfl : n = k := hkeq.symm
    have hF_univ : F = Finset.univ :=
      Finset.eq_univ_of_card F (by simpa using hF_card)
    have hbase := sum_sqrt_cost_sq_le_rppWCube hM hk1 le_rfl hρ1 hρj hu k₀ hk₀ hW_lo hW_hi
      V huV hL_rank F hF_card hF_rank
    unfold rppRadWCubeQ at hbase
    simp only [↓reduceIte] at hbase
    unfold rppRadWCubeSharpQ
    simp only [↓reduceIte, Rat.cast_min]
    refine le_min hbase ?_
    by_cases hn1 : n ≤ 1
    · unfold phiUpNWCubeQ
      simp only [hn1, ↓reduceIte]
      exact hbase
    · have hn2 : 2 ≤ n := by omega
      unfold phiUpNWCubeQ
      simp only [hn1, ↓reduceIte]
      have hu0 : u ≠ 0 := fun h0 => by
        have := congrFun h0 k₀; rw [hk₀] at this; norm_num at this
      have hCS : (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
          (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq F
          (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (leverageScore q hq L i))
        have hL_eq : ∑ i ∈ F, Real.sqrt (q i) * Real.sqrt (leverageScore q hq L i) =
            ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) :=
          Finset.sum_congr rfl fun i _ => (Real.sqrt_mul (hq i).le _).symm
        have hR1 : ∑ i ∈ F, Real.sqrt (q i) ^ 2 = ∑ i ∈ F, q i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq i).le
        have hR2 : ∑ i ∈ F, Real.sqrt (leverageScore q hq L i) ^ 2 =
            ∑ i ∈ F, leverageScore q hq L i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (leverageScore_nonneg q hq L i)
        rw [hL_eq, hR1, hR2] at h1; exact h1
      have hW_pos : 0 < totalWCube u :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) (totalWCube_bounds hu k₀ hk₀).1
      have hlev_sub := TorusRpp.sum_leverageScore_projOff_subset_le q hq V huV hu0 F
      have hlev_le_ρ1 : ∑ i ∈ F, leverageScore q hq L i ≤ ((ρ - 1 : ℕ) : ℝ) := by
        have hrankR : (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) ≤ (ρ : ℝ) := by
          exact_mod_cast hF_rank
        have hsumF : ∑ i ∈ F, rppWCube (u i) = totalWCube u := by rw [hF_univ]; rfl
        have h1 : ∑ i ∈ F, leverageScore q hq L i ≤ (ρ : ℝ) - (∑ i ∈ F, rppWCube (u i)) / totalWCube u := by
          simpa [L, rppWCube, totalWCube, q] using hlev_sub.trans (by linarith)
        rw [hsumF, div_self hW_pos.ne'] at h1
        rw [Nat.cast_sub hρ1, Nat.cast_one]
        exact h1
      have hlev_le_j : ∑ i ∈ F, leverageScore q hq L i ≤ (j : ℝ) := by
        have htot := sum_leverageScore q hq L
        have hsub_all : ∑ i ∈ F, leverageScore q hq L i ≤ ∑ i : Fin n, leverageScore q hq L i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => leverageScore_nonneg q hq L i
        have hL_dimR : (Module.finrank ℝ L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hL_rank
        linarith
      have hlev_min : ∑ i ∈ F, leverageScore q hq L i ≤ ((min (ρ - 1) j : ℕ) : ℝ) := by
        rw [Nat.cast_min]; exact le_min hlev_le_ρ1 hlev_le_j
      set F' : Finset (Fin n) := Finset.univ.erase k₀
      have hF'_card : F'.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      have hF'_ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set wbar : ℝ := (∑ i ∈ F', rppWCube (u i)) / ((n - 1 : ℕ) : ℝ)
      have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 3 / 5 := by
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i)) hn1_pos.le
        · rw [div_le_iff₀ hn1_pos]
          calc ∑ i ∈ F', rppWCube (u i) ≤ ∑ _i ∈ F', (3 / 5 : ℝ) :=
                Finset.sum_le_sum fun i _ => (rppWCube_bounds (hu i).1.le (hu i).2).2
            _ = (F'.card : ℝ) * (3 / 5 : ℝ) := by simp
            _ = (3 / 5 : ℝ) * ((n - 1 : ℕ) : ℝ) := by rw [hF'_card, mul_comm]
      have hsum_F' : ∑ i ∈ F', rppWCube (u i) = totalWCube u - 3 / 5 := by
        unfold totalWCube
        rw [← Finset.add_sum_erase Finset.univ (fun i => rppWCube (u i)) (Finset.mem_univ k₀),
            hk₀, rppWCube_one]
        ring
      set wAvgQ : ℚ := max 0 (min (3 / 5 : ℚ) ((W_hi - 3 / 5 : ℚ) / ((n - 1 : ℕ) : ℚ)))
      have hwbar_le_avg : wbar ≤ (wAvgQ : ℝ) := by
        dsimp [wAvgQ]
        push_cast
        refine le_max_of_le_right (le_min hwbar_bounds.2 ?_)
        dsimp [wbar]
        rw [hsum_F']
        exact div_le_div_of_nonneg_right (by linarith) hn1_pos.le
      rcases exists_rppWCubeT_eq hwbar_bounds.1 hwbar_bounds.2 with ⟨tbar, htbar0, htbar1, htbar_eq⟩
      have hq_avg := sum_speedWeightCube_le_card_mul_of_avg F' hF'_ne u
        (fun i _ => ⟨(hu i).1.le, (hu i).2⟩) htbar0 (by simpa [hF'_card, wbar] using htbar_eq)
      rw [hF'_card] at hq_avg
      have hq_ceil := speedWeightCubeT_le_qCubeOfWUpQ hM htbar0 htbar1 (htbar_eq.le.trans hwbar_le_avg)
      have hqF_le : ∑ i ∈ F, q i ≤ (5 / 3 : ℝ) + ((n - 1 : ℕ) : ℝ) * (qCubeOfWUpQ M wAvgQ : ℝ) := by
        rw [hF_univ, ← Finset.add_sum_erase Finset.univ q (Finset.mem_univ k₀)]
        have hqk0 : q k₀ = 5 / 3 := by dsimp [q]; rw [hk₀, speedWeightCube_one]
        rw [hqk0]
        have hmul := mul_le_mul_of_nonneg_left hq_ceil hn1_pos.le
        linarith
      have hq_nn : 0 ≤ ∑ i ∈ F, q i := Finset.sum_nonneg fun i _ => (hq i).le
      have hlev_nn : 0 ≤ ∑ i ∈ F, leverageScore q hq L i :=
        Finset.sum_nonneg fun i _ => leverageScore_nonneg q hq L i
      have hprod := mul_le_mul hqF_le hlev_min hlev_nn (by
        have : (0 : ℝ) < (qCubeOfWUpQ M wAvgQ : ℝ) := by exact_mod_cast qCubeOfWUpQ_pos M wAvgQ
        positivity)
      refine hCS.trans ?_
      simpa [wAvgQ, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast] using hprod
  · have hbase := sum_sqrt_cost_sq_le_rppWCube hM hk1 hkn hρ1 hρj hu k₀ hk₀ hW_lo hW_hi
      V huV hL_rank F hF_card hF_rank
    unfold rppRadWCubeSharpQ
    unfold rppRadWCubeQ at hbase
    simp only [hkeq, ↓reduceIte] at hbase ⊢
    exact hbase

end RppKeqNSharp

/-! ## §3  Lever 2A: Exact 1-Variable Calculus `H_W` (`checkCubeBotCalculusPos/Neg`) -/

section ExactCalculusHW

/-- Degree-4 Taylor lower bound on `exp(y)` for `y ≥ 0`: `1 + y + y²/2 + y³/6 + y⁴/24`. -/
def taylorExpLoStepQ (y : ℚ) : ℚ := 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24

/-- `K`-step Taylor lower bound on `exp(x)` for `x ≥ 0`: `(taylorExpLoStepQ (x / K))^K ≤ exp(x)`. -/
def taylorExpLoQ (K : ℕ) (x : ℚ) : ℚ := (taylorExpLoStepQ (x / (K : ℚ))) ^ K

/-- Degree-5 Taylor lower bound on `exp(-y)` for `y ≥ 0`:
`1 - y + y²/2 - y³/6 + y⁴/24 - y⁵/120 ≤ exp(-y)`. -/
def taylorExpNegLoStepQ (y : ℚ) : ℚ :=
  1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120

/-- Monotone helper `h_i(t) = t^6 (9 + 5t) / (3 + 2t)^2` (strictly increasing on `(0, ∞)`). -/
def hiCubeQ (t : ℚ) : ℚ := t ^ 6 * (9 + 5 * t) / (3 + 2 * t) ^ 2
noncomputable def hiCubeR (t : ℝ) : ℝ := t ^ 6 * (9 + 5 * t) / (3 + 2 * t) ^ 2

/-- Monotone helper `ψ(t) = t^5 (162 + 177t + 50t^2) / (3 + 2t)` (strictly increasing on `(0, ∞)`). -/
def psiCubeQ (t : ℚ) : ℚ := t ^ 5 * (162 + 177 * t + 50 * t ^ 2) / (3 + 2 * t)
noncomputable def psiCubeR (t : ℝ) : ℝ := t ^ 5 * (162 + 177 * t + 50 * t ^ 2) / (3 + 2 * t)

/-- Exact 1-variable calculus certificate for `λ < 0` (`D = dNum / dDen ≥ 1`, `μ = ln D ≥ 0`). -/
structure CubeCalcNegCert where
  muLo : ℚ
  muHi : ℚ
  kMu : ℕ
  tbL : ℚ
  tbR : ℚ
  kB : ℕ
  tiL : ℚ
  tiR : ℚ
  kI : ℕ
  deriving DecidableEq, Repr

/-- Exact 1-variable calculus certificate for `λ ≥ 0` (`C = cNum / cDen ≥ 1`, `λ = ln C ≥ 0`). -/
structure CubeCalcPosCert where
  lamLo : ℚ
  lamHi : ℚ
  kLam : ℕ
  isMonoDec : Bool
  tL : ℚ
  tR : ℚ
  kB : ℕ
  deriving DecidableEq, Repr

/-- Pure-rational `O(1)` calculus verifier for `λ < 0` (`D = dNum / dDen ≥ 1`):
certifies `cb * u^{2/n} ≤ q_cube(u) * D^{w_cube(u)}` and `ci * u^{2/n} ≤ D^{w_cube(u)}` for all
`u ∈ (0, 1]` using unique stationary-point brackets `[tbL, tbR]` and `[tiL, tiR]`. -/
def checkCubeBotCalculusNeg (n dNum dDen cbNum cbDen ciNum ciDen : ℕ)
    (cert : CubeCalcNegCert) : Bool :=
  let D : ℚ := (dNum : ℚ) / (dDen : ℚ)
  let cb : ℚ := (cbNum : ℚ) / (cbDen : ℚ)
  let ci : ℚ := (ciNum : ℚ) / (ciDen : ℚ)
  let stepMu : ℚ := taylorExpNegLoStepQ (cert.muLo / (cert.kMu : ℚ))
  let hbL : ℚ := (n : ℚ) * cert.tbL / (3 + 2 * cert.tbL) + 3 * (n : ℚ) * cert.muHi * hiCubeQ cert.tbL
  let hbR : ℚ := (n : ℚ) * cert.tbR / (3 + 2 * cert.tbR) + 3 * (n : ℚ) * cert.muLo * hiCubeQ cert.tbR
  let hiL : ℚ := (n : ℚ) * cert.muHi * hiCubeQ cert.tiL
  let hiR : ℚ := (n : ℚ) * cert.muLo * hiCubeQ cert.tiR
  let expB : ℚ := taylorExpLoQ cert.kB (cert.muLo * rppWCubeTQ cert.tbL)
  let expI : ℚ := taylorExpLoQ cert.kI (cert.muLo * rppWCubeTQ cert.tiL)
  decide (
    0 < n ∧ 0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
    0 < cert.kMu ∧ 0 < cert.kB ∧ 0 < cert.kI ∧
    0 ≤ cert.muLo ∧ cert.muLo ≤ cert.muHi ∧
    0 < stepMu ∧ 1 ≤ D * stepMu ^ cert.kMu ∧ D ≤ taylorExpLoQ cert.kMu cert.muHi ∧
    0 < cert.tbL ∧ cert.tbL ≤ cert.tbR ∧ cert.tbR ≤ 1 ∧
    hbL ≤ 3 ∧ (cert.tbR = 1 ∨ 3 ≤ hbR) ∧
    cb ^ n * cert.tbR ^ 6 ≤ (speedWeightCubeTQ cert.tbL) ^ n * expB ^ n ∧
    0 < cert.tiL ∧ cert.tiL ≤ cert.tiR ∧ cert.tiR ≤ 1 ∧
    hiL ≤ 1 ∧ (cert.tiR = 1 ∨ 1 ≤ hiR) ∧
    ci ^ n * cert.tiR ^ 6 ≤ expI ^ n)

/-- Pure-rational `O(1)` calculus verifier for `λ ≥ 0` (`C = cNum / cDen ≥ 1`):
certifies `cb * u^{2/n} * C^{w_cube(u)} ≤ q_cube(u)` and `ci * u^{2/n} * C^{w_cube(u)} ≤ 1` for all
`u ∈ (0, 1]` via exact unimodality of `Φ(t) = (n t / 2) f'_{pos}(t)`. -/
def checkCubeBotCalculusPos (n cNum cDen cbNum cbDen ciNum ciDen : ℕ)
    (cert : CubeCalcPosCert) : Bool :=
  let C : ℚ := (cNum : ℚ) / (cDen : ℚ)
  let cb : ℚ := (cbNum : ℚ) / (cbDen : ℚ)
  let stepLam : ℚ := taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ))
  let baseOk : Bool :=
    decide (
      0 < n ∧ 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
      0 < cert.kLam ∧ 0 < cert.kB ∧
      0 ≤ cert.lamLo ∧ cert.lamLo ≤ cert.lamHi ∧
      0 < stepLam ∧ 1 ≤ C * stepLam ^ cert.kLam ∧ C ≤ taylorExpLoQ cert.kLam cert.lamHi ∧
      ciNum ^ 5 * cNum ^ 3 ≤ ciDen ^ 5 * cDen ^ 3 ∧
      (3 * cbNum) ^ 5 * cNum ^ 3 ≤ (5 * cbDen) ^ 5 * cDen ^ 3 ∧
      0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1)
  if !baseOk then false
  else if cert.isMonoDec then
    decide (
      cert.lamHi * psiCubeQ cert.tL ≤ 1 ∧
      (cert.tR = 1 ∨ 1 ≤ cert.lamLo * psiCubeQ cert.tR) ∧
      (n : ℚ) * cert.tR / (3 + 2 * cert.tR) - 3 - 3 * (n : ℚ) * cert.lamLo * hiCubeQ cert.tL ≤ 0)
  else
    let stepB : ℚ := taylorExpNegLoStepQ (cert.lamHi * rppWCubeTQ cert.tR / (cert.kB : ℚ))
    decide (
      cert.lamHi * psiCubeQ cert.tL ≤ 1 ∧
      (n : ℚ) * cert.tL / (3 + 2 * cert.tL) - 3 - 3 * (n : ℚ) * cert.lamLo * hiCubeQ cert.tL ≤ 0 ∧
      (cert.tR = 1 ∨ 0 ≤ (n : ℚ) * cert.tR / (3 + 2 * cert.tR) - 3 - 3 * (n : ℚ) * cert.lamHi * hiCubeQ cert.tR) ∧
      0 < stepB ∧
      cb ^ n * cert.tR ^ 6 ≤ (speedWeightCubeTQ cert.tL) ^ n * (stepB ^ cert.kB) ^ n)

private theorem taylorExpLoStepQ_le_exp {y : ℚ} (hy : 0 ≤ y) :
    (taylorExpLoStepQ y : ℝ) ≤ Real.exp (y : ℝ) := by
  have hyR : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h := Real.sum_le_exp_of_nonneg hyR 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at h
  unfold taylorExpLoStepQ
  push_cast
  linarith

theorem taylorExpLoQ_le_exp {K : ℕ} (hK : 0 < K) {x : ℚ} (hx : 0 ≤ x) :
    (taylorExpLoQ K x : ℝ) ≤ Real.exp (x : ℝ) := by
  have hy0 : (0 : ℚ) ≤ x / (K : ℚ) := div_nonneg hx (Nat.cast_nonneg K)
  have hstep := taylorExpLoStepQ_le_exp hy0
  have hstep_nn : (0 : ℝ) ≤ (taylorExpLoStepQ (x / (K : ℚ)) : ℝ) := by
    unfold taylorExpLoStepQ; push_cast
    have : (0 : ℝ) ≤ (x : ℝ) / (K : ℝ) := by positivity
    positivity
  have hpow := pow_le_pow_left₀ hstep_nn hstep K
  have hexp : (Real.exp ((x / (K : ℚ) : ℚ) : ℝ)) ^ K = Real.exp (x : ℝ) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp [(Nat.cast_pos.mpr hK).ne']
  rw [hexp] at hpow
  unfold taylorExpLoQ
  simpa only [Rat.cast_pow] using hpow

private theorem taylorExpNegLo_le_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hdExpNeg : ∀ t : ℝ, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := fun t =>
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) - (1 - t + t ^ 2 / 2) ≤ 0 := by
    let g2 : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2)
    have hderiv : ∀ t : ℝ, HasDerivAt g2 (-(Real.exp (-t) - (1 - t))) t := fun t => by
      dsimp [g2]
      have hd2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
      exact ((hdExpNeg t).sub hd2).congr_deriv (by ring)
    have hanti : AntitoneOn g2 (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hderiv t).deriv]; linarith [h1 t (interior_subset ht)])
    intro t ht
    have h0 : g2 0 = 0 := by dsimp [g2]; norm_num
    simpa [g2, h0] using hanti h0_mem ht ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := by
    let g3 : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
    have hderiv : ∀ t : ℝ, HasDerivAt g3 (-(Real.exp (-t) - (1 - t + t ^ 2 / 2))) t := fun t => by
      dsimp [g3]
      have hd2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + t - t ^ 2 / 2) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
      exact ((hdExpNeg t).sub hd2).congr_deriv (by ring)
    have hmono : MonotoneOn g3 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hderiv t).deriv]; linarith [h2 t (interior_subset ht)])
    intro t ht
    have h0 : g3 0 = 0 := by dsimp [g3]; norm_num
    simpa [g3, h0] using hmono h0_mem ht ht
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) ≤ 0 := by
    let g4 : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24)
    have hderiv : ∀ t : ℝ, HasDerivAt g4 (-(Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))) t := fun t => by
      dsimp [g4]
      have hd2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
          (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t :=
        (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by ring)
      exact ((hdExpNeg t).sub hd2).congr_deriv (by ring)
    have hanti : AntitoneOn g4 (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hderiv t).deriv]; linarith [h3 t (interior_subset ht)])
    intro t ht
    have h0 : g4 0 = 0 := by dsimp [g4]; norm_num
    simpa [g4, h0] using hanti h0_mem ht ht
  let g5 : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)
  have hderiv : ∀ t : ℝ, HasDerivAt g5 (-(Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24))) t := fun t => by
    dsimp [g5]
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
        (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24) t :=
      ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by ring)
    exact ((hdExpNeg t).sub hd2).congr_deriv (by ring)
  have hmono : MonotoneOn g5 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t).deriv]; linarith [h4 t (interior_subset ht)])
  have h0 : g5 0 = 0 := by dsimp [g5]; norm_num
  have h5 := hmono h0_mem hy hy
  rw [h0] at h5
  dsimp [g5] at h5
  linarith

theorem taylorExpNegLo_pow_le_exp_neg {K : ℕ} (hK : 0 < K) {x : ℚ} (hx : 0 ≤ x)
    (hstep_pos : 0 < taylorExpNegLoStepQ (x / (K : ℚ))) :
    ((taylorExpNegLoStepQ (x / (K : ℚ)) : ℝ)) ^ K ≤ Real.exp (-(x : ℝ)) := by
  have hy0 : (0 : ℝ) ≤ ((x / (K : ℚ) : ℚ) : ℝ) := by
    push_cast; exact div_nonneg (by exact_mod_cast hx) (Nat.cast_nonneg K)
  have hstep : (taylorExpNegLoStepQ (x / (K : ℚ)) : ℝ) ≤ Real.exp (-((x / (K : ℚ) : ℚ) : ℝ)) := by
    unfold taylorExpNegLoStepQ; push_cast
    simpa [Rat.cast_div, Rat.cast_natCast] using taylorExpNegLo_le_exp_neg hy0
  have hpow := pow_le_pow_left₀ (by exact_mod_cast hstep_pos.le) hstep K
  have hexp : (Real.exp (-((x / (K : ℚ) : ℚ) : ℝ))) ^ K = Real.exp (-(x : ℝ)) := by
    rw [← Real.exp_natCast_mul]
    congr 1; push_cast; field_simp [(Nat.cast_pos.mpr hK).ne']
  rwa [hexp] at hpow

private theorem log_bracket_of_taylor {B : ℚ} {lo hi : ℚ} {K : ℕ}
    (hB : 0 < B) (hK : 0 < K) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hstep_pos : 0 < taylorExpNegLoStepQ (lo / (K : ℚ)))
    (hlo_chk : 1 ≤ B * (taylorExpNegLoStepQ (lo / (K : ℚ))) ^ K)
    (hhi_chk : B ≤ taylorExpLoQ K hi) :
    (lo : ℝ) ≤ Real.log (B : ℝ) ∧ Real.log (B : ℝ) ≤ (hi : ℝ) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  constructor
  · have h1 : ((taylorExpNegLoStepQ (lo / (K : ℚ)) : ℝ)) ^ K ≤ Real.exp (-(lo : ℝ)) :=
      taylorExpNegLo_pow_le_exp_neg hK hlo hstep_pos
    have h2 : (1 : ℝ) ≤ (B : ℝ) * ((taylorExpNegLoStepQ (lo / (K : ℚ)) : ℝ)) ^ K := by
      exact_mod_cast hlo_chk
    have h3 : (1 : ℝ) ≤ (B : ℝ) * Real.exp (-(lo : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 hBR.le)
    have h4 : Real.exp (lo : ℝ) ≤ (B : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (lo : ℝ)).le
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    exact (Real.le_log_iff_exp_le hBR).mpr h4
  · have h1 : (B : ℝ) ≤ (taylorExpLoQ K hi : ℝ) := by exact_mod_cast hhi_chk
    have h2 := h1.trans (taylorExpLoQ_le_exp hK hhi)
    exact (Real.log_le_iff_le_exp hBR).mpr h2

private theorem hiCubeQ_cast (t : ℚ) : ((hiCubeQ t : ℚ) : ℝ) = hiCubeR (t : ℝ) := by
  unfold hiCubeQ hiCubeR; push_cast; rfl

private theorem psiCubeQ_cast (t : ℚ) : ((psiCubeQ t : ℚ) : ℝ) = psiCubeR (t : ℝ) := by
  unfold psiCubeQ psiCubeR; push_cast; rfl

private theorem hasDerivAt_rppWCubeT {t : ℝ} (ht : 0 < t) :
    HasDerivAt rppWCubeT (6 * t ^ 5 * (9 + 5 * t) / (3 + 2 * t) ^ 2) t := by
  have hq : 3 + 2 * t ≠ 0 := by linarith
  have heq : rppWCubeT =ᶠ[nhds t] fun x => (3 * x ^ 6) / (3 + 2 * x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    unfold rppWCubeT speedWeightCubeT
    have hx3 : 3 + 2 * x ≠ 0 := by linarith
    field_simp [hx3]
  have hd : HasDerivAt (fun x => (3 * x ^ 6) / (3 + 2 * x))
      (((3 * (6 * t ^ 5)) * (3 + 2 * t) - (3 * t ^ 6) * 2) / (3 + 2 * t) ^ 2) t := by
    refine HasDerivAt.div ?_ ?_ hq
    · exact ((hasDerivAt_pow 6 t).const_mul 3).congr_deriv (by ring)
    · exact ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hq]; ring

private theorem hasDerivAt_hiCubeR {t : ℝ} (ht : 0 < t) :
    HasDerivAt hiCubeR (t ^ 5 * (162 + 177 * t + 50 * t ^ 2) / (3 + 2 * t) ^ 3) t := by
  have hq : 3 + 2 * t ≠ 0 := by linarith
  have hq2 : (3 + 2 * t) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hd_num : HasDerivAt (fun x : ℝ => x ^ 6 * (9 + 5 * x)) (54 * t ^ 5 + 35 * t ^ 6) t := by
    have h1 : HasDerivAt (fun x : ℝ => 9 * x ^ 6 + 5 * x ^ 7) (9 * (6 * t ^ 5) + 5 * (7 * t ^ 6)) t :=
      ((hasDerivAt_pow 6 t).const_mul 9).add ((hasDerivAt_pow 7 t).const_mul 5)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun x : ℝ => (3 + 2 * x) ^ 2) (4 * (3 + 2 * t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 3 + 2 * x) 2 t :=
      ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
    exact (h1.pow 2).congr_deriv (by ring)
  unfold hiCubeR
  refine (hd_num.div hd_den hq2).congr_deriv ?_
  field_simp [hq]; ring

private theorem hiCubeR_strictMono : StrictMonoOn hiCubeR (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_hiCubeR ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : 0 < t := interior_subset ht
      rw [(hasDerivAt_hiCubeR ht').deriv]
      positivity)

private theorem hasDerivAt_psiCubeR {t : ℝ} (ht : 0 < t) :
    HasDerivAt psiCubeR (t ^ 4 * (2430 + 4482 * t + 2820 * t ^ 2 + 600 * t ^ 3) / (3 + 2 * t) ^ 2) t := by
  have hq : 3 + 2 * t ≠ 0 := by linarith
  have hd_num : HasDerivAt (fun x : ℝ => x ^ 5 * (162 + 177 * x + 50 * x ^ 2))
      (810 * t ^ 4 + 1062 * t ^ 5 + 350 * t ^ 6) t := by
    have h1 : HasDerivAt (fun x : ℝ => 162 * x ^ 5 + 177 * x ^ 6 + 50 * x ^ 7)
        (162 * (5 * t ^ 4) + 177 * (6 * t ^ 5) + 50 * (7 * t ^ 6)) t :=
      (((hasDerivAt_pow 5 t).const_mul 162).add ((hasDerivAt_pow 6 t).const_mul 177)).add
        ((hasDerivAt_pow 7 t).const_mul 50)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun x : ℝ => 3 + 2 * x) 2 t :=
    ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
  unfold psiCubeR
  refine (hd_num.div hd_den hq).congr_deriv ?_
  field_simp [hq]; ring

private theorem psiCubeR_strictMono : StrictMonoOn psiCubeR (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_psiCubeR ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : 0 < t := interior_subset ht
      rw [(hasDerivAt_psiCubeR ht').deriv]
      positivity)

private theorem div_three_add_two_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / (3 + 2 * a) ≤ b / (3 + 2 * b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem u_rpow_eq_cbrt_rpow_sharp {n : ℕ} {u : ℝ} (hu0 : 0 < u) :
    u ^ ((2 : ℝ) / (n : ℝ)) = (cbrtPos u) ^ ((6 : ℝ) / (n : ℝ)) := by
  have ht0 : 0 < cbrtPos u := cbrtPos_pos hu0
  conv_lhs => rw [← cube_cbrtPos hu0.le]
  rw [← Real.rpow_natCast (cbrtPos u) 3, ← Real.rpow_mul ht0.le]
  congr 1; ring

/-- **Exact Calculus Pointwise Bound for `λ < 0` (`botCoordCubeCalcNeg_ge`):**
For every `u ∈ (0, 1]`, `checkCubeBotCalculusNeg = true` implies both
`cb * u^{2/n} ≤ q_cube(u) * D^{w_cube(u)}` and `ci * u^{2/n} ≤ D^{w_cube(u)}`. -/
theorem botCoordCubeCalcNeg_ge {n dNum dDen cbNum cbDen ciNum ciDen : ℕ}
    {cert : CubeCalcNegCert}
    (hcalc : checkCubeBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        speedWeightCube u * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCube u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCube u := by
  unfold checkCubeBotCalculusNeg at hcalc
  simp only [decide_eq_true_eq] at hcalc
  rcases hcalc with ⟨hn, hdD, hdGe, hcbN, hcbD, hciN, hciD, hkMu, hkB, hkI,
    hmuLo0, hmuLoHi, hstepMuPos, hmuLoChk, hmuHiChk,
    htbL0, htbLR, htbR1, hhbL, hhbR, hboxB,
    htiL0, htiLR, htiR1, hhiL, hhiR, hboxI⟩
  set t : ℝ := cbrtPos u
  have ht0 : 0 < t := cbrtPos_pos hu0
  have ht1 : t ≤ 1 := (cbrtPos_mono hu1).trans_eq cbrtPos_one
  rw [u_rpow_eq_cbrt_rpow_sharp hu0, rppWCube_eq_rppWCubeT hu0.le, speedWeightCube_eq_T_cbrt]
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have hcb_pos : 0 < cb := by dsimp [cb]; positivity
  have hci_pos : 0 < ci := by dsimp [ci]; positivity
  have hDQ_pos : (0 : ℚ) < (dNum : ℚ) / (dDen : ℚ) := by
    have : 0 < dNum := lt_of_lt_of_le hdD hdGe; positivity
  have hmu_br := log_bracket_of_taylor hDQ_pos hkMu hmuLo0 (hmuLo0.trans hmuLoHi)
    hstepMuPos hmuLoChk hmuHiChk
  set μ : ℝ := Real.log D
  have hμ_ge : (cert.muLo : ℝ) ≤ μ := by simpa [D, μ] using hmu_br.1
  have hμ_le : μ ≤ (cert.muHi : ℝ) := by simpa [D, μ] using hmu_br.2
  have hμ_nn : 0 ≤ μ := Real.log_nonneg hD_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDw_eq : ∀ x : ℝ, D ^ rppWCubeT x = Real.exp (μ * rppWCubeT x) := fun x => by
    rw [Real.rpow_def_of_pos hD_pos]
  -- Outer `cb` bound via `f_b(x) = ln q(x) - (6/n) ln x + μ w(x)`
  have hcb_goal : cb * t ^ ((6 : ℝ) / (n : ℝ)) ≤ speedWeightCubeT t * D ^ rppWCubeT t := by
    let fb : ℝ → ℝ := fun x => Real.log (speedWeightCubeT x) - (6 / (n : ℝ)) * Real.log x + μ * rppWCubeT x
    have hfb_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt fb ((2 / ((n : ℝ) * x)) *
          ((n : ℝ) * x / (3 + 2 * x) + 3 * (n : ℝ) * μ * hiCubeR x - 3)) x := by
      intro x hx
      have hq3 : 3 + 2 * x ≠ 0 := by linarith
      have hqpos : 0 < speedWeightCubeT x := speedWeightCubeT_pos hx.le
      have hdq : HasDerivAt (fun y => Real.log (speedWeightCubeT y)) (2 / (3 + 2 * x)) x := by
        have hd1 : HasDerivAt speedWeightCubeT (2 / 3 : ℝ) x :=
          ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
        refine (hd1.log hqpos.ne').congr_deriv ?_
        unfold speedWeightCubeT; field_simp [hq3]
      have hdl : HasDerivAt (fun y => (6 / (n : ℝ)) * Real.log y) ((6 / (n : ℝ)) * x⁻¹) x :=
        (Real.hasDerivAt_log hx.ne').const_mul _
      have hdw : HasDerivAt (fun y => μ * rppWCubeT y) (μ * (6 * x ^ 5 * (9 + 5 * x) / (3 + 2 * x) ^ 2)) x :=
        (hasDerivAt_rppWCubeT hx).const_mul μ
      refine ((hdq.sub hdl).add hdw).congr_deriv ?_
      unfold hiCubeR; field_simp [hn_pos.ne', hx.ne', hq3]; ring
    have hbox_at : ∀ x : ℝ, (cert.tbL : ℝ) ≤ x → x ≤ (cert.tbR : ℝ) →
        cb * x ^ ((6 : ℝ) / (n : ℝ)) ≤ speedWeightCubeT x * D ^ rppWCubeT x := by
      intro x hxL hxR
      have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast htbL0) hxL
      have htbL0R : (0 : ℝ) < (cert.tbL : ℝ) := by exact_mod_cast htbL0
      have htbR0R : (0 : ℝ) < (cert.tbR : ℝ) := lt_of_lt_of_le htbL0R (by exact_mod_cast htbLR)
      have hpow_le : (cb * (cert.tbR : ℝ) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤
          (speedWeightCubeT (cert.tbL : ℝ) *
            (taylorExpLoQ cert.kB (cert.muLo * rppWCubeTQ cert.tbL) : ℝ)) ^ n := by
        rw [mul_pow, mul_pow,
            ← Real.rpow_natCast ((cert.tbR : ℝ) ^ ((6 : ℝ) / (n : ℝ))) n,
            ← Real.rpow_mul htbR0R.le, div_mul_cancel₀ _ hn_pos.ne',
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            ← speedWeightCubeTQ_cast]
        have hcast := Rat.cast_le (K := ℝ).mpr hboxB
        push_cast at hcast
        simpa [cb] using hcast
      have hexpB_le : (taylorExpLoQ cert.kB (cert.muLo * rppWCubeTQ cert.tbL) : ℝ) ≤
          D ^ rppWCubeT (cert.tbL : ℝ) := by
        have hw_nn : (0 : ℚ) ≤ cert.muLo * rppWCubeTQ cert.tbL := by
          have : (0 : ℚ) ≤ rppWCubeTQ cert.tbL := by
            unfold rppWCubeTQ speedWeightCubeTQ; have : (0 : ℚ) ≤ cert.tbL := htbL0.le; positivity
          exact mul_nonneg hmuLo0 this
        have h1 := taylorExpLoQ_le_exp hkB hw_nn
        rw [hDw_eq]
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        rw [Rat.cast_mul, rppWCubeTQ_cast]
        exact mul_le_mul_of_nonneg_right hμ_ge (rppWCubeT_nonneg htbL0R.le)
      have hexpB_nn : (0 : ℝ) ≤ (taylorExpLoQ cert.kB (cert.muLo * rppWCubeTQ cert.tbL) : ℝ) := by
        unfold taylorExpLoQ taylorExpLoStepQ; push_cast
        have hw_nn : (0 : ℝ) ≤ (cert.muLo : ℝ) * (rppWCubeTQ cert.tbL : ℝ) := by
          rw [rppWCubeTQ_cast]
          exact mul_nonneg (by exact_mod_cast hmuLo0) (rppWCubeT_nonneg htbL0R.le)
        have harg : (0 : ℝ) ≤ ((cert.muLo : ℝ) * (rppWCubeTQ cert.tbL : ℝ)) / (cert.kB : ℝ) := by positivity
        positivity
      have hcore : cb * (cert.tbR : ℝ) ^ ((6 : ℝ) / (n : ℝ)) ≤
          speedWeightCubeT (cert.tbL : ℝ) * (taylorExpLoQ cert.kB (cert.muLo * rppWCubeTQ cert.tbL) : ℝ) :=
        le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (speedWeightCubeT_pos htbL0R.le).le hexpB_nn) hpow_le
      calc cb * x ^ ((6 : ℝ) / (n : ℝ))
          ≤ cb * (cert.tbR : ℝ) ^ ((6 : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxR (by positivity)) hcb_pos.le
        _ ≤ speedWeightCubeT (cert.tbL : ℝ) *
              (taylorExpLoQ cert.kB (cert.muLo * rppWCubeTQ cert.tbL) : ℝ) := hcore
        _ ≤ speedWeightCubeT x * D ^ rppWCubeT x :=
            mul_le_mul (speedWeightCubeT_mono hxL)
              (hexpB_le.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (rppWCubeT_mono htbL0R.le hxL)))
              hexpB_nn (speedWeightCubeT_pos hx0.le).le
    have hlog_iff : ∀ x : ℝ, 0 < x →
        (cb * x ^ ((6 : ℝ) / (n : ℝ)) ≤ speedWeightCubeT x * D ^ rppWCubeT x ↔ Real.log cb ≤ fb x) := by
      intro x hx
      have hL : 0 < cb * x ^ ((6 : ℝ) / (n : ℝ)) := mul_pos hcb_pos (Real.rpow_pos_of_pos hx _)
      have hR : 0 < speedWeightCubeT x * D ^ rppWCubeT x :=
        mul_pos (speedWeightCubeT_pos hx.le) (Real.rpow_pos_of_pos hD_pos _)
      rw [← Real.log_le_log_iff hL hR, Real.log_mul hcb_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_rpow hx, Real.log_mul (speedWeightCubeT_pos hx.le).ne' (Real.rpow_pos_of_pos hD_pos _).ne',
          hDw_eq, Real.log_exp]
      dsimp [fb]; constructor <;> intro h <;> linarith
    by_cases htL : t ≤ (cert.tbL : ℝ)
    · have htbL0R : (0 : ℝ) < (cert.tbL : ℝ) := by exact_mod_cast htbL0
      have hanti : AntitoneOn fb (Set.Ioc 0 (cert.tbL : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 _)
          (fun x hx => (hfb_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hfb_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hfb_deriv x hx'.1).deriv]
            have hfac : 0 ≤ 2 / ((n : ℝ) * x) := by have := hx'.1; positivity
            have hmono1 : (n : ℝ) * x / (3 + 2 * x) ≤ (n : ℝ) * (cert.tbL : ℝ) / (3 + 2 * (cert.tbL : ℝ)) := by
              simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_three_add_two_mono hx'.1 hx'.2) hn_pos.le
            have hmono2 : 3 * (n : ℝ) * μ * hiCubeR x ≤ 3 * (n : ℝ) * (cert.muHi : ℝ) * hiCubeR (cert.tbL : ℝ) := by
              have hhi_le : hiCubeR x ≤ hiCubeR (cert.tbL : ℝ) := hiCubeR_strictMono.monotoneOn hx'.1 htbL0R hx'.2
              have hhi_nn : 0 ≤ hiCubeR x := by unfold hiCubeR; have := hx'.1; positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_le (by positivity)) hhi_le hhi_nn
                (mul_nonneg (by positivity) (by exact_mod_cast (hmuLo0.trans hmuLoHi)))
            have hhbLR : (n : ℝ) * (cert.tbL : ℝ) / (3 + 2 * (cert.tbL : ℝ)) +
                3 * (n : ℝ) * (cert.muHi : ℝ) * hiCubeR (cert.tbL : ℝ) ≤ 3 := by
              rw [← hiCubeQ_cast]; exact_mod_cast hhbL
            exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith))
      have hge := hanti ⟨ht0, htL⟩ ⟨htbL0R, le_rfl⟩ htL
      have htbL_ok := (hlog_iff (cert.tbL : ℝ) htbL0R).mp
        (hbox_at (cert.tbL : ℝ) le_rfl (by exact_mod_cast htbLR))
      exact (hlog_iff t ht0).mpr (htbL_ok.trans hge)
    · push Not at htL
      by_cases htR : t ≤ (cert.tbR : ℝ)
      · exact hbox_at t htL.le htR
      · push Not at htR
        rcases hhbR with hR1 | hhbR_ge
        · exfalso
          have h1 : (cert.tbR : ℝ) = 1 := by exact_mod_cast hR1
          linarith
        · have htbL0R : (0 : ℝ) < (cert.tbL : ℝ) := by exact_mod_cast htbL0
          have htbR0 : (0 : ℝ) < (cert.tbR : ℝ) := lt_of_lt_of_le htbL0R (by exact_mod_cast htbLR)
          have hmono : MonotoneOn fb (Set.Icc (cert.tbR : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ 1)
              (fun x hx => (hfb_deriv x (lt_of_lt_of_le htbR0 hx.1)).continuousAt.continuousWithinAt)
              (fun x hx => (hfb_deriv x (lt_of_lt_of_le htbR0 (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hx0 : 0 < x := lt_of_lt_of_le htbR0 hx'.1
                rw [(hfb_deriv x hx0).deriv]
                have hfac : 0 ≤ 2 / ((n : ℝ) * x) := by positivity
                have hmono1 : (n : ℝ) * (cert.tbR : ℝ) / (3 + 2 * (cert.tbR : ℝ)) ≤ (n : ℝ) * x / (3 + 2 * x) := by
                  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_three_add_two_mono htbR0 hx'.1) hn_pos.le
                have hmono2 : 3 * (n : ℝ) * (cert.muLo : ℝ) * hiCubeR (cert.tbR : ℝ) ≤ 3 * (n : ℝ) * μ * hiCubeR x := by
                  have hhi_le : hiCubeR (cert.tbR : ℝ) ≤ hiCubeR x := hiCubeR_strictMono.monotoneOn htbR0 hx0 hx'.1
                  have hhi_nn : 0 ≤ hiCubeR (cert.tbR : ℝ) := by unfold hiCubeR; positivity
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_ge (by positivity)) hhi_le hhi_nn (by positivity)
                have hhbRR : (3 : ℝ) ≤ (n : ℝ) * (cert.tbR : ℝ) / (3 + 2 * (cert.tbR : ℝ)) +
                    3 * (n : ℝ) * (cert.muLo : ℝ) * hiCubeR (cert.tbR : ℝ) := by
                  rw [← hiCubeQ_cast]; exact_mod_cast hhbR_ge
                exact mul_nonneg hfac (by linarith))
          have hge := hmono ⟨le_rfl, by exact_mod_cast htbR1⟩ ⟨htR.le, ht1⟩ htR.le
          have htbR_ok := (hlog_iff (cert.tbR : ℝ) htbR0).mp
            (hbox_at (cert.tbR : ℝ) (by exact_mod_cast htbLR) le_rfl)
          exact (hlog_iff t ht0).mpr (htbR_ok.trans hge)
  -- Inner `ci` bound via `f_i(x) = -(6/n) ln x + μ w(x)`
  have hci_goal : ci * t ^ ((6 : ℝ) / (n : ℝ)) ≤ D ^ rppWCubeT t := by
    let fi : ℝ → ℝ := fun x => -(6 / (n : ℝ)) * Real.log x + μ * rppWCubeT x
    have hfi_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt fi ((6 / ((n : ℝ) * x)) * ((n : ℝ) * μ * hiCubeR x - 1)) x := by
      intro x hx
      have hq3 : 3 + 2 * x ≠ 0 := by linarith
      have hdl : HasDerivAt (fun y => -(6 / (n : ℝ)) * Real.log y) (-(6 / (n : ℝ)) * x⁻¹) x :=
        (Real.hasDerivAt_log hx.ne').const_mul _
      have hdw : HasDerivAt (fun y => μ * rppWCubeT y) (μ * (6 * x ^ 5 * (9 + 5 * x) / (3 + 2 * x) ^ 2)) x :=
        (hasDerivAt_rppWCubeT hx).const_mul μ
      refine (hdl.add hdw).congr_deriv ?_
      unfold hiCubeR; field_simp [hn_pos.ne', hx.ne', hq3]; ring
    have hbox_at : ∀ x : ℝ, (cert.tiL : ℝ) ≤ x → x ≤ (cert.tiR : ℝ) →
        ci * x ^ ((6 : ℝ) / (n : ℝ)) ≤ D ^ rppWCubeT x := by
      intro x hxL hxR
      have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast htiL0) hxL
      have htiL0R : (0 : ℝ) < (cert.tiL : ℝ) := by exact_mod_cast htiL0
      have htiR0R : (0 : ℝ) < (cert.tiR : ℝ) := lt_of_lt_of_le htiL0R (by exact_mod_cast htiLR)
      have hpow_le : (ci * (cert.tiR : ℝ) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤
          (taylorExpLoQ cert.kI (cert.muLo * rppWCubeTQ cert.tiL) : ℝ) ^ n := by
        rw [mul_pow,
            ← Real.rpow_natCast ((cert.tiR : ℝ) ^ ((6 : ℝ) / (n : ℝ))) n,
            ← Real.rpow_mul htiR0R.le, div_mul_cancel₀ _ hn_pos.ne',
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hcast := Rat.cast_le (K := ℝ).mpr hboxI
        push_cast at hcast
        simpa [ci] using hcast
      have hexpI_le : (taylorExpLoQ cert.kI (cert.muLo * rppWCubeTQ cert.tiL) : ℝ) ≤
          D ^ rppWCubeT (cert.tiL : ℝ) := by
        have hw_nn : (0 : ℚ) ≤ cert.muLo * rppWCubeTQ cert.tiL := by
          have : (0 : ℚ) ≤ rppWCubeTQ cert.tiL := by
            unfold rppWCubeTQ speedWeightCubeTQ; have : (0 : ℚ) ≤ cert.tiL := htiL0.le; positivity
          exact mul_nonneg hmuLo0 this
        have h1 := taylorExpLoQ_le_exp hkI hw_nn
        rw [hDw_eq]
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        rw [Rat.cast_mul, rppWCubeTQ_cast]
        exact mul_le_mul_of_nonneg_right hμ_ge (rppWCubeT_nonneg htiL0R.le)
      have hexpI_nn : (0 : ℝ) ≤ (taylorExpLoQ cert.kI (cert.muLo * rppWCubeTQ cert.tiL) : ℝ) := by
        unfold taylorExpLoQ taylorExpLoStepQ; push_cast
        have hw_nn : (0 : ℝ) ≤ (cert.muLo : ℝ) * (rppWCubeTQ cert.tiL : ℝ) := by
          rw [rppWCubeTQ_cast]
          exact mul_nonneg (by exact_mod_cast hmuLo0) (rppWCubeT_nonneg htiL0R.le)
        have harg : (0 : ℝ) ≤ ((cert.muLo : ℝ) * (rppWCubeTQ cert.tiL : ℝ)) / (cert.kI : ℝ) := by positivity
        positivity
      have hcore : ci * (cert.tiR : ℝ) ^ ((6 : ℝ) / (n : ℝ)) ≤
          (taylorExpLoQ cert.kI (cert.muLo * rppWCubeTQ cert.tiL) : ℝ) :=
        le_of_pow_le_pow_left₀ hn.ne' hexpI_nn hpow_le
      calc ci * x ^ ((6 : ℝ) / (n : ℝ))
          ≤ ci * (cert.tiR : ℝ) ^ ((6 : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxR (by positivity)) hci_pos.le
        _ ≤ (taylorExpLoQ cert.kI (cert.muLo * rppWCubeTQ cert.tiL) : ℝ) := hcore
        _ ≤ D ^ rppWCubeT x :=
            hexpI_le.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (rppWCubeT_mono htiL0R.le hxL))
    have hlog_iff : ∀ x : ℝ, 0 < x →
        (ci * x ^ ((6 : ℝ) / (n : ℝ)) ≤ D ^ rppWCubeT x ↔ Real.log ci ≤ fi x) := by
      intro x hx
      have hL : 0 < ci * x ^ ((6 : ℝ) / (n : ℝ)) := mul_pos hci_pos (Real.rpow_pos_of_pos hx _)
      have hR : 0 < D ^ rppWCubeT x := Real.rpow_pos_of_pos hD_pos _
      rw [← Real.log_le_log_iff hL hR, Real.log_mul hci_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_rpow hx, hDw_eq, Real.log_exp]
      dsimp [fi]; constructor <;> intro h <;> linarith
    by_cases htL : t ≤ (cert.tiL : ℝ)
    · have htiL0R : (0 : ℝ) < (cert.tiL : ℝ) := by exact_mod_cast htiL0
      have hanti : AntitoneOn fi (Set.Ioc 0 (cert.tiL : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 _)
          (fun x hx => (hfi_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hfi_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hfi_deriv x hx'.1).deriv]
            have hfac : 0 ≤ 6 / ((n : ℝ) * x) := by have := hx'.1; positivity
            have hmono2 : (n : ℝ) * μ * hiCubeR x ≤ (n : ℝ) * (cert.muHi : ℝ) * hiCubeR (cert.tiL : ℝ) := by
              have hhi_le : hiCubeR x ≤ hiCubeR (cert.tiL : ℝ) :=
                hiCubeR_strictMono.monotoneOn hx'.1 htiL0R hx'.2
              have hhi_nn : 0 ≤ hiCubeR x := by unfold hiCubeR; have := hx'.1; positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_le hn_pos.le) hhi_le hhi_nn
                (mul_nonneg hn_pos.le (by exact_mod_cast (hmuLo0.trans hmuLoHi)))
            have hhiLR : (n : ℝ) * (cert.muHi : ℝ) * hiCubeR (cert.tiL : ℝ) ≤ 1 := by
              rw [← hiCubeQ_cast]; exact_mod_cast hhiL
            exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith))
      have hge := hanti ⟨ht0, htL⟩ ⟨htiL0R, le_rfl⟩ htL
      have htiL_ok := (hlog_iff (cert.tiL : ℝ) htiL0R).mp
        (hbox_at (cert.tiL : ℝ) le_rfl (by exact_mod_cast htiLR))
      exact (hlog_iff t ht0).mpr (htiL_ok.trans hge)
    · push Not at htL
      by_cases htR : t ≤ (cert.tiR : ℝ)
      · exact hbox_at t htL.le htR
      · push Not at htR
        rcases hhiR with hR1 | hhiR_ge
        · exfalso
          have h1 : (cert.tiR : ℝ) = 1 := by exact_mod_cast hR1
          linarith
        · have htiL0R : (0 : ℝ) < (cert.tiL : ℝ) := by exact_mod_cast htiL0
          have htiR0 : (0 : ℝ) < (cert.tiR : ℝ) := lt_of_lt_of_le htiL0R (by exact_mod_cast htiLR)
          have hmono : MonotoneOn fi (Set.Icc (cert.tiR : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ 1)
              (fun x hx => (hfi_deriv x (lt_of_lt_of_le htiR0 hx.1)).continuousAt.continuousWithinAt)
              (fun x hx => (hfi_deriv x (lt_of_lt_of_le htiR0 (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hx0 : 0 < x := lt_of_lt_of_le htiR0 hx'.1
                rw [(hfi_deriv x hx0).deriv]
                have hfac : 0 ≤ 6 / ((n : ℝ) * x) := by positivity
                have hmono2 : (n : ℝ) * (cert.muLo : ℝ) * hiCubeR (cert.tiR : ℝ) ≤ (n : ℝ) * μ * hiCubeR x := by
                  have hhi_le : hiCubeR (cert.tiR : ℝ) ≤ hiCubeR x := hiCubeR_strictMono.monotoneOn htiR0 hx0 hx'.1
                  have hhi_nn : 0 ≤ hiCubeR (cert.tiR : ℝ) := by unfold hiCubeR; positivity
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_ge hn_pos.le) hhi_le hhi_nn (by positivity)
                have hhiRR : (1 : ℝ) ≤ (n : ℝ) * (cert.muLo : ℝ) * hiCubeR (cert.tiR : ℝ) := by
                  rw [← hiCubeQ_cast]; exact_mod_cast hhiR_ge
                exact mul_nonneg hfac (by linarith))
          have hge := hmono ⟨le_rfl, by exact_mod_cast htiR1⟩ ⟨htR.le, ht1⟩ htR.le
          have htiR_ok := (hlog_iff (cert.tiR : ℝ) htiR0).mp
            (hbox_at (cert.tiR : ℝ) (by exact_mod_cast htiLR) le_rfl)
          exact (hlog_iff t ht0).mpr (htiR_ok.trans hge)
  exact ⟨hcb_goal, hci_goal⟩

/-- **Exact Calculus Pointwise Bound for `λ ≥ 0` (`botCoordCubeCalcPos_ge`):**
For every `u ∈ (0, 1]`, `checkCubeBotCalculusPos = true` implies both
`cb * u^{2/n} * C^{w_cube(u)} ≤ q_cube(u)` and `ci * u^{2/n} * C^{w_cube(u)} ≤ 1`. -/
theorem botCoordCubeCalcPos_ge {n cNum cDen cbNum cbDen ciNum ciDen : ℕ}
    {cert : CubeCalcPosCert}
    (hcalc : checkCubeBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCube u ≤ speedWeightCube u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCube u ≤ 1 := by
  unfold checkCubeBotCalculusPos at hcalc
  by_cases hbase :
      decide (
        0 < n ∧ 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
        0 < cert.kLam ∧ 0 < cert.kB ∧
        0 ≤ cert.lamLo ∧ cert.lamLo ≤ cert.lamHi ∧
        0 < taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ)) ∧
        1 ≤ ((cNum : ℚ) / (cDen : ℚ)) * (taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ))) ^ cert.kLam ∧
        ((cNum : ℚ) / (cDen : ℚ)) ≤ taylorExpLoQ cert.kLam cert.lamHi ∧
        ciNum ^ 5 * cNum ^ 3 ≤ ciDen ^ 5 * cDen ^ 3 ∧
        (3 * cbNum) ^ 5 * cNum ^ 3 ≤ (5 * cbDen) ^ 5 * cDen ^ 3 ∧
        0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1) = true
  · simp only [hbase, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcalc
    rcases decide_eq_true_eq.mp hbase with ⟨hn, hcD, hcGe, hcbN, hcbD, hciN, hciD,
      hkLam, hkB, hlamLo0, hlamLoHi, hstepLamPos, hlamLoChk, hlamHiChk,
      hciPow, hcb1Pow, htL0, htLR, htR1⟩
    set t : ℝ := cbrtPos u
    have ht0 : 0 < t := cbrtPos_pos hu0
    have ht1 : t ≤ 1 := (cbrtPos_mono hu1).trans_eq cbrtPos_one
    rw [u_rpow_eq_cbrt_rpow_sharp hu0, rppWCube_eq_rppWCubeT hu0.le, speedWeightCube_eq_T_cbrt]
    set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
    set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
    set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
    have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
    have hcb_pos : 0 < cb := by dsimp [cb]; positivity
    have hci_pos : 0 < ci := by dsimp [ci]; positivity
    have hCQ_pos : (0 : ℚ) < (cNum : ℚ) / (cDen : ℚ) := by
      have : 0 < cNum := lt_of_lt_of_le hcD hcGe; positivity
    have hlam_br := log_bracket_of_taylor hCQ_pos hkLam hlamLo0 (hlamLo0.trans hlamLoHi)
      hstepLamPos hlamLoChk hlamHiChk
    set lam : ℝ := Real.log C
    have hlam_ge : (cert.lamLo : ℝ) ≤ lam := by simpa [C, lam] using hlam_br.1
    have hlam_le : lam ≤ (cert.lamHi : ℝ) := by simpa [C, lam] using hlam_br.2
    have hlam_nn : 0 ≤ lam := Real.log_nonneg hC_ge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    -- Exact `ci` bound at `t = 1`
    have hci_goal : ci * t ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT t ≤ 1 := by
      have ht_rpow : t ^ ((6 : ℝ) / (n : ℝ)) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by positivity)
      have hCw_le : C ^ rppWCubeT t ≤ C ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC_ge1 ((rppWCubeT_mono ht0.le ht1).trans_eq rppWCubeT_one)
      have hci_le : ci * C ^ (3 / 5 : ℝ) ≤ 1 := by
        have hpow : (ci * C ^ (3 / 5 : ℝ)) ^ 5 ≤ (1 : ℝ) ^ 5 := by
          rw [one_pow, mul_pow, ← Real.rpow_natCast (C ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul hC_pos.le,
              show (3 / 5 : ℝ) * (5 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          dsimp [ci, C]
          rw [div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
          have hcast : ((ciNum ^ 5 * cNum ^ 3 : ℕ) : ℝ) ≤ ((ciDen ^ 5 * cDen ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast hciPow
          push_cast at hcast; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hpow
      calc ci * t ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT t
          ≤ ci * 1 * C ^ (3 / 5 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow hci_pos.le) hCw_le
              (Real.rpow_nonneg hC_pos.le _) (by positivity)
        _ = ci * C ^ (3 / 5 : ℝ) := by ring
        _ ≤ 1 := hci_le
    -- Exact `cb` bound at `t = 1`
    have hcb_at1 : cb * (1 : ℝ) ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT 1 ≤ speedWeightCubeT 1 := by
      rw [Real.one_rpow, mul_one, rppWCubeT_one]
      have hq1 : speedWeightCubeT 1 = 5 / 3 := by unfold speedWeightCubeT; norm_num
      rw [hq1]
      have hpow : (cb * C ^ (3 / 5 : ℝ)) ^ 5 ≤ (5 / 3 : ℝ) ^ 5 := by
        rw [mul_pow, ← Real.rpow_natCast (C ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul hC_pos.le,
            show (3 / 5 : ℝ) * (5 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp [cb, C]
        rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hcast : (((3 * cbNum) ^ 5 * cNum ^ 3 : ℕ) : ℝ) ≤ (((5 * cbDen) ^ 5 * cDen ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast hcb1Pow
        push_cast at hcast; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
    -- Main `cb` bound via `fp(x) = ln q(x) - (6/n) ln x - lam w(x)` and `Phi(x) = n x/(3+2x) - 3 - 3 n lam h_i(x)`
    let fp : ℝ → ℝ := fun x => Real.log (speedWeightCubeT x) - (6 / (n : ℝ)) * Real.log x - lam * rppWCubeT x
    let Phi : ℝ → ℝ := fun x => (n : ℝ) * x / (3 + 2 * x) - 3 - 3 * (n : ℝ) * lam * hiCubeR x
    have hCw_eq : ∀ x : ℝ, C ^ rppWCubeT x = Real.exp (lam * rppWCubeT x) := fun x => by
      rw [Real.rpow_def_of_pos hC_pos]
    have hlog_iff : ∀ x : ℝ, 0 < x →
        (cb * x ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT x ≤ speedWeightCubeT x ↔ Real.log cb ≤ fp x) := by
      intro x hx
      have hL : 0 < cb * x ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT x :=
        mul_pos (mul_pos hcb_pos (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hC_pos _)
      have hR : 0 < speedWeightCubeT x := speedWeightCubeT_pos hx.le
      rw [← Real.log_le_log_iff hL hR,
          Real.log_mul (mul_pos hcb_pos (Real.rpow_pos_of_pos hx _)).ne' (Real.rpow_pos_of_pos hC_pos _).ne',
          Real.log_mul hcb_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_rpow hx, hCw_eq, Real.log_exp]
      dsimp [fp]; constructor <;> intro h <;> linarith
    have hfp_deriv : ∀ x : ℝ, 0 < x → HasDerivAt fp ((2 / ((n : ℝ) * x)) * Phi x) x := by
      intro x hx
      have hq3 : 3 + 2 * x ≠ 0 := by linarith
      have hqpos : 0 < speedWeightCubeT x := speedWeightCubeT_pos hx.le
      have hdq : HasDerivAt (fun y => Real.log (speedWeightCubeT y)) (2 / (3 + 2 * x)) x := by
        have hd1 : HasDerivAt speedWeightCubeT (2 / 3 : ℝ) x :=
          ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
        refine (hd1.log hqpos.ne').congr_deriv ?_
        unfold speedWeightCubeT; field_simp [hq3]
      have hdl : HasDerivAt (fun y => (6 / (n : ℝ)) * Real.log y) ((6 / (n : ℝ)) * x⁻¹) x :=
        (Real.hasDerivAt_log hx.ne').const_mul _
      have hdw : HasDerivAt (fun y => lam * rppWCubeT y) (lam * (6 * x ^ 5 * (9 + 5 * x) / (3 + 2 * x) ^ 2)) x :=
        (hasDerivAt_rppWCubeT hx).const_mul lam
      refine ((hdq.sub hdl).sub hdw).congr_deriv ?_
      dsimp [Phi]; unfold hiCubeR; field_simp [hn_pos.ne', hx.ne', hq3]; ring
    have hPhi_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt Phi ((3 * (n : ℝ) / (3 + 2 * x) ^ 2) * (1 - lam * psiCubeR x)) x := by
      intro x hx
      have hq3 : 3 + 2 * x ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun y => (n : ℝ) * y / (3 + 2 * y)) (3 * (n : ℝ) / (3 + 2 * x) ^ 2) x := by
        have hnum : HasDerivAt (fun y => (n : ℝ) * y) (n : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (n : ℝ)
        have hden : HasDerivAt (fun y => 3 + 2 * y) 2 x :=
          ((hasDerivAt_const x (3 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
        refine (hnum.div hden hq3).congr_deriv ?_
        field_simp [hq3]; ring
      have hd2 : HasDerivAt (fun y => 3 * (n : ℝ) * lam * hiCubeR y)
          (3 * (n : ℝ) * lam * (x ^ 5 * (162 + 177 * x + 50 * x ^ 2) / (3 + 2 * x) ^ 3)) x :=
        (hasDerivAt_hiCubeR hx).const_mul _
      refine ((hd1.sub (hasDerivAt_const x (3 : ℝ))).sub hd2).congr_deriv ?_
      unfold psiCubeR; field_simp [hq3]; ring
    have hcb_goal : cb * t ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT t ≤ speedWeightCubeT t := by
      cases hmode : cert.isMonoDec
      · -- Mode 2 (`isMonoDec = false`): unique interior min bracket `[tL, tR]` + right endpoint `1`
        simp only [hmode, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcalc
        rcases hcalc with ⟨hpsiL, hPhiL, hPhiR, hstepBPos, hboxB⟩
        have htL0R : (0 : ℝ) < (cert.tL : ℝ) := by exact_mod_cast htL0
        have htR0R : (0 : ℝ) < (cert.tR : ℝ) := lt_of_lt_of_le htL0R (by exact_mod_cast htLR)
        have hbox_at : ∀ x : ℝ, (cert.tL : ℝ) ≤ x → x ≤ (cert.tR : ℝ) →
            cb * x ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT x ≤ speedWeightCubeT x := by
          intro x hxL hxR
          have hx0 : 0 < x := lt_of_lt_of_le htL0R hxL
          set stepB := taylorExpNegLoStepQ (cert.lamHi * rppWCubeTQ cert.tR / (cert.kB : ℚ))
          have hstepBPosR : (0 : ℝ) < (stepB : ℝ) := by exact_mod_cast hstepBPos
          have hpow_le : (cb * (cert.tR : ℝ) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤
              (speedWeightCubeT (cert.tL : ℝ) * (stepB : ℝ) ^ cert.kB) ^ n := by
            rw [mul_pow, mul_pow,
                ← Real.rpow_natCast ((cert.tR : ℝ) ^ ((6 : ℝ) / (n : ℝ))) n,
                ← Real.rpow_mul htR0R.le, div_mul_cancel₀ _ hn_pos.ne',
                show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                ← speedWeightCubeTQ_cast]
            have hcast := Rat.cast_le (K := ℝ).mpr hboxB
            push_cast at hcast
            simpa [cb, stepB] using hcast
          have hcore : cb * (cert.tR : ℝ) ^ ((6 : ℝ) / (n : ℝ)) ≤
              speedWeightCubeT (cert.tL : ℝ) * (stepB : ℝ) ^ cert.kB :=
            le_of_pow_le_pow_left₀ hn.ne'
              (mul_nonneg (speedWeightCubeT_pos htL0R.le).le (pow_nonneg hstepBPosR.le _)) hpow_le
          have hw_nnQ : (0 : ℚ) ≤ cert.lamHi * rppWCubeTQ cert.tR := by
            have : (0 : ℚ) ≤ rppWCubeTQ cert.tR := by
              unfold rppWCubeTQ speedWeightCubeTQ; have : (0 : ℚ) ≤ cert.tR := (htL0.le.trans htLR); positivity
            exact mul_nonneg (hlamLo0.trans hlamLoHi) this
          have hstep_le : (stepB : ℝ) ^ cert.kB ≤ Real.exp (-((cert.lamHi * rppWCubeTQ cert.tR : ℚ) : ℝ)) :=
            taylorExpNegLo_pow_le_exp_neg hkB hw_nnQ hstepBPos
          have hexp_le : C ^ rppWCubeT x * (stepB : ℝ) ^ cert.kB ≤ 1 := by
            rw [hCw_eq]
            have h1 := mul_le_mul_of_nonneg_left hstep_le (Real.exp_pos (lam * rppWCubeT x)).le
            rw [← Real.exp_add] at h1
            refine h1.trans (Real.exp_le_one_iff.mpr ?_)
            rw [Rat.cast_mul, rppWCubeTQ_cast]
            have h2 : lam * rppWCubeT x ≤ (cert.lamHi : ℝ) * rppWCubeT (cert.tR : ℝ) :=
              mul_le_mul hlam_le (rppWCubeT_mono hx0.le hxR) (rppWCubeT_nonneg hx0.le)
                (by exact_mod_cast (hlamLo0.trans hlamLoHi))
            linarith
          have hstep1 : cb * x ^ ((6 : ℝ) / (n : ℝ)) ≤ speedWeightCubeT x * (stepB : ℝ) ^ cert.kB :=
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxR (by positivity)) hcb_pos.le).trans
              (hcore.trans (mul_le_mul_of_nonneg_right (speedWeightCubeT_mono hxL) (pow_nonneg hstepBPosR.le _)))
          calc cb * x ^ ((6 : ℝ) / (n : ℝ)) * C ^ rppWCubeT x
              ≤ (speedWeightCubeT x * (stepB : ℝ) ^ cert.kB) * C ^ rppWCubeT x :=
                mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hC_pos.le _)
            _ = speedWeightCubeT x * (C ^ rppWCubeT x * (stepB : ℝ) ^ cert.kB) := by ring
            _ ≤ speedWeightCubeT x * 1 := mul_le_mul_of_nonneg_left hexp_le (speedWeightCubeT_pos hx0.le).le
            _ = speedWeightCubeT x := mul_one _
        by_cases htL : t ≤ (cert.tL : ℝ)
        · -- On `(0, tL]`: `lam * psi(x) ≤ lamHi * psi(tL) ≤ 1`, so `Phi` increases to `Phi(tL) ≤ 0`, so `fp` decreases!
          have hPhi_mono : MonotoneOn Phi (Set.Ioc 0 (cert.tL : ℝ)) :=
            monotoneOn_of_deriv_nonneg (convex_Ioc 0 _)
              (fun x hx => (hPhi_deriv x hx.1).continuousAt.continuousWithinAt)
              (fun x hx => (hPhi_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                rw [(hPhi_deriv x hx'.1).deriv]
                have hpsi_le : psiCubeR x ≤ psiCubeR (cert.tL : ℝ) :=
                  psiCubeR_strictMono.monotoneOn hx'.1 htL0R hx'.2
                have hpsi_nn : 0 ≤ psiCubeR x := by unfold psiCubeR; have := hx'.1; positivity
                have hprod : lam * psiCubeR x ≤ (cert.lamHi : ℝ) * psiCubeR (cert.tL : ℝ) :=
                  mul_le_mul hlam_le hpsi_le hpsi_nn (by exact_mod_cast (hlamLo0.trans hlamLoHi))
                have hpsiLR : (cert.lamHi : ℝ) * psiCubeR (cert.tL : ℝ) ≤ 1 := by
                  rw [← psiCubeQ_cast]; exact_mod_cast hpsiL
                exact mul_nonneg (by positivity) (by linarith))
          have hPhi_tL : Phi (cert.tL : ℝ) ≤ 0 := by
            have h1 : (n : ℝ) * (cert.tL : ℝ) / (3 + 2 * (cert.tL : ℝ)) - 3 -
                3 * (n : ℝ) * (cert.lamLo : ℝ) * hiCubeR (cert.tL : ℝ) ≤ 0 := by
              rw [← hiCubeQ_cast]; exact_mod_cast hPhiL
            have hhi_nn : 0 ≤ hiCubeR (cert.tL : ℝ) := by unfold hiCubeR; positivity
            have h2 : 3 * (n : ℝ) * (cert.lamLo : ℝ) * hiCubeR (cert.tL : ℝ) ≤
                3 * (n : ℝ) * lam * hiCubeR (cert.tL : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_ge (by positivity)) hhi_nn
            dsimp [Phi]; linarith
          have hanti : AntitoneOn fp (Set.Ioc 0 (cert.tL : ℝ)) :=
            antitoneOn_of_deriv_nonpos (convex_Ioc 0 _)
              (fun x hx => (hfp_deriv x hx.1).continuousAt.continuousWithinAt)
              (fun x hx => (hfp_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                rw [(hfp_deriv x hx'.1).deriv]
                have hle0 := (hPhi_mono hx' ⟨htL0R, le_rfl⟩ hx'.2).trans hPhi_tL
                exact mul_nonpos_of_nonneg_of_nonpos (by have := hx'.1; positivity) hle0)
          have hge := hanti ⟨ht0, htL⟩ ⟨htL0R, le_rfl⟩ htL
          have htL_ok := (hlog_iff (cert.tL : ℝ) htL0R).mp
            (hbox_at (cert.tL : ℝ) le_rfl (by exact_mod_cast htLR))
          exact (hlog_iff t ht0).mpr (htL_ok.trans hge)
        · push Not at htL
          by_cases htR : t ≤ (cert.tR : ℝ)
          · exact hbox_at t htL.le htR
          · push Not at htR
            rcases hPhiR with hR1 | hPhiR_ge
            · exfalso
              have h1 : (cert.tR : ℝ) = 1 := by exact_mod_cast hR1
              linarith
            · -- On `[tR, 1]`: `Phi(tR) ≥ 0` and `Phi'` has same sign as `1 - lam * psi`, so global min is at `{tR, 1}`!
              have hPhi_tR : 0 ≤ Phi (cert.tR : ℝ) := by
                have h1 : 0 ≤ (n : ℝ) * (cert.tR : ℝ) / (3 + 2 * (cert.tR : ℝ)) - 3 -
                    3 * (n : ℝ) * (cert.lamHi : ℝ) * hiCubeR (cert.tR : ℝ) := by
                  rw [← hiCubeQ_cast]; exact_mod_cast hPhiR_ge
                have hhi_nn : 0 ≤ hiCubeR (cert.tR : ℝ) := by unfold hiCubeR; positivity
                have h2 : 3 * (n : ℝ) * lam * hiCubeR (cert.tR : ℝ) ≤
                    3 * (n : ℝ) * (cert.lamHi : ℝ) * hiCubeR (cert.tR : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le (by positivity)) hhi_nn
                dsimp [Phi]; linarith
              have hfp_cont : ContinuousOn fp (Set.Icc (cert.tR : ℝ) 1) :=
                fun x hx => (hfp_deriv x (lt_of_lt_of_le htR0R hx.1)).continuousAt.continuousWithinAt
              have hne : (Set.Icc (cert.tR : ℝ) 1).Nonempty := ⟨t, htR.le, ht1⟩
              rcases isCompact_Icc.exists_isMinOn hne hfp_cont with ⟨x0, hx0_mem, hx0_min⟩
              have hmin_ge : min (fp (cert.tR : ℝ)) (fp 1) ≤ fp x0 := by
                by_cases hxL : x0 = (cert.tR : ℝ)
                · rw [hxL]; exact min_le_left _ _
                · by_cases hxR : x0 = 1
                  · rw [hxR]; exact min_le_right _ _
                  · have hx0_ltL : (cert.tR : ℝ) < x0 := lt_of_le_of_ne hx0_mem.1 (Ne.symm hxL)
                    have hx0_ltR : x0 < 1 := lt_of_le_of_ne hx0_mem.2 hxR
                    have hx0_pos : 0 < x0 := lt_trans htR0R hx0_ltL
                    have hloc : IsLocalMin fp x0 :=
                      hx0_min.isLocalMin (Icc_mem_nhds hx0_ltL hx0_ltR)
                    have hderiv0 : deriv fp x0 = 0 := hloc.deriv_eq_zero
                    rw [(hfp_deriv x0 hx0_pos).deriv] at hderiv0
                    have hPhi0 : Phi x0 = 0 :=
                      (mul_eq_zero.mp hderiv0).resolve_left (by positivity)
                    by_cases hpsi0 : lam * psiCubeR x0 < 1
                    · exfalso
                      have hPhi_smono : StrictMonoOn Phi (Set.Icc (cert.tR : ℝ) x0) :=
                        strictMonoOn_of_deriv_pos (convex_Icc _ _)
                          (fun x hx => (hPhi_deriv x (lt_of_lt_of_le htR0R hx.1)).continuousAt.continuousWithinAt)
                          (fun x hx => by
                            have hx' := interior_subset hx
                            have hxpos : 0 < x := lt_of_lt_of_le htR0R hx'.1
                            rw [(hPhi_deriv x hxpos).deriv]
                            have hps : psiCubeR x ≤ psiCubeR x0 :=
                              psiCubeR_strictMono.monotoneOn hxpos hx0_pos hx'.2
                            have h1 : lam * psiCubeR x ≤ lam * psiCubeR x0 :=
                              mul_le_mul_of_nonneg_left hps hlam_nn
                            exact mul_pos (by positivity) (by linarith))
                      have hlt := hPhi_smono ⟨le_rfl, hx0_ltL.le⟩ ⟨hx0_ltL.le, le_rfl⟩ hx0_ltL
                      linarith
                    · push Not at hpsi0
                      have hPhi_anti : AntitoneOn Phi (Set.Icc x0 1) :=
                        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                          (fun x hx => (hPhi_deriv x (lt_of_lt_of_le hx0_pos hx.1)).continuousAt.continuousWithinAt)
                          (fun x hx => (hPhi_deriv x (lt_of_lt_of_le hx0_pos (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
                          (fun x hx => by
                            have hx' := interior_subset hx
                            have hxpos : 0 < x := lt_of_lt_of_le hx0_pos hx'.1
                            rw [(hPhi_deriv x hxpos).deriv]
                            have hps : psiCubeR x0 ≤ psiCubeR x :=
                              psiCubeR_strictMono.monotoneOn hx0_pos hxpos hx'.1
                            have h1 : lam * psiCubeR x0 ≤ lam * psiCubeR x :=
                              mul_le_mul_of_nonneg_left hps hlam_nn
                            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
                      have hfp_anti : AntitoneOn fp (Set.Icc x0 1) :=
                        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                          (fun x hx => (hfp_deriv x (lt_of_lt_of_le hx0_pos hx.1)).continuousAt.continuousWithinAt)
                          (fun x hx => (hfp_deriv x (lt_of_lt_of_le hx0_pos (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
                          (fun x hx => by
                            have hx' := interior_subset hx
                            have hxpos : 0 < x := lt_of_lt_of_le hx0_pos hx'.1
                            rw [(hfp_deriv x hxpos).deriv]
                            have hle0 : Phi x ≤ 0 := (hPhi_anti ⟨le_rfl, hx0_ltR.le⟩ hx' hx'.1).trans hPhi0.le
                            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0)
                      have h1le : fp 1 ≤ fp x0 := hfp_anti ⟨le_rfl, hx0_ltR.le⟩ ⟨hx0_ltR.le, le_rfl⟩ hx0_ltR.le
                      exact (min_le_right _ _).trans h1le
              have htR_ok := (hlog_iff (cert.tR : ℝ) htR0R).mp
                (hbox_at (cert.tR : ℝ) (by exact_mod_cast htLR) le_rfl)
              have h1_ok := (hlog_iff 1 one_pos).mp hcb_at1
              exact (hlog_iff t ht0).mpr ((le_min htR_ok h1_ok).trans (hmin_ge.trans (hx0_min ⟨htR.le, ht1⟩)))
      · -- Mode 1 (`isMonoDec = true`): `Phi ≤ 0` on all of `(0, 1]`, so `fp(t) ≥ fp(1)`
        simp only [hmode, ↓reduceIte, decide_eq_true_eq] at hcalc
        rcases hcalc with ⟨hpsiL, hpsiR, hPhiBox⟩
        have htL0R : (0 : ℝ) < (cert.tL : ℝ) := by exact_mod_cast htL0
        have htR0R : (0 : ℝ) < (cert.tR : ℝ) := lt_of_lt_of_le htL0R (by exact_mod_cast htLR)
        have hPhi_box : ∀ x : ℝ, (cert.tL : ℝ) ≤ x → x ≤ (cert.tR : ℝ) → Phi x ≤ 0 := by
          intro x hxL hxR
          have hx0 : 0 < x := lt_of_lt_of_le htL0R hxL
          have h1 : (n : ℝ) * x / (3 + 2 * x) ≤ (n : ℝ) * (cert.tR : ℝ) / (3 + 2 * (cert.tR : ℝ)) := by
            simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_three_add_two_mono hx0 hxR) hn_pos.le
          have h2 : 3 * (n : ℝ) * (cert.lamLo : ℝ) * hiCubeR (cert.tL : ℝ) ≤ 3 * (n : ℝ) * lam * hiCubeR x := by
            have hhi_le : hiCubeR (cert.tL : ℝ) ≤ hiCubeR x := hiCubeR_strictMono.monotoneOn htL0R hx0 hxL
            have hhi_nn : 0 ≤ hiCubeR (cert.tL : ℝ) := by unfold hiCubeR; positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlam_ge (by positivity)) hhi_le hhi_nn (by positivity)
          have hboxR : (n : ℝ) * (cert.tR : ℝ) / (3 + 2 * (cert.tR : ℝ)) - 3 -
              3 * (n : ℝ) * (cert.lamLo : ℝ) * hiCubeR (cert.tL : ℝ) ≤ 0 := by
            rw [← hiCubeQ_cast]; exact_mod_cast hPhiBox
          dsimp [Phi]; linarith
        have hPhi_all : ∀ x : ℝ, 0 < x → x ≤ 1 → Phi x ≤ 0 := by
          intro x hx0 hx1
          by_cases hxL : x ≤ (cert.tL : ℝ)
          · have hPhi_mono : MonotoneOn Phi (Set.Ioc 0 (cert.tL : ℝ)) :=
              monotoneOn_of_deriv_nonneg (convex_Ioc 0 _)
                (fun y hy => (hPhi_deriv y hy.1).continuousAt.continuousWithinAt)
                (fun y hy => (hPhi_deriv y (interior_subset hy).1).differentiableAt.differentiableWithinAt)
                (fun y hy => by
                  have hy' := interior_subset hy
                  rw [(hPhi_deriv y hy'.1).deriv]
                  have hps : psiCubeR y ≤ psiCubeR (cert.tL : ℝ) :=
                    psiCubeR_strictMono.monotoneOn hy'.1 htL0R hy'.2
                  have hps_nn : 0 ≤ psiCubeR y := by unfold psiCubeR; have := hy'.1; positivity
                  have hprod : lam * psiCubeR y ≤ (cert.lamHi : ℝ) * psiCubeR (cert.tL : ℝ) :=
                    mul_le_mul hlam_le hps hps_nn (by exact_mod_cast (hlamLo0.trans hlamLoHi))
                  have hpsiLR : (cert.lamHi : ℝ) * psiCubeR (cert.tL : ℝ) ≤ 1 := by
                    rw [← psiCubeQ_cast]; exact_mod_cast hpsiL
                  exact mul_nonneg (by positivity) (by linarith))
            exact (hPhi_mono ⟨hx0, hxL⟩ ⟨htL0R, le_rfl⟩ hxL).trans (hPhi_box (cert.tL : ℝ) le_rfl (by exact_mod_cast htLR))
          · push Not at hxL
            by_cases hxR : x ≤ (cert.tR : ℝ)
            · exact hPhi_box x hxL.le hxR
            · push Not at hxR
              rcases hpsiR with hR1 | hpsiR_ge
              · exfalso
                have : (cert.tR : ℝ) = 1 := by exact_mod_cast hR1
                linarith
              · have hPhi_anti : AntitoneOn Phi (Set.Icc (cert.tR : ℝ) 1) :=
                  antitoneOn_of_deriv_nonpos (convex_Icc _ 1)
                    (fun y hy => (hPhi_deriv y (lt_of_lt_of_le htR0R hy.1)).continuousAt.continuousWithinAt)
                    (fun y hy => (hPhi_deriv y (lt_of_lt_of_le htR0R (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
                    (fun y hy => by
                      have hy' := interior_subset hy
                      have hypos : 0 < y := lt_of_lt_of_le htR0R hy'.1
                      rw [(hPhi_deriv y hypos).deriv]
                      have hps : psiCubeR (cert.tR : ℝ) ≤ psiCubeR y :=
                        psiCubeR_strictMono.monotoneOn htR0R hypos hy'.1
                      have hps_nn : 0 ≤ psiCubeR (cert.tR : ℝ) := by unfold psiCubeR; positivity
                      have hprod : (cert.lamLo : ℝ) * psiCubeR (cert.tR : ℝ) ≤ lam * psiCubeR y :=
                        mul_le_mul hlam_ge hps hps_nn hlam_nn
                      have hpsiRR : (1 : ℝ) ≤ (cert.lamLo : ℝ) * psiCubeR (cert.tR : ℝ) := by
                        rw [← psiCubeQ_cast]; exact_mod_cast hpsiR_ge
                      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
                exact (hPhi_anti ⟨le_rfl, by exact_mod_cast htR1⟩ ⟨hxR.le, hx1⟩ hxR.le).trans
                  (hPhi_box (cert.tR : ℝ) (by exact_mod_cast htLR) le_rfl)
        have hfp_anti : AntitoneOn fp (Set.Ioc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun x hx => (hfp_deriv x hx.1).continuousAt.continuousWithinAt)
            (fun x hx => (hfp_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              rw [(hfp_deriv x hx'.1).deriv]
              exact mul_nonpos_of_nonneg_of_nonpos (by have := hx'.1; positivity) (hPhi_all x hx'.1 hx'.2))
        have h1_ok := (hlog_iff 1 one_pos).mp hcb_at1
        exact (hlog_iff t ht0).mpr (h1_ok.trans (hfp_anti ⟨ht0, ht1⟩ ⟨one_pos, le_rfl⟩ ht1))
    exact ⟨hcb_goal, hci_goal⟩
  · have hbf : _ = false := Bool.eq_false_iff.mpr hbase
    simp only [hbf, Bool.not_false, ↓reduceIte] at hcalc
    cases hcalc

/-! ### Direct-W & Schur-W Jensen Theorems from Exact Calculus Certificates -/

private theorem rat_le_rpow_of_nat_sharp {rNum rDen bNum bDen : ℕ} {exp : ℚ}
    (hbPos : 0 < bDen) (hbGe : bDen ≤ bNum)
    (hchk : checkRatLePowNat rNum rDen bNum bDen exp = true) :
    ((rNum : ℝ) / (rDen : ℝ)) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ) := by
  unfold checkRatLePowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, _, hexp0, hineq⟩
  have hB_pos : (0 : ℝ) < (bNum : ℝ) / (bDen : ℝ) := by
    have : 0 < bNum := lt_of_lt_of_le hbPos hbGe; positivity
  have hed_pos : 0 < exp.den := exp.pos
  have hexp_eq : (exp : ℝ) = ((exp.num.toNat : ℕ) : ℝ) / (exp.den : ℝ) := by
    rw [Rat.cast_def]
    have hcast : ((exp.num.toNat : ℕ) : ℝ) = (exp.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hexp0)
    rw [hcast]
  have hpow : (((rNum : ℝ) / (rDen : ℝ)) ^ exp.den) ≤
      (((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ)) ^ exp.den := by
    rw [← Real.rpow_natCast (((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ)) exp.den,
        ← Real.rpow_mul hB_pos.le, hexp_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hed_pos.ne'),
        Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hineq
  exact le_of_pow_le_pow_left₀ hed_pos.ne' (Real.rpow_nonneg hB_pos.le _) hpow

private theorem rat_le_w_mul_inv_rpow_of_nat_sharp {eNum eDen dNum dDen : ℕ} {wEnd exp : ℚ}
    (hdPos : 0 < dDen) (hdGe : dDen ≤ dNum)
    (hchk : checkRatLeWDivPowNat eNum eDen dNum dDen wEnd exp = true) :
    ((eNum : ℝ) / (eDen : ℝ)) ≤ (wEnd : ℝ) * ((dNum : ℝ) / (dDen : ℝ)) ^ (-(exp : ℝ)) := by
  unfold checkRatLeWDivPowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, _, hwPos, hexp0, hineq⟩
  have hD_pos : (0 : ℝ) < (dNum : ℝ) / (dDen : ℝ) := by
    have : 0 < dNum := lt_of_lt_of_le hdPos hdGe; positivity
  have hW_pos : (0 : ℝ) < (wEnd : ℝ) := Rat.cast_pos.mpr hwPos
  have hed_pos : 0 < exp.den := exp.pos
  have hexp_eq : (exp : ℝ) = ((exp.num.toNat : ℕ) : ℝ) / (exp.den : ℝ) := by
    rw [Rat.cast_def]
    have hcast : ((exp.num.toNat : ℕ) : ℝ) = (exp.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hexp0)
    rw [hcast]
  have hw_eq : (wEnd : ℝ) = ((wEnd.num.toNat : ℕ) : ℝ) / (wEnd.den : ℝ) := by
    rw [Rat.cast_def]
    have hcast : ((wEnd.num.toNat : ℕ) : ℝ) = (wEnd.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hwPos.le)
    rw [hcast]
  have hmul_le : ((eNum : ℝ) / (eDen : ℝ)) * ((dNum : ℝ) / (dDen : ℝ)) ^ (exp : ℝ) ≤ (wEnd : ℝ) := by
    have hpow : (((eNum : ℝ) / (eDen : ℝ)) * ((dNum : ℝ) / (dDen : ℝ)) ^ (exp : ℝ)) ^ exp.den ≤
        (wEnd : ℝ) ^ exp.den := by
      rw [mul_pow, ← Real.rpow_natCast (((dNum : ℝ) / (dDen : ℝ)) ^ (exp : ℝ)) exp.den,
          ← Real.rpow_mul hD_pos.le, hexp_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hed_pos.ne'),
          Real.rpow_natCast, hw_eq, div_pow, div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : ((eNum ^ exp.den * dNum ^ exp.num.toNat * wEnd.den ^ exp.den : ℕ) : ℝ) ≤
          ((wEnd.num.toNat ^ exp.den * eDen ^ exp.den * dDen ^ exp.num.toNat : ℕ) : ℝ) := by
        exact_mod_cast hineq
      push_cast at hcast; linarith
    exact le_of_pow_le_pow_left₀ hed_pos.ne' hW_pos.le hpow
  rw [Real.rpow_neg hD_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
  exact hmul_le

private theorem fin_prod_split2_sharp {n a b : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * (∏ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  have heq : n = a + b := hab.symm
  have h1 : (∏ i : Fin n, f i) = ∏ k : Fin (a + b), f ⟨k.1, by omega⟩ :=
    Fintype.prod_equiv (finCongr heq) _ _ (fun i => by simp)
  rw [h1, Fin.prod_univ_add]; rfl

private theorem fin_prod_split_direct_sharp {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
  have h1 := fin_prod_split2_sharp (a := r) (b := n - r) (by omega) f
  have h2 := fin_prod_split2_sharp (a := 1) (b := r - 1) (by omega) (fun i : Fin r => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2; simpa [h2] using h1

private theorem fin_prod_split_schur_sharp {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin r, f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
  have h1 := fin_prod_split2_sharp (a := r + 1) (b := n - 1 - r) (by omega) f
  have h2 := fin_prod_split2_sharp (a := 1) (b := r) (by omega) (fun i : Fin (r + 1) => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2; simpa [h2] using h1

private theorem fin_sum_split_direct_sharp {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ +
      (∑ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩) +
      (∑ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
  have h1 : (∑ i : Fin n, f i) =
      (∑ i : Fin r, f ⟨i.1, by omega⟩) + (∑ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
    have heq : n = r + (n - r) := (Nat.add_sub_of_le hrn.le).symm
    have := Fin.sum_univ_add (a := r) (b := n - r) (fun k : Fin (r + (n - r)) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin n, f i) = ∑ k : Fin (r + (n - r)), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this]; rfl
  have h2 : (∑ i : Fin r, f ⟨i.1, by omega⟩) =
      f ⟨0, by omega⟩ + ∑ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩ := by
    have heq : r = 1 + (r - 1) := (Nat.add_sub_of_le hr).symm
    have := Fin.sum_univ_add (a := 1) (b := r - 1) (fun k : Fin (1 + (r - 1)) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin r, f ⟨i.1, by omega⟩) = ∑ k : Fin (1 + (r - 1)), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this, Fin.sum_univ_one]; rfl
  rw [h1, h2]

private theorem fin_sum_split_schur_sharp {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ +
      (∑ i : Fin r, f ⟨1 + i.1, by omega⟩) +
      (∑ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
  have h1 : (∑ i : Fin n, f i) =
      (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) + (∑ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
    have heq : n = (r + 1) + (n - 1 - r) := by omega
    have := Fin.sum_univ_add (a := r + 1) (b := n - 1 - r)
      (fun k : Fin ((r + 1) + (n - 1 - r)) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin n, f i) = ∑ k : Fin ((r + 1) + (n - 1 - r)), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this]; rfl
  have h2 : (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) =
      f ⟨0, by omega⟩ + ∑ i : Fin r, f ⟨1 + i.1, by omega⟩ := by
    have heq : r + 1 = 1 + r := by omega
    have := Fin.sum_univ_add (a := 1) (b := r) (fun k : Fin (1 + r) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) = ∑ k : Fin (1 + r), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this, Fin.sum_univ_one]; rfl
  rw [h1, h2]

private theorem rpow_prod_eq_prod_rpow_sharp {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a t))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem rpow_sum_eq_prod_rpow_sharp {ι : Type*} (s : Finset ι) (b : ℝ) (hb : 0 < b) (f : ι → ℝ) :
    b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add hb, ih]

private theorem sum_sq_ge_jensen_cube_sharp {n : ℕ} (hn : 1 ≤ n) {t0 : ℚ} (ht0_nn : 0 ≤ t0)
    {W_lo : ℚ} {u : Fin n → ℝ} (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) :
    (1 + (jensenAlphaCubeQ t0 : ℝ) * ((W_lo : ℝ) - 3 / 5) -
      ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0 : ℝ)) ≤ ∑ i : Fin n, u i ^ 2 := by
  have hα_eq : (jensenAlphaCubeQ t0 : ℝ) =
      6 * (1 + (2 / 3 : ℝ) * (t0 : ℝ)) ^ 2 / (6 + (10 / 3 : ℝ) * (t0 : ℝ)) := by
    unfold jensenAlphaCubeQ; push_cast; rfl
  have hβ_eq : (jensenBetaCubeQ t0 : ℝ) =
      (2 / 3 : ℝ) * (t0 : ℝ) ^ 7 / (6 + (10 / 3 : ℝ) * (t0 : ℝ)) := by
    unfold jensenBetaCubeQ; push_cast; rfl
  have hα_nn : 0 ≤ (jensenAlphaCubeQ t0 : ℝ) := by
    rw [hα_eq]
    have : (0 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_nn
    positivity
  have hsplit_sq : ∑ i : Fin n, u i ^ 2 =
      1 + ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ ⟨0, by omega⟩), hu0]
    norm_num
  have hsplit_W : totalWCube u - 3 / 5 =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), rppWCube (u i) := by
    unfold totalWCube
    rw [← Finset.add_sum_erase Finset.univ (fun i => rppWCube (u i)) (Finset.mem_univ ⟨0, by omega⟩),
        hu0, rppWCube_one]
    ring
  have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_tang :
      (jensenAlphaCubeQ t0 : ℝ) * (totalWCube u - 3 / 5) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0 : ℝ) ≤
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [hsplit_W, Finset.mul_sum]
    have hconst : ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0 : ℝ) =
        ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (jensenBetaCubeQ t0 : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hα_eq, hβ_eq]
    exact sq_ge_jensen_tangent_cube (by exact_mod_cast ht0_nn) (hu i).1.le
  rw [hsplit_sq]
  have hmono := mul_le_mul_of_nonneg_left (show (W_lo : ℝ) - 3 / 5 ≤ totalWCube u - 3 / 5 by linarith) hα_nn
  linarith

private theorem calcPos_pars {n cNum cDen cbNum cbDen ciNum ciDen : ℕ} {cert : CubeCalcPosCert}
    (hcalc : checkCubeBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true) :
    0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
  unfold checkCubeBotCalculusPos at hcalc
  by_cases hb :
      decide (
        0 < n ∧ 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
        0 < cert.kLam ∧ 0 < cert.kB ∧
        0 ≤ cert.lamLo ∧ cert.lamLo ≤ cert.lamHi ∧
        0 < taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ)) ∧
        1 ≤ ((cNum : ℚ) / (cDen : ℚ)) * (taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ))) ^ cert.kLam ∧
        ((cNum : ℚ) / (cDen : ℚ)) ≤ taylorExpLoQ cert.kLam cert.lamHi ∧
        ciNum ^ 5 * cNum ^ 3 ≤ ciDen ^ 5 * cDen ^ 3 ∧
        (3 * cbNum) ^ 5 * cNum ^ 3 ≤ (5 * cbDen) ^ 5 * cDen ^ 3 ∧
        0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1) = true
  · rcases decide_eq_true_eq.mp hb with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hbf : _ = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.not_false, ↓reduceIte] at hcalc
    cases hcalc

private theorem calcNeg_pars {n dNum dDen cbNum cbDen ciNum ciDen : ℕ} {cert : CubeCalcNegCert}
    (hcalc : checkCubeBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true) :
    0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
  unfold checkCubeBotCalculusNeg at hcalc
  simp only [decide_eq_true_eq] at hcalc
  rcases hcalc with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Direct-W `λ ≥ 0` Exact-Calculus Theorem (`direct_W_cube_pos_of_calc`):** -/
theorem direct_W_cube_pos_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : CubeCalcPosCert}
    (hcalc : checkCubeBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkDirectWCubePosTail n r W_lo H_val cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
  rcases calcPos_pars hcalc with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWCubePosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, hWlo_3, _, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hRlo_le : R_lo ≤ C ^ ((W_lo : ℝ) - 3 / 5) := by
    simpa [R_lo, C] using rat_le_rpow_of_nat_sharp hcD hcGe hRlo_chk
  have hC_mono : C ^ ((W_lo : ℝ) - 3 / 5) ≤ C ^ (totalWCube u - 3 / 5) :=
    Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith)
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin (r - 1), rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWCube (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct_sharp hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hpow_split : C ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hC_pos, rpow_sum_eq_prod_rpow_sharp _ C hC_pos,
        rpow_sum_eq_prod_rpow_sharp _ C hC_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_sharp _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_direct_sharp hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun i _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun i _ => (botCoordCubeCalcPos_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun j _ => (botCoordCubeCalcPos_ge hcalc (hu _).1 (hu _).2).1)
  have hH_leR : (H_val : ℝ) ≤ (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [R_lo, cb, ci] using hcast
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h3 : (((3 / 5 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_3
    push_cast at h3; linarith
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩; dsimp [R_lo]; positivity
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩)) :=
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _))
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _)
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ ((W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1)) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWCube u * C ^ (totalWCube u - 3 / 5) * cb ^ (n - r) * ci ^ (r - 1)) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hWR := mul_le_mul hWlo (hRlo_le.trans hC_mono) hRlo_pos.le (by linarith)
        have h1 : (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) ≤
            totalWCube u * C ^ (totalWCube u - 3 / 5) * cb ^ (n - r) * ci ^ (r - 1) := by
          have : 0 ≤ cb ^ (n - r) * ci ^ (r - 1) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = totalWCube u *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ totalWCube u * 1 * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in (by linarith)) hprod_out hprod_out_nn (by linarith)
    _ = totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by ring

/-- **Direct-W `λ < 0` Exact-Calculus Theorem (`direct_W_cube_neg_of_calc`):** -/
theorem direct_W_cube_neg_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ} {dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : CubeCalcNegCert}
    (hcalc : checkCubeBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkDirectWCubeNegTail n r W_lo W_hi H_val dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) (hWhi : totalWCube u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
  rcases calcNeg_pars hcalc with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWCubeNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨⟨_, _, _, hWlo_3, _, _, hHle⟩, hElo⟩, hEhi⟩
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set e_min : ℝ := (e_min_num : ℝ) / (e_min_den : ℝ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have he_pos : 0 < e_min := by
    unfold checkRatLeWDivPowNat at hElo; simp only [decide_eq_true_eq] at hElo
    rcases hElo with ⟨heN, heD, _, _, _⟩; dsimp [e_min]; positivity
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h3 : (((3 / 5 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_3
    push_cast at h3; linarith
  have h_lo_r : e_min ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 3 / 5)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat_sharp hdD hdGe hElo
  have h_hi_r : e_min ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 3 / 5)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat_sharp hdD hdGe hEhi
  have hE_conc : e_min ≤ totalWCube u * D ^ (-(totalWCube u - 3 / 5)) := by
    have hshift : ∀ x : ℝ, D ^ (-(x - 7 / 10)) = D ^ (-(x - 3 / 5)) * D ^ ((1 : ℝ) / 10) := fun x => by
      rw [← Real.rpow_add hD_pos]; congr 1; ring
    have hD10_pos : 0 < D ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hD_pos _
    have h_lo_7 : e_min * D ^ ((1 : ℝ) / 10) ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 7 / 10)) := by
      rw [hshift, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_lo_r hD10_pos.le
    have h_hi_7 : e_min * D ^ ((1 : ℝ) / 10) ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 7 / 10)) := by
      rw [hshift, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_hi_r hD10_pos.le
    have h7 := w_mul_inv_rpow_ge_min_endpoints hD_pos hWlo_pos hWlo hWhi (mul_pos he_pos hD10_pos) h_lo_7 h_hi_7
    rw [hshift, ← mul_assoc] at h7
    exact le_of_mul_le_mul_right h7 hD10_pos
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin (r - 1), rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWCube (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct_sharp hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hDpow_split : D ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), D ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hD_pos, rpow_sum_eq_prod_rpow_sharp _ D hD_pos,
        rpow_sum_eq_prod_rpow_sharp _ D hD_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_sharp _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_direct_sharp hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        ∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordCubeCalcNeg_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩)) *
          (∏ j : Fin (n - r), D ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordCubeCalcNeg_ge hcalc (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _)
  have hprod_in_nn : 0 ≤ ci ^ (r - 1) *
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu _).1.le _)
  have hH_leR : (H_val : ℝ) ≤ e_min * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [e_min, cb, ci] using hcast
  have hDinv_mul : D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (e_min * cb ^ (n - r) * ci ^ (r - 1)) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWCube u * D ^ (-(totalWCube u - 3 / 5))) *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have h1 : (e_min * cb ^ (n - r) * ci ^ (r - 1)) *
            ((∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) =
            e_min * (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
              (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
        rw [h1]
        have hnn : 0 ≤ (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
            (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) :=
          mul_nonneg hprod_in_nn hprod_out_nn
        nlinarith [hE_conc]
    _ ≤ (totalWCube u * D ^ (-(totalWCube u - 3 / 5))) *
          (∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩)) *
            (∏ j : Fin (n - r), D ^ rppWCube (u ⟨r + j.1, by omega⟩))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _)))
          hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = totalWCube u * (D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5)) *
          ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

/-- **Schur-W Jensen `λ ≥ 0` Exact-Calculus Theorem (`schur_W_jensen_cube_pos_of_calc`):** -/
theorem schur_W_jensen_cube_pos_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ}
    {t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : CubeCalcPosCert}
    (hcalc : checkCubeBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkSchurWJensenCubePosTail n r W_lo H_val t0Num t0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
  rcases calcPos_pars hcalc with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenCubePosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, _, _, ht0D, _, hs2N, hs2D, hs2_le, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  set s2_lo : ℝ := (s2_lo_num : ℝ) / (s2_lo_den : ℝ)
  set t0Q : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hs2_pos : 0 < s2_lo := by dsimp [s2_lo]; positivity
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩; dsimp [R_lo]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_cube_sharp (by omega) (show (0 : ℚ) ≤ t0Q by dsimp [t0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaCubeQ t0Q : ℝ) * ((W_lo : ℝ) - 3 / 5) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le; simpa [s2_lo, t0Q] using hcast
    exact h2.trans h1
  have hRlo_le : R_lo ≤ C ^ (totalWCube u - 3 / 5) := by
    have h1 : R_lo ≤ C ^ ((W_lo : ℝ) - 3 / 5) := by
      simpa [R_lo, C] using rat_le_rpow_of_nat_sharp hcD hcGe hRlo_chk
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin r, rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur_sharp hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hpow_split : C ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hC_pos, rpow_sum_eq_prod_rpow_sharp _ C hC_pos,
        rpow_sum_eq_prod_rpow_sharp _ C hC_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_sharp _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_schur_sharp hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun i _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun i _ => (botCoordCubeCalcPos_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun j _ => (botCoordCubeCalcPos_ge hcalc (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) :=
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _))
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _)
  have hH_leR : (H_val : ℝ) ≤ s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [s2_lo, R_lo, cb, ci] using hcast
  have hs2_sum_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * C ^ (totalWCube u - 3 / 5) * cb ^ (n - 1 - r) * ci ^ r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hSR := mul_le_mul hs2_ge hRlo_le hRlo_pos.le hs2_sum_nn
        have h1 : s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r ≤
            (∑ i : Fin n, u i ^ 2) * C ^ (totalWCube u - 3 / 5) * cb ^ (n - 1 - r) * ci ^ r := by
          have : 0 ≤ cb ^ (n - 1 - r) * ci ^ r := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = (∑ i : Fin n, u i ^ 2) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ (∑ i : Fin n, u i ^ 2) * 1 * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in hs2_sum_nn) hprod_out hprod_out_nn (by linarith)
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by ring

/-- **Schur-W Jensen `λ < 0` Exact-Calculus Theorem (`schur_W_jensen_cube_neg_of_calc`):** -/
theorem schur_W_jensen_cube_neg_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ}
    {t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : CubeCalcNegCert}
    (hcalc : checkCubeBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkSchurWJensenCubeNegTail n r W_lo W_hi H_val t0Num t0Den s2_lo_num s2_lo_den
      dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) (hWhi : totalWCube u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
  rcases calcNeg_pars hcalc with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenCubeNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, _, _, _, ht0D, _, hs2N, hs2D, hs2_le, hHle⟩, hRhi_chk⟩
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_hi : ℝ := (R_hi_num : ℝ) / (R_hi_den : ℝ)
  set s2_lo : ℝ := (s2_lo_num : ℝ) / (s2_lo_den : ℝ)
  set t0Q : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have hs2_pos : 0 < s2_lo := by dsimp [s2_lo]; positivity
  have hRhi_pos : 0 < R_hi := by
    unfold checkRatLeWDivPowNat at hRhi_chk; simp only [decide_eq_true_eq] at hRhi_chk
    rcases hRhi_chk with ⟨hRN, hRD, _, _, _⟩; dsimp [R_hi]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_cube_sharp (by omega) (show (0 : ℚ) ≤ t0Q by dsimp [t0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaCubeQ t0Q : ℝ) * ((W_lo : ℝ) - 3 / 5) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le; simpa [s2_lo, t0Q] using hcast
    exact h2.trans h1
  have hRhi_le : R_hi ≤ D ^ (-(totalWCube u - 3 / 5)) := by
    have h1 : R_hi ≤ 1 * D ^ (-((W_hi : ℝ) - 3 / 5)) := by
      simpa [R_hi, D] using rat_le_w_mul_inv_rpow_of_nat_sharp hdD hdGe hRhi_chk
    rw [one_mul] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith))
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin r, rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur_sharp hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hDpow_split : D ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin r, D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), D ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hD_pos, rpow_sum_eq_prod_rpow_sharp _ D hD_pos,
        rpow_sum_eq_prod_rpow_sharp _ D hD_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_sharp _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_schur_sharp hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        ∏ i : Fin r, D ^ rppWCube (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordCubeCalcNeg_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩)) *
          (∏ j : Fin (n - 1 - r), D ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordCubeCalcNeg_ge hcalc (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _)
  have hprod_in_nn : 0 ≤ ci ^ r *
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu _).1.le _)
  have hH_leR : (H_val : ℝ) ≤ s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [s2_lo, R_hi, cb, ci] using hcast
  have hs2_sum_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDinv_mul : D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWCube u - 3 / 5))) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have h1 : (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) *
            ((∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) =
            (s2_lo * R_hi) * (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
              (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
        rw [h1]
        have hSR := mul_le_mul hs2_ge hRhi_le hRhi_pos.le hs2_sum_nn
        have hnn := mul_nonneg hprod_in_nn hprod_out_nn
        nlinarith
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWCube u - 3 / 5))) *
          (∏ i : Fin r, D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩)) *
            (∏ j : Fin (n - 1 - r), D ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in (mul_nonneg hs2_sum_nn (Real.rpow_nonneg hD_pos.le _)))
          hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg hs2_sum_nn (Real.rpow_nonneg hD_pos.le _))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = (∑ i : Fin n, u i ^ 2) * (D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5)) *
          ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

end ExactCalculusHW

/-! ## §4  Lever 5C (`W`-Coupled `PddWaste`) & Stacked `Mix(.60, 1/3) + Vor2D` End-to-End Closure -/

section WCoupledPddAndVor2D

/-- `W`-coupled `q`-product cap for any `s`-subset `S ⊆ Fin n` disjoint from `k₀`:
`∏_{i ∈ S} q_cube(u_i) ≤ qCubeOfWUpQ M (min(3/5, (W_hi - 3/5)/s)) ^ s`. -/
def qProdNoK0CapW (M : ℕ) (W_hi : ℚ) (s : ℕ) : ℚ :=
  if s = 0 then 1
  else
    let wAvg : ℚ := max 0 (min (3 / 5 : ℚ) ((W_hi - 3 / 5 : ℚ) / (s : ℚ)))
    (qCubeOfWUpQ M wAvg) ^ s

/-- `W`-coupled `q`-product cap for any `r`-subset `J ⊆ Fin n`:
`∏_{i ∈ J} q_cube(u_i) ≤ (5/3) * qCubeOfWUpQ M (min(3/5, (W_hi - 3/5)/(r - 1))) ^ (r - 1)` (`r ≥ 2`). -/
def qProdCapW (M : ℕ) (W_hi : ℚ) (r : ℕ) : ℚ :=
  if r = 0 then 1
  else if r = 1 then 5 / 3
  else (5 / 3 : ℚ) * qProdNoK0CapW M W_hi (r - 1)

private theorem prod_le_avg_pow_sharp {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have h1 := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 : ℝ) / (s.card : ℝ)) f
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard_pos.ne'])
    hf
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _) h1 s.card
  rw [← Real.rpow_natCast (∏ i ∈ s, (f i) ^ ((1 : ℝ) / (s.card : ℝ))) s.card,
      rpow_prod_eq_prod_rpow_sharp s _ (fun i hi => Real.rpow_nonneg (hf i hi) _)] at hpow
  have hL : ∏ i ∈ s, ((f i) ^ ((1 : ℝ) / (s.card : ℝ))) ^ (s.card : ℝ) = ∏ i ∈ s, f i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hf i hi), one_div_mul_cancel hcard_pos.ne', Real.rpow_one]
  have hR : ∑ i ∈ s, (1 : ℝ) / (s.card : ℝ) * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hL, hR] at hpow; exact hpow

/-- **Lever 5C Core Lemma (`prod_qCube_subset_not_mem_le_of_totalW`):**
For any `s`-subset `S ⊆ Fin n` with `k₀ ∉ S`, `u k₀ = 1`, and `totalWCube u ≤ W_hi`,
`∏ i ∈ S, speedWeightCube (u i) ≤ qProdNoK0CapW M W_hi s`. -/
theorem prod_qCube_subset_not_mem_le_of_totalW {n s M : ℕ} (hM : 0 < M)
    {W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (S : Finset (Fin n)) (hS_card : S.card = s) (hk0_not : k₀ ∉ S) :
    ∏ i ∈ S, speedWeightCube (u i) ≤ (qProdNoK0CapW M W_hi s : ℝ) := by
  unfold qProdNoK0CapW
  by_cases hs0 : s = 0
  · subst hs0
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS_card
    simp [hS_emp]
  · simp only [hs0, ↓reduceIte, Rat.cast_pow]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hsum_w_le : ∑ i ∈ S, rppWCube (u i) ≤ (W_hi : ℝ) - 3 / 5 := by
      have hsub : S ⊆ Finset.univ.erase k₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hk0_not (h ▸ hx), Finset.mem_univ x⟩
      have h1 : ∑ i ∈ S, rppWCube (u i) ≤ ∑ i ∈ Finset.univ.erase k₀, rppWCube (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWCube_nonneg (u i)
      have h2 : ∑ i ∈ Finset.univ.erase k₀, rppWCube (u i) = totalWCube u - 3 / 5 := by
        unfold totalWCube
        rw [← Finset.add_sum_erase Finset.univ (fun i => rppWCube (u i)) (Finset.mem_univ k₀),
            hk₀, rppWCube_one]
        ring
      linarith
    set wbar : ℝ := (∑ i ∈ S, rppWCube (u i)) / (s : ℝ)
    have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 3 / 5 := by
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i)) hs_pos.le
      · rw [div_le_iff₀ hs_pos]
        calc ∑ i ∈ S, rppWCube (u i) ≤ ∑ _i ∈ S, (3 / 5 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppWCube_bounds (hu i).1.le (hu i).2).2
          _ = (S.card : ℝ) * (3 / 5 : ℝ) := by simp
          _ = (3 / 5 : ℝ) * (s : ℝ) := by rw [hS_card, mul_comm]
    set wAvgQ : ℚ := max 0 (min (3 / 5 : ℚ) ((W_hi - 3 / 5 : ℚ) / (s : ℚ)))
    have hwbar_le : wbar ≤ (wAvgQ : ℝ) := by
      dsimp [wAvgQ]; push_cast
      exact le_max_of_le_right (le_min hwbar_bounds.2 (div_le_div_of_nonneg_right hsum_w_le hs_pos.le))
    rcases exists_rppWCubeT_eq hwbar_bounds.1 hwbar_bounds.2 with ⟨tbar, htbar0, htbar1, htbar_eq⟩
    have hj := sum_speedWeightCube_le_card_mul_of_avg S hS_ne u
      (fun i _ => ⟨(hu i).1.le, (hu i).2⟩) htbar0 (by simpa [hS_card, wbar] using htbar_eq)
    rw [hS_card] at hj
    have hceil := speedWeightCubeT_le_qCubeOfWUpQ hM htbar0 htbar1 (htbar_eq.le.trans hwbar_le)
    have havg_q : (∑ i ∈ S, speedWeightCube (u i)) / (s : ℝ) ≤ (qCubeOfWUpQ M wAvgQ : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      exact hj.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hceil hs_pos.le)
    have hamgm := prod_le_avg_pow_sharp S hS_ne (fun i => speedWeightCube (u i))
      (fun i _ => (speedWeightCube_pos (u i)).le)
    rw [hS_card] at hamgm
    exact hamgm.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => (speedWeightCube_pos (u i)).le) hs_pos.le)
      havg_q s)

/-- **Lever 5C Unified `r`-Subset Lemma (`prod_qCube_subset_le_of_totalW`):**
For ANY `r`-subset `J ⊆ Fin n` (whether `k₀ ∈ J` or `k₀ ∉ J`), `u k₀ = 1`, and `totalWCube u ≤ W_hi`,
`∏ i ∈ J, speedWeightCube (u i) ≤ qProdCapW M W_hi r`. -/
theorem prod_qCube_subset_le_of_totalW {n r M : ℕ} (hM : 0 < M)
    {W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (J : Finset (Fin n)) (hJ_card : J.card = r) :
    ∏ i ∈ J, speedWeightCube (u i) ≤ (qProdCapW M W_hi r : ℝ) := by
  unfold qProdCapW
  by_cases hr0 : r = 0
  · subst hr0; have hJ : J = ∅ := Finset.card_eq_zero.mp hJ_card; simp [hJ]
  · simp only [hr0, ↓reduceIte]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte]
      rcases Finset.card_eq_one.mp hJ_card with ⟨x, rfl⟩
      simpa using speedWeightCube_le_qMax (hu x).2
    · simp only [hr1, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `i0 = k0` if `k0 ∈ J`, else any `i0 ∈ J`; in both cases `k0 ∉ J.erase i0`!
      have hex : ∃ i0 ∈ J, k₀ ∉ J.erase i0 := by
        by_cases hk : k₀ ∈ J
        · exact ⟨k₀, hk, Finset.notMem_erase k₀ J⟩
        · rcases hJ_ne with ⟨x, hx⟩
          exact ⟨x, hx, fun hm => hk (Finset.mem_of_mem_erase hm)⟩
      rcases hex with ⟨i0, hi0, hk0_not⟩
      have hJ'_card : (J.erase i0).card = r - 1 := by rw [Finset.card_erase_of_mem hi0, hJ_card]
      have h1 : speedWeightCube (u i0) ≤ 5 / 3 := speedWeightCube_le_qMax (hu i0).2
      have h2 := prod_qCube_subset_not_mem_le_of_totalW hM hu k₀ hk₀ hW_hi (J.erase i0) hJ'_card hk0_not
      rw [← Finset.mul_prod_erase J (fun i => speedWeightCube (u i)) hi0]
      exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => (speedWeightCube_pos (u i)).le) (by norm_num)

/-- **Lever 5C `W`-Coupled Rank Prefactor (`rankPrefPowN_W`):**
Upgrades `CubeRootMetricW.rankPrefPowNCube` with:
1. `qProdCapW M W_hi r` in the AM-GM branch (`Q_max · q_cube((W_hi - 3/5)/(r - 1))^{r-1}`),
2. `(1 / W_lo)^e · qProdNoK0CapW M W_hi (r - a) · Mn^{e - a}` in the sharp branch! -/
def rankPrefPowN_W (n k M : ℕ) (W_lo W_hi Mn : ℚ) (isSharp : Bool) (r : ℕ) (lam : ℚ) : ℚ :=
  let e : ℕ := n - k
  let qMax : ℚ := 5 / 3
  let am : ℚ :=
    if r = 0 then lam ^ n / (qMax ^ (n - 1) * (e : ℚ) ^ n)
    else lam ^ n * qProdCapW M W_hi r / (e : ℚ) ^ n
  if !isSharp then am
  else
    let sh : ℚ :=
      if r = 0 then lam ^ n * (1 / W_lo) ^ e * (3 / 5 : ℚ) ^ n * Mn ^ (e - 1) / (e : ℚ) ^ k
      else
        let a := min r e
        lam ^ n * (1 / W_lo) ^ e * qProdNoK0CapW M W_hi (r - a) * Mn ^ (e - a) / (e : ℚ) ^ k
    min sh am

/-- Max of `rankPrefPowN_W` over a cell-table `(r, lam)` list. -/
def maxCellPrefPowN_W (n k M : ℕ) (W_lo W_hi Mn : ℚ) (isSharp : Bool) (lamList : List (ℕ × ℚ)) : ℚ :=
  lamList.foldl (fun acc p => max acc (rankPrefPowN_W n k M W_lo W_hi Mn isSharp p.1 p.2)) 0

/-- `W`-coupled `Mix(.60, 1/3)` cell-coupled `DmaxWitness` checker (`σ = a / Q`). -/
def checkDmaxWitnessCellSharpCubeW (n j k Dmax M : ℕ) (W_lo W_hi Mn Fj etaSq B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (uCert : RatLogCert) : Bool :=
  if !(1 ≤ j && 1 ≤ k && k < n && 1 ≤ Dmax && 0 < M && 0 < Fj && 0 < etaSq && 0 < Mn &&
      (3 / 5 : ℚ) ≤ W_lo && W_lo ≤ W_hi) then false
  else if Mn * (5 / 3 : ℚ) > 1 || lamList.isEmpty then false
  else
    let qMax : ℚ := 5 / 3
    let th2 : ℚ := qMax ^ j * (Fj / (j : ℚ)) ^ j / etaSq
    let d2th2 : ℚ := ((Dmax : ℚ) ^ 2) * th2
    if d2th2 ≥ 1 then false
    else
      let isSharp : Bool := decide (d2th2 < 3 / (5 * W_hi))
      let inner : ℚ := ((n - k : ℕ) : ℚ) * d2th2 / ((k : ℚ) * (1 - d2th2))
      let pref : ℚ := maxCellPrefPowN_W n k M W_lo W_hi Mn isSharp lamList
      if pref ≤ 0 || inner ≤ 0 then false
      else
        let xU : ℚ := pref * inner ^ k
        Staged.checkRatLogCert 1 xU B_tgt uCert

/-- General-shift (`σ = a / Q`) `W`-coupled `DmaxWitness` row checker. -/
def checkDmaxWitnessCellRowCubeSharpQ (Q_den n M : ℕ) (W_lo W_hi : ℚ) (tab : List ℕ)
    (Mn B_tgt : ℚ) (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
  decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
    w.F = Staged.flagFdeltaQ Q_den n w.j w.a ∧ w.etaSq = 1) &&
  checkDmaxWitnessCellSharpCubeW n w.j w.k w.Dmax M W_lo W_hi Mn w.F w.etaSq B_tgt lamList w.uCert

/-- **Lever 5C `W`-Coupled PDD Witness Row Checker (`checkPddWitnessRowCubeSharpQ`):**
Upgrades `CubeRootMetricW.checkPddWitnessRowCubeQ` with `rankPrefPowN_W` (`W_lo, W_hi`) and
sharp threshold `gp2th2 < 3 / (5 * W_hi)`. -/
def checkPddWitnessRowCubeSharpQ (Q_den n M : ℕ) (W_lo W_hi B0 Mn : ℚ)
    (lamList : List (ℕ × ℚ)) (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitnessLin) : Bool :=
  let Fj := Staged.flagFdeltaQ Q_den n w.j w.a
  if !(1 ≤ w.j && 2 ≤ w.k && w.k < n && 0 < M && 0 < Fj && 0 < Mn && 0 < w.Gp &&
      (3 / 5 : ℚ) ≤ W_lo && W_lo ≤ W_hi) then false
  else if Mn * (5 / 3 : ℚ) > 1 || lamList.isEmpty then false
  else
    let qMax : ℚ := 5 / 3
    let th2 : ℚ := qMax ^ w.j * (Fj / (w.j : ℚ)) ^ w.j
    let gp2th2 : ℚ := w.Gp ^ 2 * th2
    if gp2th2 ≥ 1 then false
    else
      let isSharp : Bool := decide (gp2th2 < 3 / (5 * W_hi))
      let inner : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2 / ((w.k : ℚ) * (1 - gp2th2))
      let pref : ℚ := maxCellPrefPowN_W n w.k M W_lo W_hi Mn isSharp lamList
      if pref ≤ 0 || inner ≤ 0 then false
      else
        let xU : ℚ := pref * inner ^ w.k
        let nEff : ℕ := N_Q * PddWaste.pddBonusList facs w.k
        let targetQ : ℚ := (nEff : ℚ) * w.Gp ^ (w.k - 1)
        Staged.checkRatLogCert 1 xU B0 w.uCert &&
        decide (w.mPd ≥ B0 ∧ 0 < w.dPd ∧
          (w.cPd : ℚ) / (w.dPd : ℚ) ≤ ((w.mPd : ℚ) - B0) / (max w.kPd 1 : ℚ) ∧
          ((13591409143 : ℚ) ^ w.mPd) * ((w.dPd : ℚ) ^ w.kPd) <
            targetQ * ((5000000000 : ℚ) ^ w.mPd) * (((w.cPd + w.dPd : ℕ) : ℚ) ^ w.kPd))

/-- **Lever 5C `W`-Coupled AM-GM Inequality (`prod_u_sq_div_q_W_le_cell_amgm_cube_W`):**
Replaces `(5/3)^r` in `CubeRootMetricW.prod_u_sq_div_q_W_le_cell_amgm_cube` with `qProdCapW M W_hi r`. -/
theorem prod_u_sq_div_q_W_le_cell_amgm_cube_W {n k r M : ℕ} (hM : 0 < M)
    {W_hi : ℚ} (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hk : 0 < k) (hkn : k < n) {ρ_hi : ℝ}
    (hρ_le : classWeightShareCube u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1) :
    let q : Fin n → ℝ := fun i => speedWeightCube (u i)
    let W : ℝ := totalWCube u
    let e : ℕ := n - k
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((qProdCapW M W_hi r : ℝ) / (e : ℝ) ^ n) * (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hq_ge1 : ∀ i, 1 ≤ q i := fun i => one_le_speedWeightCube (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightCube_pos (u i)
  let w : Fin n → ℝ := fun i => rppWCube (u i)
  have hw_pos : ∀ i, 0 < w i := fun i => rppWCube_pos (hu i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  set ρ_C : ℝ := classWeightShareCube u C
  have hρC_pos : 0 < ρ_C := div_pos (Finset.sum_pos (fun i _ => hw_pos i) ⟨iC, hiC⟩) hW_pos
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, w i) = ((∑ i ∈ C, w i) / W) * W; rw [div_mul_cancel₀ _ hW_pos.ne']
  have hY_eq : ∑ i ∈ Cᶜ, w i = (1 - ρ_C) * W := by
    have htot := (Finset.sum_compl_add_sum C w).symm
    have : W = ∑ i ∈ Cᶜ, w i + ρ_C * W := by rw [← hX_eq]; exact htot
    linarith
  have hρC_lt1 : ρ_C < 1 := by
    have hY_pos : 0 < ∑ i ∈ Cᶜ, w i := Finset.sum_pos (fun i _ => hw_pos i) ⟨iCc, hiCc⟩
    rw [hY_eq] at hY_pos
    have : 0 < 1 - ρ_C := pos_of_mul_pos_left hY_pos hW_pos.le
    linarith
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_sharp C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1; exact h1
  have ham_Cc : ∏ i ∈ Cᶜ, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e := by
    have h1 := prod_le_avg_pow_sharp Cᶜ ⟨iCc, hiCc⟩ w (fun i _ => (hw_pos i).le)
    rw [hCc_card, hY_eq] at h1; exact h1
  have hw_prod_le : ∏ i : Fin n, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [(Finset.prod_compl_mul_prod C w).symm]
    exact mul_le_mul ham_Cc ham_C (Finset.prod_nonneg fun i _ => (hw_pos i).le) (by
      have : 0 ≤ 1 - ρ_C := by linarith
      positivity)
  have hqJ_le : ∏ j ∈ J, q j ≤ (qProdCapW M W_hi r : ℝ) :=
    prod_qCube_subset_le_of_totalW hM hu k₀ hk₀ hW_hi J hr_eq
  have hqCap_nn : (0 : ℝ) ≤ (qProdCapW M W_hi r : ℝ) :=
    (Finset.prod_nonneg fun j _ => (hq_pos j).le).trans hqJ_le
  let rOut : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hcancel_q :
      (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n := by
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
      have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
        rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
      rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hrOut_eq : ∏ i ∈ Jᶜ, rOut i = (∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, (q i) ^ n) := by
      dsimp [rOut]; rw [Finset.prod_div_distrib]
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have hqJ_ne : (∏ i ∈ J, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hqJc_ne : (∏ i ∈ Jᶜ, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    rw [hu_split, hq_split, hrOut_eq, hqJ_eq]
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  have hnum_le_w : (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i) ≤ (qProdCapW M W_hi r : ℝ) * ∏ i : Fin n, w i := by
    have h1 : ∏ i ∈ J, (u i) ^ 2 ≤ (qProdCapW M W_hi r : ℝ) * ∏ i ∈ J, w i := by
      have ha : ∏ i ∈ J, (u i) ^ 2 = ∏ i ∈ J, (q i * w i) :=
        Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ ((u i) ^ 2) (hq_pos i).ne').symm
      rw [ha, Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hqJ_le (Finset.prod_nonneg fun i _ => (hw_pos i).le)
    have h2 : ∏ i ∈ Jᶜ, rOut i ≤ ∏ i ∈ Jᶜ, w i := by
      refine Finset.prod_le_prod₀ (fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le) fun i _ => ?_
      dsimp [rOut, w, rppWCube, q]
      have hqn1 : 1 ≤ (q i) ^ (n - 1) := one_le_pow₀ (hq_ge1 i)
      have hsp : (q i) ^ n = q i * (q i) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [hsp, ← div_div]
      exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le hqn1
    calc (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)
        ≤ ((qProdCapW M W_hi r : ℝ) * ∏ i ∈ J, w i) * ∏ i ∈ Jᶜ, w i :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le)
            (mul_nonneg hqCap_nn (Finset.prod_nonneg fun i _ => (hw_pos i).le))
      _ = (qProdCapW M W_hi r : ℝ) * ((∏ i ∈ Jᶜ, w i) * ∏ i ∈ J, w i) := by ring
      _ = (qProdCapW M W_hi r : ℝ) * ∏ i : Fin n, w i := by rw [(Finset.prod_compl_mul_prod J w).symm]
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_lt1
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have he_pow_add : (e : ℝ) ^ n = (e : ℝ) ^ e * (e : ℝ) ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
  have hW_pow_add : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
  have hstep1 :
      ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n ≤
        ((qProdCapW M W_hi r : ℝ) * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n :=
    div_le_div_of_nonneg_right
      (hnum_le_w.trans (mul_le_mul_of_nonneg_left hw_prod_le hqCap_nn))
      (pow_pos hW_pos n).le
  have hstep2 :
      ((qProdCapW M W_hi r : ℝ) * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n =
        ((qProdCapW M W_hi r : ℝ) / (e : ℝ) ^ n) * ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
    simp only [div_pow, mul_pow]; rw [hW_pow_add, he_pow_add]; field_simp [he_pos.ne', hk_pos.ne', hW_pos.ne']
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    Staged.div_one_sub_mono hρC_pos.le hρ_le hρ_lt
  have hk_term_le :
      (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    have h1 : (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤ 1 * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h1ρ_pos.le (by linarith)) (by positivity)
    have h2 : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤ ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k := by
      have hdiv_eq : (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) = ((e : ℝ) * ρ_C / (k : ℝ)) / (1 - ρ_C) := by
        field_simp [hk_pos.ne', h1ρ_pos.ne']
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg he_pos.le hρC_pos.le) hk_pos.le) ?_ k
      rw [hdiv_eq, le_div_iff₀ h1ρ_pos]
      exact mul_le_of_le_one_right (div_nonneg (mul_nonneg he_pos.le hρC_pos.le) hk_pos.le) (by linarith)
    have h3 : ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k ≤ (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) = ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) by
            field_simp [hk_pos.ne', h1ρ_pos.ne'],
          show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
            field_simp [hk_pos.ne', h1ρhi_pos.ne']]
      exact mul_le_mul_of_nonneg_left hratio_mono (div_pos he_pos hk_pos).le
    linarith
  rw [hcancel_q]
  exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_left hk_term_le
    (div_nonneg hqCap_nn (pow_nonneg he_pos.le n)))

/-- **Lever 5C `W`-Coupled Sharp Inequality (`prod_u_sq_div_q_W_le_cell_sharp_cube_W`):**
Under `W_lo ≤ totalWCube u ≤ W_hi` and `ρ_hi < min 1 (3 / (5 * W_hi))` (which proves `k₀ ∉ C`),
replaces `(5/3)^(e + r - a)` by `(1 / W_lo)^e * qProdNoK0CapW M W_hi (r - a)`. -/
theorem prod_u_sq_div_q_W_le_cell_sharp_cube_W {n k r M : ℕ} (hM : 0 < M)
    {W_lo W_hi : ℚ} (hWlo_pos : (0 : ℚ) < W_lo)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWCube u) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hk : 0 < k) (hkn : k < n) {M_n ρ_hi : ℝ}
    (hM_pos : 0 < M_n) (hM_qle : (5 / 3 : ℝ) * M_n ≤ 1)
    (hM_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeightCube x) ^ n ≤ M_n)
    (hρ_le : classWeightShareCube u C ≤ ρ_hi)
    (hρ_lt1 : ρ_hi < 1) (hρ_lt_w : ρ_hi < (3 / 5 : ℝ) / (W_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightCube (u i)
    let W : ℝ := totalWCube u
    let e : ℕ := n - k
    let a := min r e
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((1 / (W_lo : ℝ)) ^ e * (qProdNoK0CapW M W_hi (r - a) : ℝ) * M_n ^ (e - a) / (e : ℝ) ^ k) *
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e a_max
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hq_ge1 : ∀ i, 1 ≤ q i := fun i => one_le_speedWeightCube (u i)
  have hq_leQ : ∀ i, q i ≤ 5 / 3 := fun i => speedWeightCube_le_qMax (hu i).2
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightCube_pos (u i)
  let w : Fin n → ℝ := fun i => rppWCube (u i)
  have hw_pos : ∀ i, 0 < w i := fun i => rppWCube_pos (hu i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  have hWloR_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_pos
  have hWhiR_pos : (0 : ℝ) < (W_hi : ℝ) := lt_of_lt_of_le hW_pos hW_hi
  set ρ_C : ℝ := classWeightShareCube u C
  have hρC_pos : 0 < ρ_C := div_pos (Finset.sum_pos (fun i _ => hw_pos i) ⟨iC, hiC⟩) hW_pos
  have hρC_lt1 : ρ_C < 1 := lt_of_le_of_lt hρ_le hρ_lt1
  have hk0_not_C : k₀ ∉ C := by
    intro hk0C
    have hwk0_le : 3 / 5 ≤ ∑ i ∈ C, w i := by
      have := Finset.single_le_sum (fun i _ => (hw_pos i).le) hk0C
      simpa [w, hk₀, rppWCube_one] using this
    have hshare_ge : (3 / 5 : ℝ) / (W_hi : ℝ) ≤ ρ_C := by
      calc (3 / 5 : ℝ) / (W_hi : ℝ) ≤ (3 / 5 : ℝ) / W :=
            div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi
        _ ≤ (∑ i ∈ C, w i) / W := div_le_div_of_nonneg_right hwk0_le hW_pos.le
        _ = ρ_C := rfl
    linarith
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, w i) = ((∑ i ∈ C, w i) / W) * W; rw [div_mul_cancel₀ _ hW_pos.ne']
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_sharp C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1; exact h1
  let rOut : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hrOut_pos : ∀ i, 0 < rOut i := fun i => div_pos (sq_pos_of_pos (hu i).1) (pow_pos (hq_pos i) n)
  have hcancel_q :
      (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n := by
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
      have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
        rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
      rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hrOut_eq : ∏ i ∈ Jᶜ, rOut i = (∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, (q i) ^ n) := by
      dsimp [rOut]; rw [Finset.prod_div_distrib]
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have hqJ_ne : (∏ i ∈ J, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hqJc_ne : (∏ i ∈ Jᶜ, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    rw [hu_split, hq_split, hrOut_eq, hqJ_eq]
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  let JC := J ∩ C
  let JCc := J ∩ Cᶜ
  let JcC := Jᶜ ∩ C
  let JcCc := Jᶜ ∩ Cᶜ
  have hJ_part : ∀ f : Fin n → ℝ, ∏ i ∈ J, f i = (∏ i ∈ JC, f i) * (∏ i ∈ JCc, f i) := fun f => by
    have h := (Finset.prod_filter_mul_prod_filter_not J (fun i => i ∈ C) f).symm
    have h1 : J.filter (fun i => i ∈ C) = JC := by ext x; simp [JC]
    have h2 : J.filter (fun i => i ∉ C) = JCc := by ext x; simp [JCc, Finset.mem_inter, Finset.mem_compl]
    rwa [h1, h2] at h
  have hJc_part : ∀ f : Fin n → ℝ, ∏ i ∈ Jᶜ, f i = (∏ i ∈ JcC, f i) * (∏ i ∈ JcCc, f i) := fun f => by
    have h := (Finset.prod_filter_mul_prod_filter_not Jᶜ (fun i => i ∈ C) f).symm
    have h1 : Jᶜ.filter (fun i => i ∈ C) = JcC := by ext x; simp [JcC]
    have h2 : Jᶜ.filter (fun i => i ∉ C) = JcCc := by ext x; simp [JcCc, Finset.mem_inter, Finset.mem_compl]
    rwa [h1, h2] at h
  have hC_part : ∀ f : Fin n → ℝ, ∏ i ∈ C, f i = (∏ i ∈ JC, f i) * (∏ i ∈ JcC, f i) := fun f => by
    have h := (Finset.prod_filter_mul_prod_filter_not C (fun i => i ∈ J) f).symm
    have h1 : C.filter (fun i => i ∈ J) = JC := by ext x; simp [JC, and_comm]
    have h2 : C.filter (fun i => i ∉ J) = JcC := by ext x; simp [JcC, Finset.mem_inter, Finset.mem_compl, and_comm]
    rwa [h1, h2] at h
  have hcard_J : JC.card + JCc.card = r := by
    have hdisj : Disjoint JC JCc := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2
    have hun : JC ∪ JCc = J := by ext x; simp only [JC, JCc, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hr_eq]
  have hcard_Cc : JCc.card + JcCc.card = e := by
    have hdisj : Disjoint JCc JcCc := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
    have hun : JCc ∪ JcCc = Cᶜ := by ext x; simp only [JCc, JcCc, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hCc_card]
  have ha_le_max : JCc.card ≤ a_max := by dsimp [a_max]; exact le_min (by omega) (by omega)
  have hJC_ge : r - a_max ≤ JC.card := by omega
  -- Split `JC` into a subset `JC1` of size `r - a_max` (disjoint from `k₀`) and `JC \ JC1` of size `a_max - JCc.card`!
  rcases Finset.exists_subset_card_eq hJC_ge with ⟨JC1, hJC1_sub, hJC1_card⟩
  have hk0_not_JC1 : k₀ ∉ JC1 := fun hm => hk0_not_C (Finset.mem_inter.mp (hJC1_sub hm)).2
  have hq_JC1 : ∏ i ∈ JC1, q i ≤ (qProdNoK0CapW M W_hi (r - a_max) : ℝ) :=
    prod_qCube_subset_not_mem_le_of_totalW hM hu k₀ hk₀ hW_hi JC1 hJC1_card hk0_not_JC1
  have hqCap_nn : (0 : ℝ) ≤ (qProdNoK0CapW M W_hi (r - a_max) : ℝ) :=
    (Finset.prod_nonneg fun i _ => (hq_pos i).le).trans hq_JC1
  have hq_JC2 : ∏ i ∈ JC \ JC1, q i ≤ (5 / 3 : ℝ) ^ (a_max - JCc.card) := by
    have hcard_sdiff : (JC \ JC1).card = a_max - JCc.card := by
      rw [Finset.card_sdiff_of_subset hJC1_sub, hJC1_card]; omega
    calc ∏ i ∈ JC \ JC1, q i ≤ ∏ _i ∈ JC \ JC1, (5 / 3 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => (hq_pos i).le) (fun i _ => hq_leQ i)
      _ = (5 / 3 : ℝ) ^ (JC \ JC1).card := Finset.prod_const _
      _ = (5 / 3 : ℝ) ^ (a_max - JCc.card) := by rw [hcard_sdiff]
  have hq_JC_le : ∏ i ∈ JC, q i ≤ (qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card) := by
    rw [← Finset.prod_sdiff hJC1_sub, mul_comm]
    exact mul_le_mul hq_JC1 hq_JC2 (Finset.prod_nonneg fun i _ => (hq_pos i).le) hqCap_nn
  have hJC_le : ∏ i ∈ JC, (u i) ^ 2 ≤
      ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * ∏ i ∈ JC, w i := by
    have h1 : ∏ i ∈ JC, (u i) ^ 2 = ∏ i ∈ JC, (q i * w i) :=
      Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ ((u i) ^ 2) (hq_pos i).ne').symm
    rw [h1, Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right hq_JC_le (Finset.prod_nonneg fun i _ => (hw_pos i).le)
  have hJcC_le : ∏ i ∈ JcC, rOut i ≤ ∏ i ∈ JcC, w i := by
    refine Finset.prod_le_prod₀ (fun i _ => (hrOut_pos i).le) fun i _ => ?_
    dsimp [rOut, w, rppWCube, q]
    have hqn1 : 1 ≤ (q i) ^ (n - 1) := one_le_pow₀ (hq_ge1 i)
    have hsp : (q i) ^ n = q i * (q i) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hsp, ← div_div]
    exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le hqn1
  have hJCc_le1 : ∏ i ∈ JCc, (u i) ^ 2 ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => sq_nonneg _) (fun i _ => pow_le_one₀ (hu i).1.le (hu i).2)
  have hJcCc_le : ∏ i ∈ JcCc, rOut i ≤ M_n ^ JcCc.card := by
    calc ∏ i ∈ JcCc, rOut i ≤ ∏ _i ∈ JcCc, M_n :=
          Finset.prod_le_prod₀ (fun i _ => (hrOut_pos i).le) (fun i _ => hM_bound (u i) (hu i).1 (hu i).2)
      _ = M_n ^ JcCc.card := Finset.prod_const _
  have hqM_pow : ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * M_n ^ JcCc.card ≤
      (qProdNoK0CapW M W_hi (r - a_max) : ℝ) * M_n ^ (e - a_max) := by
    have hJcCc_eq : JcCc.card = (e - a_max) + (a_max - JCc.card) := by omega
    rw [hJcCc_eq, pow_add]
    have hrearr :
        ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) *
          (M_n ^ (e - a_max) * M_n ^ (a_max - JCc.card)) =
        ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * M_n ^ (e - a_max)) *
          ((5 / 3 : ℝ) * M_n) ^ (a_max - JCc.card) := by rw [mul_pow]; ring
    rw [hrearr]
    exact mul_le_of_le_one_right (mul_nonneg hqCap_nn (pow_nonneg hM_pos.le _))
      (pow_le_one₀ (by positivity) hM_qle)
  have hnum_le :
      (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i) ≤
        ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [hJ_part, hJc_part]
    have hrearr :
        ((∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JCc, (u i) ^ 2)) *
          ((∏ i ∈ JcC, rOut i) * (∏ i ∈ JcCc, rOut i)) =
        ((∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i)) *
          ((∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i)) := by ring
    rw [hrearr]
    have hC_comb : (∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i) ≤
        ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * ∏ i ∈ C, w i := by
      calc (∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i)
          ≤ (((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * ∏ i ∈ JC, w i) *
              (∏ i ∈ JcC, w i) :=
            mul_le_mul hJC_le hJcC_le (Finset.prod_nonneg fun i _ => (hrOut_pos i).le)
              (mul_nonneg (mul_nonneg hqCap_nn (by positivity)) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
        _ = ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * ∏ i ∈ C, w i := by
            rw [mul_assoc, ← hC_part w]
    have hCc_comb : (∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i) ≤ M_n ^ JcCc.card := by
      calc (∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i)
          ≤ 1 * M_n ^ JcCc.card :=
            mul_le_mul hJCc_le1 hJcCc_le (Finset.prod_nonneg fun i _ => (hrOut_pos i).le) zero_le_one
        _ = M_n ^ JcCc.card := one_mul _
    calc ((∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i)) * ((∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i))
        ≤ (((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * ∏ i ∈ C, w i) *
            M_n ^ JcCc.card :=
          mul_le_mul hC_comb hCc_comb
            (mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) (Finset.prod_nonneg fun i _ => (hrOut_pos i).le))
            (mul_nonneg (mul_nonneg hqCap_nn (by positivity)) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
      _ = (((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * (5 / 3 : ℝ) ^ (a_max - JCc.card)) * M_n ^ JcCc.card) *
            ∏ i ∈ C, w i := by ring
      _ ≤ ((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k :=
          mul_le_mul hqM_pow ham_C (Finset.prod_nonneg fun i _ => (hw_pos i).le)
            (mul_nonneg hqCap_nn (pow_nonneg hM_pos.le _))
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hW_pow_ge : (W_lo : ℝ) ^ e * W ^ k ≤ W ^ n := by
    have hW_pow : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
    rw [hW_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWloR_pos.le hW_lo e) (pow_nonneg hW_pos.le k)
  have hstep1 := div_le_div₀
    (mul_nonneg (mul_nonneg hqCap_nn (pow_nonneg hM_pos.le _))
      (pow_nonneg (div_nonneg (mul_nonneg hρC_pos.le hW_pos.le) hk_pos.le) _))
    hnum_le (mul_pos (pow_pos hWloR_pos e) (pow_pos hW_pos k)) hW_pow_ge
  have hstep2 :
      (((qProdNoK0CapW M W_hi (r - a_max) : ℝ) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k) /
          ((W_lo : ℝ) ^ e * W ^ k) =
        ((1 / (W_lo : ℝ)) ^ e * (qProdNoK0CapW M W_hi (r - a_max) : ℝ) * M_n ^ (e - a_max) / (e : ℝ) ^ k) *
          ((e : ℝ) * ρ_C / (k : ℝ)) ^ k := by
    simp only [one_div, inv_pow, div_pow, mul_pow]
    field_simp [hW_pos.ne', hWloR_pos.ne', hk_pos.ne', he_pos.ne']
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt1
  have hk_le : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤ (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have h1 : ρ_C ≤ ρ_hi / (1 - ρ_hi) := by
      have h1_lt : 1 - ρ_hi ≤ 1 := by linarith [hρC_pos, hρ_le]
      exact hρ_le.trans ((le_div_iff₀ h1ρhi_pos).mpr (mul_le_of_le_one_right (hρC_pos.le.trans hρ_le) h1_lt))
    rw [show (e : ℝ) * ρ_C / (k : ℝ) = ((e : ℝ) / (k : ℝ)) * ρ_C by ring,
        show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
          field_simp [hk_pos.ne', h1ρhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left h1 (div_pos he_pos hk_pos).le
  rw [hcancel_q]
  exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_left hk_le
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hqCap_nn) (pow_nonneg hM_pos.le _))
      (pow_nonneg he_pos.le k)))

/-- **`r = 0` `W`-Coupled Sharp Inequality (`prod_u_sq_div_q_W_le_cell_r0_sharp_cube_W`):** -/
theorem prod_u_sq_div_q_W_le_cell_r0_sharp_cube_W {n k : ℕ}
    {W_lo W_hi : ℚ} (hWlo_pos : (0 : ℚ) < W_lo)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWCube u) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (C : Finset (Fin n)) (hk_eq : C.card = k) (hk : 0 < k) (hkn : k < n)
    {M_n ρ_hi : ℝ} (hM_pos : 0 < M_n)
    (hM_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeightCube x) ^ n ≤ M_n)
    (hρ_le : classWeightShareCube u C ≤ ρ_hi)
    (hρ_lt1 : ρ_hi < 1) (hρ_lt_w : ρ_hi < (3 / 5 : ℝ) / (W_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightCube (u i)
    let W : ℝ := totalWCube u
    let e : ℕ := n - k
    (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((1 / (W_lo : ℝ)) ^ e * (3 / 5 : ℝ) ^ n * M_n ^ (e - 1) / (e : ℝ) ^ k) *
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hq_ge1 : ∀ i, 1 ≤ q i := fun i => one_le_speedWeightCube (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightCube_pos (u i)
  let w : Fin n → ℝ := fun i => rppWCube (u i)
  have hw_pos : ∀ i, 0 < w i := fun i => rppWCube_pos (hu i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  have hWloR_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_pos
  set ρ_C : ℝ := classWeightShareCube u C
  have hρC_pos : 0 < ρ_C := div_pos (Finset.sum_pos (fun i _ => hw_pos i) ⟨iC, hiC⟩) hW_pos
  have hk0_not_C : k₀ ∉ C := by
    intro hk0C
    have hwk0_le : 3 / 5 ≤ ∑ i ∈ C, w i := by
      have := Finset.single_le_sum (fun i _ => (hw_pos i).le) hk0C
      simpa [w, hk₀, rppWCube_one] using this
    have hshare_ge : (3 / 5 : ℝ) / (W_hi : ℝ) ≤ ρ_C :=
      (div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi).trans
        (div_le_div_of_nonneg_right hwk0_le hW_pos.le)
    linarith
  have hk0_Cc : k₀ ∈ Cᶜ := Finset.mem_compl.mpr hk0_not_C
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, w i) = ((∑ i ∈ C, w i) / W) * W; rw [div_mul_cancel₀ _ hW_pos.ne']
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_sharp C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1; exact h1
  let rOut : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hrOut_pos : ∀ i, 0 < rOut i := fun i => div_pos (sq_pos_of_pos (hu i).1) (pow_pos (hq_pos i) n)
  have hrew : (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      (∏ i : Fin n, rOut i) / W ^ n := by
    have hq_pow : (∏ i : Fin n, q i) ^ n = ∏ i : Fin n, (q i) ^ n := (Finset.prod_pow _ n q).symm
    have hdiv : ∏ i : Fin n, rOut i = (∏ i : Fin n, (u i) ^ 2) / ∏ i : Fin n, (q i) ^ n := by
      dsimp [rOut]; rw [Finset.prod_div_distrib]
    rw [hq_pow, hdiv, div_div]
  have hC_le : ∏ i ∈ C, rOut i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    refine (Finset.prod_le_prod₀ (fun i _ => (hrOut_pos i).le) fun i _ => ?_).trans ham_C
    dsimp [rOut, w, rppWCube, q]
    have hsp : (q i) ^ n = q i * (q i) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hsp, ← div_div]
    exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le (one_le_pow₀ (hq_ge1 i))
  have hCc_le : ∏ i ∈ Cᶜ, rOut i ≤ (3 / 5 : ℝ) ^ n * M_n ^ (e - 1) := by
    rw [← Finset.mul_prod_erase Cᶜ rOut hk0_Cc]
    have hrk0 : rOut k₀ = (3 / 5 : ℝ) ^ n := by
      dsimp [rOut, q]; rw [hk₀, speedWeightCube_one]; norm_num [one_div, inv_pow, div_pow]
    have hrest : ∏ i ∈ Cᶜ.erase k₀, rOut i ≤ M_n ^ (e - 1) := by
      have hcard : (Cᶜ.erase k₀).card = e - 1 := by rw [Finset.card_erase_of_mem hk0_Cc, hCc_card]
      calc ∏ i ∈ Cᶜ.erase k₀, rOut i ≤ ∏ _i ∈ Cᶜ.erase k₀, M_n :=
            Finset.prod_le_prod₀ (fun i _ => (hrOut_pos i).le) (fun i _ => hM_bound (u i) (hu i).1 (hu i).2)
        _ = M_n ^ (Cᶜ.erase k₀).card := Finset.prod_const _
        _ = M_n ^ (e - 1) := by rw [hcard]
    rw [hrk0]; exact mul_le_mul_of_nonneg_left hrest (by positivity)
  have hnum_le : ∏ i : Fin n, rOut i ≤ ((3 / 5 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [← Finset.prod_compl_mul_prod C rOut]
    exact mul_le_mul hCc_le hC_le (Finset.prod_nonneg fun i _ => (hrOut_pos i).le) (by positivity)
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hW_pow_ge : (W_lo : ℝ) ^ e * W ^ k ≤ W ^ n := by
    have hW_pow : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
    rw [hW_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWloR_pos.le hW_lo e) (pow_nonneg hW_pos.le k)
  have hstep1 := div_le_div₀ (by positivity) hnum_le (mul_pos (pow_pos hWloR_pos e) (pow_pos hW_pos k)) hW_pow_ge
  have hstep2 :
      (((3 / 5 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k) / ((W_lo : ℝ) ^ e * W ^ k) =
        ((1 / (W_lo : ℝ)) ^ e * (3 / 5 : ℝ) ^ n * M_n ^ (e - 1) / (e : ℝ) ^ k) *
          ((e : ℝ) * ρ_C / (k : ℝ)) ^ k := by
    simp only [one_div, inv_pow, div_pow, mul_pow]
    field_simp [hW_pos.ne', hWloR_pos.ne', hk_pos.ne', he_pos.ne']
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt1
  have hk_le : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤ (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have h1 : ρ_C ≤ ρ_hi / (1 - ρ_hi) := by
      have h1_lt : 1 - ρ_hi ≤ 1 := by linarith [hρC_pos, hρ_le]
      exact hρ_le.trans ((le_div_iff₀ h1ρhi_pos).mpr (mul_le_of_le_one_right (hρC_pos.le.trans hρ_le) h1_lt))
    rw [show (e : ℝ) * ρ_C / (k : ℝ) = ((e : ℝ) / (k : ℝ)) * ρ_C by ring,
        show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
          field_simp [hk_pos.ne', h1ρhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left h1 (div_pos he_pos hk_pos).le
  rw [hrew]
  exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_left hk_le (by positivity))

/-! ### Stacked `Mix(.60, 1/3)` + `Voronoi2DPooling` (`ρ = 1`) Direct-W Bridge & End-to-End Closure -/

/-- **`Mix(.60, 1/3)` Direct-W `SectionBoundHoldsVor2D` Bridge:**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`,
`Voronoi2DPooling` (`tVor j ≤ dpVorPrefix t j`), and a `Mix(.60, 1/3)` `DirectW` shape bound
(e.g. from `direct_W_cube_pos_of_calc` / `direct_W_cube_neg_of_calc`) directly into
`Voronoi2DPooling.SectionBoundHoldsVor2D v r m X tVor`. -/
theorem sectionBoundHoldsVor2D_of_projected_covol_directWCube {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_directW D_cell twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_directW) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_directW ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      H_directW * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalWCube u' * ∏ j : Fin (n - r), speedWeightCube (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢; omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    simpa using hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => speedWeightCube (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightCube (u i)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightCube_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightCube_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightCube_mono (hu_anti hij)
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b
    simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i : Fin n, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b =
        (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) := fun i => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ k : Fin n, (A_orig * Matrix.diagonal q_orig) a k * A_origᵀ k b =
        (h a k : ℝ) * q_orig k * (h b k : ℝ) := fun k => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * q_orig k * (h b k : ℝ))
  let Qmax : ℝ := ∏ i : Fin r, q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin r, q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1); simp)
    rw [hprod_I]; dsimp only [Qmax]
    refine Finset.prod_le_prod₀ (fun a _ => (hq_pos _).le) fun a _ => ?_
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
            (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))))
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hCB := FlagGeometry.det_gram_weighted_le Hperm q (fun i => (hq_pos i).le) Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    fin_prod_split2_sharp (a := r) (b := n - r) (by omega) q
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l := Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hW_perm : totalWCube u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWCube rppWCube; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti
  have hq_tail_nn : 0 ≤ totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i))
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWCube u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ)) z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) :=
    fin_prod_split2_sharp (a := m) (b := r) (by omega) (fun i : Fin (n - 1) => wNormSq q_orig (bStar i))
  have hw_v_eq : wNormSq q_orig (fun k => (v k : ℝ)) = M ^ 2 * ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold wNormSq wInner; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp [u_orig]; field_simp [hM_pos.ne']
  have hv_prod_eq : (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) =
      M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
    have hvu : (∏ k : Fin n, (v k : ℝ)) = M ^ n * ∏ k : Fin n, u_orig k := by
      have : M ^ n = ∏ _k : Fin n, M := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by dsimp [u_orig]; field_simp [hM_pos.ne']
    rw [hvu, Real.mul_rpow (pow_nonneg hM_pos.le n) (Finset.prod_nonneg fun k _ => by positivity),
        ← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrhs_nn : 0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l) :=
    mul_nonneg hD_nn (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le)
  have hbound :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) *
        (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h1 := hmul.trans (mul_le_mul_of_nonneg_right htwoR_le hrhs_nn)
    have hsub : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
        (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le
    have h2 : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
      have : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l)) =
          (twoR_sq * D_cell) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hX_le hsub
    exact h1.trans h2
  have hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * 1 / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) := by
    have ht_head_pos : 0 < ∏ i : Fin m, t i := Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
    rw [le_div_iff₀ hden_pos, mul_one, hv_prod_eq]
    have hcov' : M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i) = 1 := by
      have h1 : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) * (wNormSq q_orig (fun k => (v k : ℝ)) *
          ∏ k : Fin n, q_orig k) = 1 := by linarith [hcov]
      rw [hprod_split, hw_v_eq] at h1; linarith
    have hmul_b := mul_le_mul_of_nonneg_left hbound (sq_nonneg M)
    have hmul_c := mul_le_mul_of_nonneg_right hmul_b ht_head_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) * (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        = M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) * (∏ i : Fin m, t i) := by ring
      _ ≤ M ^ 2 * ((X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) * (∏ i : Fin m, t i) := hmul_c
      _ = (X : ℝ) * (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i)) := by ring
      _ = (X : ℝ) := by rw [hcov', mul_one]
  exact sectionBoundHoldsVor2D_of_covol hn hmr v hv t
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tVor htVor hX_pos (by linarith) hcovol

/-- **Unified End-to-End Theorem (`lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables`):**
Universal (`∀ n`) pure-kernel closure stacking:
- `Mix(.60, 1/3)` (`totalWCube`, `checkWCoverCube` on `[3/5, 3n/5]`),
- `Voronoi2DPooling` (`checkCellRowVor2D`, `SectionBoundHoldsVor2D`, `ρ = 1`),
- Sharp `R++ k = n` (`rppPassTableFastWCubeSharpQ_sound`, `sum_sqrt_cost_sq_le_rppWCubeSharp`),
- Exact 1-variable calculus `H_W` (`direct_W_cube_pos/neg_of_calc`, `schur_W_jensen_cube_pos/neg_of_calc`),
- `W`-coupled `PddWaste` (`checkPddWitnessRowCubeSharpQ`, `rankPrefPowN_W`),
- Arbitrary sound `RelationCap` tables (ready for Wave 15 `RelationCapsSpecCone` + deep `GenumCaps`). -/
theorem lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables {n : ℕ} (hn : 0 < n)
    (tables₂ : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (D : ℕ) (B_cert : ℚ) (primes : List ℕ)
    (m_c k_c c_c d_c modulus : ℕ)
    (hprime : checkPrimeCert D B_cert primes m_c k_c c_c d_c modulus = true)
    (hB_cert : B_target ≤ B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverCube n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (htables₂_ok : ∀ t ∈ tables₂, t.rows.all (checkCellRowVor2D n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),
        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tVor j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tVor j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine TorusRpp.lonelyRunnerPosInt_of_lrc (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWCube_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverCube hcover hW_bounds.1 hW_bounds.2 with ⟨I, hI_map, hI_lo, hI_hi⟩
  rcases List.mem_map.mp hI_map with ⟨t, ht_mem, rfl⟩
  have hdiv_all : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (D * ∏ q ∈ primes.toFinset, q : ℕ) ≤ speedProd v :=
    Nat.le_of_dvd hsp_pos hdiv_all
  have hmod_pos : (0 : ℝ) < ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv_all hsp_pos
  have hlog_ge : (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) := by
    have hlog_le : Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
      Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
    linarith
  rcases hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi
    (hq v hv hprim) with ⟨c, tVor, hsec, hinit, hstep⟩
  have hfinal_sat : ∀ j : Fin c.1.m, (F₂_stage t (S₂ t) c j : ℝ) ≤ tVor j := by
    have hind : ∀ s ≤ S₂ t, ∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j := by
      intro s
      induction s with
      | zero => intro _; exact hinit
      | succ s' ih =>
        intro hs
        exact hstep s' (by omega) hlog_ge (ih (by omega))
    exact hind (S₂ t) le_rfl
  rw [hF₂_end t c] at hfinal_sat
  have hrow_ok : checkCellRowVor2D n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables₂_ok t ht_mem)) c.1 c.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    log_speedProd_lt_of_checkCellRowVor2D hn v hsec hfinal_sat hrow_ok
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

end WCoupledPddAndVor2D

end LonelyRunner.CubeSharpCore
