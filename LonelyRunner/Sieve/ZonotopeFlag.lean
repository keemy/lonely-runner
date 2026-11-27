module

public import LonelyRunner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Zonotope / spike-cube flag (work in progress)

Euclidean Babai in `ProductBound.lean` bounds the residual by `‖e‖₂`. On the
Allikvere spike `v = (1, t, …, t)` the shift `c = -e 0` kills the fast
coordinate, and the gap inequality becomes a slow-coordinate `ℓ_∞` bound.

On the spike, LLL of `π(ℤⁿ)` is explicit: `π(e₀)` then the slow star
`g_j[j] = (m-1)/m`, `g_j[i>j] = -1/m` with `m = n-j`. Rank 2 stays
Euclidean. For `n ≥ 12` and prefix length `r ≥ 3`, the triangle bound
`D ≤ ‖e'‖_∞ + t/2` is `≤ (3/4) · (1/2) √(Σ t_j)` whenever `t ≤ 1/5`.

That is the C1-safe `ρ ≤ 3/4` lemma for the **unscaled exact spike**.
It does not yet splice into `weighted_flag_bound` (Q-scaling, C1
perturbation). The A₃ root flag (length `√2`) has `ρ_∞ ≈ 0.834` and is
the wrong lattice: LLL prefers `π(e_i)` of length `≈ 1`.
-/

namespace LonelyRunner

/-- Spike shift `c = -e 0` with `v 0 = 1` and `v i = t` for `i ≠ 0`. -/
theorem spike_shift_eval {n : ℕ} {t : ℝ} {e v : Fin n → ℝ}
    (h0 : 0 < n) (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → v i = t) :
    let c : ℝ := -e ⟨0, h0⟩
    |e ⟨0, h0⟩ + c * v ⟨0, h0⟩| = 0 ∧
      ∀ i : Fin n, i.val ≠ 0 → |e i + c * v i| = |e i - t * e ⟨0, h0⟩| := by
  intro c
  constructor
  · simp [c, hv0]
  · intro i hi
    have hvi : v i = t := hvt i hi
    dsimp [c]
    rw [hvi]
    ring_nf

/-- The spike `D`-norm is realized by `c = -e 0`: fast coordinate vanishes,
slow coordinates are `|e i - t e 0|`. -/
theorem spike_shift_coord_le {n : ℕ} {t : ℝ} {e v : Fin n → ℝ}
    (h0 : 0 < n) (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → v i = t) (ht : 0 ≤ t) :
    ∃ c : ℝ, |e ⟨0, h0⟩ + c * v ⟨0, h0⟩| = 0 ∧
      ∀ i : Fin n, |e i + c * v i| ≤
        |e i| + t * |e ⟨0, h0⟩| := by
  refine ⟨-e ⟨0, h0⟩, ?_⟩
  have h := spike_shift_eval (t := t) (e := e) (v := v) h0 hv0 hvt
  refine ⟨h.1, fun i => ?_⟩
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, h0⟩ := Fin.ext hi
    rw [hi', h.1]
    positivity
  · have heq := h.2 i hi
    rw [heq]
    calc |e i - t * e ⟨0, h0⟩|
        ≤ |e i| + |t * e ⟨0, h0⟩| := abs_sub _ _
      _ = |e i| + t * |e ⟨0, h0⟩| := by
          rw [abs_mul, abs_of_nonneg ht]

/-- Squared length of the spike. -/
def spikeNormSq (n : ℕ) (t : ℝ) : ℝ :=
  1 + (n - 1 : ℝ) * t ^ 2

/-- Orthogonal projection of `e₀` onto the spike hyperplane `v^⊥`.
`g 0 = 1 - 1/N`, `g i = -t/N` for `i ≠ 0`, with `N = 1 + (n-1) t²`. -/
noncomputable def spikePiE0 {n : ℕ} (t : ℝ) : Fin n → ℝ :=
  fun i =>
    if i.val = 0 then 1 - (spikeNormSq n t)⁻¹
    else -t / spikeNormSq n t

/-- Slow coordinates of `π(e₀)` are `-t / N`. -/
theorem spikePiE0_slow {n : ℕ} {t : ℝ} {i : Fin n} (hi : i.val ≠ 0) :
    spikePiE0 t i = -t / spikeNormSq n t := by
  simp [spikePiE0, hi]

/-- Fast coordinate of `π(e₀)` is `1 - 1/N`. -/
theorem spikePiE0_fast {n : ℕ} {t : ℝ} (h0 : 0 < n) :
    spikePiE0 t ⟨0, h0⟩ = 1 - (spikeNormSq n t)⁻¹ := by
  simp [spikePiE0]

/-- `N = 1 + (n-1)t² ≥ 1`. -/
theorem spikeNormSq_pos {n : ℕ} {t : ℝ} (h0 : 0 < n) :
    0 < spikeNormSq n t := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h0)
  dsimp [spikeNormSq]
  nlinarith [sq_nonneg t]

/-- Residual identity on `H₀`: if `e = a • π(e₀) + e'` with `e' 0 = 0`,
then `e i - t e 0 = e' i - a t` on every slow coordinate.

Combined with `spike_shift_eval`, the spike `D`-norm is
`max_i |e' i - a t|`. -/
theorem spike_residual_id {n : ℕ} {t a : ℝ} {e e' : Fin n → ℝ}
    (h0 : 0 < n) (he0 : e' ⟨0, h0⟩ = 0)
    (he : e = a • spikePiE0 t + e') :
    ∀ i : Fin n, i.val ≠ 0 →
      e i - t * e ⟨0, h0⟩ = e' i - a * t := by
  intro i hi
  have hN : spikeNormSq n t ≠ 0 := ne_of_gt (spikeNormSq_pos h0)
  have hfast : e ⟨0, h0⟩ = a * (1 - (spikeNormSq n t)⁻¹) := by
    rw [he]
    simp [Pi.add_apply, Pi.smul_apply, spikePiE0, he0, smul_eq_mul]
  have hslow : e i = a * (-t / spikeNormSq n t) + e' i := by
    rw [he]
    simp [Pi.add_apply, Pi.smul_apply, spikePiE0, hi, smul_eq_mul]
  rw [hslow, hfast]
  field_simp [hN]
  ring

/-- Spike shift plus the `H₀` splitting: slow residuals equal `|e' i - a t|`. -/
theorem spike_shift_of_H0 {n : ℕ} {t a : ℝ} {e e' v : Fin n → ℝ}
    (h0 : 0 < n) (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → v i = t)
    (he0 : e' ⟨0, h0⟩ = 0)
    (he : e = a • spikePiE0 t + e') :
    let c : ℝ := -e ⟨0, h0⟩
    |e ⟨0, h0⟩ + c * v ⟨0, h0⟩| = 0 ∧
      ∀ i : Fin n, i.val ≠ 0 →
        |e i + c * v i| = |e' i - a * t| := by
  intro c
  have hshift := spike_shift_eval (t := t) (e := e) (v := v) h0 hv0 hvt
  refine ⟨hshift.1, fun i hi => ?_⟩
  rw [hshift.2 i hi, spike_residual_id (t := t) (a := a) (e := e) (e' := e') h0 he0 he i hi]

/-! ### Explicit LLL / star flag of the spike lattice -/

/-- Harmonic number `H_n = ∑_{i=1}^n 1/i` as a rational. -/
def harmQ : ℕ → ℚ
  | 0 => 0
  | n + 1 => harmQ n + (n + 1 : ℚ)⁻¹

@[simp] theorem harmQ_zero : harmQ 0 = 0 := rfl
@[simp] theorem harmQ_succ (n : ℕ) : harmQ (n + 1) = harmQ n + (n + 1 : ℚ)⁻¹ := rfl

/-- `α(n,r) = 1 - 1/(n-r) + H_{n-1} - H_{n-r}`.
This is twice the worst slow `ℓ_∞` of a rank-`r` star Babai corner. -/
def starAlpha (n r : ℕ) : ℚ :=
  1 - ((n - r : ℕ) : ℚ)⁻¹ + harmQ (n - 1) - harmQ (n - r)

/-- `∑_{j=1}^r (n-j-1)/(n-j) = r - (H_{n-1} - H_{n-r-1})`. -/
def starTsum (n r : ℕ) : ℚ :=
  (r : ℚ) - (harmQ (n - 1) - harmQ (n - r - 1))

/-- `‖π(e₀)‖² = (n-1) t² / (1+(n-1)t²)`. -/
def spikeT0Q (n : ℕ) (t : ℚ) : ℚ :=
  let nt := (n - 1 : ℚ) * t * t
  nt / (1 + nt)

/-- Triangle-bound comparison `(α + t)² ≤ (9/16)(t₀ + Σ t_j)`, i.e. `ρ_△ ≤ 3/4`. -/
def rhoTriangleSqLe (n r : ℕ) (t : ℚ) : Prop :=
  (starAlpha n r + t) ^ 2 ≤ (9 / 16 : ℚ) * (spikeT0Q n t + starTsum n r)

/-- Star Gram–Schmidt vector in ambient `ℝ^n`: support on slow coordinates `≥ j`.
`g_j[j] = (m-1)/m`, `g_j[i>j] = -1/m` with `m = n-j`; fast coordinate 0. -/
noncomputable def spikeStarVec {n : ℕ} (j : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val < j then 0
  else
    let m : ℝ := (n - j : ℕ)
    if i.val = j then (m - 1) / m else -m⁻¹

/-- Spike ratio `t ≈ 1.1/n` used by the Allikvere equal-slow minimizer. -/
def spikeTRatio (n : ℕ) : ℚ :=
  (11 : ℚ) / (10 * n)

/-- Executable form of `rhoTriangleSqLe n r (11/(10n))`. -/
def rhoTriangleOk (n r : ℕ) : Bool :=
  decide ((starAlpha n r + spikeTRatio n) ^ 2 ≤
    (9 / 16 : ℚ) * (spikeT0Q n (spikeTRatio n) + starTsum n r))

/-- All `(n,r)` with `12 ≤ n ≤ 16` and `3 ≤ r ≤ n-2`. Lean `k = 13..17`. -/
def rhoTrianglePairs : List (ℕ × ℕ) :=
  (List.range' 12 5).flatMap fun n =>
    (List.range' 3 (n - 4)).map fun r => (n, r)

/-- The triangle comparison `ρ_△ ≤ 3/4` at `t = 11/(10n)` holds for every
prefix `r ≥ 3` at `n = 12..16`. -/
theorem rhoTriangleOk_k13_to_17 :
    rhoTrianglePairs.all (fun p => rhoTriangleOk p.1 p.2) = true := by
  native_decide

theorem rhoTriangleOk_twelve_three : rhoTriangleOk 12 3 = true := by
  native_decide

theorem rhoTriangleSqLe_of_ok {n r : ℕ} (h : rhoTriangleOk n r = true) :
    rhoTriangleSqLe n r (spikeTRatio n) := by
  simpa [rhoTriangleOk, rhoTriangleSqLe, spikeTRatio] using of_decide_eq_true h

theorem rhoTriangleSqLe_twelve_three :
    rhoTriangleSqLe 12 3 (spikeTRatio 12) :=
  rhoTriangleSqLe_of_ok rhoTriangleOk_twelve_three

end LonelyRunner
