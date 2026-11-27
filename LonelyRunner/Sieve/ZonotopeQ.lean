module

public import LonelyRunner.Sieve.ZonotopeStar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Q-scaled residuals on the C1 two-scale spike

`weighted_flag_bound` works in `Q^{-1/2}` coordinates with
`q(x) = 1+2x-x²`. The shape-factor minimizer on C1 is two-scale
`v = (1, t, …, t, ε)` with `ε ≤ t/(n-2t)`.

Delaying the extra-slow vector and starring the equal mids restores
the spike residual in scaled coordinates:

* `√qᵢ (g₀)ᵢ − √q₀ vᵢ (g₀)₀ = −vᵢ` on every slow coordinate
* after killing the fast coordinate, `Dᵢ = |√qᵢ e'ᵢ − a vᵢ|`
* extra-slow with `e' = 0` contributes `|a|ε`

Triangle `ρ_△ ≤ 4/5` at the `n = 12` C1 minimizer (`t = 5/48`,
`ε = 5/566`, `r = 3`). This is not yet a splice into `H₀`.
-/

namespace LonelyRunner

open Finset

def shapeQQ (x : ℚ) : ℚ :=
  1 + 2 * x - x ^ 2

theorem shapeQQ_one : shapeQQ 1 = 2 := by
  simp [shapeQQ]

noncomputable def twoScaleN {n : ℕ} (v q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2 / q i

noncomputable def twoScaleLam {n : ℕ} (h0 : 0 < n) (v q : Fin n → ℝ) : ℝ :=
  v ⟨0, h0⟩ / (q ⟨0, h0⟩ * twoScaleN v q)

/-- Closed form of `π_{vS^⊥}(s₀ e₀)` in `Q^{-1/2}` coordinates. -/
noncomputable def twoScaleG0 {n : ℕ} (h0 : 0 < n) (v q : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i =>
    if i.val = 0 then
      (Real.sqrt (q ⟨0, h0⟩))⁻¹ * (1 - twoScaleLam h0 v q * v ⟨0, h0⟩)
    else
      -twoScaleLam h0 v q * v i / Real.sqrt (q i)

/-- Mid A-star: unscaled star of ambient `n−1`, zero on extra-slow `n−1`. -/
noncomputable def twoScaleStarVec {n : ℕ} (hn : 1 < n) (j : ℕ) (i : Fin n) : ℝ :=
  if hlast : i.val + 1 = n then 0
  else spikeStarVec (n := n - 1) j ⟨i.val, by omega⟩

noncomputable def twoScaleStarResidual {n : ℕ} (hn : 1 < n) (r : ℕ)
    (θ : ℕ → ℝ) : Fin n → ℝ :=
  fun i => ∑ j ∈ Icc 1 r, θ j * twoScaleStarVec hn j i

theorem twoScaleG0_fast {n : ℕ} (h0 : 0 < n) (v q : Fin n → ℝ) :
    twoScaleG0 h0 v q ⟨0, h0⟩ =
      (Real.sqrt (q ⟨0, h0⟩))⁻¹ *
        (1 - twoScaleLam h0 v q * v ⟨0, h0⟩) := by
  simp [twoScaleG0]

theorem twoScaleG0_slow {n : ℕ} (h0 : 0 < n) (v q : Fin n → ℝ)
    {i : Fin n} (hi : i.val ≠ 0) :
    twoScaleG0 h0 v q i =
      -twoScaleLam h0 v q * v i / Real.sqrt (q i) := by
  simp [twoScaleG0, hi]

/-- Q-scaled residual identity: on every slow coordinate,
`√qᵢ (g₀)ᵢ − √q₀ vᵢ (g₀)₀ = −vᵢ` whenever `v 0 = 1`. -/
theorem twoScaleG0_identity {n : ℕ} (h0 : 0 < n) {v q : Fin n → ℝ}
    (hv0 : v ⟨0, h0⟩ = 1)
    (hq : ∀ i : Fin n, 0 < q i)
    (_hN : twoScaleN v q ≠ 0)
    {i : Fin n} (hi : i.val ≠ 0) :
    Real.sqrt (q i) * twoScaleG0 h0 v q i -
        Real.sqrt (q ⟨0, h0⟩) * v i * twoScaleG0 h0 v q ⟨0, h0⟩ =
      -v i := by
  have hq0 : 0 < q ⟨0, h0⟩ := hq _
  have hsqrt0 : Real.sqrt (q ⟨0, h0⟩) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hq0)
  have hsqrti : Real.sqrt (q i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hq i))
  have hlam : twoScaleLam h0 v q = 1 / (q ⟨0, h0⟩ * twoScaleN v q) := by
    simp [twoScaleLam, hv0]
  have hfast :
      Real.sqrt (q ⟨0, h0⟩) * twoScaleG0 h0 v q ⟨0, h0⟩ =
        1 - twoScaleLam h0 v q := by
    rw [twoScaleG0_fast, hv0]
    field_simp [hsqrt0]
  have hslow :
      Real.sqrt (q i) * twoScaleG0 h0 v q i =
        -twoScaleLam h0 v q * v i := by
    rw [twoScaleG0_slow h0 v q hi]
    field_simp [hsqrti]
  calc
    Real.sqrt (q i) * twoScaleG0 h0 v q i -
        Real.sqrt (q ⟨0, h0⟩) * v i * twoScaleG0 h0 v q ⟨0, h0⟩
      = -twoScaleLam h0 v q * v i -
          v i * (Real.sqrt (q ⟨0, h0⟩) * twoScaleG0 h0 v q ⟨0, h0⟩) := by
            rw [hslow]; ring
    _ = -twoScaleLam h0 v q * v i - v i * (1 - twoScaleLam h0 v q) := by
          rw [hfast]
    _ = -v i := by ring

theorem twoScale_shift_eval {n : ℕ} (h0 : 0 < n) {v q eS : Fin n → ℝ}
    (hv0 : v ⟨0, h0⟩ = 1) :
    let e_un : Fin n → ℝ := fun i => Real.sqrt (q i) * eS i
    let c : ℝ := -e_un ⟨0, h0⟩
    |e_un ⟨0, h0⟩ + c * v ⟨0, h0⟩| = 0 ∧
      ∀ i : Fin n, i.val ≠ 0 →
        |e_un i + c * v i| =
          |Real.sqrt (q i) * eS i -
            Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩ * v i| := by
  intro e_un c
  constructor
  · simp [c, e_un, hv0]
  · intro i _hi
    dsimp [c, e_un]
    ring_nf

theorem twoScaleStarVec_last {n : ℕ} (hn : 1 < n) (j : ℕ)
    {i : Fin n} (hi : i.val + 1 = n) :
    twoScaleStarVec hn j i = 0 := by
  simp [twoScaleStarVec, hi]

theorem twoScaleStarVec_mid {n : ℕ} (hn : 1 < n) (j : ℕ)
    {i : Fin n} (hi : i.val + 1 ≠ n) :
    twoScaleStarVec hn j i =
      spikeStarVec (n := n - 1) j ⟨i.val, by omega⟩ := by
  simp [twoScaleStarVec, hi]

theorem twoScaleStarVec_fast {n : ℕ} (hn : 1 < n) (h0 : 0 < n) (j : ℕ) :
    twoScaleStarVec hn j ⟨0, h0⟩ = 0 := by
  have hne : (0 : ℕ) + 1 ≠ n := by omega
  rw [twoScaleStarVec_mid (i := ⟨0, h0⟩) hn j hne]
  exact spikeStarVec_fast (n := n - 1)
    (j := j) ⟨0, Nat.sub_pos_of_lt hn⟩ rfl

theorem twoScaleStarResidual_last {n : ℕ} (hn : 1 < n) (r : ℕ)
    (θ : ℕ → ℝ) {i : Fin n} (hi : i.val + 1 = n) :
    twoScaleStarResidual hn r θ i = 0 := by
  simp [twoScaleStarResidual, twoScaleStarVec_last (hn := hn) (hi := hi)]

theorem twoScaleStarResidual_fast {n : ℕ} (hn : 1 < n) (h0 : 0 < n)
    (r : ℕ) (θ : ℕ → ℝ) :
    twoScaleStarResidual hn r θ ⟨0, h0⟩ = 0 := by
  simp [twoScaleStarResidual, twoScaleStarVec_fast hn h0]

theorem twoScaleStarResidual_mid {n : ℕ} (hn : 1 < n) (r : ℕ)
    (θ : ℕ → ℝ) {i : Fin n} (hi : i.val + 1 ≠ n) :
    twoScaleStarResidual hn r θ i =
      starResidual (n := n - 1) r θ ⟨i.val, by omega⟩ := by
  simp [twoScaleStarResidual, twoScaleStarVec_mid hn _ hi, starResidual]

theorem twoScaleStarResidual_abs_le {n r : ℕ} (hn : 1 < n)
    {θ : ℕ → ℝ} {i : Fin n}
    (hr : 0 < r) (hrn : r + 1 < n - 1)
    (hθ : ∀ j ∈ Icc 1 r, |θ j| ≤ (1 : ℝ) / 2)
    (hi : i.val + 1 ≠ n) :
    |twoScaleStarResidual hn r θ i| ≤ (starAlpha (n - 1) r : ℝ) / 2 := by
  rw [twoScaleStarResidual_mid hn r θ hi]
  exact starResidual_abs_le (n := n - 1) (r := r) (θ := θ)
    (i := ⟨i.val, by omega⟩) hr hrn hθ

noncomputable def twoScaleBabaiVec {n : ℕ} (h0 : 0 < n) (hn : 1 < n)
    (a : ℝ) (r : ℕ) (θ : ℕ → ℝ) (v q : Fin n → ℝ) : Fin n → ℝ :=
  fun j =>
    a * twoScaleG0 h0 v q j +
      twoScaleStarResidual hn r θ j / Real.sqrt (q j)

/-- Combining `a • g₀` with a scaled mid-star: the Q-identity plus the
fast shift give slow residuals `|e'ᵢ − a vᵢ|` after unscaling. -/
theorem twoScale_combo_residual {n : ℕ} (h0 : 0 < n)
    {a : ℝ} {v q : Fin n → ℝ} {e' : Fin n → ℝ}
    (hv0 : v ⟨0, h0⟩ = 1)
    (hq : ∀ i : Fin n, 0 < q i)
    (hN : twoScaleN v q ≠ 0)
    (_he0 : e' ⟨0, h0⟩ = 0)
    {i : Fin n} (hi : i.val ≠ 0) :
    Real.sqrt (q i) *
          (a * twoScaleG0 h0 v q i + e' i / Real.sqrt (q i)) -
        Real.sqrt (q ⟨0, h0⟩) *
          (a * twoScaleG0 h0 v q ⟨0, h0⟩) * v i =
      e' i - a * v i := by
  have hsqrti : Real.sqrt (q i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hq i))
  have hid := twoScaleG0_identity (v := v) (q := q) h0 hv0 hq hN hi
  calc
    Real.sqrt (q i) *
          (a * twoScaleG0 h0 v q i + e' i / Real.sqrt (q i)) -
        Real.sqrt (q ⟨0, h0⟩) * (a * twoScaleG0 h0 v q ⟨0, h0⟩) * v i
      = a * (Real.sqrt (q i) * twoScaleG0 h0 v q i -
            Real.sqrt (q ⟨0, h0⟩) * v i * twoScaleG0 h0 v q ⟨0, h0⟩) +
          Real.sqrt (q i) * (e' i / Real.sqrt (q i)) := by ring
    _ = a * (-v i) + e' i := by
          rw [hid]
          field_simp [hsqrti]
    _ = e' i - a * v i := by ring

/-- After the fast shift, two-scale Babai has `D ≤ max((α+t)/2, |a|ε)`. -/
theorem twoScale_babai_d_le {n r : ℕ} {a t ε : ℝ} {θ : ℕ → ℝ}
    {v q : Fin n → ℝ}
    (h0 : 0 < n) (hn : 1 < n) (hr : 0 < r) (hrn : r + 1 < n - 1)
    (hv0 : v ⟨0, h0⟩ = 1)
    (hvt : ∀ i : Fin n, i.val ≠ 0 → i.val + 1 ≠ n → v i = t)
    (hvε : v ⟨n - 1, by omega⟩ = ε)
    (hq : ∀ i : Fin n, 0 < q i)
    (hN : twoScaleN v q ≠ 0)
    (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (ha : |a| ≤ (1 : ℝ) / 2)
    (hθ : ∀ j ∈ Icc 1 r, |θ j| ≤ (1 : ℝ) / 2) :
    ∃ c : ℝ, ∀ i : Fin n,
      |Real.sqrt (q i) * twoScaleBabaiVec h0 hn a r θ v q i + c * v i| ≤
        max (((starAlpha (n - 1) r : ℝ) + t) / 2) (|a| * ε) := by
  let e' : Fin n → ℝ := twoScaleStarResidual hn r θ
  let eS : Fin n → ℝ := twoScaleBabaiVec h0 hn a r θ v q
  have he0 : e' ⟨0, h0⟩ = 0 := twoScaleStarResidual_fast hn h0 r θ
  have hα : 0 ≤ (starAlpha (n - 1) r : ℝ) := by
    exact_mod_cast starAlpha_nonneg hr hrn
  refine ⟨-(Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩), fun i => ?_⟩
  by_cases hi0 : i.val = 0
  · have hi' : i = ⟨0, h0⟩ := Fin.ext hi0
    subst hi'
    have hz :
        Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩ +
          (-(Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩)) * v ⟨0, h0⟩ = 0 := by
      rw [hv0]; ring
    rw [hz, abs_zero]
    exact le_max_of_le_left (by positivity)
  · have heval :
        |Real.sqrt (q i) * eS i +
            (-(Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩)) * v i| =
          |Real.sqrt (q i) * eS i -
            Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩ * v i| := by
      ring_nf
    rw [heval]
    have heS0 : eS ⟨0, h0⟩ = a * twoScaleG0 h0 v q ⟨0, h0⟩ := by
      simp [eS, twoScaleBabaiVec, e', he0]
    have heSi : eS i =
        a * twoScaleG0 h0 v q i + e' i / Real.sqrt (q i) := rfl
    have hrew :=
      twoScale_combo_residual h0 (a := a) (v := v) (q := q) (e' := e')
        hv0 hq hN he0 hi0
    have hcoord :
        Real.sqrt (q i) * eS i -
            Real.sqrt (q ⟨0, h0⟩) * eS ⟨0, h0⟩ * v i =
          e' i - a * v i := by
      rw [heSi, heS0]
      exact hrew
    rw [hcoord]
    by_cases hlast : i.val + 1 = n
    · have he'0 : e' i = 0 :=
        twoScaleStarResidual_last hn r θ (i := i) hlast
      have hvi : v i = ε := by
        have hval : i.val = n - 1 :=
          calc i.val = i.val + 1 - 1 := (Nat.add_sub_cancel i.val 1).symm
            _ = n - 1 := by rw [hlast]
        have : i = ⟨n - 1, Nat.sub_lt
            (Nat.lt_trans Nat.zero_lt_one hn) Nat.one_pos⟩ :=
          Fin.ext hval
        rw [this, hvε]
      rw [he'0, hvi]
      simp only [zero_sub, abs_neg]
      have habs : |a * ε| = |a| * ε := by
        rw [abs_mul, abs_of_nonneg hε]
      rw [habs]
      exact le_max_of_le_right le_rfl
    · have hvi : v i = t := hvt i hi0 hlast
      rw [hvi]
      have habs := twoScaleStarResidual_abs_le (n := n) (r := r)
        (θ := θ) (i := i) hn hr hrn hθ hlast
      have htri : |e' i - a * t| ≤ |e' i| + |a| * t := by
        calc |e' i - a * t|
            ≤ |e' i| + |a * t| := abs_sub _ _
          _ = |e' i| + |a| * |t| := by rw [abs_mul]
          _ = |e' i| + |a| * t := by rw [abs_of_nonneg ht]
      have hhalf : |e' i| + |a| * t ≤
          (starAlpha (n - 1) r : ℝ) / 2 + (1 / 2 : ℝ) * t := by
        nlinarith
      have hαt : (starAlpha (n - 1) r : ℝ) / 2 + (1 / 2 : ℝ) * t =
          ((starAlpha (n - 1) r : ℝ) + t) / 2 := by ring
      have hle : |e' i - a * t| ≤
          ((starAlpha (n - 1) r : ℝ) + t) / 2 := by linarith
      exact le_max_of_le_left hle

/-- Rational `‖g₀‖²` proxy used in the triangle comparison. -/
def twoScaleNQ (n : ℕ) (t ε : ℚ) : ℚ :=
  (1 / 2) + ((n - 2 : ℕ) : ℚ) * t * t / shapeQQ t + ε * ε / shapeQQ ε

def twoScaleT0Q (n : ℕ) (t ε : ℚ) : ℚ :=
  let N : ℚ := twoScaleNQ n t ε
  (2 * N - 1) / (4 * N)

/-- Extra-slow delayed GS length `‖π(s_{n-1} e_{n-1})‖²`. -/
def twoScaleSlowLenQ (n : ℕ) (t ε : ℚ) : ℚ :=
  let N : ℚ := twoScaleNQ n t ε
  let qe : ℚ := shapeQQ ε
  qe⁻¹ * (1 - ε * ε / (qe * N))

/-- Mid A-star GS length in Q-scaled coordinates: `((m-1)/m) / q(t)`. -/
def twoScaleMidLenQ (t : ℚ) (m : ℕ) : ℚ :=
  (1 - (m : ℚ)⁻¹) / shapeQQ t

/-- Triangle `ρ_△ ≤ 4/5`. -/
def twoScaleRho80SqLe (n r : ℕ) (t ε : ℚ) : Prop :=
  (starAlpha (n - 1) r + t) ^ 2 ≤
    (16 / 25 : ℚ) *
      (twoScaleT0Q n t ε + starTsum (n - 1) r / shapeQQ t)

def c1TwelveT : ℚ := 5 / 48
def c1TwelveE : ℚ := 5 / 566

def twoScaleRho80Ok (n r : ℕ) (t ε : ℚ) : Bool :=
  decide ((starAlpha (n - 1) r + t) ^ 2 ≤
    (16 / 25 : ℚ) *
      (twoScaleT0Q n t ε + starTsum (n - 1) r / shapeQQ t))

theorem twoScaleRho80SqLe_twelve_three :
    twoScaleRho80SqLe 12 3 c1TwelveT c1TwelveE := by
  dsimp [twoScaleRho80SqLe, twoScaleT0Q, twoScaleNQ, shapeQQ,
    c1TwelveT, c1TwelveE, starAlpha, starTsum, harmQ]
  norm_num

theorem twoScaleRho80SqLe_twelve_four :
    twoScaleRho80SqLe 12 4 c1TwelveT c1TwelveE := by
  dsimp [twoScaleRho80SqLe, twoScaleT0Q, twoScaleNQ, shapeQQ,
    c1TwelveT, c1TwelveE, starAlpha, starTsum, harmQ]
  norm_num

/-- `λ = 1/(2N)` when `v 0 = 1` and `q 0 = 2`. -/
theorem twoScaleLam_two {n : ℕ} (h0 : 0 < n) {v q : Fin n → ℝ}
    (hv0 : v ⟨0, h0⟩ = 1) (hq0 : q ⟨0, h0⟩ = 2) :
    twoScaleLam h0 v q = 1 / (2 * twoScaleN v q) := by
  simp [twoScaleLam, hv0, hq0]

/-- `‖g₀‖² = (1 − λ)/2`. -/
theorem twoScaleG0_normSq {n : ℕ} (h0 : 0 < n) {v q : Fin n → ℝ}
    (hv0 : v ⟨0, h0⟩ = 1) (hq0 : q ⟨0, h0⟩ = 2)
    (hq : ∀ i : Fin n, 0 < q i) (hN : 0 < twoScaleN v q) :
    ∑ i : Fin n, (twoScaleG0 h0 v q i) ^ 2 =
      (1 - twoScaleLam h0 v q) / 2 := by
  have hlam : twoScaleLam h0 v q = 1 / (2 * twoScaleN v q) :=
    twoScaleLam_two h0 hv0 hq0
  have hmem : ⟨0, h0⟩ ∈ (univ : Finset (Fin n)) := mem_univ _
  rw [← add_sum_erase univ (fun i => (twoScaleG0 h0 v q i) ^ 2) hmem]
  have hfast :
      (twoScaleG0 h0 v q ⟨0, h0⟩) ^ 2 =
        (1 - twoScaleLam h0 v q) ^ 2 / 2 := by
    rw [twoScaleG0_fast, hq0, hv0]
    have hs2 : Real.sqrt (2 : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs2]
    have : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [this]
    ring
  have hslow :
      ∑ i ∈ univ.erase ⟨0, h0⟩, (twoScaleG0 h0 v q i) ^ 2 =
        (twoScaleLam h0 v q) ^ 2 *
          (twoScaleN v q - (1 : ℝ) / 2) := by
    have hterm : ∀ i ∈ univ.erase ⟨0, h0⟩,
        (twoScaleG0 h0 v q i) ^ 2 =
          (twoScaleLam h0 v q) ^ 2 * ((v i) ^ 2 / q i) := by
      intro i hi
      have hi0 : i.val ≠ 0 := by
        have hne := (mem_erase.mp hi).1
        intro h
        exact hne (Fin.ext h)
      have hsqi : Real.sqrt (q i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hq i))
      rw [twoScaleG0_slow h0 v q hi0, div_pow, mul_pow, neg_sq,
        Real.sq_sqrt (le_of_lt (hq i))]
      ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hNsplit :
        twoScaleN v q =
          (v ⟨0, h0⟩) ^ 2 / q ⟨0, h0⟩ +
            ∑ i ∈ univ.erase ⟨0, h0⟩, (v i) ^ 2 / q i := by
      rw [twoScaleN, ← add_sum_erase univ (fun i => (v i) ^ 2 / q i) hmem]
    rw [hNsplit, hv0, hq0]
    ring
  rw [hfast, hslow, hlam]
  have hNne : (2 : ℝ) * twoScaleN v q ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt hN)
  field_simp [hNne]
  ring

theorem twoScaleG0_normSq_T0 {n : ℕ} (h0 : 0 < n) {v q : Fin n → ℝ}
    (hv0 : v ⟨0, h0⟩ = 1) (hq0 : q ⟨0, h0⟩ = 2)
    (hq : ∀ i : Fin n, 0 < q i) (hN : 0 < twoScaleN v q) :
    ∑ i : Fin n, (twoScaleG0 h0 v q i) ^ 2 =
      (2 * twoScaleN v q - 1) / (4 * twoScaleN v q) := by
  rw [twoScaleG0_normSq h0 hv0 hq0 hq hN, twoScaleLam_two h0 hv0 hq0]
  have hNne : (2 : ℝ) * twoScaleN v q ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt hN)
  field_simp [hNne]
  ring

/-- Unscaled mid-star length `(m−1)/m` with `m = n−1−j`. -/
def midStarLenQ (n j : ℕ) : ℚ :=
  let m : ℚ := ((n - 1 - j : ℕ) : ℚ)
  1 - m⁻¹

/-- Consecutive mid-star lengths satisfy Lovász `t_{j+1} ≥ (3/4) t_j`
whenever the remaining mid-count `m = n−1−j` is at least `3`. -/
theorem midStarLenQ_lovasz {n j : ℕ} (h3 : 3 ≤ n - 1 - j)
    (hj : j + 1 < n - 1) :
    (3 / 4 : ℚ) * midStarLenQ n j ≤ midStarLenQ n (j + 1) := by
  have hmnat : n - 1 - (j + 1) + 1 = n - 1 - j := by omega
  have hmj : (0 : ℚ) < ((n - 1 - j : ℕ) : ℚ) := by
    have : (0 : ℕ) < n - 1 - j := by omega
    exact_mod_cast this
  have hmjp : (0 : ℚ) < ((n - 1 - (j + 1) : ℕ) : ℚ) := by
    have : (0 : ℕ) < n - 1 - (j + 1) := by omega
    exact_mod_cast this
  dsimp [midStarLenQ]
  -- `(3/4)(1 - 1/m) ≤ 1 - 1/(m-1)` iff `0 ≤ (m-3)(m+1)`.
  have hdiff :
      (1 - ((n - 1 - (j + 1) : ℕ) : ℚ)⁻¹) -
          (3 / 4 : ℚ) * (1 - ((n - 1 - j : ℕ) : ℚ)⁻¹) =
        ((((n - 1 - j : ℕ) : ℚ) - 3) *
          (((n - 1 - j : ℕ) : ℚ) + 1)) /
            (4 * ((n - 1 - j : ℕ) : ℚ) *
              ((n - 1 - (j + 1) : ℕ) : ℚ)) := by
    have hmQ : ((n - 1 - j : ℕ) : ℚ) =
        ((n - 1 - (j + 1) : ℕ) : ℚ) + 1 := by exact_mod_cast hmnat.symm
    rw [hmQ]
    field_simp [ne_of_gt hmjp, ne_of_gt (add_pos hmjp (by norm_num : (0 : ℚ) < 1))]
    ring
  have hnn : 0 ≤
      (((n - 1 - j : ℕ) : ℚ) - 3) * (((n - 1 - j : ℕ) : ℚ) + 1) := by
    have : (3 : ℚ) ≤ ((n - 1 - j : ℕ) : ℚ) := by exact_mod_cast h3
    nlinarith
  have hden : 0 <
      4 * ((n - 1 - j : ℕ) : ℚ) * ((n - 1 - (j + 1) : ℕ) : ℚ) := by
    positivity
  have : 0 ≤
      (1 - ((n - 1 - (j + 1) : ℕ) : ℚ)⁻¹) -
        (3 / 4 : ℚ) * (1 - ((n - 1 - j : ℕ) : ℚ)⁻¹) := by
    rw [hdiff]
    exact div_nonneg hnn (le_of_lt hden)
  linarith

end LonelyRunner
