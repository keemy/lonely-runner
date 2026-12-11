module

public import Mathlib
public import LonelyRunner.Sieve.ColoopLambdaShift
public import LonelyRunner.Sieve.QuarticSharpCore
public import LonelyRunner.Sieve.Voronoi2DPooling
public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.PrimeGate

@[expose] public section

/-!
# Unified Pure-Kernel `Mix(.50, 1/4)` + `Coloop λ-Shift` + `2D-Block Voronoi` Bridge (`QuarticColoopBridge`)

Unified pure-kernel bridge module wiring together:
1. `LonelyRunner.ColoopLambdaShift` (`MetricUpperQ`, `MetricUpperSound`, `checkColoopLambdaRowQ`,
   `rpp_closure_of_checkColoopLambdaRowQ`) instantiated for `QuarticSharpCore` (`Mix(.50, 1/4)`,
   `Q_max = 2`, `w_max = 1/2`, `qQuarticOfWUpQ`), plus a pure-rational `s = 0` unshifted checker
   `checkRppS0QuarticQ` and unified all-`s` level checker `checkRppColoopQuarticLevelQ`.
2. `LonelyRunner.QuarticSharpCore`'s exact 1-variable calculus `H_W` certifiers
   (`QuarticCalcPosCert`/`QuarticCalcNegCert`, both Direct-W and Schur-W Jensen) +
   `LonelyRunner.Voronoi2DPooling` (`theorem_G_T1_voronoi2d_of_gs`, `checkCellRowVor2D`, 7-candidate
   `ρ`-swept PAV lower envelope), optional `RelationRankTierB` `w = 1/2` clearance for `n = 15, 16`,
   and a clean universal `HasCapSound n cap` relation-cell cap interface (`HasRelationCellCaps` adapter).
3. Stage-2 closure via `QuarticSharpCore.checkStage2LagrangeSplitCert` (`stage2_lagrange_of_split_cert`)
   + `QuarticSharpCore.gcd_le_subsetDmax_n` (Subset-GCD `Dmax`) +
   `QuarticSharpCore.classWeightShareQuartic_le_th2_W` (`W`-coupled `th2`) +
   `PddWaste.pdd_log_speedProd` (Silver Lemma 3.1 PDD waste).
4. Flagship one-call endpoint theorems **`lonelyRunnerPosInt_W17Quartic_of_table`** and
   **`lonelyRunnerPosInt_W17Quartic_of_primeCert`** (with `log_bound_of_cert_sub` and `PrimeGate`
   improper-tuple integration), parameterized cleanly by ANY `cap : ℕ → ℕ → ℕ`.
5. Fast `decide +kernel` smoke tests exercising every checker path.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.QuarticColoopBridge

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsExtra
open LonelyRunner.Voronoi2DPooling
open LonelyRunner.TorusRpp
open LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore
open LonelyRunner.PddWaste
open LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus

/-! ## §1  `ColoopLambdaShift` Instantiation for `Mix(.50, 1/4)` (`QuarticSharpCore`) -/

section ColoopQuarticInstantiation

/-- `ColoopLambdaShift.MetricUpperQ` instantiation for `QuarticSharpCore` (`Mix(.50, 1/4)`):
`Q_max = 2`, `w_max = 1/2`, and monotone rational envelope `qQuarticOfWUpQ M`. -/
def quarticMetricUpperQ (M : ℕ) : MetricUpperQ where
  Q_max := 2
  w_max := 1 / 2
  qUp := qQuarticOfWUpQ M

/-- **Soundness of `quarticMetricUpperQ M` (`quarticMetricUpperSound`):**
Connects the pure-rational `Mix(.50, 1/4)` envelope `quarticMetricUpperQ M` (`0 < M`) to
`QuarticSharpCore.speedWeightQuartic`. -/
theorem quarticMetricUpperSound {M : ℕ} (hM : 0 < M) :
    MetricUpperSound (quarticMetricUpperQ M) speedWeightQuartic where
  Q_max_pos := by norm_num [quarticMetricUpperQ]
  w_max_pos := by norm_num [quarticMetricUpperQ]
  qUp_nonneg := fun w => (qQuarticOfWUpQ_pos M w).le
  q_bounds := fun u hu0 hu1 =>
    ⟨speedWeightQuartic_pos u,
     by simpa [quarticMetricUpperQ] using speedWeightQuartic_le_qMax hu1,
     by simpa [quarticMetricUpperQ, rppWQuartic] using (rppWQuartic_bounds hu0.le hu1).2⟩
  q_one := by simpa [quarticMetricUpperQ] using speedWeightQuartic_one
  w_one := by simpa [quarticMetricUpperQ, rppWQuartic] using rppWQuartic_one
  q_le_qUp := fun u hu0 hu1 wCap hwCap => by
    set t : ℝ := qdrtPos u
    have ht0 : 0 ≤ t := (qdrtPos_pos hu0).le
    have ht1 : t ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
    have hq_eq : speedWeightQuartic u = speedWeightQuarticT t :=
      speedWeightQuartic_eq_T_qdrt u
    have hw_eq : u ^ 2 / speedWeightQuartic u = rppWQuarticT t := by
      simpa [rppWQuartic] using rppWQuartic_eq_rppWQuarticT hu0.le
    rw [hq_eq]
    rw [hw_eq] at hwCap
    exact speedWeightQuarticT_le_qQuarticOfWUpQ hM ht0 ht1 hwCap
  sum_q_le_jensen := fun {n} u hu A hA wHi hwHi => by
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    set avg : ℝ := (∑ i ∈ A, rppWQuartic (u i)) / (A.card : ℝ)
    have havg0 : 0 ≤ avg :=
      div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hcard_pos.le
    have havg_half : avg ≤ 1 / 2 := by
      have h1 : (∑ i ∈ A, rppWQuartic (u i)) ≤ ∑ _i ∈ A, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact (div_le_iff₀ hcard_pos).mpr (by linarith)
    rcases exists_rppWQuarticT_eq havg0 havg_half with ⟨t₀, ht₀0, ht₀1, ht₀_eq⟩
    have hjen := sum_speedWeightQuartic_le_card_mul_of_avg A hA u
      (fun i _ => ⟨(hu i).1.le, (hu i).2⟩) ht₀0 ht₀_eq
    have ht₀_le_cap : rppWQuarticT t₀ ≤ ((min (1 / 2 : ℚ) (wHi / (A.card : ℚ)) : ℚ) : ℝ) := by
      rw [ht₀_eq, Rat.cast_min, le_min_iff]
      refine ⟨by simpa using havg_half, ?_⟩
      have h1 : avg ≤ (wHi : ℝ) / (A.card : ℝ) :=
        div_le_div_of_nonneg_right (by simpa [rppWQuartic] using hwHi) hcard_pos.le
      simpa using h1
    have hqt₀ := speedWeightQuarticT_le_qQuarticOfWUpQ hM ht₀0 ht₀1 ht₀_le_cap
    have hstep := hjen.trans (mul_le_mul_of_nonneg_left hqt₀ hcard_pos.le)
    simpa [quarticMetricUpperQ] using hstep

/-- **Per-Row `Coloop λ-Shift` Soundness under `Mix(.50, 1/4)` (`coloopLambda_quartic_sound`):**
Specializes `ColoopLambdaShift.checkColoopLambdaRowQ_sound` directly to `quarticMetricUpperQ M`
and `QuarticSharpCore.speedWeightQuartic`. -/
theorem coloopLambda_quartic_sound {n j s ρmin M_H M : ℕ} (hM : 0 < M)
    {g r W_lo W_hi : ℚ} {cellsA cellsB : List ColoopWfCell}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V) (hV_dim : Module.finrank ℝ V = j + 1)
    (hS_card : (coloopSet V).card = s)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u)
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hchk : checkColoopLambdaRowQ (quarticMetricUpperQ M) n j s ρmin M_H g r W_lo W_hi
      cellsA cellsB = true) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    Real.sqrt 2 * (r : ℝ) ≤ 1 / 2 - (g : ℝ) ∧
    ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      (coloopSet V = ∅ → lam = 0) ∧
      (∀ i ∈ coloopSet V,
        (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u (coloopSet V)ᶜ lam i) ≤
          1 / 2 - (g : ℝ)) ∧
      (∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → ρmin ≤ matroidRank V G →
        ∑ k ∈ G, (2 * (g : ℝ) +
          2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u (coloopSet V)ᶜ lam k)) ≤
          (matroidRank V G : ℝ)) := by
  have hW_eq : wNormSq (fun i => speedWeightQuartic (u i)) u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← hW_eq] at hW_lo hW_hi
  simpa [quarticMetricUpperQ] using
    checkColoopLambdaRowQ_sound (quarticMetricUpperSound hM) hu hk₀ V huV hV_dim
      hW_lo hW_hi (hS_card ▸ hchk)

/-- **R++ Closure under `Mix(.50, 1/4)` + `Coloop λ-Shift` (`rpp_closure_of_coloopLambda_quartic`):**
Specializes `ColoopLambdaShift.rpp_closure_of_checkColoopLambdaRowQ` to `quarticMetricUpperQ M`
and `QuarticSharpCore.speedWeightQuartic`. -/
theorem rpp_closure_of_coloopLambda_quartic {n j M_H M : ℕ} (hM : 0 < M)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    {r W_lo W_hi : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (r : ℝ))
    (hQ_col : Real.sqrt 2 * (r : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    (hs0 : coloopSet V = ∅ →
      ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
        ∑ k ∈ G, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
            leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun _ => speedWeightQuartic_pos _)
              (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
                (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ))
    (hrows : ∀ s : ℕ, 1 ≤ s → s < j →
      ∃ cellsA cellsB : List ColoopWfCell,
        checkColoopLambdaRowQ (quarticMetricUpperQ M) n j s 2 M_H (1 / ((n : ℚ) + 1)) r W_lo W_hi
          cellsA cellsB = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ¬ (Real.sqrt 2 * (r : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  have hW_eq : wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
      (fun k => (v k : ℝ) / (v k₀ : ℝ)) =
      totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) := by
    unfold wNormSq wInner totalWQuartic rppWQuartic
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← hW_eq] at hW_lo hW_hi
  have hQ_col' : Real.sqrt ((quarticMetricUpperQ M).Q_max : ℝ) * (r : ℝ) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := by
    simpa [quarticMetricUpperQ] using hQ_col
  have hres := rpp_closure_of_checkColoopLambdaRowQ hj1 hjn hprev (quarticMetricUpperSound hM)
    hv k₀ hmax B_int V hV_intSpan hV_dim hvV hR0 hRR hQ_col' hW_lo hW_hi hround
    (fun hemp G hG => by simpa using hs0 hemp G hG) hrows
  simpa [quarticMetricUpperQ] using hres

/-! ### Pure-Rational `s = 0` Unshifted R++ Checker & Unified All-`s` Level Checker -/

/-- Pure-rational `s = 0` (no coloops, unshifted `λ = 0`) R++ verifier for `Mix(.50, 1/4)`:
checks both the full-rank `ρ = j + 1` bound (`∑ h_k ≤ j`) and every proper-flat interior `(k, ρ)`
pair (`2 ≤ ρ ≤ j`, `1 ≤ k ≤ min (n - 1) (n + ρ - j - 2)`) across `M_H` uniform `W_G`-subcells
`[wgLo, wgHi] ⊆ [max(0, W_lo - (n - k)/2), min(k/2, W_hi)]`. -/
def checkRppS0QuarticQ (n j M_H M : ℕ) (g r W_lo W_hi : ℚ) : Bool :=
  let mq := quarticMetricUpperQ M
  let qAll := qSumUpperQ mq true n W_hi
  let okBasic := decide (0 ≤ g ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi)
  let okFull :=
    decide (2 * (n : ℚ) * g ≤ ((j + 1 : ℕ) : ℚ)) &&
    decide (4 * r ^ 2 * qAll * (j : ℚ) ≤ (((j + 1 : ℕ) : ℚ) - 2 * (n : ℚ) * g) ^ 2)
  let okInter :=
    (List.range (j + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (n - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          let wgMin := max 0 (W_lo - ((n - k : ℕ) : ℚ) * mq.w_max)
          let wgMax := min ((k : ℚ) * mq.w_max) W_hi
          if wgMax < wgMin then true
          else if M_H == 0 then false
          else
            let step := (wgMax - wgMin) / (M_H : ℚ)
            (List.range M_H).all fun p =>
              let wgLo := wgMin + (p : ℚ) * step
              let wgHi := if p + 1 == M_H then wgMax else wgMin + ((p + 1 : ℕ) : ℚ) * step
              let qG := qHSubcellUpperQ mq true k W_hi wgLo wgHi
              let hG := max 0 (min ((ρ : ℚ) - wgLo / W_hi) (j : ℚ))
              decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
              decide (4 * r ^ 2 * qG * hG ≤ ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2)
        else true
  okBasic && okFull && okInter

private theorem exists_grid_interval_local (pts : ℕ → ℝ) {x : ℝ} :
    ∀ {M : ℕ}, 0 < M → pts 0 ≤ x → x ≤ pts M →
      ∃ p < M, pts p ≤ x ∧ x ≤ pts (p + 1) := by
  intro M
  induction M with
  | zero => intro h0; exact (Nat.lt_irrefl 0 h0).elim
  | succ m ih =>
    intro _ h0 hsm
    cases m with
    | zero => exact ⟨0, Nat.succ_pos 0, h0, hsm⟩
    | succ m' =>
      by_cases hx : x ≤ pts (m' + 1)
      · rcases ih (Nat.succ_pos m') h0 hx with ⟨p, hp, hlo, hhi⟩
        exact ⟨p, Nat.lt_succ_of_lt hp, hlo, hhi⟩
      · exact ⟨m' + 1, Nat.lt_succ_self (m' + 1), le_of_not_ge hx, hsm⟩

private theorem qSumUpperQ_quartic_ge {n M : ℕ} (hM : 0 < M)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} {wHi : ℚ}
    (hwHi : ∑ i ∈ A, rppWQuartic (u i) ≤ (wHi : ℝ))
    (hasK0 : Bool) (hk0_mem : hasK0 = true → k₀ ∈ A) :
    ∑ i ∈ A, speedWeightQuartic (u i) ≤
      (qSumUpperQ (quarticMetricUpperQ M) hasK0 A.card wHi : ℝ) := by
  have hsound := quarticMetricUpperSound hM
  unfold qSumUpperQ
  rcases Nat.eq_zero_or_pos A.card with hcard0 | hcard_pos
  · rw [Finset.card_eq_zero.mp hcard0]
    simp
  · have hne0 : (A.card == 0) = false := beq_false_of_ne hcard_pos.ne'
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    cases hasK0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : A.Nonempty := Finset.card_pos.mp hcard_pos
      have hjen := hsound.sum_q_le_jensen u hu A hne wHi (by simpa [rppWQuartic] using hwHi)
      simpa using hjen
    · simp only [↓reduceIte]
      have hk0A : k₀ ∈ A := hk0_mem rfl
      by_cases hk1 : A.card ≤ 1
      · simp only [hk1, ↓reduceIte]
        have hA_eq : A = {k₀} := by
          have hc1 : A.card = 1 := by omega
          rcases Finset.card_eq_one.mp hc1 with ⟨a, rfl⟩
          have : k₀ = a := Finset.mem_singleton.mp hk0A
          subst this; rfl
        rw [hA_eq, Finset.sum_singleton, hk₀, speedWeightQuartic_one]
        simp [quarticMetricUpperQ]
      · simp only [hk1, ↓reduceIte]
        set A' : Finset (Fin n) := A.erase k₀
        have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem hk0A
        have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
        have hsum_split : ∑ i ∈ A, speedWeightQuartic (u i) =
            2 + ∑ i ∈ A', speedWeightQuartic (u i) := by
          rw [← Finset.add_sum_erase _ _ hk0A, hk₀, speedWeightQuartic_one]
        have hw_split : ∑ i ∈ A', rppWQuartic (u i) ≤ ((wHi - 1 / 2 : ℚ) : ℝ) := by
          have h1 : (1 / 2 : ℝ) + ∑ i ∈ A', rppWQuartic (u i) = ∑ i ∈ A, rppWQuartic (u i) := by
            rw [← Finset.add_sum_erase _ _ hk0A, hk₀, rppWQuartic_one]
          push_cast; linarith
        have hw_nn : (0 : ℝ) ≤ ∑ i ∈ A', rppWQuartic (u i) :=
          Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have hjen := hsound.sum_q_le_jensen u hu A' hA'_ne (wHi - 1 / 2)
          (by simpa [rppWQuartic] using hw_split)
        rw [hA'_card] at hjen
        have hmin_nn : (0 : ℚ) ≤ min (1 / 2 : ℚ) ((wHi - 1 / 2) / ((A.card - 1 : ℕ) : ℚ)) := by
          have hw0 : (0 : ℝ) ≤ ((wHi - 1 / 2 : ℚ) : ℝ) := hw_nn.trans hw_split
          have hw0Q : (0 : ℚ) ≤ wHi - 1 / 2 := by exact_mod_cast hw0
          exact le_min (by norm_num) (by positivity)
        have hmax_eq : max 0 (min (1 / 2 : ℚ) ((wHi - 1 / 2) / ((A.card - 1 : ℕ) : ℚ))) =
            min (1 / 2 : ℚ) ((wHi - 1 / 2) / ((A.card - 1 : ℕ) : ℚ)) := max_eq_right hmin_nn
        rw [hsum_split]
        have hstep := add_le_add_left hjen (2 : ℝ)
        dsimp only [quarticMetricUpperQ] at hstep ⊢
        rw [hmax_eq]
        simpa using hstep

private theorem qHSubcellUpperQ_quartic_ge {n M : ℕ} (hM : 0 < M)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {G : Finset (Fin n)} {W_hi wgLo wgHi : ℚ}
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hwgLo : (wgLo : ℝ) ≤ ∑ i ∈ G, rppWQuartic (u i))
    (hwgHi : ∑ i ∈ G, rppWQuartic (u i) ≤ (wgHi : ℝ)) :
    ∑ i ∈ G, speedWeightQuartic (u i) ≤
      (qHSubcellUpperQ (quarticMetricUpperQ M) true G.card W_hi wgLo wgHi : ℝ) := by
  unfold qHSubcellUpperQ
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hsum_false : ∑ i ∈ G, speedWeightQuartic (u i) ≤
      (qSumUpperQ (quarticMetricUpperQ M) false G.card wgHi : ℝ) :=
    qSumUpperQ_quartic_ge hM hu hk₀ hwgHi false (fun h => by cases h)
  split_ifs with h1 h2
  · exact hsum_false
  · have hk0_mem : k₀ ∈ G := by
      by_contra hnot
      have htot : (1 / 2 : ℝ) + ∑ i ∈ G, rppWQuartic (u i) ≤ totalWQuartic u := by
        have hsub : insert k₀ G ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        rw [Finset.sum_insert hnot, hk₀, rppWQuartic_one] at hle
        exact hle
      have hlt : ((W_hi - 1 / 2 : ℚ) : ℝ) < (wgLo : ℝ) := by
        simpa [quarticMetricUpperQ] using Rat.cast_lt (K := ℝ).mpr h2
      push_cast at hlt
      linarith
    exact qSumUpperQ_quartic_ge hM hu hk₀ hwgHi true (fun _ => hk0_mem)
  · rw [Rat.cast_max]
    exact hsum_false.trans (le_max_right _ _)

/-- **Soundness of `checkRppS0QuarticQ` (`checkRppS0QuarticQ_sound`):**
Directly discharges the `hs0` (`coloopSet V = ∅`) obligation of `rpp_closure_of_coloopLambda_quartic`
from a single `decide +kernel` call to `checkRppS0QuarticQ`! -/
theorem checkRppS0QuarticQ_sound {n j M_H M : ℕ} (hM : 0 < M)
    {g r W_lo W_hi : ℚ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS_emp : coloopSet V = ∅)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hchk : checkRppS0QuarticQ n j M_H M g r W_lo W_hi = true) :
    ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
      ∑ k ∈ G, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
          leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
            (fun _ => speedWeightQuartic_pos _)
            (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ) := by
  unfold checkRppS0QuarticQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hg0, hr0, hWlo_pos, hWlo_hi⟩, ⟨hfull_g, hfull_cs⟩⟩, hinter⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq_pos : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
  have hv_ne0 : (fun i : Fin n => (v i : ℝ)) ≠ 0 := fun h =>
    (Nat.cast_pos.mpr (hv k₀)).ne' (congrFun h k₀)
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by exact_mod_cast hWlo_pos) hW_lo
  have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := lt_of_lt_of_le hW_pos hW_hi
  have hcs_step : ∀ (G : Finset (Fin n)) (qUp hUp : ℝ),
      0 ≤ qUp → 0 ≤ hUp →
      (∑ k ∈ G, q k) ≤ qUp →
      (∑ k ∈ G, leverageScore q hq_pos L k) ≤ hUp →
      2 * (G.card : ℝ) * (g : ℝ) ≤ (matroidRank V G : ℝ) →
      4 * (r : ℝ) ^ 2 * qUp * hUp ≤ ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 →
      ∑ k ∈ G, (2 * (g : ℝ) + 2 * (r : ℝ) * Real.sqrt (q k * leverageScore q hq_pos L k)) ≤
        (matroidRank V G : ℝ) := by
    intro G qUp hUp hqUp_nn hhUp_nn hqG hhG hg_le hsq_le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hlev_nn : ∀ k ∈ G, 0 ≤ leverageScore q hq_pos L k := fun k _ =>
      leverageScore_nonneg q hq_pos L k
    have hcs : (∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k)) ^ 2 ≤
        (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq G
        (fun k => Real.sqrt (q k)) (fun k => Real.sqrt (leverageScore q hq_pos L k))
      have hL : ∀ k ∈ G, Real.sqrt (q k) * Real.sqrt (leverageScore q hq_pos L k) =
          Real.sqrt (q k * leverageScore q hq_pos L k) := fun k _ =>
        (Real.sqrt_mul (hq_pos k).le _).symm
      have hR1 : ∀ k ∈ G, Real.sqrt (q k) ^ 2 = q k := fun k _ => Real.sq_sqrt (hq_pos k).le
      have hR2 : ∀ k ∈ G, Real.sqrt (leverageScore q hq_pos L k) ^ 2 = leverageScore q hq_pos L k :=
        fun k hk => Real.sq_sqrt (hlev_nn k hk)
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR1, Finset.sum_congr rfl hR2] at h1
      exact h1
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have h2r_sq : (2 * (r : ℝ) * ∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k)) ^ 2 ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      calc (2 * (r : ℝ) * ∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k)) ^ 2
          = 4 * (r : ℝ) ^ 2 * (∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k)) ^ 2 := by ring
        _ ≤ 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 4 * (r : ℝ) ^ 2 * (qUp * hUp) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hqG hhG (Finset.sum_nonneg hlev_nn) hqUp_nn) (by positivity)
        _ = 4 * (r : ℝ) ^ 2 * qUp * hUp := by ring
        _ ≤ ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := hsq_le
    have hsum_nn : 0 ≤ 2 * (r : ℝ) * ∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)
    have h2r_le : 2 * (r : ℝ) * ∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k) ≤
        (matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by
      nlinarith [sq_nonneg (2 * (r : ℝ) * ∑ k ∈ G, Real.sqrt (q k * leverageScore q hq_pos L k) -
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)))]
    linarith
  intro G hG2
  have hG_rk_le : matroidRank V G ≤ j + 1 := by
    rw [← hV_dim]
    exact Submodule.finrank_map_le (restrictToF G) V
  have hsum_all_lev : ∑ k : Fin n, leverageScore q hq_pos L k = (j : ℝ) := by
    have h := sum_leverageScore_projOff_eq q hq_pos V hvV hv_ne0
    rw [hV_dim] at h; push_cast at h; linarith
  have hsum_G_le_j : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (j : ℝ) := by
    rw [← hsum_all_lev]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
      fun k _ _ => leverageScore_nonneg q hq_pos L k
  by_cases hfull : matroidRank V G = j + 1
  · have hq_le_all : ∑ k ∈ G, q k ≤ (qSumUpperQ (quarticMetricUpperQ M) true n W_hi : ℝ) := by
      have h1 : ∑ k ∈ G, q k ≤ ∑ k : Fin n, q k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun k _ _ => (hq_pos k).le
      have h2 := qSumUpperQ_quartic_ge hM hu hk₀ (A := Finset.univ)
        (by simpa [totalWQuartic] using hW_hi) true (fun _ => Finset.mem_univ k₀)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      exact h1.trans h2
    have hcard_le : (G.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
    have hg0R : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hfull_gR : 2 * (n : ℝ) * (g : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull_g
    have hG_eq : (matroidRank V G : ℝ) = ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull
    have h2g : 2 * (G.card : ℝ) * (g : ℝ) ≤ 2 * (n : ℝ) * (g : ℝ) := by nlinarith
    have hfull_csR : 4 * (r : ℝ) ^ 2 * (qSumUpperQ (quarticMetricUpperQ M) true n W_hi : ℝ) * (j : ℝ) ≤
        (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 := by exact_mod_cast hfull_cs
    have hsq_mono : (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by nlinarith
    exact hcs_step G (qSumUpperQ (quarticMetricUpperQ M) true n W_hi : ℝ) (j : ℝ)
      (le_trans (Finset.sum_nonneg fun k _ => (hq_pos k).le) hq_le_all)
      (Nat.cast_nonneg j) hq_le_all hsum_G_le_j (by linarith) (hfull_csR.trans hsq_mono)
  · set ρ : ℕ := matroidRank V G
    have hρ_lt : ρ < j + 1 := lt_of_le_of_ne hG_rk_le hfull
    have hG_ne : G.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : matroidRank V G = 0 := by
        rw [hempty]; unfold matroidRank
        have : V.map (restrictToF (∅ : Finset (Fin n))) = ⊥ :=
          eq_bot_iff.mpr fun x _ => funext fun i => (Finset.notMem_empty i.1 i.2).elim
        rw [this, finrank_bot]
      omega
    have hS_card0 : (coloopSet V).card = 0 := by rw [hS_emp]; rfl
    have hG_sub_compl : G ⊆ (coloopSet V)ᶜ := by rw [hS_emp, Finset.compl_empty]; exact Finset.subset_univ G
    have ht7 := subspace_proper_flat_card_le V hV_dim hS_card0.symm (Nat.zero_le j) hG_sub_compl rfl (by omega)
    have hG_card_lt_n : G.card ≤ n - 1 := by omega
    have hG_card_t7 : G.card ≤ n + ρ - (j + 2) := by omega
    have hdr_lt : ρ - 2 < j + 1 - 2 := by omega
    have hdk_lt : G.card - 1 < min (n - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
      have hpos := hG_ne.card_pos; omega
    have hpair := hinter (ρ - 2) hdr_lt (G.card - 1) hdk_lt
    have hρ_eq : 2 + (ρ - 2) = ρ := by omega
    have hk_eq : G.card - 1 + 1 = G.card := Nat.sub_add_cancel hG_ne.card_pos
    have hcond : G.card + j + 2 ≤ n + ρ := by omega
    rw [hρ_eq, hk_eq] at hpair
    simp only [hcond, ↓reduceIte] at hpair
    set WG : ℝ := ∑ i ∈ G, rppWQuartic (u i)
    set wgMin : ℚ := max 0 (W_lo - ((n - G.card : ℕ) : ℚ) * (1 / 2 : ℚ))
    set wgMax : ℚ := min ((G.card : ℚ) * (1 / 2 : ℚ)) W_hi
    have hWG_nn : 0 ≤ WG := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hWG_ge_min : (wgMin : ℝ) ≤ WG := by
      dsimp [wgMin]
      rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      refine max_le hWG_nn ?_
      have hcompl_card : Gᶜ.card = n - G.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gᶜ, rppWQuartic (u i) ≤ ((n - G.card : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        calc ∑ i ∈ Gᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gᶜ, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (Gᶜ.card : ℝ) * (1 / 2 : ℝ) := by simp
          _ = ((n - G.card : ℕ) : ℝ) * (1 / 2 : ℝ) := by rw [hcompl_card]
      have hsplit : WG + ∑ i ∈ Gᶜ, rppWQuartic (u i) = totalWQuartic u := by
        unfold totalWQuartic
        exact Finset.sum_add_sum_compl G (fun i => rppWQuartic (u i))
      push_cast; linarith
    have hWG_le_max : WG ≤ (wgMax : ℝ) := by
      dsimp [wgMax]
      rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      calc WG ≤ ∑ _i ∈ G, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (G.card : ℝ) * (1 / 2 : ℝ) := by simp
        _ = (G.card : ℝ) * ((1 / 2 : ℚ) : ℝ) := by norm_num
    have hmin_le_max : wgMin ≤ wgMax := by exact_mod_cast (hWG_ge_min.trans hWG_le_max)
    have hnot_lt : ¬ wgMax < wgMin := not_lt.mpr hmin_le_max
    change (if wgMax < wgMin then true else if M_H == 0 then false else _) = true at hpair
    simp only [hnot_lt, ↓reduceIte] at hpair
    have hMH_ne : (M_H == 0) = false := by
      by_contra h0; simp only [Bool.not_eq_false] at h0; simp [h0] at hpair
    have hMH_pos : 0 < M_H := Nat.pos_of_ne_zero (by simpa using hMH_ne)
    simp only [hMH_ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hpair
    set step : ℚ := (wgMax - wgMin) / (M_H : ℚ)
    let pts : ℕ → ℝ := fun p =>
      if p = M_H then (wgMax : ℝ) else ((wgMin + (p : ℚ) * step : ℚ) : ℝ)
    have hpts0 : pts 0 = (wgMin : ℝ) := by simp [pts, Nat.ne_of_lt hMH_pos]
    have hptsM : pts M_H = (wgMax : ℝ) := by simp [pts]
    rcases exists_grid_interval_local pts hMH_pos (hpts0.symm ▸ hWG_ge_min) (hptsM.symm ▸ hWG_le_max) with
      ⟨p, hp_lt, hp_lo, hp_hi⟩
    set wgLo : ℚ := wgMin + (p : ℚ) * step
    set wgHi : ℚ := if p + 1 == M_H then wgMax else wgMin + ((p + 1 : ℕ) : ℚ) * step
    have hwgLo_le : (wgLo : ℝ) ≤ WG := by
      have hp_ne : p ≠ M_H := hp_lt.ne
      simpa [pts, hp_ne, wgLo] using hp_lo
    have hwgHi_ge : WG ≤ (wgHi : ℝ) := by
      by_cases hp1 : p + 1 = M_H
      · have hbeq : (p + 1 == M_H) = true := by simp [hp1]
        simpa [pts, hp1, wgHi, hbeq] using hp_hi
      · have hbeq : (p + 1 == M_H) = false := by simp [hp1]
        simpa [pts, hp1, wgHi, hbeq] using hp_hi
    have hsub := hpair p hp_lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
    rcases hsub with ⟨hg_q, hsq_q⟩
    have hq_bound : ∑ k ∈ G, q k ≤ (qHSubcellUpperQ (quarticMetricUpperQ M) true G.card W_hi wgLo wgHi : ℝ) :=
      qHSubcellUpperQ_quartic_ge hM hu hk₀ hW_hi hwgLo_le hwgHi_ge
    have hh_sub : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (ρ : ℝ) - (wgLo : ℝ) / (W_hi : ℝ) := by
      have h1 := sum_leverageScore_projOff_subset_le q hq_pos V hvV hv_ne0 G
      have hscale : (∑ k ∈ G, (v k : ℝ) ^ 2 / q k) / (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
          WG / totalWQuartic u := by
        have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
          ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
        have hws := weightShare_smul q hMv_pos.ne' u G
        rw [← hv_eq] at hws
        simpa [WG, totalWQuartic, rppWQuartic] using hws
      rw [hscale] at h1
      have hwgLo_nn : (0 : ℝ) ≤ (wgLo : ℝ) := by
        have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hmin_le_max) (Nat.cast_nonneg M_H)
        have hmin_nn : (0 : ℚ) ≤ wgMin := le_max_left _ _
        exact_mod_cast (show (0 : ℚ) ≤ wgLo by dsimp [wgLo]; positivity)
      have hdiv_le : (wgLo : ℝ) / (W_hi : ℝ) ≤ WG / totalWQuartic u := by
        calc (wgLo : ℝ) / (W_hi : ℝ) ≤ (wgLo : ℝ) / totalWQuartic u :=
              div_le_div_of_nonneg_left hwgLo_nn hW_pos hW_hi
          _ ≤ WG / totalWQuartic u := div_le_div_of_nonneg_right hwgLo_le hW_pos.le
      exact h1.trans (by dsimp only [ρ, matroidRank]; linarith)
    have hh_bound : ∑ k ∈ G, leverageScore q hq_pos L k ≤
        ((max 0 (min ((ρ : ℚ) - wgLo / W_hi) (j : ℚ)) : ℚ) : ℝ) := by
      rw [Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact le_max_of_le_right (le_min hh_sub hsum_G_le_j)
    have hh_nn : (0 : ℝ) ≤ ((max 0 (min ((ρ : ℚ) - wgLo / W_hi) (j : ℚ)) : ℚ) : ℝ) := by
      rw [Rat.cast_max, Rat.cast_zero]; exact le_max_left _ _
    exact hcs_step G (qHSubcellUpperQ (quarticMetricUpperQ M) true G.card W_hi wgLo wgHi : ℝ)
      ((max 0 (min ((ρ : ℚ) - wgLo / W_hi) (j : ℚ)) : ℚ) : ℝ)
      (le_trans (Finset.sum_nonneg fun k _ => (hq_pos k).le) hq_bound)
      hh_nn hq_bound hh_bound (by exact_mod_cast hg_q) (by exact_mod_cast hsq_q)

/-- Compact rational certificate for a single `(j, [W_lo, W_hi])` R++ level under `Mix(.50, 1/4)` +
`Coloop λ-Shift`: stores the `(cellsA, cellsB)` `W_F`-partitions for each `1 ≤ s < j`
(index `s - 1` in `coloopRows`). -/
structure ColoopQuarticLevelCert where
  coloopRows : List (List ColoopWfCell × List ColoopWfCell)
  deriving DecidableEq, Repr

/-- Unified all-`s` (`0 ≤ s < j`) pure-rational R++ level verifier for `Mix(.50, 1/4)` +
`Coloop λ-Shift`. -/
def checkRppColoopQuarticLevelQ (n j M_H M : ℕ) (r W_lo W_hi : ℚ)
    (cert : ColoopQuarticLevelCert) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  decide (0 ≤ r ∧ 2 * r ^ 2 ≤ (1 / 2 - g) ^ 2 ∧ j - 1 ≤ cert.coloopRows.length) &&
  checkRppS0QuarticQ n j M_H M g r W_lo W_hi &&
  (List.range (j - 1)).all fun idx =>
    let s := idx + 1
    let row := cert.coloopRows.getD idx ([], [])
    checkColoopLambdaRowQ (quarticMetricUpperQ M) n j s 2 M_H g r W_lo W_hi row.1 row.2

/-- **Unified All-`s` (`0 ≤ s < j`) R++ Closure under `Mix(.50, 1/4)` + `Coloop λ-Shift`:**
From a single `decide +kernel` call to `checkRppColoopQuarticLevelQ`, proves that every
`j`-dimensional flag subspace `V` (`1 ≤ j ≤ n - 2`) with `R ≤ r` either closes or yields a
rank-1 parallel class `C` violating the `Q_max = 2` margin bound. -/
theorem rpp_closure_of_checkRppColoopQuarticLevelQ {n j M_H M : ℕ} (hM : 0 < M)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    {r W_lo W_hi : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (r : ℝ))
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    {cert : ColoopQuarticLevelCert}
    (hchk : checkRppColoopQuarticLevelQ n j M_H M r W_lo W_hi cert = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ¬ (Real.sqrt 2 * (r : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppColoopQuarticLevelQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hr0, hQ2, _⟩, hs0_chk⟩, hrows_chk⟩
  have hn1 : 1 ≤ n := by omega
  have hQ_col : Real.sqrt 2 * (r : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hsq : (Real.sqrt 2 * (r : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hcast : (2 : ℝ) * (r : ℝ) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hQ2
        push_cast at h; exact h
      exact hcast
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (r : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (r : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hs0 : coloopSet V = ∅ →
      ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
        ∑ k ∈ G, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
            leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun _ => speedWeightQuartic_pos _)
              (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
                (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ) := by
    intro hemp G hG
    have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    simpa [hg_cast] using checkRppS0QuarticQ_sound hM hv.1 k₀ hmax V hvV hV_dim hemp hW_lo hW_hi
      hs0_chk G hG
  have hrows : ∀ s : ℕ, 1 ≤ s → s < j →
      ∃ cellsA cellsB : List ColoopWfCell,
        checkColoopLambdaRowQ (quarticMetricUpperQ M) n j s 2 M_H (1 / ((n : ℚ) + 1)) r W_lo W_hi
          cellsA cellsB = true := by
    intro s hs1 hsj
    have hidx : s - 1 < j - 1 := by omega
    have hrow := hrows_chk (s - 1) hidx
    have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hs1
    rw [hs_eq] at hrow
    exact ⟨(cert.coloopRows.getD (s - 1) ([], [])).1, (cert.coloopRows.getD (s - 1) ([], [])).2, hrow⟩
  exact rpp_closure_of_coloopLambda_quartic hM hj1 hjn hprev hv k₀ hmax B_int V hV_intSpan
    hV_dim hvV hR0 hRR hQ_col hW_lo hW_hi hround hs0 hrows

end ColoopQuarticInstantiation

/-! ## §2  Exact Calculus `H_W` + `Voronoi2DPooling` + `RelationRankTierB` + Universal `cap` Interface -/

section HWVoronoiAndCaps

/-- **Theorem G (T1) under `Mix(.50, 1/4)` + 2D-Block Voronoi Rounding (`theorem_G_T1_vor2d_quartic_of_gs`):**
Direct specialization of `Voronoi2DPooling.theorem_G_T1_voronoi2d_of_gs` to the quartic speed
weight `q k = speedWeightQuartic (v k / v k₀)` (which satisfies `0 < q k ≤ 2` everywhere). -/
theorem theorem_G_T1_vor2d_quartic_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r : ℤ) (μ : ℝ),
        wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z ⟨i.1 + 1, hi⟩ m : ℝ)) -
          (r : ℝ) • wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ)) -
          (bStar ⟨i.1 + 1, hi⟩ + μ • bStar i) ∈
        Submodule.span ℝ
          ((fun l => wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z l m : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, hi⟩) +
            μ ^ 2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (S : Finset (Fin n))
    {δ : ℝ} (hgδ : 1 / ((n : ℝ) + 1) ≤ δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
              leverageScore (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
                (fun _ => speedWeightQuartic_pos _)
                (V ⊓ wOrthogonal (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
                  (fun i => (v i : ℝ))) k) ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1)) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 <
      dpVor (fun i : Fin j =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) := by
  have hM_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hq2 : ∀ k : Fin n, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ 2 := fun k =>
    speedWeightQuartic_le_qMax ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  exact theorem_G_T1_voronoi2d_of_gs hv
    (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
    (fun _ => speedWeightQuartic_pos _) hq2 z V hV bStar hb_pos horth hgs hgauss
    S hgδ hmargin hS

/-- **`Mix(.50, 1/4)` Direct-W `SectionBoundHoldsVor2D` Bridge:**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`,
`Hkz3Pooling` (`3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`), 2D-Block Voronoi prefix covering
(`tVor j ≤ dpVorPrefix t j`), and a `Mix(.50, 1/4)` `DirectW` shape bound (conditioned on
`totalWQuartic u' = totalWQuartic (fun k => v k / v k₀)`) into
`Voronoi2DPooling.SectionBoundHoldsVor2D v r m X tVor` (which feeds directly into
`checkCellRowVor2D` / 7-candidate `ρ`-swept PAV lower envelope via `log_speedProd_lt_of_checkCellRowVor2D`). -/
theorem sectionBoundHoldsVor2D_of_projected_covol_directWQuartic {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_directW D_cell twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_directW) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_directW ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      totalWQuartic u' = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
      H_directW * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalWQuartic u' * ∏ j : Fin (n - r), speedWeightQuartic (u' ⟨r + j.1, by omega⟩))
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
  let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightQuartic_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightQuartic_mono (hu_anti hij)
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
        (fun x _ => by
          change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1)
          simp)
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
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < r) q
    rw [← hsplit]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun j _ => ⟨r + j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - r, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hW_perm : totalWQuartic u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWQuartic rppWQuartic; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hW_eq_orig : totalWQuartic u = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) := by
    simpa [totalWQuartic, rppWQuartic, u_orig, q_orig, M] using hW_perm
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti hW_eq_orig
  have hq_tail_nn : 0 ≤ totalWQuartic u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWQuartic u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWQuartic u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWQuartic u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) := by
    have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (n - 1) => i.1 < m) (fun i => wNormSq q_orig (bStar i))
    rw [← hsp]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun l _ => ⟨m + l.1, by omega⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - m, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have hw_v_eq : wNormSq q_orig (fun k => (v k : ℝ)) =
      M ^ 2 * ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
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
    have hmul := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) *
        (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h1 := hmul.trans (mul_le_mul_of_nonneg_right htwoR_le hrhs_nn)
    have hsub : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l :=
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
    have ht_head_pos : 0 < ∏ i : Fin m, t i :=
      Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
    rw [le_div_iff₀ hden_pos, mul_one, hv_prod_eq]
    have hcov' : M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i) = 1 := by
      have h1 : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) *
          (wNormSq q_orig (fun k => (v k : ℝ)) * ∏ k : Fin n, q_orig k) = 1 := by
        linarith [hcov]
      rw [hprod_split, hw_v_eq] at h1; linarith
    have hmul_b := mul_le_mul_of_nonneg_left hbound (sq_nonneg M)
    have hmul_c := mul_le_mul_of_nonneg_right hmul_b ht_head_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) *
            (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        = M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin m, t i) := by ring
      _ ≤ M ^ 2 * ((X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) * (∏ i : Fin m, t i) := hmul_c
      _ = (X : ℝ) * (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i)) := by ring
      _ = (X : ℝ) := by rw [hcov', mul_one]
  exact sectionBoundHoldsVor2D_of_covol hn hmr v hv t
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tVor htVor hX_pos (by linarith) hcovol

/-- **`Mix(.50, 1/4)` Schur-W `SectionBoundHoldsVor2D` Bridge:**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`,
`FlagGeometry.det_gram_schur_bound`, `Hkz3Pooling`, 2D-Block Voronoi prefix covering, and a
`Mix(.50, 1/4)` `SchurWJensen` shape bound into `Voronoi2DPooling.SectionBoundHoldsVor2D v r m X tVor`. -/
theorem sectionBoundHoldsVor2D_of_projected_covol_schurWQuartic {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_schur D_cell twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_schur) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_schur ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_schur : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      totalWQuartic u' = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
      H_schur * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ i : Fin n, u' i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u' ⟨r + 1 + j.1, by omega⟩))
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
  let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightQuartic_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightQuartic_mono (hu_anti hij)
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => Hperm a i) := by
    rw [Fintype.linearIndependent_iff] at hh_li ⊢
    intro c hc
    refine hh_li c ?_
    ext k
    have hk := congrFun hc (σ.symm k)
    simpa [Hperm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] using hk
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have hHperm_u : ∀ a : Fin r, ∑ i : Fin n, Hperm a i * u i = 0 := fun a => by
    have h1 : ∑ i : Fin n, Hperm a i * u i = (∑ k : Fin n, (h a k : ℝ) * (v k : ℝ)) / M := by
      rw [Finset.sum_div]
      simpa [Hperm, u, u_orig, mul_div_assoc] using
        Equiv.sum_comp σ (fun k => (h a k : ℝ) * ((v k : ℝ) / M))
    rw [h1, hh_vR a, zero_div]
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
  let Qmax : ℝ := ∏ i : Fin (r + 1), q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r + 1 → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin (r + 1), q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1)
          simp)
    rw [hprod_I]; dsimp only [Qmax]
    refine Finset.prod_le_prod₀ (fun a _ => (hq_pos _).le) fun a _ => ?_
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r + 1, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
            (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))))
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hSchur := FlagGeometry.det_gram_schur_bound hn Hperm hHperm_li u (fun i => (hu_bounds i).1)
    hHperm_u q hq_pos Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < r + 1) q
    rw [← hsplit]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun j _ => ⟨r + 1 + j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - (r + 1), by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hS2_pos : 0 < ∑ i : Fin n, u i ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hu_bounds i).1) ⟨i0, Finset.mem_univ i0⟩
  have hW_perm : (∑ i : Fin n, u i ^ 2 / q i) = ∑ k : Fin n, u_orig k ^ 2 / q_orig k :=
    Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hW_eq_orig : totalWQuartic u = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) := by
    simpa [totalWQuartic, rppWQuartic, u_orig, q_orig, M] using hW_perm
  have hS2_le : (∑ i : Fin n, u i ^ 2) ≤
      (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell * ∏ l : Fin r, t_tail l := by
    have h1 : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * (∑ i : Fin n, u i ^ 2) ≤
        (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell := by
      rw [← hHperm_Qdet, ← hW_perm]
      exact hSchur.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le)
        (mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq_pos i).le) hQmax_pos.le))
    have h2 := mul_le_mul_of_nonneg_right h1 htail_pos.le
    have h3 : (∑ i : Fin n, u i ^ 2) ≤
        (((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * ∏ l : Fin r, t_tail l) *
          (∑ i : Fin n, u i ^ 2) := le_mul_of_one_le_left hS2_pos.le htail
    calc (∑ i : Fin n, u i ^ 2)
        ≤ (((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * ∏ l : Fin r, t_tail l) *
            (∑ i : Fin n, u i ^ 2) := h3
      _ = ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * (∑ i : Fin n, u i ^ 2) *
            ∏ l : Fin r, t_tail l := by ring
      _ ≤ (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell * ∏ l : Fin r, t_tail l := h2
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hH_cert := hH_schur u hu0 hu_bounds hu_anti hW_eq_orig
  have hmain :
      H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ := hH_cert
      _ ≤ ((∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell * ∏ l : Fin r, t_tail l) *
            ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ :=
          mul_le_mul_of_nonneg_right hS2_le (Finset.prod_nonneg fun j _ => (hq_pos _).le)
      _ = D_cell * ((Qmax * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩) *
            (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod]
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) := by
    have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (n - 1) => i.1 < m) (fun i => wNormSq q_orig (bStar i))
    rw [← hsp]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun l _ => ⟨m + l.1, by omega⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - m, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have hw_v_eq : wNormSq q_orig (fun k => (v k : ℝ)) =
      M ^ 2 * ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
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
    have hmul := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_schur) *
        (H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h1 := hmul.trans (mul_le_mul_of_nonneg_right htwoR_le hrhs_nn)
    have hsub : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l :=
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
    have ht_head_pos : 0 < ∏ i : Fin m, t i :=
      Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
    rw [le_div_iff₀ hden_pos, mul_one, hv_prod_eq]
    have hcov' : M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i) = 1 := by
      have h1 : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) *
          (wNormSq q_orig (fun k => (v k : ℝ)) * ∏ k : Fin n, q_orig k) = 1 := by
        linarith [hcov]
      rw [hprod_split, hw_v_eq] at h1; linarith
    have hmul_b := mul_le_mul_of_nonneg_left hbound (sq_nonneg M)
    have hmul_c := mul_le_mul_of_nonneg_right hmul_b ht_head_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) *
            (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        = M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin m, t i) := by ring
      _ ≤ M ^ 2 * ((X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) * (∏ i : Fin m, t i) := hmul_c
      _ = (X : ℝ) * (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i)) := by ring
      _ = (X : ℝ) := by rw [hcov', mul_one]
  exact sectionBoundHoldsVor2D_of_covol hn hmr v hv t
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tVor htVor hX_pos (by linarith) hcovol

/-- One-call `SectionBoundHoldsVor2D` wrapper wiring `QuarticSharpCore.direct_W_quartic_pos_of_calc`
(`λ ≥ 0`, `QuarticCalcPosCert`). -/
theorem sectionBoundHoldsVor2D_of_quarticCalcPos {n r m : ℕ}
    (hn3 : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo H_val X : ℚ} {D_cell : ℝ}
    {cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ} {cert : QuarticCalcPosCert}
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hcalc : checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkDirectWQuarticPosTail n r W_lo H_val cNum cDen R_lo_num R_lo_den
      cbNum cbDen ciNum ciDen = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  have hH_pos : (0 : ℝ) < (H_val : ℝ) := by
    unfold checkDirectWQuarticPosTail at htail
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
    exact_mod_cast htail.1.2.2.2.2.1
  exact sectionBoundHoldsVor2D_of_projected_covol_directWQuartic (by omega) hmr v hv k₀ hmax z hdet
    bStar horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z
    hX_pos hH_pos hD_nn le_rfl hX_le
    (fun u' hu0' hu' _ hWeq =>
      direct_W_quartic_pos_of_calc hn3 hr1 (by omega) hcalc htail u' hu0' hu' (hWeq ▸ hWlo))
    hdetH_le

/-- One-call `SectionBoundHoldsVor2D` wrapper wiring `QuarticSharpCore.direct_W_quartic_neg_of_calc`
(`λ < 0`, `QuarticCalcNegCert`). -/
theorem sectionBoundHoldsVor2D_of_quarticCalcNeg {n r m : ℕ}
    (hn3 : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo W_hi H_val X : ℚ} {D_cell : ℝ}
    {dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ} {cert : QuarticCalcNegCert}
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hWhi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hcalc : checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkDirectWQuarticNegTail n r W_lo W_hi H_val dNum dDen e_min_num e_min_den
      cbNum cbDen ciNum ciDen = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  have hH_pos : (0 : ℝ) < (H_val : ℝ) := by
    unfold checkDirectWQuarticNegTail at htail
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
    exact_mod_cast htail.1.1.2.2.2.2.2.1
  exact sectionBoundHoldsVor2D_of_projected_covol_directWQuartic (by omega) hmr v hv k₀ hmax z hdet
    bStar horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z
    hX_pos hH_pos hD_nn le_rfl hX_le
    (fun u' hu0' hu' _ hWeq =>
      direct_W_quartic_neg_of_calc hn3 hr1 (by omega) hcalc htail u' hu0' hu'
        (hWeq ▸ hWlo) (hWeq ▸ hWhi))
    hdetH_le

/-- One-call `SectionBoundHoldsVor2D` wrapper wiring `QuarticSharpCore.schur_W_jensen_quartic_pos_of_calc`
(`λ ≥ 0`, `QuarticCalcPosCert`). -/
theorem sectionBoundHoldsVor2D_of_schurQuarticCalcPos {n r m : ℕ}
    (hn3 : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo H_val X : ℚ} {D_cell : ℝ}
    {t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcPosCert}
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hcalc : checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkSchurWJensenQuarticPosTail n r W_lo H_val t0Num t0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  have hH_pos : (0 : ℝ) < (H_val : ℝ) := by
    unfold checkSchurWJensenQuarticPosTail at htail
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
    exact_mod_cast htail.1.2.2.2.2.1
  exact sectionBoundHoldsVor2D_of_projected_covol_schurWQuartic (by omega) hmr v hv k₀ hmax z hdet
    bStar horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z
    hX_pos hH_pos hD_nn le_rfl hX_le
    (fun u' hu0' hu' _ hWeq =>
      schur_W_jensen_quartic_pos_of_calc hn3 hr1 (by omega) hcalc htail u' hu0' hu' (hWeq ▸ hWlo))
    hdetH_le

/-- One-call `SectionBoundHoldsVor2D` wrapper wiring `QuarticSharpCore.schur_W_jensen_quartic_neg_of_calc`
(`λ < 0`, `QuarticCalcNegCert`). -/
theorem sectionBoundHoldsVor2D_of_schurQuarticCalcNeg {n r m : ℕ}
    (hn3 : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo W_hi H_val X : ℚ} {D_cell : ℝ}
    {t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcNegCert}
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hWhi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hcalc : checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkSchurWJensenQuarticNegTail n r W_lo W_hi H_val t0Num t0Den s2_lo_num s2_lo_den
      dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  have hH_pos : (0 : ℝ) < (H_val : ℝ) := by
    unfold checkSchurWJensenQuarticNegTail at htail
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
    exact_mod_cast htail.1.2.2.2.2.2.1
  exact sectionBoundHoldsVor2D_of_projected_covol_schurWQuartic (by omega) hmr v hv k₀ hmax z hdet
    bStar horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z
    hX_pos hH_pos hD_nn le_rfl hX_le
    (fun u' hu0' hu' _ hWeq =>
      schur_W_jensen_quartic_neg_of_calc hn3 hr1 (by omega) hcalc htail u' hu0' hu'
        (hWeq ▸ hWlo) (hWeq ▸ hWhi))
    hdetH_le

/-! ### Optional `RelationRankTierB` `w = 1/2` Clearance (`n = 15, 16`) & Universal `cap` Interface -/

/-- Exact `w = 1 / 2 = 1 / Q_max` Euclidean-to-quartic norm transfer: since
`0 < speedWeightQuartic (u k) ≤ 2` for every `u k ≤ 1`,
`(1 / 2) * ∑ k, (x k)^2 ≤ wNormSq (fun k => speedWeightQuartic (u k)) x`. -/
theorem half_mul_euclid_le_wNormSq_quartic {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ k, u k ≤ 1) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ k : Fin n, (x k) ^ 2 ≤
      wNormSq (fun k => speedWeightQuartic (u k)) x := by
  unfold wNormSq wInner
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hq_pos : 0 < speedWeightQuartic (u k) := speedWeightQuartic_pos (u k)
  have hq_le2 : speedWeightQuartic (u k) ≤ 2 := speedWeightQuartic_le_qMax (hu k)
  have hinv : (1 / 2 : ℝ) ≤ (speedWeightQuartic (u k))⁻¹ := by
    rw [one_div]; exact inv_anti₀ hq_pos hq_le2
  have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg (x k))
  simpa [sq, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hmul

/-- Optional `RelationRankTierB` rank-4 clearance (`n = 15`, `k = 16`):
converts `RelationRankTierB.rank4_tierB_bound_15` + a `RatLogCert` check into
`Real.log (speedProd v : ℝ) < (B : ℝ)`. -/
theorem log_speedProd_lt_of_rank4_tierB_15
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 15 → ℤ} (hh : IsGreedyOddBasis v h)
    {B : ℚ} {cert : RatLogCert}
    (hcert : checkRatLogCert 15 (1 / RankFourBounds.cTB_15QP.toRat) B cert = true) :
    Real.log (speedProd v : ℝ) < (B : ℝ) := by
  have htb := RankFourBounds.RankFourA56.rank4_tierB_bound_15 hprev hv_pos hv_inj hprim hce
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  have hlog_cert := half_mul_log_lt_of_checkRatLogCert hcert
  have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := Nat.cast_pos.mpr (speedProd_pos hv_pos)
  have hc_pos : (0 : ℝ) < (RankFourBounds.cTB_15QP.toRat : ℝ) := by
    have : (0 : ℚ) < RankFourBounds.cTB_15QP.toRat := by decide +kernel
    exact_mod_cast this
  have hsp_sq_lt : (speedProd v : ℝ) ^ 2 < ((1 / RankFourBounds.cTB_15QP.toRat : ℚ) : ℝ) ^ 15 := by
    have hpow_pos : (0 : ℝ) < (RankFourBounds.cTB_15QP.toRat : ℝ) ^ 15 := pow_pos hc_pos 15
    have h1 : (speedProd v : ℝ) ^ 2 < 1 / (RankFourBounds.cTB_15QP.toRat : ℝ) ^ 15 := (lt_div_iff₀ hpow_pos).mpr htb
    have h2 : ((1 / RankFourBounds.cTB_15QP.toRat : ℚ) : ℝ) ^ 15 = 1 / (RankFourBounds.cTB_15QP.toRat : ℝ) ^ 15 := by
      push_cast; rw [div_pow, one_pow]
    linarith
  have hlog_lt : Real.log ((speedProd v : ℝ) ^ 2) < Real.log (((1 / RankFourBounds.cTB_15QP.toRat : ℚ) : ℝ) ^ 15) :=
    Real.log_lt_log (sq_pos_of_pos hsp_pos) hsp_sq_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt hlog_cert ⊢
  linarith

/-- Optional `RelationRankTierB` rank-4 clearance (`n = 16`, `k = 17`):
converts `RelationRankTierB.rank4_tierB_bound_16` + a `RatLogCert` check into
`Real.log (speedProd v : ℝ) < (B : ℝ)`. -/
theorem log_speedProd_lt_of_rank4_tierB_16
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 16 → ℤ} (hh : IsGreedyOddBasis v h)
    {B : ℚ} {cert : RatLogCert}
    (hcert : checkRatLogCert 16 (1 / RankFourBounds.cTB_16QP.toRat) B cert = true) :
    Real.log (speedProd v : ℝ) < (B : ℝ) := by
  have htb := RankFourBounds.RankFourA56.rank4_tierB_bound_16 hprev hv_pos hv_inj hprim hce
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  have hlog_cert := half_mul_log_lt_of_checkRatLogCert hcert
  have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := Nat.cast_pos.mpr (speedProd_pos hv_pos)
  have hc_pos : (0 : ℝ) < (RankFourBounds.cTB_16QP.toRat : ℝ) := by
    have : (0 : ℚ) < RankFourBounds.cTB_16QP.toRat := by decide +kernel
    exact_mod_cast this
  have hsp_sq_lt : (speedProd v : ℝ) ^ 2 < ((1 / RankFourBounds.cTB_16QP.toRat : ℚ) : ℝ) ^ 16 := by
    have hpow_pos : (0 : ℝ) < (RankFourBounds.cTB_16QP.toRat : ℝ) ^ 16 := pow_pos hc_pos 16
    have h1 : (speedProd v : ℝ) ^ 2 < 1 / (RankFourBounds.cTB_16QP.toRat : ℝ) ^ 16 := (lt_div_iff₀ hpow_pos).mpr htb
    have h2 : ((1 / RankFourBounds.cTB_16QP.toRat : ℚ) : ℝ) ^ 16 = 1 / (RankFourBounds.cTB_16QP.toRat : ℝ) ^ 16 := by
      push_cast; rw [div_pow, one_pow]
    linarith
  have hlog_lt : Real.log ((speedProd v : ℝ) ^ 2) < Real.log (((1 / RankFourBounds.cTB_16QP.toRat : ℚ) : ℝ) ^ 16) :=
    Real.log_lt_log (sq_pos_of_pos hsp_pos) hsp_sq_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt hlog_cert ⊢
  linarith

/-- **Universal Relation-Cell Cap Soundness (`HasCapSound`):**
Parameterizes Wave D4 bridge theorems over ANY Gram-determinant cap function `cap : ℕ → ℕ → ℕ`
(whether backed by `GenumCaps.HasRelationCellCaps`, algebraic `SpecCone` caps, or pure-kernel
zero-`GenumCaps` Track-P bounds): `cap r a = 0` rules out cell `(r, a)`, while `cap r a > 0`
guarantees a saturated integral basis `b` of `span_ℝ(h)` orthogonal to `v` with
`det (gramMat b) ≤ cap r a`. -/
def HasCapSound (n : ℕ) (cap : ℕ → ℕ → ℕ) : Prop :=
  ∀ (v : Fin n → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →
    ∀ (r a : ℕ) (h : Fin r → Fin n → ℤ),
      IsGreedyOddBasis v h →
      (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a →
      cap r a ≠ 0 ∧
      ∃ (b : Fin r → Fin n → ℤ),
        LinearIndependent ℝ (fun k => vecR (b k)) ∧
        (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
        Submodule.span ℝ (Set.range fun k => vecR (b k)) =
          Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
        (gramMat (fun k => vecR (b k))).det ≤ (cap r a : ℝ)

/-- Convert any `GenumCaps.HasRelationCellCaps n caps` (with a fallback upper bound `fallback r a`
on cells not listed in `caps`) into `HasCapSound n`. -/
def capFromList (caps : List CellCapEntry) (fallback : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  (cellMaxg? caps r a).getD (fallback r a)

theorem hasCapSound_of_hasRelationCellCaps {n : ℕ} {caps : List CellCapEntry}
    {fallback : ℕ → ℕ → ℕ}
    (hcaps : HasRelationCellCaps n caps) (hfb : HasCapSound n fallback) :
    HasCapSound n (capFromList caps fallback) := by
  intro v hv_pos hv_inj hce r a h hh hsupp
  unfold capFromList
  cases hopt : cellMaxg? caps r a with
  | none =>
    simpa using hfb v hv_pos hv_inj hce r a h hh hsupp
  | some m =>
    have hmem : ⟨r, a, m⟩ ∈ caps := mem_of_cellMaxg?_eq_some hopt
    simpa using hcaps v hv_pos hv_inj hce ⟨r, a, m⟩ hmem h hh hsupp

/-- Pointwise minimum combinator: if both `cap₁` and `cap₂` are sound, `fun r a => min (cap₁ r a) (cap₂ r a)`
is sound. -/
theorem hasCapSound_min {n : ℕ} {cap₁ cap₂ : ℕ → ℕ → ℕ}
    (h1 : HasCapSound n cap₁) (h2 : HasCapSound n cap₂) :
    HasCapSound n (fun r a => min (cap₁ r a) (cap₂ r a)) := by
  intro v hv_pos hv_inj hce r a h hh hsupp
  dsimp only
  by_cases hle : cap₁ r a ≤ cap₂ r a
  · rw [min_eq_left hle]; exact h1 v hv_pos hv_inj hce r a h hh hsupp
  · rw [min_eq_right (Nat.le_of_not_le hle)]; exact h2 v hv_pos hv_inj hce r a h hh hsupp

end HWVoronoiAndCaps

/-! ## §3  Stage-2 Closure (`Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-Coupled `th2` + PDD) -/

section Stage2LagrangeClosure

/-- **Exact Quartic Parallel-Class Covolume Inequality (`parallel_class_prod_le_of_rank_one_quartic`):**
Adapts `FlagDispatch.parallel_class_prod_le_of_rank_one` to `QuarticSharpCore.speedWeightQuartic`
AND preserves the exact basis-column reciprocal weight product `∏ k ∈ J, (q k)⁻¹` (no naive `2^(-j)`
weakening!), ready to feed directly into `QuarticSharpCore.classWeightShareQuartic_le_th2_W`! -/
theorem parallel_class_prod_le_of_rank_one_quartic {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (C : Finset (Fin n)) (hC_ne : C.Nonempty)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1) :
    let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun s => speedWeightQuartic (u s)
    let d_div : ℕ := C.gcd v
    0 < d_div ∧
    ∃ J : Finset (Fin n), J.card = j ∧ Disjoint J C ∧
      (∏ k ∈ J, (q k)⁻¹) * (classWeightShareQuartic u C / (d_div : ℝ) ^ 2) ≤
        ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := by
  classical
  intro u q d_div
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv s)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax s)⟩
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos (u s)
  let BZ : Matrix (Fin (j + 1)) (Fin n) ℤ := Matrix.of fun r s =>
    if hr : r.1 = 0 then (v s : ℤ) else z ⟨r.1 - 1, by have := r.isLt; omega⟩ s
  let B : Matrix (Fin (j + 1)) (Fin n) ℝ := Matrix.of fun r s => (BZ r s : ℝ)
  set V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
    (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
  have hB_row_mem : ∀ r : Fin (j + 1), (fun s => B r s) ∈ V := by
    intro r
    refine Submodule.subset_span ?_
    by_cases hr : r.1 = 0
    · left; ext s; simp only [B, BZ, Matrix.of_apply, hr, ↓reduceDIte, Int.cast_natCast]
    · right; exact ⟨⟨r.1 - 1, by have := r.isLt; omega⟩, by ext s; simp only [B, BZ, Matrix.of_apply, hr, ↓reduceDIte]⟩
  have hB_row_li : LinearIndependent ℝ (fun r : Fin (j + 1) => fun s : Fin n => B r s) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w_u : Fin n → ℝ := fun r => if hr : r.1 < j + 1 then c ⟨r.1, hr⟩ else 0
    have hw_vec : w_u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      rw [← hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          w_u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot := (Finset.mem_filter.mp hr).2
          simp only [w_u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [w_u, borderedBasis, Matrix.of_apply, B, BZ, hr0, Nat.succ_pos, ↓reduceDIte, Int.cast_natCast]
          · simp only [w_u, hlt, borderedBasis, Matrix.of_apply, B, BZ, hr0, ↓reduceDIte])
    have hw0 : w_u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨w_u, hne, hw_vec⟩
      rw [hdet0, abs_zero] at hdet
      norm_num at hdet
    intro r
    have hr := congrFun hw0 ⟨r.1, by omega⟩
    simpa only [w_u, Pi.zero_apply, r.isLt, ↓reduceDIte] using hr
  rcases hC_ne with ⟨i₀, hi₀⟩
  have hcol_span_top : Submodule.span ℝ (Set.range fun s : Fin n => fun r : Fin (j + 1) => B r s) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrg : Submodule.span ℝ (Set.range fun s : Fin n => fun r : Fin (j + 1) => B r s) =
        LinearMap.range B.mulVecLin := by
      ext y
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
      · rintro ⟨x, rfl⟩; exact ⟨x, by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
    have hrow_rg : Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun s : Fin n => B r s) =
        LinearMap.range Bᵀ.mulVecLin := by
      ext x
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, by ext s; simp [Matrix.vecMul, dotProduct]⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, by ext s; simp [Matrix.vecMul, dotProduct]⟩
    rw [hrg, Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
      ← hrow_rg, finrank_span_eq_card hB_row_li, Module.finrank_pi, Fintype.card_fin]
  have hcol_i0_ne : (fun r : Fin (j + 1) => B r i₀) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, Nat.succ_pos j⟩
    simp only [B, BZ, Matrix.of_apply, ↓reduceDIte, Int.cast_natCast, Pi.zero_apply] at this
    exact (hv i₀).ne' (Nat.cast_eq_zero.mp this)
  have hex_basis : ∃ I₀ : Finset (Fin n), i₀ ∈ I₀ ∧ I₀.card = j + 1 ∧
      LinearIndependent ℝ (fun s : I₀ => fun r : Fin (j + 1) => B r s.1) := by
    have hli0 : LinearIndepOn ℝ (fun s : Fin n => fun r : Fin (j + 1) => B r s) ({i₀} : Set (Fin n)) := by
      rw [LinearIndepOn, Fintype.linearIndependent_iff]
      intro c hc s
      have hs : s = ⟨i₀, Set.mem_singleton i₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp s.2)
      subst hs
      have h1 : c ⟨i₀, Set.mem_singleton i₀⟩ • (fun r : Fin (j + 1) => B r i₀) = 0 := by
        simpa using hc
      exact (smul_eq_zero.mp h1).resolve_right hcol_i0_ne
    obtain ⟨S_set, _, hi0_S, hS_span, hS_li⟩ :=
      exists_linearIndepOn_extension hli0 (Set.subset_univ ({i₀} : Set (Fin n)))
    let I₀ : Finset (Fin n) := S_set.toFinset
    have hI0_eq : (I₀ : Set (Fin n)) = S_set := Set.coe_toFinset S_set
    have hI0_li : LinearIndependent ℝ (fun s : I₀ => fun r : Fin (j + 1) => B r s.1) :=
      hS_li.comp (fun s : I₀ => (⟨s.1, hI0_eq ▸ s.2⟩ : S_set))
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
    have hI0_top : Submodule.span ℝ (Set.range fun s : I₀ => fun r : Fin (j + 1) => B r s.1) = ⊤ := by
      apply eq_top_iff.mpr
      have hrange : Set.range (fun s : I₀ => fun r : Fin (j + 1) => B r s.1) =
          (fun s : Fin n => fun r : Fin (j + 1) => B r s) '' S_set := by
        ext y; simp [I₀]
      rw [hrange, ← hcol_span_top, Submodule.span_le, ← Set.image_univ]
      exact hS_span
    have hI0_card : I₀.card = j + 1 := by
      have hdim := finrank_span_eq_card hI0_li
      rw [hI0_top, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hdim
      exact hdim.symm
    exact ⟨I₀, Set.mem_toFinset.mpr (hi0_S (Set.mem_singleton i₀)), hI0_card, hI0_li⟩
  obtain ⟨I₀, hi₀_I0, hI0_card, hI0_li⟩ := hex_basis
  let J : Finset (Fin n) := I₀.erase i₀
  have hJ_card : J.card = j := by rw [Finset.card_erase_of_mem hi₀_I0, hI0_card]; omega
  have hprop_B : ∀ (r : Fin (j + 1)) (i : Fin n), i ∈ C →
      B r i = ((v i : ℝ) / (v i₀ : ℝ)) * B r i₀ := by
    intro r i hi
    have h1 := eq_smul_on_of_matroidRank_one hC_rk
      (Submodule.subset_span (Or.inl rfl) : (fun s => (v s : ℝ)) ∈ V) hi₀
      (Nat.cast_ne_zero.mpr (hv i₀).ne') (hB_row_mem r) i hi
    linarith [show (B r i₀ / (v i₀ : ℝ)) * (v i : ℝ) = ((v i : ℝ) / (v i₀ : ℝ)) * B r i₀ by ring]
  have hJ_disj_C : Disjoint J C := by
    rw [Finset.disjoint_left]
    intro i hiJ hiC
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hiJ).1
    have hi_I0 : i ∈ I₀ := (Finset.mem_erase.mp hiJ).2
    let f : I₀ → ℝ := fun s =>
      if s.1 = i then 1 else if s.1 = i₀ then -((v i : ℝ) / (v i₀ : ℝ)) else 0
    have hf0 : ∑ s : I₀, f s • (fun r : Fin (j + 1) => B r s.1) = 0 := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi_I0⟩ : I₀)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨fun h => hi_ne.symm (congrArg Subtype.val h), Finset.mem_univ (⟨i₀, hi₀_I0⟩ : I₀)⟩)]
      have hrest : ∑ s ∈ (Finset.univ.erase (⟨i, hi_I0⟩ : I₀)).erase ⟨i₀, hi₀_I0⟩, f s * B r s.1 = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have h1 : s.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hs).1 (Subtype.ext h)
          have h2 : s.1 ≠ i := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (Subtype.ext h)
          simp [f, h1, h2]
      rw [hrest, add_zero]
      simp only [f, ↓reduceIte, hi_ne.symm]
      rw [hprop_B r i hiC]
      ring
    have h10 := Fintype.linearIndependent_iff.mp hI0_li f hf0 ⟨i, hi_I0⟩
    simp [f] at h10
  have hd_pos : 0 < d_div := by
    have hne : d_div ≠ 0 := by
      intro h0
      have hdvd : 0 ∣ v i₀ := h0 ▸ Finset.gcd_dvd hi₀
      exact (hv i₀).ne' (zero_dvd_iff.mp hdvd)
    omega
  let m : Fin n → ℕ := fun i => v i / d_div
  have hv_eq_dm : ∀ i ∈ C, v i = d_div * m i := fun i hi =>
    (Nat.mul_div_cancel' (Finset.gcd_dvd hi)).symm
  have hm_pos : ∀ i ∈ C, 0 < m i := fun i hi => by
    have h1 := hv_eq_dm i hi
    have h2 := hv i
    rcases Nat.eq_zero_or_pos (m i) with h0 | hp
    · rw [h0, mul_zero] at h1; omega
    · exact hp
  have hm_gcd : C.gcd m = 1 := by
    have hmul_gcd : d_div * C.gcd m = C.gcd v := by
      have h1 : C.gcd (fun i => d_div * m i) = d_div * C.gcd m := by
        simpa using (Finset.gcd_mul_left (s := C) (a := d_div) (f := m))
      rw [← h1]
      exact Finset.gcd_congr rfl fun i hi => (hv_eq_dm i hi).symm
    have h1 : d_div * C.gcd m = d_div * 1 := by simpa [d_div] using hmul_gcd
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  let embJ := J.orderEmbOfFin hJ_card
  let colIdx (i : Fin n) : Fin (j + 1) → Fin n := fun c =>
    if hc : c.1 = 0 then i else embJ ⟨c.1 - 1, by have := c.isLt; omega⟩
  let MZ (i : Fin n) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ := Matrix.of fun r c => BZ r (colIdx i c)
  let MR (i : Fin n) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := Matrix.of fun r c => B r (colIdx i c)
  have hMR_det_cast : ∀ i : Fin n, (MR i).det = ((MZ i).det : ℝ) := fun i => by
    have heq : MR i = (MZ i).map (Int.cast : ℤ → ℝ) := by ext r c; simp [MR, MZ, B]
    rw [heq]; exact ((Int.castRingHom ℝ).map_det (MZ i)).symm
  have hMR_i0_ne : (MR i₀).det ≠ 0 := by
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨w, hw_ne, hw_eq⟩
    let f : I₀ → ℝ := fun s =>
      if h0 : s.1 = i₀ then w ⟨0, Nat.succ_pos j⟩
      else w ⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, Finset.mem_erase.mpr ⟨h0, s.2⟩⟩).1 + 1, by omega⟩
    have hf0 : ∑ s : I₀, f s • (fun r : Fin (j + 1) => B r s.1) = 0 := by
      ext r
      have hr := congrFun hw_eq r
      simp only [Matrix.mulVec, dotProduct, MR, Matrix.of_apply, Pi.zero_apply] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hr]
      refine Finset.sum_bij (fun s _ =>
          if h0 : s.1 = i₀ then ⟨0, Nat.succ_pos j⟩
          else ⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, Finset.mem_erase.mpr ⟨h0, s.2⟩⟩).1 + 1, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ _ s₂ _ h => by
          by_cases h1 : s₁.1 = i₀ <;> by_cases h2 : s₂.1 = i₀
          · exact Subtype.ext (h1.trans h2.symm)
          · simp [h1, h2] at h
          · simp [h1, h2] at h
          · simp only [h1, h2, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp at hv
            have heq : (J.orderIsoOfFin hJ_card).symm ⟨s₁.1, Finset.mem_erase.mpr ⟨h1, s₁.2⟩⟩ =
                (J.orderIsoOfFin hJ_card).symm ⟨s₂.1, Finset.mem_erase.mpr ⟨h2, s₂.2⟩⟩ :=
              Fin.ext (by omega)
            have hinj := (J.orderIsoOfFin hJ_card).symm.injective heq
            exact Subtype.ext (Subtype.mk.inj hinj))
        (fun c _ => by
          by_cases hc : c.1 = 0
          · refine ⟨⟨i₀, hi₀_I0⟩, Finset.mem_univ _, ?_⟩
            have hc0 : (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) = c := Fin.ext hc.symm
            simpa using hc0
          · set a : Fin j := ⟨c.1 - 1, by have := c.isLt; omega⟩
            have ha_J : embJ a ∈ J := Finset.orderEmbOfFin_mem J hJ_card a
            have ha_ne : embJ a ≠ i₀ := (Finset.mem_erase.mp ha_J).1
            have ha_I0 : embJ a ∈ I₀ := (Finset.mem_erase.mp ha_J).2
            refine ⟨⟨embJ a, ha_I0⟩, Finset.mem_univ _, ?_⟩
            simp only [ha_ne, ↓reduceDIte]
            have hsym : ((J.orderIsoOfFin hJ_card).symm ⟨embJ a, ha_J⟩).1 = a.1 :=
              congrArg Fin.val ((J.orderIsoOfFin hJ_card).symm_apply_apply a)
            exact Fin.ext (by dsimp [a] at hsym ⊢; omega))
        (fun s _ => by
          by_cases h0 : s.1 = i₀
          · simp [f, colIdx, h0, mul_comm]
          · simp only [f, colIdx, h0, ↓reduceDIte, Nat.succ_ne_zero]
            have hmem : s.1 ∈ J := Finset.mem_erase.mpr ⟨h0, s.2⟩
            have happ : embJ ⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).1 + 1 - 1,
                by have := ((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).isLt; omega⟩ = s.1 := by
              have hidx : (⟨((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).1 + 1 - 1,
                  by have := ((J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩).isLt; omega⟩ : Fin j) =
                  (J.orderIsoOfFin hJ_card).symm ⟨s.1, hmem⟩ := Fin.ext (by simp)
              rw [hidx]
              exact congrArg Subtype.val ((J.orderIsoOfFin hJ_card).apply_symm_apply ⟨s.1, hmem⟩)
            rw [happ, mul_comm])
    have hf_all0 := Fintype.linearIndependent_iff.mp hI0_li f hf0
    apply hw_ne
    ext c
    by_cases hc : c.1 = 0
    · have hc0 : c = ⟨0, Nat.succ_pos j⟩ := Fin.ext hc
      rw [hc0]; simpa [f] using hf_all0 ⟨i₀, hi₀_I0⟩
    · set a : Fin j := ⟨c.1 - 1, by have := c.isLt; omega⟩
      have ha_J : embJ a ∈ J := Finset.orderEmbOfFin_mem J hJ_card a
      have ha_ne : embJ a ≠ i₀ := (Finset.mem_erase.mp ha_J).1
      have ha_I0 : embJ a ∈ I₀ := (Finset.mem_erase.mp ha_J).2
      have h1 := hf_all0 ⟨embJ a, ha_I0⟩
      simp only [f, ha_ne, ↓reduceDIte] at h1
      have hsym : ((J.orderIsoOfFin hJ_card).symm ⟨embJ a, ha_J⟩).1 = a.1 :=
        congrArg Fin.val ((J.orderIsoOfFin hJ_card).symm_apply_apply a)
      have hc_eq : (⟨((J.orderIsoOfFin hJ_card).symm ⟨embJ a, ha_J⟩).1 + 1, by omega⟩ : Fin (j + 1)) = c :=
        Fin.ext (by dsimp [a] at hsym ⊢; omega)
      rwa [hc_eq] at h1
  have hMR_scale : ∀ i ∈ C, (MR i).det = ((m i : ℝ) / (m i₀ : ℝ)) * (MR i₀).det := by
    intro i hi
    have hratio : (v i : ℝ) / (v i₀ : ℝ) = (m i : ℝ) / (m i₀ : ℝ) := by
      rw [hv_eq_dm i hi, hv_eq_dm i₀ hi₀]
      push_cast
      have hdR : (d_div : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hdR]
    let Dcol : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
      Matrix.diagonal (fun c : Fin (j + 1) => if c.1 = 0 then (m i : ℝ) / (m i₀ : ℝ) else 1)
    have hmul : MR i = MR i₀ * Dcol := by
      ext r c
      rw [Matrix.mul_diagonal]
      by_cases hc : c.1 = 0
      · simp only [MR, Matrix.of_apply, colIdx, hc, ↓reduceDIte, ↓reduceIte]
        rw [hprop_B r i hi, hratio]; ring
      · simp only [MR, Matrix.of_apply, colIdx, hc, ↓reduceDIte, ↓reduceIte, mul_one]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [mul_comm]
  have hdet_ge_m : ∀ i ∈ C, (m i : ℝ) ^ 2 ≤ (MR i).det ^ 2 := by
    have hdiv_all : ∀ i ∈ C, (m i₀ : ℤ) ∣ (m i : ℤ) * (MZ i₀).det := by
      intro i hi
      refine ⟨(MZ i).det, ?_⟩
      have hR : ((m i : ℝ) * ((MZ i₀).det : ℝ)) = ((m i₀ : ℝ) * ((MZ i).det : ℝ)) := by
        have h1 := hMR_scale i hi
        rw [hMR_det_cast i, hMR_det_cast i₀] at h1
        have hm0 : (m i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos i₀ hi₀).ne'
        field_simp [hm0] at h1
        linarith
      exact_mod_cast hR
    have hdiv_nat : ∀ i ∈ C, m i₀ ∣ m i * (MZ i₀).det.natAbs := by
      intro i hi
      have h1 := Int.natAbs_dvd_natAbs.mpr (hdiv_all i hi)
      simpa [Int.natAbs_mul] using h1
    have hdiv_gcd : m i₀ ∣ C.gcd (fun i => m i * (MZ i₀).det.natAbs) :=
      Finset.dvd_gcd hdiv_nat
    have hgcd_pull : C.gcd (fun i => m i * (MZ i₀).det.natAbs) = C.gcd m * (MZ i₀).det.natAbs := by
      have h1 := Finset.gcd_mul_left (s := C) (a := (MZ i₀).det.natAbs) (f := m)
      simpa [mul_comm] using h1
    rw [hgcd_pull, hm_gcd, one_mul] at hdiv_gcd
    have hMZ_i0_pos : 0 < (MZ i₀).det.natAbs := by
      have hne : (MZ i₀).det ≠ 0 := by
        intro h0; rw [hMR_det_cast i₀, h0, Int.cast_zero] at hMR_i0_ne; exact hMR_i0_ne rfl
      exact Int.natAbs_pos.mpr hne
    have hge_m0 : m i₀ ≤ (MZ i₀).det.natAbs := Nat.le_of_dvd hMZ_i0_pos hdiv_gcd
    have hge_m0_R : (m i₀ : ℝ) ≤ |(MR i₀).det| := by
      rw [hMR_det_cast i₀, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hge_m0
    intro i hi
    rw [hMR_scale i hi, mul_pow, div_pow]
    have hm0_pos : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (hm_pos i₀ hi₀)
    have hsq_ge : (m i₀ : ℝ) ^ 2 ≤ (MR i₀).det ^ 2 := by
      have h1 := pow_le_pow_left₀ hm0_pos.le hge_m0_R 2
      rwa [sq_abs] at h1
    have hratio_ge : (1 : ℝ) ≤ (MR i₀).det ^ 2 / (m i₀ : ℝ) ^ 2 :=
      (one_le_div (sq_pos_of_pos hm0_pos)).mpr hsq_ge
    calc (m i : ℝ) ^ 2 = (m i : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (m i : ℝ) ^ 2 * ((MR i₀).det ^ 2 / (m i₀ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio_ge (sq_nonneg _)
      _ = (m i : ℝ) ^ 2 / (m i₀ : ℝ) ^ 2 * (MR i₀).det ^ 2 := by ring
  have hminor_sq : ∀ i ∈ C,
      ∃ (I : {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))}),
        I.1 = insert i J ∧
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 = (MR i).det ^ 2 := by
    intro i hi
    have hi_notJ : i ∉ J := Finset.disjoint_right.mp hJ_disj_C hi
    have hcard : (insert i J).card = j + 1 := by rw [Finset.card_insert_of_notMem hi_notJ, hJ_card]
    let I : {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))} :=
      ⟨insert i J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
    refine ⟨I, rfl, ?_⟩
    set embI := I.1.orderEmbOfFin hcard
    have hcol_mem : ∀ c : Fin (j + 1), colIdx i c ∈ I.1 := fun c => by
      by_cases hc : c.1 = 0
      · simp only [colIdx, I, hc, ↓reduceDIte]; exact Finset.mem_insert_self i J
      · simp only [colIdx, I, hc, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem J hJ_card _)
    have hcol_inj : Function.Injective (colIdx i) := by
      intro c₁ c₂ h
      by_cases h1 : c₁.1 = 0 <;> by_cases h2 : c₂.1 = 0
      · exact Fin.ext (h1.trans h2.symm)
      · simp only [colIdx, h1, h2, ↓reduceDIte] at h
        exact (hi_notJ (h ▸ Finset.orderEmbOfFin_mem J hJ_card _)).elim
      · simp only [colIdx, h1, h2, ↓reduceDIte] at h
        exact (hi_notJ (h.symm ▸ Finset.orderEmbOfFin_mem J hJ_card _)).elim
      · simp only [colIdx, h1, h2, ↓reduceDIte] at h
        have h' := embJ.injective h
        have hv := congrArg Fin.val h'; dsimp at hv
        exact Fin.ext (by omega)
    let f_perm : Fin (j + 1) → Fin (j + 1) :=
      fun c => (I.1.orderIsoOfFin hcard).symm ⟨colIdx i c, hcol_mem c⟩
    have hf_inj : Function.Injective f_perm := fun c₁ c₂ h =>
      hcol_inj (congrArg Subtype.val ((I.1.orderIsoOfFin hcard).symm.injective h))
    let σ : Equiv.Perm (Fin (j + 1)) := Equiv.ofBijective f_perm (Finite.injective_iff_bijective.mp hf_inj)
    have hMR_sub : MR i = (B.submatrix id embI).submatrix id σ := by
      ext r c
      simp only [MR, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      congr 1
      have h1 : embI (σ c) = colIdx i c :=
        congrArg Subtype.val ((I.1.orderIsoOfFin hcard).apply_symm_apply ⟨colIdx i c, hcol_mem c⟩)
      exact h1.symm
    rw [hMR_sub, Matrix.det_permute', mul_pow]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsign, one_mul]
  have hB_def : B = Matrix.of (fun (r : Fin (j + 1)) (s : Fin n) =>
      if hr : r.1 = 0 then (v s : ℝ) else (z ⟨r.1 - 1, by have := r.isLt; omega⟩ s : ℝ)) := by
    ext r s; by_cases hr : r.1 = 0 <;> (dsimp only [B, BZ, Matrix.of_apply]; simp [hr])
  have hgram : (B * Matrix.diagonal (fun k => (q k)⁻¹) * Bᵀ).det =
      wNormSq q (fun s => (v s : ℝ)) * ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) := by
    have h0 := det_flag_weighted_gram hn hjn q hq_pos (fun s => (v s : ℝ)) z bStar horth hgs
    dsimp only at h0
    rwa [← hB_def] at h0
  rw [det_weighted_gram_eq_cauchy_binet B (fun k => (q k)⁻¹)] at hgram
  let P := (Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))).attach
  let fI : {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))} → ℝ :=
    fun I => (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 *
      ∏ k ∈ I.1, (q k)⁻¹
  have hfI_nn : ∀ I ∈ P, 0 ≤ fI I := fun I _ =>
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => (inv_pos.mpr (hq_pos k)).le)
  let PC : Finset {x // x ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))} :=
    P.filter fun I => ∃ i ∈ C, I.1 = insert i J
  have hsum_ge_PC : ∑ I ∈ PC, fI I ≤ ∑ I ∈ P, fI I :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I hI _ => hfI_nn I hI
  have hPC_eq : ∑ I ∈ PC, fI I = ∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹ * ∏ k ∈ J, (q k)⁻¹ := by
    refine Finset.sum_bij (fun I hI => (Finset.mem_filter.mp hI).2.choose)
      (fun I hI => (Finset.mem_filter.mp hI).2.choose_spec.1)
      (fun I₁ hI₁ I₂ hI₂ h => by
        have h1 := (Finset.mem_filter.mp hI₁).2.choose_spec.2
        have h2 := (Finset.mem_filter.mp hI₂).2.choose_spec.2
        exact Subtype.ext (h1.trans (h ▸ h2.symm)))
      (fun i hi => by
        obtain ⟨I, hI_eq, _⟩ := hminor_sq i hi
        have hI_mem : I ∈ PC := Finset.mem_filter.mpr ⟨Finset.mem_attach _ I, ⟨i, hi, hI_eq⟩⟩
        refine ⟨I, hI_mem, ?_⟩
        set i' := (Finset.mem_filter.mp hI_mem).2.choose
        have hi'_spec := (Finset.mem_filter.mp hI_mem).2.choose_spec
        have hmem : i' ∈ insert i J := by rw [← hI_eq, hi'_spec.2]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hJ_mem
        · rfl
        · exact (Finset.disjoint_right.mp hJ_disj_C hi'_spec.1 hJ_mem).elim)
      (fun I hI => by
        set i := (Finset.mem_filter.mp hI).2.choose
        have hi : i ∈ C := (Finset.mem_filter.mp hI).2.choose_spec.1
        have hI_eq : I.1 = insert i J := (Finset.mem_filter.mp hI).2.choose_spec.2
        have hi_notJ : i ∉ J := Finset.disjoint_right.mp hJ_disj_C hi
        obtain ⟨I', hI'_eq, hdet_sq⟩ := hminor_sq i hi
        have hII' : I = I' := Subtype.ext (hI_eq.trans hI'_eq.symm)
        subst hII'
        dsimp only [fI]
        rw [hdet_sq, hI'_eq, Finset.prod_insert hi_notJ, mul_assoc])
  have hsum_m : ∑ i ∈ C, (m i : ℝ) ^ 2 * (q i)⁻¹ ≤
      (∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hdet_ge_m i hi) (inv_pos.mpr (hq_pos i)).le
  have hPC_ge : (∏ k ∈ J, (q k)⁻¹) * (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) ≤ ∑ I ∈ PC, fI I := by
    rw [hPC_eq]
    have hpull : ∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹ * ∏ k ∈ J, (q k)⁻¹ =
        (∏ k ∈ J, (q k)⁻¹) * ∑ i ∈ C, (MR i).det ^ 2 * (q i)⁻¹ := by
      rw [← Finset.sum_mul, mul_comm]
    rw [hpull]
    have hrew : ∑ i ∈ C, (m i : ℝ) ^ 2 / q i = ∑ i ∈ C, (m i : ℝ) ^ 2 * (q i)⁻¹ :=
      Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsum_m (Finset.prod_nonneg fun k _ => (inv_pos.mpr (hq_pos k)).le)
  have hgram_ge : (∏ k ∈ J, (q k)⁻¹) * (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) ≤
      wNormSq q (fun s => (v s : ℝ)) * ∏ l : Fin j, wNormSq q (bStar ⟨l.1, by omega⟩) :=
    hPC_ge.trans (hsum_ge_PC.trans hgram.le)
  have hwv_pos : 0 < wNormSq q (fun s => (v s : ℝ)) := by
    unfold wNormSq wInner
    refine Finset.sum_pos (fun s _ => div_pos (mul_pos (Nat.cast_pos.mpr (hv s)) (Nat.cast_pos.mpr (hv s))) (hq_pos s))
      ⟨k₀, Finset.mem_univ k₀⟩
  have hshare_eq : (∑ i ∈ C, (m i : ℝ) ^ 2 / q i) / wNormSq q (fun s => (v s : ℝ)) =
      classWeightShareQuartic u C / (d_div : ℝ) ^ 2 := by
    unfold classWeightShareQuartic totalWQuartic rppWQuartic
    have hvk0_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv k₀)
    have hdR_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd_pos
    have hnum : ∑ i ∈ C, (m i : ℝ) ^ 2 / q i =
        ((v k₀ : ℝ) ^ 2 / (d_div : ℝ) ^ 2) * ∑ i ∈ C, (u i) ^ 2 / q i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hv_i : (v i : ℝ) = (d_div : ℝ) * (m i : ℝ) := by exact_mod_cast hv_eq_dm i hi
      dsimp only [u]
      rw [hv_i]
      field_simp [hvk0_pos.ne', hdR_pos.ne', (hq_pos i).ne']
    have hden : wNormSq q (fun s => (v s : ℝ)) =
        (v k₀ : ℝ) ^ 2 * ∑ s : Fin n, (u s) ^ 2 / q s := by
      unfold wNormSq wInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [u]
      field_simp [hvk0_pos.ne', (hq_pos s).ne']
    have hden_u_pos : 0 < ∑ s : Fin n, (u s) ^ 2 / q s :=
      Finset.sum_pos (fun s _ => div_pos (sq_pos_of_pos (hu s).1) (hq_pos s)) ⟨k₀, Finset.mem_univ k₀⟩
    rw [hnum, hden]
    change (((v k₀ : ℝ) ^ 2 / (d_div : ℝ) ^ 2) * ∑ i ∈ C, u i ^ 2 / q i) /
        ((v k₀ : ℝ) ^ 2 * ∑ s : Fin n, u s ^ 2 / q s) =
        (∑ i ∈ C, u i ^ 2 / q i) / (∑ s : Fin n, u s ^ 2 / q s) / (d_div : ℝ) ^ 2
    field_simp [hvk0_pos.ne', hdR_pos.ne', hden_u_pos.ne']
  refine ⟨hd_pos, J, hJ_card, hJ_disj_C, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hgram_ge hwv_pos.le
  rw [mul_div_assoc, hshare_eq, mul_div_cancel_left₀ _ hwv_pos.ne'] at hdiv
  exact hdiv

/-- **One-Call `W`-Coupled `th2` Bound from Rank-1 Flag Subspace (`classWeightShareQuartic_le_d_sq_th2_W`):**
Combines `parallel_class_prod_le_of_rank_one_quartic` + `QuarticSharpCore.classWeightShareQuartic_le_th2_W`
to deduce `classWeightShareQuartic u C ≤ (C.gcd v : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj 1 : ℝ)`! -/
theorem classWeightShareQuartic_le_d_sq_th2_W {n j M : ℕ} (hM : 0 < M)
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (C : Finset (Fin n)) (hC_ne : C.Nonempty)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1)
    {W_hi Fj : ℚ}
    (hW_hi : totalWQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hsum_le : ∑ l : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩) ≤ (Fj : ℝ)) :
    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj 1 : ℝ) := by
  let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv s)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax s)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  obtain ⟨hd_pos, J, hJ_card, _, hcb⟩ :=
    parallel_class_prod_le_of_rank_one_quartic hn hj1 hjn v hv k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk
  have hht_nn : ∀ l : Fin j, 0 ≤ wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨l.1, by omega⟩) :=
    fun l => by
      unfold wNormSq wInner
      exact Finset.sum_nonneg fun s _ =>
        div_nonneg (mul_self_nonneg _) (speedWeightQuartic_pos (u s)).le
  have hth := classWeightShareQuartic_le_th2_W hM hj1 hu k₀ hk₀ hW_hi C J hJ_card hd_pos
    hht_nn hsum_le hcb
  unfold th2QuarticW
  simpa [div_one, mul_assoc] using hth

/-- **Covolume-to-Lagrange Master Inequality (`speedProd_sq_le_lagrange_mul_lam_pow`):**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, and
`FlagGeometry.det_gram_weighted_le` at the maximizing `r`-subset `J ⊆ Fin n` directly into the
EXACT LHS of `QuarticSharpCore.stage2_lagrange_of_split_cert`!
Produces an `r`-subset `J : Finset (Fin n)` with
`(speedProd v : ℝ) ^ 2 ≤
  ((∏ j ∈ J, q j) ^ n * (∏ i, (u i) ^ 2) / ((∏ i, q i) ^ n * W ^ n)) *
  (D_cell / ∏ i : Fin m, t i) ^ n`. -/
theorem speedProd_sq_le_lagrange_mul_lam_pow {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {D_cell : ℝ}
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
    let t : Fin m → ℝ := fun i => wNormSq q (bStar ⟨i.1, by omega⟩)
    0 < ∏ i : Fin m, t i ∧
    ∃ J : Finset (Fin n), J.card = r ∧
      (speedProd v : ℝ) ^ 2 ≤
        ((∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) /
          ((∏ i : Fin n, q i) ^ n * (totalWQuartic u) ^ n)) *
        (D_cell / ∏ i : Fin m, t i) ^ n := by
  classical
  intro u q t
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  have hq_pos : ∀ k : Fin n, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun k _ => rppWQuartic_pos (div_pos (Nat.cast_pos.mpr (hv k)) hM_pos))
      ⟨k₀, Finset.mem_univ k₀⟩
  have hpow_ne : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp fun hemp => ?_
    have hcard := congrArg Finset.card hemp
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
    exact (Nat.choose_pos (show r ≤ n by omega)).ne' hcard
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image (Finset.powersetCard r (Finset.univ : Finset (Fin n)))
      (fun I => ∏ j ∈ I, q j) hpow_ne
  have hJ_card : J.card = r := (Finset.mem_powersetCard.mp hJ_mem).2
  set QJ : ℝ := ∏ j ∈ J, q j
  have hQJ_pos : 0 < QJ := Finset.prod_pos fun j _ => hq_pos j
  let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  have hCB := FlagGeometry.det_gram_weighted_le A q (fun i => (hq_pos i).le) QJ
    (fun I hIcard => hJ_max I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩))
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q hq_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq_pos (fun k => (v k : ℝ)) z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l := Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have ht_pos : 0 < ∏ i : Fin m, t i := Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
  have hAQA_le : ((A * Matrix.diagonal q) * Aᵀ).det ≤ QJ * D_cell :=
    hCB.trans (mul_le_mul_of_nonneg_left hdetH_le hQJ_pos.le)
  have h1_le_QDt : 1 ≤ QJ * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hcov := projected_covol_sq_eq_bordered hn q hq_pos (fun k => (v k : ℝ)) z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q (bStar i)) =
      (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) := by
    have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (n - 1) => i.1 < m) (fun i => wNormSq q (bStar i))
    rw [← hsp]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun l _ => ⟨m + l.1, by omega⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - m, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have hw_v_eq : wNormSq q (fun k => (v k : ℝ)) = M ^ 2 * totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [u, q]
      have hM_ne : (v k₀ : ℝ) ≠ 0 := hM_pos.ne'
      change (v k : ℝ) * (v k : ℝ) / speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) =
        (v k₀ : ℝ) ^ 2 * (((v k : ℝ) / (v k₀ : ℝ)) ^ 2 / speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
      field_simp [hM_ne]
  have hcov' : M ^ 2 * totalWQuartic u * (∏ i : Fin n, q i) * (∏ i : Fin m, t i) *
      (∏ l : Fin r, t_tail l) = 1 := by
    have h1 : (∏ i : Fin (n - 1), wNormSq q (bStar i)) *
        (wNormSq q (fun k => (v k : ℝ)) * ∏ i : Fin n, q i) = 1 := by linarith [hcov]
    rw [hprod_split, hw_v_eq] at h1; linarith
  -- From `1 ≤ QJ * D_cell * (∏ t_tail)` and `M² * W * (∏ q) * (∏ t) * (∏ t_tail) = 1`, we get:
  -- `M² ≤ QJ * D_cell / (W * (∏ q) * (∏ t))`!
  have hM2_le : M ^ 2 ≤ (QJ / ((∏ i : Fin n, q i) * totalWQuartic u)) * (D_cell / ∏ i : Fin m, t i) := by
    have hqP_pos : 0 < ∏ i : Fin n, q i := Finset.prod_pos fun i _ => hq_pos i
    have hden_pos : 0 < ((∏ i : Fin n, q i) * totalWQuartic u) * ∏ i : Fin m, t i := by positivity
    rw [div_mul_div_comm, le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left h1_le_QDt
      (show 0 ≤ M ^ 2 * ((∏ i : Fin n, q i) * totalWQuartic u * ∏ i : Fin m, t i) by positivity)
    calc M ^ 2 * (((∏ i : Fin n, q i) * totalWQuartic u) * ∏ i : Fin m, t i)
        = M ^ 2 * ((∏ i : Fin n, q i) * totalWQuartic u * ∏ i : Fin m, t i) * 1 := by ring
      _ ≤ M ^ 2 * ((∏ i : Fin n, q i) * totalWQuartic u * ∏ i : Fin m, t i) *
            (QJ * D_cell * ∏ l : Fin r, t_tail l) := hmul
      _ = (M ^ 2 * totalWQuartic u * (∏ i : Fin n, q i) * (∏ i : Fin m, t i) *
            (∏ l : Fin r, t_tail l)) * (QJ * D_cell) := by ring
      _ = QJ * D_cell := by rw [hcov', one_mul]
  have hsp_sq : (speedProd v : ℝ) ^ 2 = (M ^ 2) ^ n * ∏ i : Fin n, (u i) ^ 2 := by
    rw [Staged.speedProd_eq_prod, Nat.cast_prod, ← Finset.prod_pow]
    have hMn : (M ^ 2) ^ n = ∏ _i : Fin n, M ^ 2 := by simp
    rw [hMn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by
      have hM_ne : (v k₀ : ℝ) ≠ 0 := hM_pos.ne'
      change (v i : ℝ) ^ 2 = (v k₀ : ℝ) ^ 2 * ((v i : ℝ) / (v k₀ : ℝ)) ^ 2
      field_simp [hM_ne]
  have hM2_pow : (M ^ 2) ^ n ≤
      ((QJ / ((∏ i : Fin n, q i) * totalWQuartic u)) * (D_cell / ∏ i : Fin m, t i)) ^ n :=
    pow_le_pow_left₀ (sq_nonneg M) hM2_le n
  refine ⟨ht_pos, J, hJ_card, ?_⟩
  rw [hsp_sq]
  have hu2_nn : 0 ≤ ∏ i : Fin n, (u i) ^ 2 := Finset.prod_nonneg fun i _ => sq_nonneg _
  calc (M ^ 2) ^ n * ∏ i : Fin n, (u i) ^ 2
      ≤ ((QJ / ((∏ i : Fin n, q i) * totalWQuartic u)) * (D_cell / ∏ i : Fin m, t i)) ^ n *
          ∏ i : Fin n, (u i) ^ 2 := mul_le_mul_of_nonneg_right hM2_pow hu2_nn
    _ = (QJ ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * (totalWQuartic u) ^ n)) *
          (D_cell / ∏ i : Fin m, t i) ^ n := by rw [mul_pow, div_pow, mul_pow]; ring

/-! ### Pure-Rational Stage-2 `Lagrange-(C, E')` Checkers (Dmax + PDD) -/

/-- Pure-rational checker verifying `checkStage2LagrangeSplitCert` across EVERY feasible
split `r_C ∈ [r - (n - k), min r k]` (`r_E = r - r_C`), given a list of per-split certificates
indexed by `r_C - (r - (n - k))`. -/
def checkStage2LagrangeSplitsQ (n k r : ℕ) (W_lo W_hi rho_hi : ℚ) (isSharp : Bool)
    (bound : ℚ) (splitCerts : List Stage2LagrangeSplitCert) : Bool :=
  let rC_min := r - (n - k)
  let rC_max := min r k
  let count := rC_max + 1 - rC_min
  decide (k ≤ n ∧ r ≤ n ∧ rC_min ≤ rC_max ∧ count ≤ splitCerts.length) &&
  (List.range count).all fun idx =>
    let r_C := rC_min + idx
    let r_E := r - r_C
    match splitCerts[idx]? with
    | none => false
    | some cert => checkStage2LagrangeSplitCert n k r_C r_E isSharp W_lo W_hi rho_hi bound cert

/-- **Soundness of `checkStage2LagrangeSplitsQ` (`stage2_lagrange_all_splits_le`):**
For ANY `r`-subset `J ⊆ Fin n` and ANY `k`-subset `C ⊆ Fin n` with `classWeightShareQuartic u C ≤ rho_hi`,
`checkStage2LagrangeSplitsQ = true` certifies the Stage-2 Lagrange bound `≤ bound`. -/
theorem stage2_lagrange_all_splits_le {n k r : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    {W_lo W_hi rho_hi bound : ℚ} {isSharp : Bool}
    {splitCerts : List Stage2LagrangeSplitCert}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ))
    (hchk : checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi isSharp bound splitCerts = true) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (bound : ℝ) := by
  unfold checkStage2LagrangeSplitsQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨hkn, hrn, hrmin_le, hlen⟩, hall⟩
  set r_C : ℕ := (J ∩ C).card
  set r_E : ℕ := (J ∩ Cᶜ).card
  have hsum_r : r_C + r_E = r := by
    have hdisj : Disjoint (J ∩ C) (J ∩ Cᶜ) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hunion : (J ∩ C) ∪ (J ∩ Cᶜ) = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hr_eq]
  have hrC_le_r : r_C ≤ r := by omega
  have hrC_le_k : r_C ≤ k := hk_eq ▸ Finset.card_le_card Finset.inter_subset_right
  have hrE_le_e : r_E ≤ n - k := by
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := J) (s₂ := Cᶜ))
    rw [Finset.card_compl, Fintype.card_fin, hk_eq] at h1
    exact h1
  have hrC_ge_min : r - (n - k) ≤ r_C := by omega
  have hrC_le_max : r_C ≤ min r k := le_min hrC_le_r hrC_le_k
  set idx : ℕ := r_C - (r - (n - k))
  have hidx_lt : idx < min r k + 1 - (r - (n - k)) := by omega
  have hstep := hall idx hidx_lt
  have hidx_len : idx < splitCerts.length := lt_of_lt_of_le hidx_lt hlen
  have hget : splitCerts[idx]? = some splitCerts[idx] := List.getElem?_eq_getElem hidx_len
  rw [hget] at hstep
  have hrC_eq : r - (n - k) + idx = r_C := by omega
  have hrE_eq : r - r_C = r_E := by omega
  rw [hrC_eq, hrE_eq] at hstep
  exact stage2_lagrange_of_split_cert hstep hu k₀ hk₀ hW_lo hW_hi C J hk_eq rfl rfl hρ_le

/-- Compact rational witness closing a Stage-2 `(k, r)` branch via Subset-GCD `Dmax` +
`W`-coupled `th2QuarticW` + `Lagrange-(C, E')` + `RatLogCert` (`checkRatLogCert 1 xU B_tgt`). -/
structure Stage2LagrangeDmaxRow where
  /-- Rational upper bound on `Lagrange-(C, E')` LHS across all `(r_C, r_E)` splits. -/
  lagBound : ℚ
  /-- Whether to activate the sharp `k₀ ∉ C` branch (`rho_hi < 1 / (2 * W_hi)`). -/
  isSharp : Bool
  /-- Per-split `Stage2LagrangeSplitCert` list for `r_C = r - (n - k) .. min r k`. -/
  splitCerts : List Stage2LagrangeSplitCert
  /-- Rational upper bound on `D_cell / ∏_{i < m} t_i` (`lamHi ≥ D_cell / ∏ t_i`). -/
  lamHi : ℚ
  /-- Rational log certificate certifying `(1 / 2) * log (lagBound * lamHi ^ n) < B_tgt`. -/
  uCert : RatLogCert
  deriving DecidableEq, Repr

/-- Pure-rational checker for a Stage-2 `Dmax` Lagrange row with `d ≤ dMax` and `W`-coupled
`th2QuarticW M j W_hi Fj 1`. -/
def checkStage2LagrangeDmaxRowQ (n k r j M dMax : ℕ) (W_lo W_hi Fj B_tgt : ℚ)
    (row : Stage2LagrangeDmaxRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj 1
  let rho_hi : ℚ := (dMax : ℚ) ^ 2 * th2
  let xU : ℚ := row.lagBound * row.lamHi ^ n
  decide (0 ≤ th2 ∧ 0 < row.lagBound ∧ 0 < row.lamHi) &&
  checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi row.isSharp row.lagBound row.splitCerts &&
  checkRatLogCert 1 xU B_tgt row.uCert

/-- **Stage-2 `Dmax` Lagrange Closure (`stage2_lagrange_dmax_closed`):**
Given `C.gcd v ≤ dMax`, `classWeightShareQuartic u C ≤ (C.gcd v)^2 * th2QuarticW M j W_hi Fj 1`,
`D_cell / ∏ t_i ≤ row.lamHi`, `B_tgt ≤ log (speedProd v)`, and `checkStage2LagrangeDmaxRowQ = true`,
derives `False`! -/
theorem stage2_lagrange_dmax_closed {n k r m j M dMax : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeDmaxRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hd_le : C.gcd v ≤ dMax)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj 1 : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeDmaxRowQ n k r j M dMax W_lo W_hi Fj B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeDmaxRowQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hth_nnQ, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  obtain ⟨ht_pos, J, hJ_card, hsp_le⟩ :=
    speedProd_sq_le_lagrange_mul_lam_pow hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z
      hdetH_le
  have hth_nn : (0 : ℝ) ≤ (th2QuarticW M j W_hi Fj 1 : ℝ) := by exact_mod_cast hth_nnQ
  have hd_sq_le : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ (dMax : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2
  have hρ_le : classWeightShareQuartic u C ≤ (((dMax : ℚ) ^ 2 * th2QuarticW M j W_hi Fj 1 : ℚ) : ℝ) := by
    push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right hd_sq_le hth_nn)
  have hlag := stage2_lagrange_all_splits_le hu k₀ hk₀ hW_lo hW_hi C J hk_eq hJ_card hρ_le hsplits
  have hlam_nn : 0 ≤ D_cell / ∏ i : Fin m, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩) :=
    div_nonneg hD_nn ht_pos.le
  have hlam_pow : (D_cell / ∏ i : Fin m, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩)) ^ n ≤
      (row.lamHi : ℝ) ^ n := pow_le_pow_left₀ hlam_nn hlam_le n
  have hsp_sq_le : (speedProd v : ℝ) ^ 2 ≤ ((row.lagBound * row.lamHi ^ n : ℚ) : ℝ) := by
    push_cast
    exact hsp_le.trans (mul_le_mul hlag hlam_pow (pow_nonneg hlam_nn n) (by exact_mod_cast hlag_pos.le))
  have hlog_cert := half_mul_log_lt_of_checkRatLogCert hcert
  have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := Nat.cast_pos.mpr (speedProd_pos hv)
  have hlog_le : Real.log ((speedProd v : ℝ) ^ 2) ≤ Real.log ((row.lagBound * row.lamHi ^ n : ℚ) : ℝ) :=
    Real.log_le_log (sq_pos_of_pos hsp_pos) hsp_sq_le
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le hlog_cert
  linarith

/-- **One-Call Stage-2 `Subset-GCD Dmax` + `W`-Coupled `th2` + `Lagrange-(C, E')` Closure (`stage2_lagrange_dmax_closed_n`):**
Wires `QuarticSharpCore.gcd_le_subsetDmax_n` (`11 ≤ n ≤ 20`) + `classWeightShareQuartic_le_d_sq_th2_W`
+ `stage2_lagrange_dmax_closed` into a single call closing any rank-1 class `C` (`C.card = k`)! -/
theorem stage2_lagrange_dmax_closed_n {n k r m j M : ℕ}
    (hM : 0 < M) (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hmr : m + r = n - 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (he_lt : n - k < (subsetDmaxTable n).length)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1)
    {W_lo W_hi Fj B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeDmaxRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hsum_le : ∑ l : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩) ≤ (Fj : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeDmaxRowQ n k r j M ((subsetDmaxTable n).getD (n - k) 1)
      W_lo W_hi Fj B_tgt row = true) :
    False := by
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hd_le : C.gcd v ≤ (subsetDmaxTable n).getD (n - k) 1 :=
    gcd_le_subsetDmax_n hn11 hn20 hprev hv.1 hprim hv.2 (n - k) he_lt C (by omega) (C.gcd v)
      (fun i hi => Finset.gcd_dvd hi)
  have hshare := classWeightShareQuartic_le_d_sq_th2_W hM (by omega) hj1 hjn v hv.1 k₀ hmax
    z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le
  exact stage2_lagrange_dmax_closed (by omega) hmr v hv.1 k₀ hmax z hdet bStar horth hgs
    h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi hd_le hshare hlam_le hlog_lb hchk

/-- Compact rational witness closing a Stage-2 `(k, r)` branch via PDD Waste (`d ≥ Gp`,
Silver Lemma 3.1 `pdd_log_speedProd`) + `W`-coupled `th2QuarticW` + `Lagrange-(C, E')` (`d < Gp`,
i.e., `d ≤ Gp - 1`) + `RatLogCert` (`checkRatLogCert 1 xU B0`). -/
structure Stage2LagrangePddRow where
  /-- Integer split threshold `Gp ≥ 2`: `d ≥ Gp` closes by PDD waste (`B0 < log(Gp^(k-1) * N_Q * pddBonus)`),
  while `d < Gp` (`d ≤ Gp - 1`) closes by `Lagrange-(C, E')` at `rho_hi = (Gp - 1)^2 * th2QuarticW`. -/
  Gp : ℕ
  /-- `log_rat_gt_of_cert_sub_lin` parameters certifying `B0 < log(Gp^(k-1) * N_Q * pddBonusList facs k)`. -/
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  /-- Rational upper bound on `Lagrange-(C, E')` LHS across all `(r_C, r_E)` splits for `d ≤ Gp - 1`. -/
  lagBound : ℚ
  /-- Whether to activate the sharp `k₀ ∉ C` branch (`rho_hi < 1 / (2 * W_hi)`). -/
  isSharp : Bool
  /-- Per-split `Stage2LagrangeSplitCert` list for `r_C = r - (n - k) .. min r k`. -/
  splitCerts : List Stage2LagrangeSplitCert
  /-- Rational upper bound on `D_cell / ∏_{i < m} t_i`. -/
  lamHi : ℚ
  /-- Rational log certificate certifying `(1 / 2) * log (lagBound * lamHi ^ n) < B_tgt`. -/
  uCert : RatLogCert
  deriving DecidableEq, Repr

/-- Pure-rational checker for a Stage-2 PDD + `Lagrange-(C, E')` row. -/
def checkStage2LagrangePddRowQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj B0 B_tgt : ℚ) (row : Stage2LagrangePddRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj 1
  let rho_hi : ℚ := ((row.Gp - 1 : ℕ) : ℚ) ^ 2 * th2
  let xU : ℚ := row.lagBound * row.lamHi ^ n
  let pddN : ℕ := row.Gp ^ (k - 1) * N_Q * pddBonusList facs k
  decide (2 ≤ k ∧ 2 ≤ row.Gp ∧ 0 < row.d_c ∧ 0 < pddN ∧ 0 ≤ th2 ∧
    0 < row.lagBound ∧ 0 < row.lamHi) &&
  decide (B0 + ((row.k_c * row.c_c : ℕ) : ℚ) / (row.d_c : ℚ) ≤ (row.m_c : ℚ)) &&
  decide (13591409143 ^ row.m_c * row.d_c ^ row.k_c <
    pddN * 5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c) &&
  checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi row.isSharp row.lagBound row.splitCerts &&
  checkRatLogCert 1 xU B_tgt row.uCert

/-- **Stage-2 PDD + `Lagrange-(C, E')` Closure (`stage2_lagrange_pdd_closed`):**
Given `log (speedProd v) < B0` (prior Stage-1 bound), `B_tgt ≤ log (speedProd v)` (prime-gate lower
bound), `D * ∏_{q ∈ Q} q ∣ speedProd v` (`checkDvdFacs D facs = true`, `∏_{q ∈ Q} q = N_Q`), and
`checkStage2LagrangePddRowQ = true`, closes BOTH `d ≥ Gp` (via Silver Lemma 3.1 `pdd_log_speedProd`)
and `d < Gp` (via `stage2_lagrange_dmax_closed` with `d ≤ Gp - 1`)! -/
theorem stage2_lagrange_pdd_closed {n k r m j M D N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj B0 B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangePddRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj 1 : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangePddRowQ n k r j M N_Q facs W_lo W_hi Fj B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangePddRowQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hk2, hGp2, hdc_pos, hpddN_pos, hth_nn, hlag_pos, hlam_pos⟩, hB0_le⟩, hpow_lt⟩,
    hsplits⟩, hcert⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hD1 : 1 ≤ D := (checkDvdFacs_sound hfacs).1
    have hd1 : 1 ≤ C.gcd v := by omega
    have hbonus_eq : pddBonusProd D C.card = pddBonusList facs k := by
      rw [hk_eq]; exact pddBonusProd_eq_of_facs hfacs k
    have hpdd_log := pdd_log_speedProd v hv D hD1 Q hQ hdvd (C.gcd v) hd1 C
      (fun i hi => Finset.gcd_dvd hi) (by omega)
    rw [hNQ, hbonus_eq, hk_eq] at hpdd_log
    have hlog_pddN : (B0 : ℝ) < Real.log ((row.Gp ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) := by
      have h1 := log_rat_gt_of_cert_sub_lin row.m_c row.k_c row.c_c row.d_c
        (row.Gp ^ (k - 1) * N_Q * pddBonusList facs k) 1 B0 hdc_pos hpddN_pos one_pos
        hB0_le (by simpa using hpow_lt)
      simpa using h1
    have hGp_pos : (0 : ℝ) < (row.Gp : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNB_pos : (0 : ℕ) < N_Q * pddBonusList facs k := by
      rcases Nat.eq_zero_or_pos (N_Q * pddBonusList facs k) with h0 | hp
      · rw [mul_assoc, h0, mul_zero] at hpddN_pos; omega
      · exact hp
    have hNB_ne : ((N_Q * pddBonusList facs k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB_pos.ne'
    have hGp_ne : ((row.Gp ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
    have hlog_split :
        Real.log ((row.Gp ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) =
        Real.log ((N_Q * pddBonusList facs k : ℕ) : ℝ) + ((k : ℝ) - 1) * Real.log (row.Gp : ℝ) := by
      have heq : row.Gp ^ (k - 1) * N_Q * pddBonusList facs k =
          (N_Q * pddBonusList facs k) * row.Gp ^ (k - 1) := by ring
      rw [heq, Nat.cast_mul, Real.log_mul hNB_ne hGp_ne, Nat.cast_pow, Real.log_pow,
        Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    have hlog_mono : ((k : ℝ) - 1) * Real.log (row.Gp : ℝ) ≤
        ((k : ℝ) - 1) * Real.log ((C.gcd v : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hGp_pos (by exact_mod_cast hge))
        (by have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith)
    linarith
  · have hd_le : C.gcd v ≤ row.Gp - 1 := by omega
    have hrow_chk : checkStage2LagrangeDmaxRowQ n k r j M (row.Gp - 1) W_lo W_hi Fj B_tgt
        ⟨row.lagBound, row.isSharp, row.splitCerts, row.lamHi, row.uCert⟩ = true := by
      unfold checkStage2LagrangeDmaxRowQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hth_nn, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
    exact stage2_lagrange_dmax_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi hd_le hshare hlam_le hlog_lb hrow_chk

end Stage2LagrangeClosure

/-! ## §4  `checkWCoverQuartic`, `log_bound_of_cert_sub`, & Flagship Endpoint Theorems -/

section FlagshipEndpoints

/-- Pure-rational check that `intervals` covers the exact `Mix(.50, 1/4)` total-weight range
`[1 / 2, (n : ℚ) / 2]` (`QuarticSharpCore.totalWQuartic_bounds`). -/
def checkWCoverQuartic (n : ℕ) (intervals : List (ℚ × ℚ)) : Bool :=
  match intervals with
  | [] => false
  | (a0, b0) :: rest =>
    decide (a0 ≤ 1 / 2 ∧ a0 ≤ b0) &&
    let rec go (cur : ℚ) : List (ℚ × ℚ) → Bool
      | [] => decide ((n : ℚ) / 2 ≤ cur)
      | (a, b) :: tl => decide (a ≤ cur ∧ a ≤ b) && go (max cur b) tl
    go b0 rest

private theorem checkWCoverQuartic_go_sound (n : ℕ) :
    ∀ (rest : List (ℚ × ℚ)) (cur : ℚ),
      checkWCoverQuartic.go n cur rest = true →
      ∀ x : ℝ, (cur : ℝ) ≤ x → x ≤ ((n : ℚ) / 2 : ℝ) →
        x ≤ (cur : ℝ) ∨ ∃ I ∈ rest, (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) := by
  intro rest
  induction rest with
  | nil =>
    intro cur hgo x _ hx_hi
    simp only [checkWCoverQuartic.go, decide_eq_true_eq] at hgo
    left
    exact hx_hi.trans (by exact_mod_cast hgo)
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    intro cur hgo x hx_lo hx_hi
    simp only [checkWCoverQuartic.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
    rcases hgo with ⟨⟨ha_cur, hab⟩, htl⟩
    by_cases hxb : x ≤ (max cur b : ℚ)
    · rw [Rat.cast_max] at hxb
      rcases le_max_iff.mp hxb with hxcur | hxb'
      · exact Or.inl hxcur
      · right
        refine ⟨(a, b), List.mem_cons_self, ?_, hxb'⟩
        exact (Rat.cast_le (K := ℝ).mpr ha_cur).trans hx_lo
    · push Not at hxb
      rcases ih (max cur b) htl x hxb.le hx_hi with hle | ⟨I, hImem, hIlo, hIhi⟩
      · exact absurd hle (not_le_of_gt hxb)
      · exact Or.inr ⟨I, List.mem_cons_of_mem (a, b) hImem, hIlo, hIhi⟩

/-- **Soundness of `checkWCoverQuartic` (`exists_mem_of_checkWCoverQuartic`):**
If `checkWCoverQuartic n intervals = true`, every `W ∈ [1/2, n/2]` lies in some `[I.1, I.2]`. -/
theorem exists_mem_of_checkWCoverQuartic {n : ℕ} {intervals : List (ℚ × ℚ)}
    (hchk : checkWCoverQuartic n intervals = true) {W : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ W) (hhi : W ≤ (n : ℝ) / 2) :
    ∃ I ∈ intervals, (I.1 : ℝ) ≤ W ∧ W ≤ (I.2 : ℝ) := by
  cases intervals with
  | nil => simp [checkWCoverQuartic] at hchk
  | cons p rest =>
    rcases p with ⟨a0, b0⟩
    simp only [checkWCoverQuartic, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨ha0, _⟩, hgo⟩
    have ha0R : (a0 : ℝ) ≤ W := by
      have : (a0 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast ha0
      push_cast at this; linarith
    by_cases hWb0 : W ≤ (b0 : ℝ)
    · exact ⟨(a0, b0), List.mem_cons_self, ha0R, hWb0⟩
    · push Not at hWb0
      have hhi' : W ≤ ((n : ℚ) / 2 : ℝ) := by push_cast; exact hhi
      rcases checkWCoverQuartic_go_sound n rest b0 hgo W hWb0.le hhi' with hle | ⟨I, hImem, hIlo, hIhi⟩
      · exact absurd hle (not_le_of_gt hWb0)
      · exact ⟨I, List.mem_cons_of_mem (a0, b0) hImem, hIlo, hIhi⟩

/-- **Prime-Product Log Lower Bound (`log_bound_of_cert_sub`):**
Clean wrapper exposing `LinearMetricW.log_rat_gt_of_cert_sub_lin` for Wave D4 emitters without
importing `StagedCells.lean`: certifies `(B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ))`. -/
theorem log_bound_of_cert_sub (m k c d Nnum Nden : ℕ) (B : ℚ)
    (hd : 0 < d) (hNnum : 0 < Nnum) (hNden : 0 < Nden)
    (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
    (hpow : 13591409143 ^ m * d ^ k * Nden < Nnum * 5000000000 ^ m * (c + d) ^ k) :
    (B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ)) :=
  log_rat_gt_of_cert_sub_lin m k c d Nnum Nden B hd hNnum hNden hB hpow

/-- Compact prime-list certificate record for `lonelyRunnerPosInt_W17Quartic_of_primeCert`. -/
structure W17QuarticPrimeCert where
  D : ℕ
  B_cert : ℚ
  primes : List ℕ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  modulus : ℕ
  deriving DecidableEq, Repr

/-- Check a `W17QuarticPrimeCert` via `LinearMetricW.checkPrimeCert`. -/
def W17QuarticPrimeCert.check (pc : W17QuarticPrimeCert) : Bool :=
  checkPrimeCert pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus

/-- **Flagship Endpoint Theorem 1 (`lonelyRunnerPosInt_W17Quartic_of_table`):**
Universal (`∀ n`), pure-kernel `LonelyRunnerPosInt n (1 / (n + 1))` closure for Wave D4
(`StagedCellsW17Quartic{12..21}.lean`), parameterized cleanly by ANY relation-cell cap function
`cap : ℕ → ℕ → ℕ` (`hcap : HasCapSound n cap`) and ANY speed-product lower bound `B_target ≤ log(∏ v)`.
Combines `checkWCoverQuartic` (`[1/2, n/2]` coverage of `totalWQuartic`), `Voronoi2DPooling.checkCellRowVor2D`
(including 7-candidate `ρ`-swept PAV lower envelopes), and staged `tVor` floor progression. -/
theorem lonelyRunnerPosInt_W17Quartic_of_table {n : ℕ} (hn : 0 < n)
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (tables : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (tables.map fun t => (t.lo, t.hi)) = true)
    (htables_ok : ∀ t ∈ tables, t.rows.all (checkCellRowVor2D n B_scen) = true)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ))
    (S_stages : WIntervalCellsLinHkz3 → ℕ)
    (F_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF_end : ∀ t c, F_stage t (S_stages t) c = LinearMetricW.listToFin c.1.m c.1.Fs)
    (hcell : HasCapSound n cap → ∀ t ∈ tables, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      IsCounterexample v → IsPrimitive v →
      (t.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),
        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧
        (∀ j : Fin c.1.m, (F_stage t 0 c j : ℝ) ≤ tVor j) ∧
        (∀ s < S_stages t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F_stage t s c j : ℝ) ≤ tVor j) →
          (∀ j : Fin c.1.m, (F_stage t (s + 1) c j : ℝ) ≤ tVor j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
     (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hI_lo, hI_hi⟩
  rcases List.mem_map.mp hI_map with ⟨t, ht_mem, rfl⟩
  have hlog_ge : (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) := hlog_lb v hv hprim
  rcases hcell hcap t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi
    hlog_ge with ⟨c, tVor, hsec, hinit, hstep⟩
  have hfinal_sat : ∀ j : Fin c.1.m, (F_stage t (S_stages t) c j : ℝ) ≤ tVor j := by
    have hind : ∀ s ≤ S_stages t, ∀ j : Fin c.1.m, (F_stage t s c j : ℝ) ≤ tVor j := by
      intro s
      induction s with
      | zero => intro _; exact hinit
      | succ s' ih =>
        intro hs
        exact hstep s' (by omega) hlog_ge (ih (by omega))
    exact hind (S_stages t) le_rfl
  rw [hF_end t c] at hfinal_sat
  have hrow_ok : checkCellRowVor2D n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables_ok t ht_mem)) c.1 c.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    log_speedProd_lt_of_checkCellRowVor2D hn v hsec hfinal_sat hrow_ok
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

/-- **Flagship Endpoint Theorem 2 (`lonelyRunnerPosInt_W17Quartic_of_primeCert`):**
Wires `W17QuarticPrimeCert.check` (`checkPrimeCert` + `log_bound_of_cert_sub`) + base divisibility
`hD` + prime divisibility `hq` directly into `lonelyRunnerPosInt_W17Quartic_of_table`, yielding a
one-call pure-kernel `LonelyRunnerPosInt n (1 / (n + 1))` endpoint for Wave D4! -/
theorem lonelyRunnerPosInt_W17Quartic_of_primeCert {n : ℕ} (hn : 0 < n)
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (tables : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert)
    (hprime : pc.check = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (tables.map fun t => (t.lo, t.hi)) = true)
    (htables_ok : ∀ t ∈ tables, t.rows.all (checkCellRowVor2D n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v)
    (S_stages : WIntervalCellsLinHkz3 → ℕ)
    (F_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF_end : ∀ t c, F_stage t (S_stages t) c = LinearMetricW.listToFin c.1.m c.1.Fs)
    (hcell : HasCapSound n cap → ∀ t ∈ tables, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      IsCounterexample v → IsPrimitive v →
      (t.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),
        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧
        (∀ j : Fin c.1.m, (F_stage t 0 c j : ℝ) ≤ tVor j) ∧
        (∀ s < S_stages t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F_stage t s c j : ℝ) ≤ tVor j) →
          (∀ j : Fin c.1.m, (F_stage t (s + 1) c j : ℝ) ≤ tVor j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  have hdiv_fn : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v := fun v hv hprim =>
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hlog_lb : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) := fun v hv hprim => by
    have hdiv := hdiv_fn v hv hprim
    have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
    have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
    have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
    have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
      Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
    linarith
  exact lonelyRunnerPosInt_W17Quartic_of_table hn cap hcap tables B_target B_scen hB_scen hcover
    htables_ok hlog_lb S_stages F_stage hF_end
    (fun hcap' t ht v k₀ hmax hv hprim hlo hhi hlb =>
      hcell hcap' t ht v k₀ hmax hv hprim hlo hhi (hdiv_fn v hv hprim) hlb)

/-- **`PrimeGate` Convenience Endpoint (`lonelyRunnerPosInt_W17Quartic_of_primeCert_noImproper`):**
Automatically discharges the `hq` prime-divisibility hypothesis of
`lonelyRunnerPosInt_W17Quartic_of_primeCert` via
`PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ` whenever `3 ≤ n`, `hprev` holds, and
no `(n, n + 1, q)`-improper tuple exists for each `q ∈ pc.primes.toFinset`. -/
theorem lonelyRunnerPosInt_W17Quartic_of_primeCert_noImproper {n : ℕ} (hn3 : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (tables : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert)
    (hprime : pc.check = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (tables.map fun t => (t.lo, t.hi)) = true)
    (htables_ok : ∀ t ∈ tables, t.rows.all (checkCellRowVor2D n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w)
    (S_stages : WIntervalCellsLinHkz3 → ℕ)
    (F_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF_end : ∀ t c, F_stage t (S_stages t) c = LinearMetricW.listToFin c.1.m c.1.Fs)
    (hcell : HasCapSound n cap → ∀ t ∈ tables, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      IsCounterexample v → IsPrimitive v →
      (t.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),
        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧
        (∀ j : Fin c.1.m, (F_stage t 0 c j : ℝ) ≤ tVor j) ∧
        (∀ s < S_stages t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F_stage t s c j : ℝ) ≤ tVor j) →
          (∀ j : Fin c.1.m, (F_stage t (s + 1) c j : ℝ) ≤ tVor j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  have hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v := fun v hv _ q hq_mem => by
    have hinj : Function.Injective v := by
      classical
      intro i j hij
      by_contra hne
      let s : Finset ℕ := Finset.univ.image v
      have hcard_lt : s.card < n := by
        have hsub : s ⊆ (Finset.univ.erase j).image v := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
          by_cases haj : a = j
          · subst haj
            exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, hij⟩
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩, rfl⟩
        calc s.card ≤ ((Finset.univ.erase j).image v).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
          _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          _ < n := Nat.sub_lt (Fin.pos j) one_pos
      have hLRC : LRC s.card := lrc_of_lonelyRunnerPosInt (hprev s.card hcard_lt)
      have hpos : ∀ a ∈ s, 0 < a := fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hv.1 k
      rcases hLRC s rfl hpos with ⟨t, ht⟩
      apply hv.2
      exact hasLR_of_exists_dist1 ⟨t, fun k => by
        have hk := ht (v k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        have hs_le : (s.card : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hcard_lt.le 1
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((s.card : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hs_le
        linarith⟩
    have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
    exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn3 hq_pos hprev_nm1
      (hnoImp q hq_mem) hinj hv.1 hv.2
  exact lonelyRunnerPosInt_W17Quartic_of_primeCert (by omega) cap hcap tables B_target B_scen pc
    hprime hB_cert hB_scen hcover htables_ok hD hq S_stages F_stage hF_end hcell

end FlagshipEndpoints

/-! ## §5  Fast Pure-Kernel `decide +kernel` Smoke Tests -/

section SmokeTests

/-- Smoke test 1: `checkColoopLambdaRowQ (quarticMetricUpperQ 16)` with real `qQuarticOfWUpQ 16`
on `n = 17, j = 6, s = 5, W ∈ [1, 3/2], r = 1/22`. -/
theorem smoke_quartic_coloopLambdaRow_ok :
    checkColoopLambdaRowQ (quarticMetricUpperQ 16) 17 6 5 2 4 (1 / 18) (1 / 22) 1 (3 / 2)
      [⟨1 / 2, 1, 1 / 2⟩, ⟨1, 3 / 2, 3 / 4⟩]
      [⟨0, 1 / 4, 0⟩, ⟨1 / 4, 1, 1 / 2⟩] = true := by
  decide +kernel

/-- Smoke test 2: `checkRppS0QuarticQ` (`s = 0` unshifted R++) on `n = 17, j = 3, W ∈ [1, 3/2], r = 1/40`. -/
theorem smoke_quartic_rppS0_ok :
    checkRppS0QuarticQ 17 3 4 16 (1 / 18) (1 / 40) 1 (3 / 2) = true := by
  decide +kernel

/-- Smoke test 3: `checkWCoverQuartic` covering `[1/2, 17/2]` for `n = 17`. -/
theorem smoke_checkWCoverQuartic_ok :
    checkWCoverQuartic 17 [(1 / 2, 2), (2, 5), (5, 17 / 2)] = true := by
  decide +kernel

/-- Smoke test 4: `checkStage2LagrangeSplitsQ` on `n = 17, k = 15, r = 1` (splits `r_C ∈ {0, 1}`)
using `QuarticSharpCore`'s exact 1-variable unimodal rational bracket certifiers. -/
def smokeSplitCert0 : Stage2LagrangeSplitCert where
  minC := ⟨16, (76 : ℚ) / 100, (77 : ℚ) / 100, 8, (1 : ℚ) / 20⟩
  moutC := ⟨16, (61 : ℚ) / 100, (62 : ℚ) / 100, 8, (1 : ℚ) / 100000⟩
  endC := ⟨10, 10, 6⟩
  minE := ⟨0, 1, 1, 1, 1⟩
  moutE := ⟨0, (88 : ℚ) / 100, (89 : ℚ) / 100, 1, 1⟩
  endE := ⟨2, 2, 1⟩

theorem smoke_checkStage2LagrangeSplitsQ_ok :
    checkStage2LagrangeSplitsQ 17 15 1 1 2 (1 / 20) false 1 [smokeSplitCert0, smokeSplitCert0] = true := by
  decide +kernel

/-- Smoke test 5: `W17QuarticPrimeCert.check` (`checkPrimeCert`) on a small prime-list threshold. -/
def smokePrimeCert : W17QuarticPrimeCert where
  D := 6
  B_cert := 4
  primes := [5, 7]
  m_c := 5
  k_c := 1
  c_c := 1
  d_c := 1
  modulus := 210

theorem smoke_W17QuarticPrimeCert_ok : smokePrimeCert.check = true := by
  decide +kernel

/-- Smoke test 6: `Voronoi2DPooling.checkCellRowVor2D` on a 2-level cell row with DP Voronoi pooling. -/
def smokeCellRowVor2D : CellRowHkz3 where
  r := 1
  m := 2
  dCell := 1
  X := 100
  Fs := [1, 2]
  FsNat := [100000000, 200000000]
  PsNat := [100000000, 10000000000000000]
  B' := 20
  cert := ⟨40, 1, 0⟩

theorem smoke_checkCellRowVor2D_ok :
    checkCellRowVor2D 5 20 smokeCellRowVor2D = true := by
  decide +kernel

end SmokeTests

end LonelyRunner.QuarticColoopBridge

