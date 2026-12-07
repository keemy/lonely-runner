module

public import Mathlib
public import LonelyRunner.Sieve.StagedClosure
public import LonelyRunner.Sieve.TorusRppClosure
public import LonelyRunner.Sieve.FlagGeometry
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.RelationRankTierB
public import LonelyRunner.Sieve.GcdShiftGen
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.PddWaste
public import LonelyRunner.Sieve.RppWSlice
public import LonelyRunner.Sieve.BudgetTablesWLow
public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.SchurShapeWCertsLow
public import LonelyRunner.Sieve.RelationCapsLow
public import LonelyRunner.Sieve.StagedCellsLow

@[expose] public section

/-!
# W-Sliced Staged Cell Certificates & PDD-Sharp PD Verification (`k = 7..15`, `n = 6..14`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Generated deterministically from `scripts/staged_cells_w_low_data.json` by
`scripts/emit_staged_cells_w_low_lean.py`.

Contains purely kernel-checked (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.StagedCellsWLow

open scoped BigOperators Matrix
open LonelyRunner.Staged
open LonelyRunner.TorusRpp
open LonelyRunner.StagedCells
open LonelyRunner.PddWaste
open LonelyRunner.SchurShapeW

set_option exponentiation.threshold 8192

/-! ## §1  Local W-Interval Table & PDD Witness Infrastructure -/

section Infra

/-- Tagged `W`-interval cell table `[lo, hi]`. -/
structure WIntervalCells where
  lo : ℚ
  hi : ℚ
  rows : List CellRow
  deriving DecidableEq, Repr

/-- Witness for `PddWaste.heavy_class_closed_PD_pdd_of_cell_table` on failing class `(j, k)` with shift `a`. -/
structure PddWitness where
  j : ℕ
  k : ℕ
  a : ℕ
  Gp : ℚ
  uCert : RatLogCert
  mPd : ℕ
  kPd : ℕ
  cPd : ℕ
  dPd : ℕ
  deriving DecidableEq, Repr

/-- Row checker wrapping `PddWaste.checkPDWitnessCellSharpPdd`. -/
def checkPddWitnessRow (n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitness) : Bool :=
  PddWaste.checkPDWitnessCellSharpPdd n B0 Mn lamList N_Q facs
    w.j w.k w.a w.Gp w.uCert w.mPd w.kPd w.cPd w.dPd

/-- General-shift (`σ = a / Q`) `DmaxWitness` row checker. -/
def checkDmaxWitnessCellRowQ (Q_den n : ℕ) (tab : List ℕ) (Mn B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
  decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
    w.F = Staged.flagFdeltaQ Q_den n w.j w.a ∧ w.etaSq = 1) &&
  GcdShiftGen.checkDmaxWitnessCellSharp n w.j w.k w.Dmax Mn w.F w.etaSq B_tgt lamList w.uCert

/-- General-shift (`σ = a / Q`) row checker wrapping `PddWaste.checkPDWitnessCellSharpPddQ`. -/
def checkPddWitnessRowQ (Q_den n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitness) : Bool :=
  PddWaste.checkPDWitnessCellSharpPddQ Q_den n B0 Mn lamList N_Q facs
    w.j w.k w.a w.Gp w.uCert w.mPd w.kPd w.cPd w.dPd

/-- Cell-coupled general-shift PDD-sharp `PD` closure wrapper connecting verified `CellRow` + `PddWitness` tables
directly into `PddWaste.heavy_class_closed_PD_pdd_of_cell_tableQ`. -/
theorem heavy_class_closed_Pdd_of_cell_rowQ {Q_den n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    {row : CellRow} (hmr : row.m + row.r = n - 1)
    (h : Fin row.r → (Fin n → ℤ))
    (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {cells : List CellRow} {B_cell : ℚ}
    (hrows_ok : cells.all (checkCellRow n B_cell) = true)
    (hrow : row ∈ cells)
    (hlam_ok : checkCellLambda lamList cells = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    {w : PddWitness}
    (hw : checkPddWitnessRowQ Q_den n B0 Mn lamList N_Q facs w = true)
    (C : Finset (Fin n)) (hk_eq : C.card = w.k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (Staged.flagFdeltaQ Q_den n w.j w.a : ℝ))
    (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin w.j, t_sub i) :
    False := by
  have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
    checkPool_of_checkCellRow_all hrows_ok hrow
  rcases hcell with ⟨hdet, horth, hgs, ht_kz, hsat, hh_li, hh_v, hh_z, hD_pos, hD_zero, hD_le⟩
  rcases mem_lamList_of_checkCellLambda hlam_ok hrow with ⟨_, _, _, lam, hlam_mem, hlam_le⟩
  exact PddWaste.heavy_class_closed_PD_pdd_of_cell_tableQ v hv k₀ hmax z hdet bStar horth hgs
    hmr ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
    h hh_li hh_v hh_z hD_pos hD_zero hD_le hD hQ hNQ hfacs hdvd
    hlam_mem hlam_le hMn_bound hw C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub
    (by simpa using hprod_sub)

/-- Cell-coupled PDD-sharp `PD` closure wrapper connecting verified `CellRow` + `PddWitness` tables
directly into `PddWaste.heavy_class_closed_PD_pdd_of_cell_table`. -/
theorem heavy_class_closed_Pdd_of_cell_row {n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    {row : CellRow} (hmr : row.m + row.r = n - 1)
    (h : Fin row.r → (Fin n → ℤ))
    (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
    {D N_Q : ℕ} {Q : Finset ℕ} {facs : List (ℕ × ℕ)}
    (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
    (hfacs : PddWaste.checkDvdFacs D facs = true)
    (hdvd : D * N_Q ∣ speedProd v)
    {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {cells : List CellRow} {B_cell : ℚ}
    (hrows_ok : cells.all (checkCellRow n B_cell) = true)
    (hrow : row ∈ cells)
    (hlam_ok : checkCellLambda lamList cells = true)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    {w : PddWitness}
    (hw : checkPddWitnessRow n B0 Mn lamList N_Q facs w = true)
    (C : Finset (Fin n)) (hk_eq : C.card = w.k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
    (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin w.j, t_sub i) :
    False := by
  have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
    checkPool_of_checkCellRow_all hrows_ok hrow
  rcases hcell with ⟨hdet, horth, hgs, ht_kz, hsat, hh_li, hh_v, hh_z, hD_pos, hD_zero, hD_le⟩
  rcases mem_lamList_of_checkCellLambda hlam_ok hrow with ⟨_, _, _, lam, hlam_mem, hlam_le⟩
  exact PddWaste.heavy_class_closed_PD_pdd_of_cell_table v hv k₀ hmax z hdet bStar horth hgs
    hmr ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
    h hh_li hh_v hh_z hD_pos hD_zero hD_le hD hQ hNQ hfacs hdvd
    hlam_mem hlam_le hMn_bound hw C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub
    (by simpa using hprod_sub)

/-- Two-stage `W`-sliced `LonelyRunnerPosInt` deduction from a verified Stage-1 `CellRow` table
and a covering list of verified Stage-2 `WIntervalCells` tables. -/
theorem lonelyRunnerPosInt_of_w_sliced_tables {n S₁ : ℕ}
    (hn : 0 < n)
    (cells₁ : List StagedCellsLow.CellRow)
    (tables₂ : List WIntervalCells)
    (B_PB B_target B_scen : ℚ)
    (D : ℕ) (B_cert : ℚ) (primes : List ℕ) (m_c k_c c_c d_c N_c : ℕ)
    (hp : checkPrimeCert D B_cert primes m_c k_c c_c d_c N_c = true)
    (hB_tgt : B_target ≤ B_cert)
    (hscen_le : B_scen ≤ B_target)
    (hfinal₁ : cells₁.all (StagedCellsLow.checkCellRow n B_PB) = true)
    (hcover₂ : checkWCover n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (hfinal₂ : ∀ t ∈ tables₂, t.rows.all (checkCellRow n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ cells₁ }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ cells₁ }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hW_bounds : (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
    have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
      div_nonneg (sq_nonneg _) (Staged.speedWeight_pos (hu_bounds i).1 (hu_bounds i).2).le
    have hk0_eq : u k₀ ^ 2 / Staged.speedWeight (u k₀) = 1 / 2 := by
      have huk0 : u k₀ = 1 := div_self hM_pos.ne'
      rw [huk0]; unfold Staged.speedWeight; norm_num
    refine ⟨?_, ?_⟩
    · rw [← hk0_eq]
      exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ k₀)
    · calc totalW u
          ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
            Finset.sum_le_sum fun i _ =>
              Staged.sq_div_speedWeight_le_half (hu_bounds i).1.le (hu_bounds i).2
        _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rcases exists_mem_of_checkWCover hcover₂ hW_bounds.1 hW_bounds.2 with ⟨I, hI_mem, hI_lo, hI_hi⟩
  rcases List.mem_map.mp hI_mem with ⟨t, ht_mem, rfl⟩
  rcases checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c N_c hp with ⟨_, hP, hProd, hgt⟩
  have hD_prod : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v := by
    have hdp := mul_prod_dvd_of_dvd_coprime hP
      (by simpa [Staged.speedProd_eq_prod] using hD v hv hprim)
      (fun q hqP => by simpa [Staged.speedProd_eq_prod] using hq v hv hprim q hqP)
    simpa [Staged.speedProd_eq_prod] using hdp
  have hfin₁ := StagedCellsLow.forall_checkCellFinal_of_all hfinal₁
  have hfin₂ := forall_checkCellFinal_of_all (hfinal₂ t ht_mem)
  have hPB_lt : Real.log (speedProd v : ℝ) < (B_PB : ℝ) := by
    have hlogp : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior := by
      simpa [Staged.cast_speedProd_eq_prod] using hprior v hv hprim
    have hc₁ := hcell₁ v hv hprim (by simpa [Staged.cast_speedProd_eq_prod] using hlogp)
    have hlt := Staged.staged_cells_speedProd_log_prod_lt v
      (fun c : { c : StagedCellsLow.CellRow // c ∈ cells₁ } => c.1.r)
      (fun c : { c : StagedCellsLow.CellRow // c ∈ cells₁ } => c.1.m)
      (fun c : { c : StagedCellsLow.CellRow // c ∈ cells₁ } => c.1.X)
      F₁_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_PB (fun c => c.1.cert)
      (by
        rcases hc₁ with ⟨c, tSum, h1, h2, h3⟩
        exact ⟨c, tSum, h1, h2, fun s hs hb => h3 s hs (by simpa [Staged.cast_speedProd_eq_prod] using hb)⟩)
      (fun c => by rw [hF₁_end c]; exact (hfin₁ c.1 c.2).2.2)
    simpa [Staged.cast_speedProd_eq_prod, Staged.speedProd_eq_prod] using hlt
  exact staged_pd_closure_of_table t.rows B_PB B_target B_scen D B_cert primes m_c k_c c_c d_c N_c
    hp hB_tgt hscen_le (hfinal₂ t ht_mem) v hv.1 hD_prod hPB_lt
    (F₂_stage t) (hF₂_end t)
    (hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi)

end Infra

/-! ## §2  Divisor Prime-Power Factorizations (`PddWaste.checkDvdFacs`) -/

section Factorizations_6

def facsBase_6 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1), (7, 1)]
theorem checkDvdFacs_base_6 : PddWaste.checkDvdFacs 420 facsBase_6 = true := by decide +kernel

end Factorizations_6

section Factorizations_7

def facsBase_7 : List (ℕ × ℕ) := [(2, 3), (3, 1), (5, 1), (7, 1)]
theorem checkDvdFacs_base_7 : PddWaste.checkDvdFacs 840 facsBase_7 = true := by decide +kernel

end Factorizations_7

section Factorizations_8

def facsBase_8 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1)]
theorem checkDvdFacs_base_8 : PddWaste.checkDvdFacs 2520 facsBase_8 = true := by decide +kernel

end Factorizations_8

section Factorizations_9

def facsBase_9 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1)]
theorem checkDvdFacs_base_9 : PddWaste.checkDvdFacs 2520 facsBase_9 = true := by decide +kernel

end Factorizations_9

section Factorizations_10

def facsBase_10 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
theorem checkDvdFacs_base_10 : PddWaste.checkDvdFacs 27720 facsBase_10 = true := by decide +kernel

end Factorizations_10

section Factorizations_11

def facsBase_11 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
theorem checkDvdFacs_base_11 : PddWaste.checkDvdFacs 27720 facsBase_11 = true := by decide +kernel

end Factorizations_11

section Factorizations_12

def facsBase_12 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
theorem checkDvdFacs_base_12 : PddWaste.checkDvdFacs 360360 facsBase_12 = true := by decide +kernel

end Factorizations_12

section Factorizations_13

def facsBase_13 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
theorem checkDvdFacs_base_13 : PddWaste.checkDvdFacs 360360 facsBase_13 = true := by decide +kernel

end Factorizations_13

section Factorizations_14

def facsBase_14 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
theorem checkDvdFacs_base_14 : PddWaste.checkDvdFacs 360360 facsBase_14 = true := by decide +kernel

end Factorizations_14

/-! ## §3  W-Sliced Stage-2 Tables, Witnesses & `LonelyRunnerPosInt` Endpoints -/

/-! ### `n = 6` (`k = 7`) Track `P` / `baseLcm` (`D = 420`, `B_scen = 32.7021`, `B_target = 33.3721`, `1` intervals) -/

section Track_6_P_baseLcm

def B_scen_6_P_baseLcm : ℚ := (1537 : ℚ) / 47
def B_target_6_P_baseLcm : ℚ := (333721 : ℚ) / 10000
theorem B_scen_le_target_6_P_baseLcm : B_scen_6_P_baseLcm ≤ B_target_6_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_7` (`9` primes, `[11..41]`). -/
def primes_6_P_baseLcm_p_gt_7 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41
]
def NQ_6_P_baseLcm_p_gt_7 : ℕ := 1448810778701
def modulus_6_P_baseLcm_p_gt_7 : ℕ := 608500527054420

theorem primes_6_P_baseLcm_p_gt_7_prod_eq : (primes_6_P_baseLcm_p_gt_7.prod : ℕ) = NQ_6_P_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_P_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 34 1 62 100 modulus_6_P_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_p_gt_7 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 34 1 62 100 modulus_6_P_baseLcm_p_gt_7
    primes_6_P_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B43` (`7` primes, `[43..71]`). -/
def primes_6_P_baseLcm_B43 : List ℕ := [
  43, 47, 53, 59, 61, 67, 71
]
def NQ_6_P_baseLcm_B43 : ℕ := 1833822011059
def modulus_6_P_baseLcm_B43 : ℕ := 770205244644780

theorem primes_6_P_baseLcm_B43_prod_eq : (primes_6_P_baseLcm_B43.prod : ℕ) = NQ_6_P_baseLcm_B43 := by decide +kernel

theorem primes_6_P_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 34 1 62 100 modulus_6_P_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_B43 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 34 1 62 100 modulus_6_P_baseLcm_B43
    primes_6_P_baseLcm_B43_primeCert_ok).2.2.2

def cells_6_P_baseLcm_i0 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (26244 : ℚ) / 1002001, (900 : ℚ) / 14161, (1144900 : ℚ) / 6385729, (25 : ℚ) / 49], [(4 : ℚ) / 617, (4 : ℚ) / 203, (13 : ℚ) / 348, (14 : ℚ) / 121, (43 : ℚ) / 130], (1537 : ℚ) / 47, ⟨65, 18, (19 : ℚ) / 47⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/1]` (`B ≤ 32.7021`). -/
theorem cells_6_P_baseLcm_i0_ok :
            cells_6_P_baseLcm_i0.all (checkCellRow 6 B_scen_6_P_baseLcm) = true := by
          decide +kernel

def prevCells_6_P_baseLcm_i0_s1 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (26244 : ℚ) / 1002001, (900 : ℚ) / 14161, (64 : ℚ) / 441, (25 : ℚ) / 49], [(4 : ℚ) / 617, (4 : ℚ) / 203, (13 : ℚ) / 348, (19 : ℚ) / 233, (23 : ℚ) / 63], (2643 : ℚ) / 79, ⟨66, 18, (72 : ℚ) / 79⟩⟩
]

theorem prevCells_6_P_baseLcm_i0_s1_ok :
    prevCells_6_P_baseLcm_i0_s1.all (checkCellRow 6 ((2643 : ℚ) / 79)) = true := by
  decide +kernel

def lam_6_P_baseLcm_i0_s1 : List (ℕ × ℚ) := [(0, (7039020 : ℚ))]

theorem lam_6_P_baseLcm_i0_s1_ok :
    prevCells_6_P_baseLcm_i0_s1.all (checkCellLambdaRow lam_6_P_baseLcm_i0_s1) = true := by
  decide +kernel

def B_prior_6_P_baseLcm_i0_s1 : ℚ := (2643 : ℚ) / 79

def pdW_6_P_baseLcm_i0_s1 : List PddWitness := [
  ⟨4, 2, 23, (2 : ℚ), ⟨62, 18, (54 : ℚ) / 65⟩, 34, 1, 54, 100⟩
]

theorem pdW_6_P_baseLcm_i0_s1_ok :
    pdW_6_P_baseLcm_i0_s1.all (checkPddWitnessRowQ 128 6 B_prior_6_P_baseLcm_i0_s1 StagedCellsLow.sharpM_6 lam_6_P_baseLcm_i0_s1 NQ_6_P_baseLcm_p_gt_7 facsBase_6) = true := by
  decide +kernel

def tables_6_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (3 : ℚ), cells_6_P_baseLcm_i0⟩
]

theorem tables_6_P_baseLcm_cover :
    checkWCover 6 (tables_6_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_6_P_baseLcm_all_ok :
    ∀ t ∈ tables_6_P_baseLcm, t.rows.all (checkCellRow 6 B_scen_6_P_baseLcm) = true := by
  intro t ht
  simp only [tables_6_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_6_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_7`
(`D = 420`, `B_scen = 32.7021`, `B_target = 33.3721`,
`9` primes in `[11..41]`). -/
theorem lonelyRunnerPosInt_W_6_P_baseLcm_p_gt_7 {S₁ : ℕ}
    (hD : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 420 ∣ speedProd v)
    (hq : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_6_P_baseLcm_p_gt_7.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_6 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_6 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_6 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_6_P_baseLcm, ∀ v : Fin 6 → ℕ, ∀ k₀ : Fin 6, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_6 : ℝ) →
      (∀ q ∈ primes_6_P_baseLcm_p_gt_7.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_6_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 6 ((1 : ℝ) / (6 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_6 tables_6_P_baseLcm
    StagedCellsLow.strictDmaxBScen_6 B_target_6_P_baseLcm B_scen_6_P_baseLcm 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7
    34 1 62 100 modulus_6_P_baseLcm_p_gt_7 primes_6_P_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `P/baseLcm/B43`
(`D = 420`, `B_scen = 32.7021`, `B_target = 33.3721`,
`7` primes in `[43..71]`). -/
theorem lonelyRunnerPosInt_W_6_P_baseLcm_B43 {S₁ : ℕ}
    (hD : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 420 ∣ speedProd v)
    (hq : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_6_P_baseLcm_B43.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_6 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_6 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_6 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_6_P_baseLcm, ∀ v : Fin 6 → ℕ, ∀ k₀ : Fin 6, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_6 : ℝ) →
      (∀ q ∈ primes_6_P_baseLcm_B43.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_6_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 6 ((1 : ℝ) / (6 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_6 tables_6_P_baseLcm
    StagedCellsLow.strictDmaxBScen_6 B_target_6_P_baseLcm B_scen_6_P_baseLcm 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43
    34 1 62 100 modulus_6_P_baseLcm_B43 primes_6_P_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_6_P_baseLcm

/-! ### `n = 6` (`k = 7`) Track `B` / `baseLcm` (`D = 420`, `B_scen = 29.2778`, `B_target = 29.2955`, `1` intervals) -/

section Track_6_B_baseLcm

def B_scen_6_B_baseLcm : ℚ := (527 : ℚ) / 18
def B_target_6_B_baseLcm : ℚ := (58591 : ℚ) / 2000
theorem B_scen_le_target_6_B_baseLcm : B_scen_6_B_baseLcm ≤ B_target_6_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_7` (`8` primes, `[11..37]`). -/
def primes_6_B_baseLcm_p_gt_7 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37
]
def NQ_6_B_baseLcm_p_gt_7 : ℕ := 35336848261
def modulus_6_B_baseLcm_p_gt_7 : ℕ := 14841476269620

theorem primes_6_B_baseLcm_p_gt_7_prod_eq : (primes_6_B_baseLcm_p_gt_7.prod : ℕ) = NQ_6_B_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_B_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7 30 1 70 100 modulus_6_B_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_B_baseLcm_p_gt_7 :
    (B_target_6_B_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_B_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7 30 1 70 100 modulus_6_B_baseLcm_p_gt_7
    primes_6_B_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B43` (`6` primes, `[43..67]`). -/
def primes_6_B_baseLcm_B43 : List ℕ := [
  43, 47, 53, 59, 61, 67
]
def NQ_6_B_baseLcm_B43 : ℕ := 25828479029
def modulus_6_B_baseLcm_B43 : ℕ := 10847961192180

theorem primes_6_B_baseLcm_B43_prod_eq : (primes_6_B_baseLcm_B43.prod : ℕ) = NQ_6_B_baseLcm_B43 := by decide +kernel

theorem primes_6_B_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43 30 1 70 100 modulus_6_B_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_B_baseLcm_B43 :
    (B_target_6_B_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_B_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43 30 1 70 100 modulus_6_B_baseLcm_B43
    primes_6_B_baseLcm_B43_primeCert_ok).2.2.2

def cells_6_B_baseLcm_i0 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (900 : ℚ) / 14161, (58564 : ℚ) / 519841, (1249924 : ℚ) / 5564881, (25 : ℚ) / 49], [(4 : ℚ) / 617, (43 : ℚ) / 945, (114 : ℚ) / 1879, (15 : ℚ) / 134, (157 : ℚ) / 550], (527 : ℚ) / 18, ⟨58, 18, (5 : ℚ) / 9⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/1]` (`B ≤ 29.2778`). -/
theorem cells_6_B_baseLcm_i0_ok :
            cells_6_B_baseLcm_i0.all (checkCellRow 6 B_scen_6_B_baseLcm) = true := by
          decide +kernel

def prevCells_6_B_baseLcm_i0_s5 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (900 : ℚ) / 14161, (925444 : ℚ) / 8439025, (1249924 : ℚ) / 5564881, (25 : ℚ) / 49], [(4 : ℚ) / 617, (8 : ℚ) / 181, (26 : ℚ) / 441, (10 : ℚ) / 87, (157 : ℚ) / 550], (1028 : ℚ) / 35, ⟨58, 18, (26 : ℚ) / 35⟩⟩
]

theorem prevCells_6_B_baseLcm_i0_s5_ok :
    prevCells_6_B_baseLcm_i0_s5.all (checkCellRow 6 ((1028 : ℚ) / 35)) = true := by
  decide +kernel

def lam_6_B_baseLcm_i0_s5 : List (ℕ × ℚ) := [(0, (1804103 : ℚ))]

theorem lam_6_B_baseLcm_i0_s5_ok :
    prevCells_6_B_baseLcm_i0_s5.all (checkCellLambdaRow lam_6_B_baseLcm_i0_s5) = true := by
  decide +kernel

def B_prior_6_B_baseLcm_i0_s5 : ℚ := (1028 : ℚ) / 35

def pdW_6_B_baseLcm_i0_s5 : List PddWitness := [
  ⟨3, 2, 100, (1 : ℚ), ⟨55, 18, (15 : ℚ) / 23⟩, 30, 1, 62, 100⟩,
  ⟨3, 3, 100, (2 : ℚ), ⟨53, 18, (26 : ℚ) / 43⟩, 30, 1, 62, 100⟩
]

theorem pdW_6_B_baseLcm_i0_s5_ok :
    pdW_6_B_baseLcm_i0_s5.all (checkPddWitnessRowQ 128 6 B_prior_6_B_baseLcm_i0_s5 StagedCellsLow.sharpM_6 lam_6_B_baseLcm_i0_s5 NQ_6_B_baseLcm_p_gt_7 facsBase_6) = true := by
  decide +kernel

def tables_6_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (3 : ℚ), cells_6_B_baseLcm_i0⟩
]

theorem tables_6_B_baseLcm_cover :
    checkWCover 6 (tables_6_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_6_B_baseLcm_all_ok :
    ∀ t ∈ tables_6_B_baseLcm, t.rows.all (checkCellRow 6 B_scen_6_B_baseLcm) = true := by
  intro t ht
  simp only [tables_6_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_6_B_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_7`
(`D = 420`, `B_scen = 29.2778`, `B_target = 29.2955`,
`8` primes in `[11..37]`). -/
theorem lonelyRunnerPosInt_W_6_B_baseLcm_p_gt_7 {S₁ : ℕ}
    (hD : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 420 ∣ speedProd v)
    (hq : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_6_B_baseLcm_p_gt_7.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_6 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_6 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_6 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_6_B_baseLcm, ∀ v : Fin 6 → ℕ, ∀ k₀ : Fin 6, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_6 : ℝ) →
      (∀ q ∈ primes_6_B_baseLcm_p_gt_7.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_6_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 6 ((1 : ℝ) / (6 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_6 tables_6_B_baseLcm
    StagedCellsLow.B_allok_6 B_target_6_B_baseLcm B_scen_6_B_baseLcm 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7
    30 1 70 100 modulus_6_B_baseLcm_p_gt_7 primes_6_B_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_B_baseLcm
    StagedCellsLow.allokCells_ok_6 tables_6_B_baseLcm_cover tables_6_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `B/baseLcm/B43`
(`D = 420`, `B_scen = 29.2778`, `B_target = 29.2955`,
`6` primes in `[43..67]`). -/
theorem lonelyRunnerPosInt_W_6_B_baseLcm_B43 {S₁ : ℕ}
    (hD : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 420 ∣ speedProd v)
    (hq : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_6_B_baseLcm_B43.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_6 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 6 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_6 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_6 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_6_B_baseLcm, ∀ v : Fin 6 → ℕ, ∀ k₀ : Fin 6, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_6 : ℝ) →
      (∀ q ∈ primes_6_B_baseLcm_B43.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_6_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 6 ((1 : ℝ) / (6 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_6 tables_6_B_baseLcm
    StagedCellsLow.B_allok_6 B_target_6_B_baseLcm B_scen_6_B_baseLcm 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43
    30 1 70 100 modulus_6_B_baseLcm_B43 primes_6_B_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_B_baseLcm
    StagedCellsLow.allokCells_ok_6 tables_6_B_baseLcm_cover tables_6_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_6_B_baseLcm

/-! ### `n = 7` (`k = 8`) Track `P` / `baseLcm` (`D = 840`, `B_scen = 52.0016`, `B_target = 52.0018`, `4` intervals) -/

section Track_7_P_baseLcm

def B_scen_7_P_baseLcm : ℚ := (32761 : ℚ) / 630
def B_target_7_P_baseLcm : ℚ := (260009 : ℚ) / 5000
theorem B_scen_le_target_7_P_baseLcm : B_scen_7_P_baseLcm ≤ B_target_7_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_8` (`13` primes, `[13..61]`). -/
def primes_7_P_baseLcm_p_gt_8 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
]
def NQ_7_P_baseLcm_p_gt_8 : ℕ := 50774191064678342417
def modulus_7_P_baseLcm_p_gt_8 : ℕ := 42650320494329807630280

theorem primes_7_P_baseLcm_p_gt_8_prod_eq : (primes_7_P_baseLcm_p_gt_8.prod : ℕ) = NQ_7_P_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_P_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 53 16 6 100 modulus_7_P_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_p_gt_8 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 53 16 6 100 modulus_7_P_baseLcm_p_gt_8
    primes_7_P_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B47` (`11` primes, `[47..97]`). -/
def primes_7_P_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
]
def NQ_7_P_baseLcm_B47 : ℕ := 176229459935520350869
def modulus_7_P_baseLcm_B47 : ℕ := 148032746345837094729960

theorem primes_7_P_baseLcm_B47_prod_eq : (primes_7_P_baseLcm_B47.prod : ℕ) = NQ_7_P_baseLcm_B47 := by decide +kernel

theorem primes_7_P_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 53 1 99 100 modulus_7_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B47 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 53 1 99 100 modulus_7_P_baseLcm_B47
    primes_7_P_baseLcm_B47_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B59` (`11` primes, `[59..103]`). -/
def primes_7_P_baseLcm_B59 : List ℕ := [
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103
]
def NQ_7_P_baseLcm_B59 : ℕ := 735975540629955122477
def modulus_7_P_baseLcm_B59 : ℕ := 618219454129162302880680

theorem primes_7_P_baseLcm_B59_prod_eq : (primes_7_P_baseLcm_B59.prod : ℕ) = NQ_7_P_baseLcm_B59 := by decide +kernel

theorem primes_7_P_baseLcm_B59_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59 53 1 99 100 modulus_7_P_baseLcm_B59 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B59 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B59.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59 53 1 99 100 modulus_7_P_baseLcm_B59
    primes_7_P_baseLcm_B59_primeCert_ok).2.2.2

def cells_7_P_baseLcm_i0 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(46225 : ℚ) / 10471696, (124609 : ℚ) / 7203856, (212521 : ℚ) / 5071504, (77841 : ℚ) / 868624, (413449 : ℚ) / 2322576, (9 : ℚ) / 16], [(5 : ℚ) / 1133, (8 : ℚ) / 621, (14 : ℚ) / 569, (26 : ℚ) / 545, (16 : ℚ) / 181, (93 : ℚ) / 242], (3482 : ℚ) / 67, ⟨103, 18, (63 : ℚ) / 67⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/4]` (`B ≤ 51.9701`). -/
theorem cells_7_P_baseLcm_i0_ok :
            cells_7_P_baseLcm_i0.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
          decide +kernel

def cells_7_P_baseLcm_i1 : List CellRow := [
  ⟨0, 6, 1, (980 : ℚ) / 799, [(46225 : ℚ) / 10471696, (124609 : ℚ) / 7203856, (13225 : ℚ) / 318096, (310249 : ℚ) / 3489424, (103041 : ℚ) / 583696, (9 : ℚ) / 16], [(5 : ℚ) / 1133, (8 : ℚ) / 621, (5 : ℚ) / 206, (15 : ℚ) / 317, (12 : ℚ) / 137, (22 : ℚ) / 57], (32761 : ℚ) / 630, ⟨104, 18, (1 : ℚ) / 315⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 21/16]` (`B ≤ 52.0016`). -/
theorem cells_7_P_baseLcm_i1_ok :
            cells_7_P_baseLcm_i1.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
          decide +kernel

def prevCells_7_P_baseLcm_i1_s3 : List CellRow := [
  ⟨0, 6, 1, (980 : ℚ) / 799, [(42849 : ℚ) / 10679824, (124609 : ℚ) / 7203856, (13225 : ℚ) / 318096, (310249 : ℚ) / 3489424, (103041 : ℚ) / 583696, (9 : ℚ) / 16], [(3 : ℚ) / 748, (7 : ℚ) / 527, (5 : ℚ) / 206, (15 : ℚ) / 317, (12 : ℚ) / 137, (22 : ℚ) / 57], (4335 : ℚ) / 83, ⟨104, 18, (38 : ℚ) / 83⟩⟩
]

theorem prevCells_7_P_baseLcm_i1_s3_ok :
    prevCells_7_P_baseLcm_i1_s3.all (checkCellRow 7 ((4335 : ℚ) / 83)) = true := by
  decide +kernel

def lam_7_P_baseLcm_i1_s3 : List (ℕ × ℚ) := [(0, (483447851 : ℚ))]

theorem lam_7_P_baseLcm_i1_s3_ok :
    prevCells_7_P_baseLcm_i1_s3.all (checkCellLambdaRow lam_7_P_baseLcm_i1_s3) = true := by
  decide +kernel

def dmaxW_7_P_baseLcm_i1_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 6, 87, 1, (46225 : ℚ) / 10471696, (1 : ℚ), ⟨96, 18, (20 : ℚ) / 27⟩⟩
]

theorem dmaxW_7_P_baseLcm_i1_s3_ok :
    dmaxW_7_P_baseLcm_i1_s3.all (checkDmaxWitnessCellRowQ 128 7 (GcdShiftGen.dmaxTable 7) StagedCellsLow.sharpM_7 B_target_7_P_baseLcm lam_7_P_baseLcm_i1_s3) = true := by
  decide +kernel

def B_prior_7_P_baseLcm_i1_s3 : ℚ := (4335 : ℚ) / 83

def pdW_7_P_baseLcm_i1_s3 : List PddWitness := [
  ⟨1, 5, 87, (3 : ℚ) / 2, ⟨104, 18, (7 : ℚ) / 60⟩, 53, 4, 19, 100⟩
]

theorem pdW_7_P_baseLcm_i1_s3_ok :
    pdW_7_P_baseLcm_i1_s3.all (checkPddWitnessRowQ 128 7 B_prior_7_P_baseLcm_i1_s3 StagedCellsLow.sharpM_7 lam_7_P_baseLcm_i1_s3 NQ_7_P_baseLcm_p_gt_8 facsBase_7) = true := by
  decide +kernel

def cells_7_P_baseLcm_i2 : List CellRow := [
  ⟨0, 6, 1, (980 : ℚ) / 839, [(46225 : ℚ) / 10471696, (124609 : ℚ) / 7203856, (210681 : ℚ) / 5107600, (19321 : ℚ) / 219024, (410881 : ℚ) / 2347024, (9 : ℚ) / 16], [(5 : ℚ) / 1133, (8 : ℚ) / 621, (13 : ℚ) / 543, (10 : ℚ) / 213, (27 : ℚ) / 311, (43 : ℚ) / 111], (3427 : ℚ) / 66, ⟨103, 18, (28 : ℚ) / 33⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 51.9242`). -/
theorem cells_7_P_baseLcm_i2_ok :
            cells_7_P_baseLcm_i2.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
          decide +kernel

def cells_7_P_baseLcm_i3 : List CellRow := [
  ⟨0, 6, 1, (9800 : ℚ) / 8789, [(46225 : ℚ) / 10471696, (124609 : ℚ) / 7203856, (3249 : ℚ) / 80656, (74529 : ℚ) / 913936, (431649 : ℚ) / 2155024, (9 : ℚ) / 16], [(5 : ℚ) / 1133, (8 : ℚ) / 621, (19 : ℚ) / 827, (17 : ℚ) / 412, (19 : ℚ) / 160, (21 : ℚ) / 58], (24101 : ℚ) / 468, ⟨102, 18, (233 : ℚ) / 234⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 7/2]` (`B ≤ 51.4979`). -/
theorem cells_7_P_baseLcm_i3_ok :
            cells_7_P_baseLcm_i3.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
          decide +kernel

def tables_7_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 4, cells_7_P_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 4, (21 : ℚ) / 16, cells_7_P_baseLcm_i1⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_7_P_baseLcm_i2⟩,
  ⟨(11 : ℚ) / 8, (7 : ℚ) / 2, cells_7_P_baseLcm_i3⟩
]

theorem tables_7_P_baseLcm_cover :
    checkWCover 7 (tables_7_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_7_P_baseLcm_all_ok :
    ∀ t ∈ tables_7_P_baseLcm, t.rows.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
  intro t ht
  simp only [tables_7_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_7_P_baseLcm_i0_ok
  · exact cells_7_P_baseLcm_i1_ok
  · exact cells_7_P_baseLcm_i2_ok
  · exact cells_7_P_baseLcm_i3_ok

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_8`
(`D = 840`, `B_scen = 52.0016`, `B_target = 52.0018`,
`13` primes in `[13..61]`). -/
theorem lonelyRunnerPosInt_W_7_P_baseLcm_p_gt_8 {S₁ : ℕ}
    (hD : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 840 ∣ speedProd v)
    (hq : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_7_P_baseLcm_p_gt_8.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_7 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_7 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_7 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_7_P_baseLcm, ∀ v : Fin 7 → ℕ, ∀ k₀ : Fin 7, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_7 : ℝ) →
      (∀ q ∈ primes_7_P_baseLcm_p_gt_8.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_7_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / (7 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_7 tables_7_P_baseLcm
    StagedCellsLow.strictDmaxBScen_7 B_target_7_P_baseLcm B_scen_7_P_baseLcm 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8
    53 16 6 100 modulus_7_P_baseLcm_p_gt_8 primes_7_P_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 840`, `B_scen = 52.0016`, `B_target = 52.0018`,
`11` primes in `[47..97]`). -/
theorem lonelyRunnerPosInt_W_7_P_baseLcm_B47 {S₁ : ℕ}
    (hD : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 840 ∣ speedProd v)
    (hq : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_7_P_baseLcm_B47.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_7 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_7 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_7 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_7_P_baseLcm, ∀ v : Fin 7 → ℕ, ∀ k₀ : Fin 7, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_7 : ℝ) →
      (∀ q ∈ primes_7_P_baseLcm_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_7_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / (7 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_7 tables_7_P_baseLcm
    StagedCellsLow.strictDmaxBScen_7 B_target_7_P_baseLcm B_scen_7_P_baseLcm 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47
    53 1 99 100 modulus_7_P_baseLcm_B47 primes_7_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B59`
(`D = 840`, `B_scen = 52.0016`, `B_target = 52.0018`,
`11` primes in `[59..103]`). -/
theorem lonelyRunnerPosInt_W_7_P_baseLcm_B59 {S₁ : ℕ}
    (hD : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 840 ∣ speedProd v)
    (hq : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_7_P_baseLcm_B59.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_7 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_7 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_7 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_7_P_baseLcm, ∀ v : Fin 7 → ℕ, ∀ k₀ : Fin 7, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_7 : ℝ) →
      (∀ q ∈ primes_7_P_baseLcm_B59.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_7_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / (7 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_7 tables_7_P_baseLcm
    StagedCellsLow.strictDmaxBScen_7 B_target_7_P_baseLcm B_scen_7_P_baseLcm 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59
    53 1 99 100 modulus_7_P_baseLcm_B59 primes_7_P_baseLcm_B59_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_7_P_baseLcm

/-! ### `n = 7` (`k = 8`) Track `B` / `baseLcm` (`D = 840`, `B_scen = 45.4088`, `B_target = 45.8704`, `1` intervals) -/

section Track_7_B_baseLcm

def B_scen_7_B_baseLcm : ℚ := (6221 : ℚ) / 137
def B_target_7_B_baseLcm : ℚ := (28669 : ℚ) / 625
theorem B_scen_le_target_7_B_baseLcm : B_scen_7_B_baseLcm ≤ B_target_7_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_8` (`12` primes, `[11..53]`). -/
def primes_7_B_baseLcm_p_gt_8 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53
]
def NQ_7_B_baseLcm_p_gt_8 : ℕ := 155186468939000213
def modulus_7_B_baseLcm_p_gt_8 : ℕ := 130356633908760178920

theorem primes_7_B_baseLcm_p_gt_8_prod_eq : (primes_7_B_baseLcm_p_gt_8.prod : ℕ) = NQ_7_B_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_B_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8 46 1 12 100 modulus_7_B_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_p_gt_8 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8 46 1 12 100 modulus_7_B_baseLcm_p_gt_8
    primes_7_B_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`10` primes, `[47..89]`). -/
def primes_7_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89
]
def NQ_7_B_baseLcm_B47 : ℕ := 1816798556036292277
def modulus_7_B_baseLcm_B47 : ℕ := 1526110787070485512680

theorem primes_7_B_baseLcm_B47_prod_eq : (primes_7_B_baseLcm_B47.prod : ℕ) = NQ_7_B_baseLcm_B47 := by decide +kernel

theorem primes_7_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47 46 1 12 100 modulus_7_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_B47 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47 46 1 12 100 modulus_7_B_baseLcm_B47
    primes_7_B_baseLcm_B47_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B59` (`9` primes, `[59..101]`). -/
def primes_7_B_baseLcm_B59 : List ℕ := [
  59, 61, 67, 73, 79, 83, 89, 97, 101
]
def NQ_7_B_baseLcm_B59 : ℕ := 100639346455620829
def modulus_7_B_baseLcm_B59 : ℕ := 84537051022721496360

theorem primes_7_B_baseLcm_B59_prod_eq : (primes_7_B_baseLcm_B59.prod : ℕ) = NQ_7_B_baseLcm_B59 := by decide +kernel

theorem primes_7_B_baseLcm_B59_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59 46 1 129 1000 modulus_7_B_baseLcm_B59 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_B59 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_B59.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59 46 1 129 1000 modulus_7_B_baseLcm_B59
    primes_7_B_baseLcm_B59_primeCert_ok).2.2.2

def cells_7_B_baseLcm_i0 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(46225 : ℚ) / 10471696, (198025 : ℚ) / 5363856, (74529 : ℚ) / 913936, (24649 : ℚ) / 156816, (117649 : ℚ) / 456976, (9 : ℚ) / 16], [(5 : ℚ) / 1133, (9 : ℚ) / 277, (12 : ℚ) / 269, (15 : ℚ) / 199, (20 : ℚ) / 199, (43 : ℚ) / 141], (6221 : ℚ) / 137, ⟨90, 18, (112 : ℚ) / 137⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/2]` (`B ≤ 45.4088`). -/
theorem cells_7_B_baseLcm_i0_ok :
            cells_7_B_baseLcm_i0.all (checkCellRow 7 B_scen_7_B_baseLcm) = true := by
          decide +kernel

def prevCells_7_B_baseLcm_i0_s7 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(169 : ℚ) / 41616, (2809 : ℚ) / 90000, (74529 : ℚ) / 913936, (24649 : ℚ) / 156816, (117649 : ℚ) / 456976, (9 : ℚ) / 16], [(3 : ℚ) / 739, (6 : ℚ) / 221, (8 : ℚ) / 159, (15 : ℚ) / 199, (20 : ℚ) / 199, (43 : ℚ) / 141], (6519 : ℚ) / 142, ⟨91, 18, (58 : ℚ) / 71⟩⟩
]

theorem prevCells_7_B_baseLcm_i0_s7_ok :
    prevCells_7_B_baseLcm_i0_s7.all (checkCellRow 7 ((6519 : ℚ) / 142)) = true := by
  decide +kernel

def lam_7_B_baseLcm_i0_s7 : List (ℕ × ℚ) := [(0, (78056110 : ℚ))]

theorem lam_7_B_baseLcm_i0_s7_ok :
    prevCells_7_B_baseLcm_i0_s7.all (checkCellLambdaRow lam_7_B_baseLcm_i0_s7) = true := by
  decide +kernel

def dmaxW_7_B_baseLcm_i0_s7 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 6, 87, 1, (46225 : ℚ) / 10471696, (1 : ℚ), ⟨83, 18, (41 : ℚ) / 42⟩⟩,
  ⟨2, 5, 189, 2, (198025 : ℚ) / 5363856, (1 : ℚ), ⟨84, 18, (57 : ℚ) / 70⟩⟩
]

theorem dmaxW_7_B_baseLcm_i0_s7_ok :
    dmaxW_7_B_baseLcm_i0_s7.all (checkDmaxWitnessCellRowQ 128 7 (GcdShiftGen.dmaxTable 7) StagedCellsLow.sharpM_7 B_target_7_B_baseLcm lam_7_B_baseLcm_i0_s7) = true := by
  decide +kernel

def B_prior_7_B_baseLcm_i0_s7 : ℚ := (6519 : ℚ) / 142

def pdW_7_B_baseLcm_i0_s7 : List PddWitness := [
  ⟨1, 5, 87, (3 : ℚ) / 2, ⟨91, 18, (19 : ℚ) / 54⟩, 46, 1, 9, 100⟩,
  ⟨2, 3, 189, (2 : ℚ), ⟨91, 18, (35 : ℚ) / 53⟩, 46, 1, 9, 100⟩,
  ⟨2, 4, 189, (2 : ℚ), ⟨88, 18, (4 : ℚ) / 11⟩, 46, 1, 9, 100⟩
]

theorem pdW_7_B_baseLcm_i0_s7_ok :
    pdW_7_B_baseLcm_i0_s7.all (checkPddWitnessRowQ 128 7 B_prior_7_B_baseLcm_i0_s7 StagedCellsLow.sharpM_7 lam_7_B_baseLcm_i0_s7 NQ_7_B_baseLcm_p_gt_8 facsBase_7) = true := by
  decide +kernel

def tables_7_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 2, cells_7_B_baseLcm_i0⟩
]

theorem tables_7_B_baseLcm_cover :
    checkWCover 7 (tables_7_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_7_B_baseLcm_all_ok :
    ∀ t ∈ tables_7_B_baseLcm, t.rows.all (checkCellRow 7 B_scen_7_B_baseLcm) = true := by
  intro t ht
  simp only [tables_7_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_7_B_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_8`
(`D = 840`, `B_scen = 45.4088`, `B_target = 45.8704`,
`12` primes in `[11..53]`). -/
theorem lonelyRunnerPosInt_W_7_B_baseLcm_p_gt_8 {S₁ : ℕ}
    (hD : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 840 ∣ speedProd v)
    (hq : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_7_B_baseLcm_p_gt_8.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_7 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_7 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_7 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_7_B_baseLcm, ∀ v : Fin 7 → ℕ, ∀ k₀ : Fin 7, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_7 : ℝ) →
      (∀ q ∈ primes_7_B_baseLcm_p_gt_8.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_7_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / (7 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_7 tables_7_B_baseLcm
    StagedCellsLow.B_allok_7 B_target_7_B_baseLcm B_scen_7_B_baseLcm 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8
    46 1 12 100 modulus_7_B_baseLcm_p_gt_8 primes_7_B_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 840`, `B_scen = 45.4088`, `B_target = 45.8704`,
`10` primes in `[47..89]`). -/
theorem lonelyRunnerPosInt_W_7_B_baseLcm_B47 {S₁ : ℕ}
    (hD : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 840 ∣ speedProd v)
    (hq : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_7_B_baseLcm_B47.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_7 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_7 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_7 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_7_B_baseLcm, ∀ v : Fin 7 → ℕ, ∀ k₀ : Fin 7, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_7 : ℝ) →
      (∀ q ∈ primes_7_B_baseLcm_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_7_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / (7 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_7 tables_7_B_baseLcm
    StagedCellsLow.B_allok_7 B_target_7_B_baseLcm B_scen_7_B_baseLcm 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47
    46 1 12 100 modulus_7_B_baseLcm_B47 primes_7_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/B59`
(`D = 840`, `B_scen = 45.4088`, `B_target = 45.8704`,
`9` primes in `[59..101]`). -/
theorem lonelyRunnerPosInt_W_7_B_baseLcm_B59 {S₁ : ℕ}
    (hD : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 840 ∣ speedProd v)
    (hq : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_7_B_baseLcm_B59.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_7 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 7 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_7 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_7 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_7_B_baseLcm, ∀ v : Fin 7 → ℕ, ∀ k₀ : Fin 7, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_7 : ℝ) →
      (∀ q ∈ primes_7_B_baseLcm_B59.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_7_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / (7 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_7 tables_7_B_baseLcm
    StagedCellsLow.B_allok_7 B_target_7_B_baseLcm B_scen_7_B_baseLcm 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59
    46 1 129 1000 modulus_7_B_baseLcm_B59 primes_7_B_baseLcm_B59_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_7_B_baseLcm

/-! ### `n = 8` (`k = 9`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 75.1449`, `B_target = 75.146`, `7` intervals) -/

section Track_8_P_baseLcm

def B_scen_8_P_baseLcm : ℚ := (5185 : ℚ) / 69
def B_target_8_P_baseLcm : ℚ := (37573 : ℚ) / 500
theorem B_scen_le_target_8_P_baseLcm : B_scen_8_P_baseLcm ≤ B_target_8_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_9` (`19` primes, `[11..83]`). -/
def primes_8_P_baseLcm_p_gt_9 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83
]
def NQ_8_P_baseLcm_p_gt_9 : ℕ := 1271735788996551673122019133299
def modulus_8_P_baseLcm_p_gt_9 : ℕ := 3204774188271310216267488215913480

theorem primes_8_P_baseLcm_p_gt_9_prod_eq : (primes_8_P_baseLcm_p_gt_9.prod : ℕ) = NQ_8_P_baseLcm_p_gt_9 := by decide +kernel

theorem primes_8_P_baseLcm_p_gt_9_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 76 1 85 100 modulus_8_P_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_p_gt_9 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 76 1 85 100 modulus_8_P_baseLcm_p_gt_9
    primes_8_P_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B53` (`16` primes, `[53..127]`). -/
def primes_8_P_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
]
def NQ_8_P_baseLcm_B53 : ℕ := 6528774835765458012477280658353
def modulus_8_P_baseLcm_B53 : ℕ := 16452512586128954191442747259049560

theorem primes_8_P_baseLcm_B53_prod_eq : (primes_8_P_baseLcm_B53.prod : ℕ) = NQ_8_P_baseLcm_B53 := by decide +kernel

theorem primes_8_P_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 76 1 85 100 modulus_8_P_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B53 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 76 1 85 100 modulus_8_P_baseLcm_B53
    primes_8_P_baseLcm_B53_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B73` (`15` primes, `[73..149]`). -/
def primes_8_P_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149
]
def NQ_8_P_baseLcm_B73 : ℕ := 2674445515307474185220420104219
def modulus_8_P_baseLcm_B73 : ℕ := 6739602698574834946755458662631880

theorem primes_8_P_baseLcm_B73_prod_eq : (primes_8_P_baseLcm_B73.prod : ℕ) = NQ_8_P_baseLcm_B73 := by decide +kernel

theorem primes_8_P_baseLcm_B73_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 76 1 85 100 modulus_8_P_baseLcm_B73 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B73 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B73.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 76 1 85 100 modulus_8_P_baseLcm_B73
    primes_8_P_baseLcm_B73_primeCert_ok).2.2.2

def cells_8_P_baseLcm_i0 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(52900 : ℚ) / 17214201, (64516 : ℚ) / 5349969, (252004 : ℚ) / 8555625, (1473796 : ℚ) / 24059025, (3364 : ℚ) / 29241, (37636 : ℚ) / 178929, (49 : ℚ) / 81], [(2 : ℚ) / 651, (3 : ℚ) / 334, (2 : ℚ) / 115, (9 : ℚ) / 283, (5 : ℚ) / 93, (79 : ℚ) / 829, (43 : ℚ) / 109], (19073 : ℚ) / 254, ⟨150, 18, (23 : ℚ) / 127⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 1/1]` (`B ≤ 75.0906`). -/
theorem cells_8_P_baseLcm_i0_ok :
            cells_8_P_baseLcm_i0.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i1 : List CellRow := [
  ⟨0, 7, 1, (2560 : ℚ) / 2557, [(52900 : ℚ) / 17214201, (64516 : ℚ) / 5349969, (27556 : ℚ) / 962361, (17956 : ℚ) / 301401, (119716 : ℚ) / 1071225, (148996 : ℚ) / 731025, (49 : ℚ) / 81], [(2 : ℚ) / 651, (3 : ℚ) / 334, (3 : ℚ) / 181, (3 : ℚ) / 97, (6 : ℚ) / 115, (15 : ℚ) / 163, (73 : ℚ) / 182], (8715 : ℚ) / 116, ⟨150, 18, (15 : ℚ) / 58⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 19/16]` (`B ≤ 75.1293`). -/
theorem cells_8_P_baseLcm_i1_ok :
            cells_8_P_baseLcm_i1.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i2 : List CellRow := [
  ⟨0, 7, 1, (6400 : ℚ) / 7591, [(20164 : ℚ) / 7935489, (64516 : ℚ) / 5349969, (988036 : ℚ) / 34751025, (1444804 : ℚ) / 24591681, (1909924 : ℚ) / 17214201, (264196 : ℚ) / 1306449, (49 : ℚ) / 81], [(3 : ℚ) / 1181, (9 : ℚ) / 946, (10 : ℚ) / 611, (55 : ℚ) / 1814, (6 : ℚ) / 115, (23 : ℚ) / 252, (31 : ℚ) / 77], (8113 : ℚ) / 108, ⟨150, 18, (13 : ℚ) / 54⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 5/4]` (`B ≤ 75.1204`). -/
theorem cells_8_P_baseLcm_i2_ok :
            cells_8_P_baseLcm_i2.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i3 : List CellRow := [
  ⟨0, 7, 1, (6400 : ℚ) / 7991, [(4900 : ℚ) / 1996569, (64516 : ℚ) / 5349969, (3844 : ℚ) / 136161, (2500 : ℚ) / 42849, (52900 : ℚ) / 480249, (592900 : ℚ) / 2954961, (49 : ℚ) / 81], [(2 : ℚ) / 815, (7 : ℚ) / 729, (7 : ℚ) / 433, (9 : ℚ) / 299, (13 : ℚ) / 251, (18 : ℚ) / 199, (19 : ℚ) / 47], (18335 : ℚ) / 244, ⟨150, 18, (35 : ℚ) / 122⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 21/16]` (`B ≤ 75.1434`). -/
theorem cells_8_P_baseLcm_i3_ok :
            cells_8_P_baseLcm_i3.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i4 : List CellRow := [
  ⟨0, 7, 1, (12800 : ℚ) / 16781, [(676 : ℚ) / 281961, (64516 : ℚ) / 5349969, (12100 : ℚ) / 431649, (1435204 : ℚ) / 24770529, (1898884 : ℚ) / 17363889, (2365444 : ℚ) / 11881809, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 1139, (8 : ℚ) / 501, (9 : ℚ) / 301, (11 : ℚ) / 214, (20 : ℚ) / 223, (28 : ℚ) / 69], (5185 : ℚ) / 69, ⟨150, 18, (20 : ℚ) / 69⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 75.1449`). -/
theorem cells_8_P_baseLcm_i4_ok :
            cells_8_P_baseLcm_i4.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def prevCells_8_P_baseLcm_i4_s2 : List CellRow := [
  ⟨0, 7, 1, (12800 : ℚ) / 16781, [(676 : ℚ) / 281961, (64516 : ℚ) / 5349969, (12100 : ℚ) / 431649, (1435204 : ℚ) / 24770529, (454276 : ℚ) / 4626801, (16 : ℚ) / 81, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 1139, (8 : ℚ) / 501, (9 : ℚ) / 301, (7 : ℚ) / 174, (15 : ℚ) / 151, (11 : ℚ) / 27], (26041 : ℚ) / 344, ⟨151, 18, (69 : ℚ) / 172⟩⟩
]

theorem prevCells_8_P_baseLcm_i4_s2_ok :
    prevCells_8_P_baseLcm_i4_s2.all (checkCellRow 8 ((26041 : ℚ) / 344)) = true := by
  decide +kernel

def lam_8_P_baseLcm_i4_s2 : List (ℕ × ℚ) := [(0, (55578533699 : ℚ))]

theorem lam_8_P_baseLcm_i4_s2_ok :
    prevCells_8_P_baseLcm_i4_s2.all (checkCellLambdaRow lam_8_P_baseLcm_i4_s2) = true := by
  decide +kernel

def B_prior_8_P_baseLcm_i4_s2 : ℚ := (26041 : ℚ) / 344

def pdW_8_P_baseLcm_i4_s2 : List PddWitness := [
  ⟨5, 2, 49, (6 : ℚ), ⟨143, 18, (10 : ℚ) / 33⟩, 76, 1, 29, 100⟩,
  ⟨5, 3, 49, (13 : ℚ), ⟨138, 18, (23 : ℚ) / 28⟩, 76, 1, 29, 100⟩,
  ⟨6, 2, 1, (8 : ℚ), ⟨143, 18, (10 : ℚ) / 51⟩, 76, 1, 29, 100⟩
]

theorem pdW_8_P_baseLcm_i4_s2_ok :
    pdW_8_P_baseLcm_i4_s2.all (checkPddWitnessRowQ 128 8 B_prior_8_P_baseLcm_i4_s2 StagedCellsLow.sharpM_8 lam_8_P_baseLcm_i4_s2 NQ_8_P_baseLcm_p_gt_9 facsBase_8) = true := by
  decide +kernel

def cells_8_P_baseLcm_i5 : List CellRow := [
  ⟨0, 7, 1, (640 : ℚ) / 879, [(676 : ℚ) / 281961, (64516 : ℚ) / 5349969, (6724 : ℚ) / 245025, (1378276 : ℚ) / 25857225, (2500 : ℚ) / 25281, (9604 : ℚ) / 42849, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 1139, (26 : ℚ) / 1691, (19 : ℚ) / 735, (16 : ℚ) / 351, (64 : ℚ) / 511, (59 : ℚ) / 155], (10513 : ℚ) / 140, ⟨150, 18, (13 : ℚ) / 70⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 5/2]` (`B ≤ 75.0929`). -/
theorem cells_8_P_baseLcm_i5_ok :
            cells_8_P_baseLcm_i5.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i6 : List CellRow := [
  ⟨0, 7, 1, (3200 : ℚ) / 7991, [(676 : ℚ) / 281961, (64516 : ℚ) / 5349969, (6724 : ℚ) / 245025, (1378276 : ℚ) / 25857225, (196 : ℚ) / 2025, (16 : ℚ) / 81, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 1139, (26 : ℚ) / 1691, (19 : ℚ) / 735, (1 : ℚ) / 23, (14 : ℚ) / 139, (11 : ℚ) / 27], (3895 : ℚ) / 53, ⟨146, 18, (52 : ℚ) / 53⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/2, 4/1]` (`B ≤ 73.4906`). -/
theorem cells_8_P_baseLcm_i6_ok :
            cells_8_P_baseLcm_i6.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def tables_8_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (1 : ℚ), cells_8_P_baseLcm_i0⟩,
  ⟨(1 : ℚ), (19 : ℚ) / 16, cells_8_P_baseLcm_i1⟩,
  ⟨(19 : ℚ) / 16, (5 : ℚ) / 4, cells_8_P_baseLcm_i2⟩,
  ⟨(5 : ℚ) / 4, (21 : ℚ) / 16, cells_8_P_baseLcm_i3⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_8_P_baseLcm_i4⟩,
  ⟨(11 : ℚ) / 8, (5 : ℚ) / 2, cells_8_P_baseLcm_i5⟩,
  ⟨(5 : ℚ) / 2, (4 : ℚ), cells_8_P_baseLcm_i6⟩
]

theorem tables_8_P_baseLcm_cover :
    checkWCover 8 (tables_8_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_8_P_baseLcm_all_ok :
    ∀ t ∈ tables_8_P_baseLcm, t.rows.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
  intro t ht
  simp only [tables_8_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_8_P_baseLcm_i0_ok
  · exact cells_8_P_baseLcm_i1_ok
  · exact cells_8_P_baseLcm_i2_ok
  · exact cells_8_P_baseLcm_i3_ok
  · exact cells_8_P_baseLcm_i4_ok
  · exact cells_8_P_baseLcm_i5_ok
  · exact cells_8_P_baseLcm_i6_ok

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_9`
(`D = 2520`, `B_scen = 75.1449`, `B_target = 75.146`,
`19` primes in `[11..83]`). -/
theorem lonelyRunnerPosInt_W_8_P_baseLcm_p_gt_9 {S₁ : ℕ}
    (hD : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_8_P_baseLcm_p_gt_9.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_8 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_8 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_8 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_8_P_baseLcm, ∀ v : Fin 8 → ℕ, ∀ k₀ : Fin 8, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_8 : ℝ) →
      (∀ q ∈ primes_8_P_baseLcm_p_gt_9.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_8_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / (8 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_8 tables_8_P_baseLcm
    StagedCellsLow.strictDmaxBScen_8 B_target_8_P_baseLcm B_scen_8_P_baseLcm 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9
    76 1 85 100 modulus_8_P_baseLcm_p_gt_9 primes_8_P_baseLcm_p_gt_9_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B53`
(`D = 2520`, `B_scen = 75.1449`, `B_target = 75.146`,
`16` primes in `[53..127]`). -/
theorem lonelyRunnerPosInt_W_8_P_baseLcm_B53 {S₁ : ℕ}
    (hD : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_8_P_baseLcm_B53.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_8 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_8 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_8 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_8_P_baseLcm, ∀ v : Fin 8 → ℕ, ∀ k₀ : Fin 8, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_8 : ℝ) →
      (∀ q ∈ primes_8_P_baseLcm_B53.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_8_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / (8 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_8 tables_8_P_baseLcm
    StagedCellsLow.strictDmaxBScen_8 B_target_8_P_baseLcm B_scen_8_P_baseLcm 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53
    76 1 85 100 modulus_8_P_baseLcm_B53 primes_8_P_baseLcm_B53_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B73`
(`D = 2520`, `B_scen = 75.1449`, `B_target = 75.146`,
`15` primes in `[73..149]`). -/
theorem lonelyRunnerPosInt_W_8_P_baseLcm_B73 {S₁ : ℕ}
    (hD : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_8_P_baseLcm_B73.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_8 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_8 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_8 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_8_P_baseLcm, ∀ v : Fin 8 → ℕ, ∀ k₀ : Fin 8, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_8 : ℝ) →
      (∀ q ∈ primes_8_P_baseLcm_B73.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_8_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / (8 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_8 tables_8_P_baseLcm
    StagedCellsLow.strictDmaxBScen_8 B_target_8_P_baseLcm B_scen_8_P_baseLcm 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73
    76 1 85 100 modulus_8_P_baseLcm_B73 primes_8_P_baseLcm_B73_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_8_P_baseLcm

/-! ### `n = 8` (`k = 9`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7552`, `1` intervals) -/

section Track_8_B_baseLcm

def B_scen_8_B_baseLcm : ℚ := (13025 : ℚ) / 194
def B_target_8_B_baseLcm : ℚ := (42347 : ℚ) / 625
theorem B_scen_le_target_8_B_baseLcm : B_scen_8_B_baseLcm ≤ B_target_8_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_9` (`17` primes, `[11..73]`). -/
def primes_8_B_baseLcm_p_gt_9 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73
]
def NQ_8_B_baseLcm_p_gt_9 : ℕ := 193950859996423924526768207
def modulus_8_B_baseLcm_p_gt_9 : ℕ := 488756167190988289807455881640

theorem primes_8_B_baseLcm_p_gt_9_prod_eq : (primes_8_B_baseLcm_p_gt_9.prod : ℕ) = NQ_8_B_baseLcm_p_gt_9 := by decide +kernel

theorem primes_8_B_baseLcm_p_gt_9_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9 68 1 24 100 modulus_8_B_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_p_gt_9 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9 68 1 24 100 modulus_8_B_baseLcm_p_gt_9
    primes_8_B_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B53` (`14` primes, `[53..109]`). -/
def primes_8_B_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109
]
def NQ_8_B_baseLcm_B53 : ℕ := 454935184709459829452810303
def modulus_8_B_baseLcm_B53 : ℕ := 1146436665467838770221081963560

theorem primes_8_B_baseLcm_B53_prod_eq : (primes_8_B_baseLcm_B53.prod : ℕ) = NQ_8_B_baseLcm_B53 := by decide +kernel

theorem primes_8_B_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53 68 1 24 100 modulus_8_B_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_B53 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53 68 1 24 100 modulus_8_B_baseLcm_B53
    primes_8_B_baseLcm_B53_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B73` (`13` primes, `[73..137]`). -/
def primes_8_B_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137
]
def NQ_8_B_baseLcm_B73 : ℕ := 129131645758653574681107629
def modulus_8_B_baseLcm_B73 : ℕ := 325411747311807008196391225080

theorem primes_8_B_baseLcm_B73_prod_eq : (primes_8_B_baseLcm_B73.prod : ℕ) = NQ_8_B_baseLcm_B73 := by decide +kernel

theorem primes_8_B_baseLcm_B73_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B73 68 1 24 100 modulus_8_B_baseLcm_B73 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_B73 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_B73.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B73 68 1 24 100 modulus_8_B_baseLcm_B73
    primes_8_B_baseLcm_B73_primeCert_ok).2.2.2

def cells_8_B_baseLcm_i0 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(52900 : ℚ) / 17214201, (6724 : ℚ) / 245025, (1378276 : ℚ) / 25857225, (196 : ℚ) / 2025, (8836 : ℚ) / 50625, (293764 : ℚ) / 1034289, (49 : ℚ) / 81], [(2 : ℚ) / 651, (11 : ℚ) / 511, (25 : ℚ) / 871, (1 : ℚ) / 23, (15 : ℚ) / 193, (22 : ℚ) / 201, (17 : ℚ) / 53], (13025 : ℚ) / 194, ⟨134, 18, (27 : ℚ) / 97⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 4/1]` (`B ≤ 67.1392`). -/
theorem cells_8_B_baseLcm_i0_ok :
            cells_8_B_baseLcm_i0.all (checkCellRow 8 B_scen_8_B_baseLcm) = true := by
          decide +kernel

def prevCells_8_B_baseLcm_i0_s15 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(196 : ℚ) / 68121, (23716 : ℚ) / 1071225, (1378276 : ℚ) / 25857225, (196 : ℚ) / 2025, (2149156 : ℚ) / 14220441, (293764 : ℚ) / 1034289, (49 : ℚ) / 81], [(3 : ℚ) / 1043, (12 : ℚ) / 623, (10 : ℚ) / 321, (7 : ℚ) / 167, (9 : ℚ) / 161, (19 : ℚ) / 143, (17 : ℚ) / 53], (6207 : ℚ) / 91, ⟨136, 18, (38 : ℚ) / 91⟩⟩
]

theorem prevCells_8_B_baseLcm_i0_s15_ok :
    prevCells_8_B_baseLcm_i0_s15.all (checkCellRow 8 ((6207 : ℚ) / 91)) = true := by
  decide +kernel

def lam_8_B_baseLcm_i0_s15 : List (ℕ × ℚ) := [(0, (5802111484 : ℚ))]

theorem lam_8_B_baseLcm_i0_s15_ok :
    prevCells_8_B_baseLcm_i0_s15.all (checkCellLambdaRow lam_8_B_baseLcm_i0_s15) = true := by
  decide +kernel

def dmaxW_8_B_baseLcm_i0_s15 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 7, 102, 1, (52900 : ℚ) / 17214201, (1 : ℚ), ⟨125, 18, (109 : ℚ) / 140⟩⟩,
  ⟨2, 6, 236, 2, (6724 : ℚ) / 245025, (1 : ℚ), ⟨124, 18, (24 : ℚ) / 41⟩⟩
]

theorem dmaxW_8_B_baseLcm_i0_s15_ok :
    dmaxW_8_B_baseLcm_i0_s15.all (checkDmaxWitnessCellRowQ 128 8 (GcdShiftGen.dmaxTable 8) StagedCellsLow.sharpM_8 B_target_8_B_baseLcm lam_8_B_baseLcm_i0_s15) = true := by
  decide +kernel

def B_prior_8_B_baseLcm_i0_s15 : ℚ := (6207 : ℚ) / 91

def pdW_8_B_baseLcm_i0_s15 : List PddWitness := [
  ⟨1, 6, 102, (5 : ℚ) / 3, ⟨135, 18, (3 : ℚ) / 38⟩, 69, 1, 79, 100⟩,
  ⟨2, 4, 236, (3 : ℚ), ⟨134, 18, (75 : ℚ) / 79⟩, 69, 1, 79, 100⟩,
  ⟨2, 5, 236, (3 : ℚ), ⟨132, 18, (39 : ℚ) / 125⟩, 69, 1, 79, 100⟩,
  ⟨5, 2, 112, (8 : ℚ), ⟨131, 18, (1 : ℚ) / 19⟩, 69, 1, 79, 100⟩,
  ⟨5, 3, 112, (9 : ℚ), ⟨125, 18, (43 : ℚ) / 78⟩, 69, 1, 79, 100⟩
]

theorem pdW_8_B_baseLcm_i0_s15_ok :
    pdW_8_B_baseLcm_i0_s15.all (checkPddWitnessRowQ 128 8 B_prior_8_B_baseLcm_i0_s15 StagedCellsLow.sharpM_8 lam_8_B_baseLcm_i0_s15 NQ_8_B_baseLcm_p_gt_9 facsBase_8) = true := by
  decide +kernel

def tables_8_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (4 : ℚ), cells_8_B_baseLcm_i0⟩
]

theorem tables_8_B_baseLcm_cover :
    checkWCover 8 (tables_8_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_8_B_baseLcm_all_ok :
    ∀ t ∈ tables_8_B_baseLcm, t.rows.all (checkCellRow 8 B_scen_8_B_baseLcm) = true := by
  intro t ht
  simp only [tables_8_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_8_B_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_9`
(`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7552`,
`17` primes in `[11..73]`). -/
theorem lonelyRunnerPosInt_W_8_B_baseLcm_p_gt_9 {S₁ : ℕ}
    (hD : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_8_B_baseLcm_p_gt_9.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_8 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_8 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_8 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_8_B_baseLcm, ∀ v : Fin 8 → ℕ, ∀ k₀ : Fin 8, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_8 : ℝ) →
      (∀ q ∈ primes_8_B_baseLcm_p_gt_9.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_8_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / (8 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_8 tables_8_B_baseLcm
    StagedCellsLow.B_allok_8 B_target_8_B_baseLcm B_scen_8_B_baseLcm 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9
    68 1 24 100 modulus_8_B_baseLcm_p_gt_9 primes_8_B_baseLcm_p_gt_9_primeCert_ok le_rfl B_scen_le_target_8_B_baseLcm
    StagedCellsLow.allokCells_ok_8 tables_8_B_baseLcm_cover tables_8_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `B/baseLcm/B53`
(`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7552`,
`14` primes in `[53..109]`). -/
theorem lonelyRunnerPosInt_W_8_B_baseLcm_B53 {S₁ : ℕ}
    (hD : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_8_B_baseLcm_B53.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_8 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_8 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_8 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_8_B_baseLcm, ∀ v : Fin 8 → ℕ, ∀ k₀ : Fin 8, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_8 : ℝ) →
      (∀ q ∈ primes_8_B_baseLcm_B53.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_8_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / (8 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_8 tables_8_B_baseLcm
    StagedCellsLow.B_allok_8 B_target_8_B_baseLcm B_scen_8_B_baseLcm 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53
    68 1 24 100 modulus_8_B_baseLcm_B53 primes_8_B_baseLcm_B53_primeCert_ok le_rfl B_scen_le_target_8_B_baseLcm
    StagedCellsLow.allokCells_ok_8 tables_8_B_baseLcm_cover tables_8_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `B/baseLcm/B73`
(`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7552`,
`13` primes in `[73..137]`). -/
theorem lonelyRunnerPosInt_W_8_B_baseLcm_B73 {S₁ : ℕ}
    (hD : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_8_B_baseLcm_B73.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_8 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 8 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_8 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_8 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_8_B_baseLcm, ∀ v : Fin 8 → ℕ, ∀ k₀ : Fin 8, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_8 : ℝ) →
      (∀ q ∈ primes_8_B_baseLcm_B73.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_8_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / (8 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_8 tables_8_B_baseLcm
    StagedCellsLow.B_allok_8 B_target_8_B_baseLcm B_scen_8_B_baseLcm 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B73
    68 1 24 100 modulus_8_B_baseLcm_B73 primes_8_B_baseLcm_B73_primeCert_ok le_rfl B_scen_le_target_8_B_baseLcm
    StagedCellsLow.allokCells_ok_8 tables_8_B_baseLcm_cover tables_8_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_8_B_baseLcm

/-! ### `n = 9` (`k = 10`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3804`, `6` intervals) -/

section Track_9_P_baseLcm

def B_scen_9_P_baseLcm : ℚ := (19019 : ℚ) / 184
def B_target_9_P_baseLcm : ℚ := (258451 : ℚ) / 2500
theorem B_scen_le_target_9_P_baseLcm : B_scen_9_P_baseLcm ≤ B_target_9_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_10` (`25` primes, `[11..109]`). -/
def primes_9_P_baseLcm_p_gt_10 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109
]
def NQ_9_P_baseLcm_p_gt_10 : ℕ := 1332071413418356838944172199390799093690463
def modulus_9_P_baseLcm_p_gt_10 : ℕ := 3356819961814259234139313942464813716099966760

theorem primes_9_P_baseLcm_p_gt_10_prod_eq : (primes_9_P_baseLcm_p_gt_10.prod : ℕ) = NQ_9_P_baseLcm_p_gt_10 := by decide +kernel

theorem primes_9_P_baseLcm_p_gt_10_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 104 1 61 100 modulus_9_P_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_p_gt_10 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 104 1 61 100 modulus_9_P_baseLcm_p_gt_10
    primes_9_P_baseLcm_p_gt_10_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B97` (`20` primes, `[97..193]`). -/
def primes_9_P_baseLcm_B97 : List ℕ := [
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193
]
def NQ_9_P_baseLcm_B97 : ℕ := 8370757579822998129617898625035293856715117
def modulus_9_P_baseLcm_B97 : ℕ := 21094309101153955286637104535088940518922094840

theorem primes_9_P_baseLcm_B97_prod_eq : (primes_9_P_baseLcm_B97.prod : ℕ) = NQ_9_P_baseLcm_B97 := by decide +kernel

theorem primes_9_P_baseLcm_B97_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 104 1 61 100 modulus_9_P_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B97 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 104 1 61 100 modulus_9_P_baseLcm_B97
    primes_9_P_baseLcm_B97_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B137` (`19` primes, `[137..233]`). -/
def primes_9_P_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233
]
def NQ_9_P_baseLcm_B137 : ℕ := 8452682918280842554801273260813603555552629
def modulus_9_P_baseLcm_B137 : ℕ := 21300760954067723238099208617250280959992625080

theorem primes_9_P_baseLcm_B137_prod_eq : (primes_9_P_baseLcm_B137.prod : ℕ) = NQ_9_P_baseLcm_B137 := by decide +kernel

theorem primes_9_P_baseLcm_B137_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 104 1 61 100 modulus_9_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B137 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 104 1 61 100 modulus_9_P_baseLcm_B137
    primes_9_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_P_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(3721 : ℚ) / 1677025, (165649 : ℚ) / 19053225, (729 : ℚ) / 34225, (426409 : ℚ) / 9828225, (34969 : ℚ) / 442225, (690561 : ℚ) / 5040025, (51529 : ℚ) / 216225, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (2 : ℚ) / 309, (3 : ℚ) / 238, (7 : ℚ) / 317, (30 : ℚ) / 841, (15 : ℚ) / 259, (8 : ℚ) / 79, (49 : ℚ) / 122], (4444 : ℚ) / 43, ⟨206, 18, (30 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 103.3488`). -/
theorem cells_9_P_baseLcm_i0_ok :
            cells_9_P_baseLcm_i0.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def cells_9_P_baseLcm_i1 : List CellRow := [
  ⟨0, 8, 1, (25 : ℚ) / 27, [(3721 : ℚ) / 1677025, (165649 : ℚ) / 19053225, (288369 : ℚ) / 13801225, (169 : ℚ) / 3969, (22201 : ℚ) / 286225, (42849 : ℚ) / 319225, (32761 : ℚ) / 140625, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (2 : ℚ) / 309, (1 : ℚ) / 82, (8 : ℚ) / 369, (17 : ℚ) / 486, (20 : ℚ) / 353, (23 : ℚ) / 233, (35 : ℚ) / 86], (19019 : ℚ) / 184, ⟨206, 18, (67 : ℚ) / 92⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 103.3641`). -/
theorem cells_9_P_baseLcm_i1_ok :
            cells_9_P_baseLcm_i1.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def prevCells_9_P_baseLcm_i1_s3 : List CellRow := [
  ⟨0, 8, 1, (25 : ℚ) / 27, [(9 : ℚ) / 4225, (165649 : ℚ) / 19053225, (288369 : ℚ) / 13801225, (169 : ℚ) / 3969, (22201 : ℚ) / 286225, (42849 : ℚ) / 319225, (32761 : ℚ) / 140625, (16 : ℚ) / 25], [(2 : ℚ) / 939, (5 : ℚ) / 762, (1 : ℚ) / 82, (8 : ℚ) / 369, (17 : ℚ) / 486, (20 : ℚ) / 353, (23 : ℚ) / 233, (35 : ℚ) / 86], (3622 : ℚ) / 35, ⟨206, 18, (34 : ℚ) / 35⟩⟩
]

theorem prevCells_9_P_baseLcm_i1_s3_ok :
    prevCells_9_P_baseLcm_i1_s3.all (checkCellRow 9 ((3622 : ℚ) / 35)) = true := by
  decide +kernel

def lam_9_P_baseLcm_i1_s3 : List (ℕ × ℚ) := [(0, (3399079675219 : ℚ))]

theorem lam_9_P_baseLcm_i1_s3_ok :
    prevCells_9_P_baseLcm_i1_s3.all (checkCellLambdaRow lam_9_P_baseLcm_i1_s3) = true := by
  decide +kernel

def dmaxW_9_P_baseLcm_i1_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 8, 116, 1, (3721 : ℚ) / 1677025, (1 : ℚ), ⟨194, 18, (9 : ℚ) / 44⟩⟩
]

theorem dmaxW_9_P_baseLcm_i1_s3_ok :
    dmaxW_9_P_baseLcm_i1_s3.all (checkDmaxWitnessCellRowQ 128 9 (GcdShiftGen.dmaxTable 9) StagedCellsLow.sharpM_9 B_target_9_P_baseLcm lam_9_P_baseLcm_i1_s3) = true := by
  decide +kernel

def B_prior_9_P_baseLcm_i1_s3 : ℚ := (3622 : ℚ) / 35

def pdW_9_P_baseLcm_i1_s3 : List PddWitness := [
  ⟨1, 7, 116, (3 : ℚ) / 2, ⟨203, 18, (5 : ℚ) / 82⟩, 104, 1, 51, 100⟩
]

theorem pdW_9_P_baseLcm_i1_s3_ok :
    pdW_9_P_baseLcm_i1_s3.all (checkPddWitnessRowQ 128 9 B_prior_9_P_baseLcm_i1_s3 StagedCellsLow.sharpM_9 lam_9_P_baseLcm_i1_s3 NQ_9_P_baseLcm_p_gt_10 facsBase_9) = true := by
  decide +kernel

def cells_9_P_baseLcm_i2 : List CellRow := [
  ⟨0, 8, 1, (4050 : ℚ) / 4999, [(9 : ℚ) / 4225, (165649 : ℚ) / 19053225, (11449 : ℚ) / 555025, (418609 : ℚ) / 10017225, (137641 : ℚ) / 1809025, (1089 : ℚ) / 8281, (203401 : ℚ) / 893025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (5 : ℚ) / 762, (5 : ℚ) / 419, (11 : ℚ) / 520, (6 : ℚ) / 175, (19 : ℚ) / 343, (18 : ℚ) / 187, (54 : ℚ) / 131], (14261 : ℚ) / 138, ⟨206, 18, (47 : ℚ) / 69⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 9/8]` (`B ≤ 103.3406`). -/
theorem cells_9_P_baseLcm_i2_ok :
            cells_9_P_baseLcm_i2.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def cells_9_P_baseLcm_i3 : List CellRow := [
  ⟨0, 8, 1, (3240 : ℚ) / 4499, [(3721 : ℚ) / 1677025, (165649 : ℚ) / 19053225, (281961 : ℚ) / 14025025, (413449 : ℚ) / 10144225, (136161 : ℚ) / 1836025, (674041 : ℚ) / 5267025, (201601 : ℚ) / 912025, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (2 : ℚ) / 309, (3 : ℚ) / 263, (7 : ℚ) / 339, (16 : ℚ) / 479, (12 : ℚ) / 223, (43 : ℚ) / 462, (31 : ℚ) / 74], (5373 : ℚ) / 52, ⟨206, 18, (17 : ℚ) / 26⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[9/8, 21/16]` (`B ≤ 103.3269`). -/
theorem cells_9_P_baseLcm_i3_ok :
            cells_9_P_baseLcm_i3.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def cells_9_P_baseLcm_i4 : List CellRow := [
  ⟨0, 8, 1, (50 : ℚ) / 81, [(3721 : ℚ) / 1677025, (165649 : ℚ) / 19053225, (69169 : ℚ) / 3553225, (24649 : ℚ) / 664225, (130321 : ℚ) / 1946025, (651249 : ℚ) / 5593225, (3249 : ℚ) / 13225, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (2 : ℚ) / 309, (6 : ℚ) / 557, (10 : ℚ) / 567, (2 : ℚ) / 67, (9 : ℚ) / 182, (23 : ℚ) / 178, (41 : ℚ) / 104], (8366 : ℚ) / 81, ⟨206, 18, (46 : ℚ) / 81⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 19/8]` (`B ≤ 103.284`). -/
theorem cells_9_P_baseLcm_i4_ok :
            cells_9_P_baseLcm_i4.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def cells_9_P_baseLcm_i5 : List CellRow := [
  ⟨0, 8, 1, (540 : ℚ) / 1583, [(9 : ℚ) / 4225, (165649 : ℚ) / 19053225, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (49 : ℚ) / 225, (16 : ℚ) / 25], [(2 : ℚ) / 939, (5 : ℚ) / 762, (6 : ℚ) / 557, (9 : ℚ) / 517, (11 : ℚ) / 393, (11 : ℚ) / 254, (31 : ℚ) / 283, (19 : ℚ) / 45], (6127 : ℚ) / 60, ⟨204, 18, (7 : ℚ) / 30⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/8, 9/2]` (`B ≤ 102.1167`). -/
theorem cells_9_P_baseLcm_i5_ok :
            cells_9_P_baseLcm_i5.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def tables_9_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_9_P_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_9_P_baseLcm_i1⟩,
  ⟨(1 : ℚ), (9 : ℚ) / 8, cells_9_P_baseLcm_i2⟩,
  ⟨(9 : ℚ) / 8, (21 : ℚ) / 16, cells_9_P_baseLcm_i3⟩,
  ⟨(21 : ℚ) / 16, (19 : ℚ) / 8, cells_9_P_baseLcm_i4⟩,
  ⟨(19 : ℚ) / 8, (9 : ℚ) / 2, cells_9_P_baseLcm_i5⟩
]

theorem tables_9_P_baseLcm_cover :
    checkWCover 9 (tables_9_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_9_P_baseLcm_all_ok :
    ∀ t ∈ tables_9_P_baseLcm, t.rows.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
  intro t ht
  simp only [tables_9_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_9_P_baseLcm_i0_ok
  · exact cells_9_P_baseLcm_i1_ok
  · exact cells_9_P_baseLcm_i2_ok
  · exact cells_9_P_baseLcm_i3_ok
  · exact cells_9_P_baseLcm_i4_ok
  · exact cells_9_P_baseLcm_i5_ok

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_10`
(`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3804`,
`25` primes in `[11..109]`). -/
theorem lonelyRunnerPosInt_W_9_P_baseLcm_p_gt_10 {S₁ : ℕ}
    (hD : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_9_P_baseLcm_p_gt_10.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_9 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_9 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_9 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_9_P_baseLcm, ∀ v : Fin 9 → ℕ, ∀ k₀ : Fin 9, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_9 : ℝ) →
      (∀ q ∈ primes_9_P_baseLcm_p_gt_10.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_9_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / (9 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_9 tables_9_P_baseLcm
    StagedCellsLow.strictDmaxBScen_9 B_target_9_P_baseLcm B_scen_9_P_baseLcm 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10
    104 1 61 100 modulus_9_P_baseLcm_p_gt_10 primes_9_P_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B97`
(`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3804`,
`20` primes in `[97..193]`). -/
theorem lonelyRunnerPosInt_W_9_P_baseLcm_B97 {S₁ : ℕ}
    (hD : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_9_P_baseLcm_B97.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_9 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_9 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_9 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_9_P_baseLcm, ∀ v : Fin 9 → ℕ, ∀ k₀ : Fin 9, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_9 : ℝ) →
      (∀ q ∈ primes_9_P_baseLcm_B97.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_9_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / (9 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_9 tables_9_P_baseLcm
    StagedCellsLow.strictDmaxBScen_9 B_target_9_P_baseLcm B_scen_9_P_baseLcm 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97
    104 1 61 100 modulus_9_P_baseLcm_B97 primes_9_P_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3804`,
`19` primes in `[137..233]`). -/
theorem lonelyRunnerPosInt_W_9_P_baseLcm_B137 {S₁ : ℕ}
    (hD : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_9_P_baseLcm_B137.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_9 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_9 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_9 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_9_P_baseLcm, ∀ v : Fin 9 → ℕ, ∀ k₀ : Fin 9, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_9 : ℝ) →
      (∀ q ∈ primes_9_P_baseLcm_B137.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_9_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / (9 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_9 tables_9_P_baseLcm
    StagedCellsLow.strictDmaxBScen_9 B_target_9_P_baseLcm B_scen_9_P_baseLcm 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137
    104 1 61 100 modulus_9_P_baseLcm_B137 primes_9_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_P_baseLcm

/-! ### `n = 9` (`k = 10`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 92.4831`, `B_target = 92.499`, `2` intervals) -/

section Track_9_B_baseLcm

def B_scen_9_B_baseLcm : ℚ := (10913 : ℚ) / 118
def B_target_9_B_baseLcm : ℚ := (92499 : ℚ) / 1000
theorem B_scen_le_target_9_B_baseLcm : B_scen_9_B_baseLcm ≤ B_target_9_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_10` (`22` primes, `[11..103]`). -/
def primes_9_B_baseLcm_p_gt_10 : List ℕ := [
  11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103
]
def NQ_9_B_baseLcm_p_gt_10 : ℕ := 6011233967149179993159529232754951979
def modulus_9_B_baseLcm_p_gt_10 : ℕ := 15148309597215933582762013666542478987080

theorem primes_9_B_baseLcm_p_gt_10_prod_eq : (primes_9_B_baseLcm_p_gt_10.prod : ℕ) = NQ_9_B_baseLcm_p_gt_10 := by decide +kernel

theorem primes_9_B_baseLcm_p_gt_10_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 93 16 31 1000 modulus_9_B_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_p_gt_10 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 93 16 31 1000 modulus_9_B_baseLcm_p_gt_10
    primes_9_B_baseLcm_p_gt_10_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B97` (`18` primes, `[97..181]`). -/
def primes_9_B_baseLcm_B97 : List ℕ := [
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181
]
def NQ_9_B_baseLcm_B97 : ℕ := 227077491789138109476111510865509965459
def modulus_9_B_baseLcm_B97 : ℕ := 572235279308628035879801007381085112956680

theorem primes_9_B_baseLcm_B97_prod_eq : (primes_9_B_baseLcm_B97.prod : ℕ) = NQ_9_B_baseLcm_B97 := by decide +kernel

theorem primes_9_B_baseLcm_B97_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 93 1 50 100 modulus_9_B_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B97 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 93 1 50 100 modulus_9_B_baseLcm_B97
    primes_9_B_baseLcm_B97_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B137` (`17` primes, `[137..227]`). -/
def primes_9_B_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227
]
def NQ_9_B_baseLcm_B137 : ℕ := 158417506949057153790529326251730861097
def modulus_9_B_baseLcm_B137 : ℕ := 399212117511624027552133902154361769964440

theorem primes_9_B_baseLcm_B137_prod_eq : (primes_9_B_baseLcm_B137.prod : ℕ) = NQ_9_B_baseLcm_B137 := by decide +kernel

theorem primes_9_B_baseLcm_B137_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 93 1 50 100 modulus_9_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B137 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 93 1 50 100 modulus_9_B_baseLcm_B137
    primes_9_B_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_B_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(3721 : ℚ) / 1677025, (17689 : ℚ) / 874225, (25921 : ℚ) / 632025, (546121 : ℚ) / 7317025, (677329 : ℚ) / 5221225, (808201 : ℚ) / 3629025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (6 : ℚ) / 361, (8 : ℚ) / 361, (4 : ℚ) / 119, (13 : ℚ) / 236, (9 : ℚ) / 121, (12 : ℚ) / 121, (34 : ℚ) / 101], (10543 : ℚ) / 114, ⟨184, 18, (55 : ℚ) / 57⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/4]` (`B ≤ 92.4825`). -/
theorem cells_9_B_baseLcm_i0_ok :
            cells_9_B_baseLcm_i0.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def cells_9_B_baseLcm_i1 : List CellRow := [
  ⟨0, 8, 1, (3240 : ℚ) / 4999, [(9 : ℚ) / 4225, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (769129 : ℚ) / 4060225, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (6 : ℚ) / 403, (8 : ℚ) / 403, (11 : ℚ) / 393, (11 : ℚ) / 254, (16 : ℚ) / 197, (14 : ℚ) / 123, (34 : ℚ) / 101], (10913 : ℚ) / 118, ⟨184, 18, (57 : ℚ) / 59⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 9/2]` (`B ≤ 92.4831`). -/
theorem cells_9_B_baseLcm_i1_ok :
            cells_9_B_baseLcm_i1.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def prevCells_9_B_baseLcm_i1_s3 : List CellRow := [
  ⟨0, 8, 1, (3240 : ℚ) / 4999, [(9 : ℚ) / 4225, (62001 : ℚ) / 3822025, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (2809 : ℚ) / 18225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (28 : ℚ) / 1987, (7 : ℚ) / 339, (11 : ℚ) / 393, (7 : ℚ) / 183, (28 : ℚ) / 549, (27 : ℚ) / 218, (38 : ℚ) / 105], (190537649 : ℚ) / 2016256, ⟨188, 20, (1009585 : ℚ) / 1008128⟩⟩
]

theorem prevCells_9_B_baseLcm_i1_s3_ok :
    prevCells_9_B_baseLcm_i1_s3.all (checkCellRow 9 ((190537649 : ℚ) / 2016256)) = true := by
  decide +kernel

def lam_9_B_baseLcm_i1_s3 : List (ℕ × ℚ) := [(0, (659238785316 : ℚ))]

theorem lam_9_B_baseLcm_i1_s3_ok :
    prevCells_9_B_baseLcm_i1_s3.all (checkCellLambdaRow lam_9_B_baseLcm_i1_s3) = true := by
  decide +kernel

def dmaxW_9_B_baseLcm_i1_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 7, 270, 2, (69169 : ℚ) / 3553225, (1 : ℚ), ⟨175, 18, (3 : ℚ) / 68⟩⟩
]

theorem dmaxW_9_B_baseLcm_i1_s3_ok :
    dmaxW_9_B_baseLcm_i1_s3.all (checkDmaxWitnessCellRowQ 128 9 (GcdShiftGen.dmaxTable 9) StagedCellsLow.sharpM_9 B_target_9_B_baseLcm lam_9_B_baseLcm_i1_s3) = true := by
  decide +kernel

def B_prior_9_B_baseLcm_i1_s3 : ℚ := (190537649 : ℚ) / 2016256

def pdW_9_B_baseLcm_i1_s3 : List PddWitness := [
  ⟨2, 5, 270, (7 : ℚ) / 2, ⟨188, 18, (72 : ℚ) / 113⟩, 95, 1, 49, 100⟩,
  ⟨2, 6, 270, (3 : ℚ), ⟨183, 18, (199 : ℚ) / 200⟩, 95, 1, 49, 100⟩,
  ⟨6, 2, 109, (45 : ℚ), ⟨188, 18, (21 : ℚ) / 59⟩, 95, 4, 124, 1000⟩,
  ⟨6, 3, 109, (22 : ℚ), ⟨178, 18, (45 : ℚ) / 94⟩, 95, 1, 49, 100⟩,
  ⟨7, 2, 43, (47 : ℚ), ⟨187, 18, (45 : ℚ) / 103⟩, 95, 4, 12, 100⟩
]

theorem pdW_9_B_baseLcm_i1_s3_ok :
    pdW_9_B_baseLcm_i1_s3.all (checkPddWitnessRowQ 128 9 B_prior_9_B_baseLcm_i1_s3 StagedCellsLow.sharpM_9 lam_9_B_baseLcm_i1_s3 NQ_9_B_baseLcm_p_gt_10 facsBase_9) = true := by
  decide +kernel

def tables_9_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 4, cells_9_B_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 4, (9 : ℚ) / 2, cells_9_B_baseLcm_i1⟩
]

theorem tables_9_B_baseLcm_cover :
    checkWCover 9 (tables_9_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_9_B_baseLcm_all_ok :
    ∀ t ∈ tables_9_B_baseLcm, t.rows.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
  intro t ht
  simp only [tables_9_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cells_9_B_baseLcm_i0_ok
  · exact cells_9_B_baseLcm_i1_ok

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_10`
(`D = 2520`, `B_scen = 92.4831`, `B_target = 92.499`,
`22` primes in `[11..103]`). -/
theorem lonelyRunnerPosInt_W_9_B_baseLcm_p_gt_10 {S₁ : ℕ}
    (hD : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_9_B_baseLcm_p_gt_10.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_9 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_9 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_9 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_9_B_baseLcm, ∀ v : Fin 9 → ℕ, ∀ k₀ : Fin 9, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_9 : ℝ) →
      (∀ q ∈ primes_9_B_baseLcm_p_gt_10.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_9_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / (9 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_9 tables_9_B_baseLcm
    StagedCellsLow.B_allok_9 B_target_9_B_baseLcm B_scen_9_B_baseLcm 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10
    93 16 31 1000 modulus_9_B_baseLcm_p_gt_10 primes_9_B_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B97`
(`D = 2520`, `B_scen = 92.4831`, `B_target = 92.499`,
`18` primes in `[97..181]`). -/
theorem lonelyRunnerPosInt_W_9_B_baseLcm_B97 {S₁ : ℕ}
    (hD : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_9_B_baseLcm_B97.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_9 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_9 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_9 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_9_B_baseLcm, ∀ v : Fin 9 → ℕ, ∀ k₀ : Fin 9, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_9 : ℝ) →
      (∀ q ∈ primes_9_B_baseLcm_B97.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_9_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / (9 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_9 tables_9_B_baseLcm
    StagedCellsLow.B_allok_9 B_target_9_B_baseLcm B_scen_9_B_baseLcm 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97
    93 1 50 100 modulus_9_B_baseLcm_B97 primes_9_B_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 2520`, `B_scen = 92.4831`, `B_target = 92.499`,
`17` primes in `[137..227]`). -/
theorem lonelyRunnerPosInt_W_9_B_baseLcm_B137 {S₁ : ℕ}
    (hD : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2520 ∣ speedProd v)
    (hq : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_9_B_baseLcm_B137.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_9 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 9 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_9 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_9 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_9_B_baseLcm, ∀ v : Fin 9 → ℕ, ∀ k₀ : Fin 9, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_9 : ℝ) →
      (∀ q ∈ primes_9_B_baseLcm_B137.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_9_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / (9 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_9 tables_9_B_baseLcm
    StagedCellsLow.B_allok_9 B_target_9_B_baseLcm B_scen_9_B_baseLcm 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137
    93 1 50 100 modulus_9_B_baseLcm_B137 primes_9_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_B_baseLcm

/-! ### `n = 10` (`k = 11`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 137.5368`, `B_target = 137.5397`, `5` intervals) -/

section Track_10_P_baseLcm

def B_scen_10_P_baseLcm : ℚ := (18705 : ℚ) / 136
def B_target_10_P_baseLcm : ℚ := (1375397 : ℚ) / 10000
theorem B_scen_le_target_10_P_baseLcm : B_scen_10_P_baseLcm ≤ B_target_10_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_11` (`31` primes, `[13..151]`). -/
def primes_10_P_baseLcm_p_gt_11 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151
]
def NQ_10_P_baseLcm_p_gt_11 : ℕ := 97540924238887955553632136895667533052244659464223612161
def modulus_10_P_baseLcm_p_gt_11 : ℕ := 2703834419901974127946682834747904016208221960348278529102920

theorem primes_10_P_baseLcm_p_gt_11_prod_eq : (primes_10_P_baseLcm_p_gt_11.prod : ℕ) = NQ_10_P_baseLcm_p_gt_11 := by decide +kernel

theorem primes_10_P_baseLcm_p_gt_11_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 138 1 46 100 modulus_10_P_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_p_gt_11 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 138 1 46 100 modulus_10_P_baseLcm_p_gt_11
    primes_10_P_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B113` (`25` primes, `[113..251]`). -/
def primes_10_P_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251
]
def NQ_10_P_baseLcm_B113 : ℕ := 229740045575186504590373882911756203178978206162918390101
def modulus_10_P_baseLcm_B113 : ℕ := 6368394063344169907245164034313881952121275874836097773599720

theorem primes_10_P_baseLcm_B113_prod_eq : (primes_10_P_baseLcm_B113.prod : ℕ) = NQ_10_P_baseLcm_B113 := by decide +kernel

theorem primes_10_P_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 138 1 46 100 modulus_10_P_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_B113 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 138 1 46 100 modulus_10_P_baseLcm_B113
    primes_10_P_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_P_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (2916 : ℚ) / 450241, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (3709476 : ℚ) / 23961025, (268324 : ℚ) / 1046529, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (2 : ℚ) / 413, (11 : ℚ) / 1198, (2 : ℚ) / 127, (5 : ℚ) / 204, (14 : ℚ) / 367, (17 : ℚ) / 280, (13 : ℚ) / 128, (45 : ℚ) / 109], (18705 : ℚ) / 136, ⟨275, 18, (5 : ℚ) / 68⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 137.5368`). -/
theorem cells_10_P_baseLcm_i0_ok :
            cells_10_P_baseLcm_i0.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def prevCells_10_P_baseLcm_i0_s2 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (656100 : ℚ) / 121727089, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (605284 : ℚ) / 12006225, (3090564 : ℚ) / 33860761, (52900 : ℚ) / 450241, (256 : ℚ) / 1089, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (4 : ℚ) / 1065, (5 : ℚ) / 487, (6 : ℚ) / 403, (8 : ℚ) / 403, (5 : ℚ) / 174, (10 : ℚ) / 261, (59 : ℚ) / 502, (33 : ℚ) / 76], (17363 : ℚ) / 122, ⟨284, 18, (39 : ℚ) / 61⟩⟩
]

theorem prevCells_10_P_baseLcm_i0_s2_ok :
    prevCells_10_P_baseLcm_i0_s2.all (checkCellRow 10 ((17363 : ℚ) / 122)) = true := by
  decide +kernel

def lam_10_P_baseLcm_i0_s2 : List (ℕ × ℚ) := [(0, (956781544936540 : ℚ))]

theorem lam_10_P_baseLcm_i0_s2_ok :
    prevCells_10_P_baseLcm_i0_s2.all (checkCellLambdaRow lam_10_P_baseLcm_i0_s2) = true := by
  decide +kernel

def dmaxW_10_P_baseLcm_i0_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 8, 176, 2, (2916 : ℚ) / 450241, (1 : ℚ), ⟨246, 18, (51 : ℚ) / 52⟩⟩
]

theorem dmaxW_10_P_baseLcm_i0_s2_ok :
    dmaxW_10_P_baseLcm_i0_s2.all (checkDmaxWitnessCellRowQ 128 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_P_baseLcm lam_10_P_baseLcm_i0_s2) = true := by
  decide +kernel

def B_prior_10_P_baseLcm_i0_s2 : ℚ := (17363 : ℚ) / 122

def pdW_10_P_baseLcm_i0_s2 : List PddWitness := [
  ⟨2, 6, 176, (5 : ℚ), ⟨270, 18, (5 : ℚ) / 33⟩, 143, 1, 68, 100⟩,
  ⟨2, 7, 176, (5 : ℚ), ⟨265, 18, (69 : ℚ) / 71⟩, 143, 1, 68, 100⟩,
  ⟨5, 3, 156, (88 : ℚ), ⟨271, 18, (77 : ℚ) / 79⟩, 143, 1, 68, 100⟩,
  ⟨5, 4, 156, (106 : ℚ), ⟨266, 18, (23 : ℚ) / 32⟩, 143, 1, 68, 100⟩,
  ⟨5, 5, 156, (127 : ℚ), ⟨261, 18, (64 : ℚ) / 71⟩, 143, 1, 68, 100⟩,
  ⟨6, 3, 116, (192 : ℚ), ⟨271, 18, (28 : ℚ) / 83⟩, 143, 1, 68, 100⟩,
  ⟨6, 4, 116, (247 : ℚ), ⟨266, 18, (17 : ℚ) / 43⟩, 143, 1, 68, 100⟩,
  ⟨7, 2, 67, (302 : ℚ), ⟨277, 18, (21 : ℚ) / 32⟩, 143, 1, 68, 100⟩,
  ⟨7, 3, 67, (314 : ℚ), ⟨271, 18, (9 : ℚ) / 73⟩, 143, 1, 68, 100⟩,
  ⟨8, 2, 12, (316 : ℚ), ⟨277, 18, (22 : ℚ) / 41⟩, 143, 1, 68, 100⟩
]

theorem pdW_10_P_baseLcm_i0_s2_ok :
    pdW_10_P_baseLcm_i0_s2.all (checkPddWitnessRowQ 128 10 B_prior_10_P_baseLcm_i0_s2 StagedCellsLow.sharpM_10 lam_10_P_baseLcm_i0_s2 NQ_10_P_baseLcm_p_gt_11 facsBase_10) = true := by
  decide +kernel

def cells_10_P_baseLcm_i1 : List CellRow := [
  ⟨0, 9, 1, (20000 : ℚ) / 24383, [(16 : ℚ) / 9801, (2916 : ℚ) / 450241, (1304164 : ℚ) / 84768849, (1909924 : ℚ) / 62204769, (2515396 : ℚ) / 45765225, (3104644 : ℚ) / 33605209, (3678724 : ℚ) / 24393721, (4268356 : ℚ) / 17015625, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (2 : ℚ) / 413, (7 : ℚ) / 786, (7 : ℚ) / 457, (9 : ℚ) / 371, (11 : ℚ) / 294, (8 : ℚ) / 137, (1 : ℚ) / 10, (41 : ℚ) / 98], (6732 : ℚ) / 49, ⟨274, 18, (38 : ℚ) / 49⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 137.3878`). -/
theorem cells_10_P_baseLcm_i1_ok :
            cells_10_P_baseLcm_i1.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def cells_10_P_baseLcm_i2 : List CellRow := [
  ⟨0, 9, 1, (5000 : ℚ) / 7089, [(16 : ℚ) / 9801, (2916 : ℚ) / 450241, (1285956 : ℚ) / 85581001, (1887876 : ℚ) / 62900761, (155236 : ℚ) / 2907025, (191844 : ℚ) / 2140369, (3648100 : ℚ) / 24830289, (4235364 : ℚ) / 17380561, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (2 : ℚ) / 413, (1 : ℚ) / 117, (4 : ℚ) / 267, (9 : ℚ) / 385, (18 : ℚ) / 497, (13 : ℚ) / 227, (53 : ℚ) / 548, (20 : ℚ) / 47], (11823 : ℚ) / 86, ⟨274, 18, (41 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 19/16]` (`B ≤ 137.4767`). -/
theorem cells_10_P_baseLcm_i2_ok :
            cells_10_P_baseLcm_i2.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def cells_10_P_baseLcm_i3 : List CellRow := [
  ⟨0, 9, 1, (2500 : ℚ) / 4321, [(264196 : ℚ) / 160300921, (2916 : ℚ) / 450241, (4900 : ℚ) / 339889, (1764 : ℚ) / 64009, (2390116 : ℚ) / 48790225, (2965284 : ℚ) / 36204289, (3541924 : ℚ) / 26388769, (1085764 : ℚ) / 4052169, (81 : ℚ) / 121], [(1 : ℚ) / 607, (5 : ℚ) / 1036, (1 : ℚ) / 126, (8 : ℚ) / 609, (3 : ℚ) / 140, (13 : ℚ) / 395, (17 : ℚ) / 325, (23 : ℚ) / 172, (55 : ℚ) / 137], (12377 : ℚ) / 90, ⟨275, 18, (2 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 2/1]` (`B ≤ 137.5222`). -/
theorem cells_10_P_baseLcm_i3_ok :
            cells_10_P_baseLcm_i3.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def cells_10_P_baseLcm_i4 : List CellRow := [
  ⟨0, 9, 1, (10000 : ℚ) / 32611, [(16 : ℚ) / 9801, (6084 : ℚ) / 958441, (4900 : ℚ) / 339889, (1779556 : ℚ) / 66438801, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (256 : ℚ) / 1089, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (6 : ℚ) / 1273, (16 : ℚ) / 1983, (7 : ℚ) / 566, (5 : ℚ) / 264, (7 : ℚ) / 240, (33 : ℚ) / 775, (59 : ℚ) / 502, (33 : ℚ) / 76], (2333 : ℚ) / 17, ⟨274, 18, (8 : ℚ) / 17⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[2/1, 5/1]` (`B ≤ 137.2353`). -/
theorem cells_10_P_baseLcm_i4_ok :
            cells_10_P_baseLcm_i4.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def tables_10_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_10_P_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_10_P_baseLcm_i1⟩,
  ⟨(1 : ℚ), (19 : ℚ) / 16, cells_10_P_baseLcm_i2⟩,
  ⟨(19 : ℚ) / 16, (2 : ℚ), cells_10_P_baseLcm_i3⟩,
  ⟨(2 : ℚ), (5 : ℚ), cells_10_P_baseLcm_i4⟩
]

theorem tables_10_P_baseLcm_cover :
    checkWCover 10 (tables_10_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_10_P_baseLcm_all_ok :
    ∀ t ∈ tables_10_P_baseLcm, t.rows.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
  intro t ht
  simp only [tables_10_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_10_P_baseLcm_i0_ok
  · exact cells_10_P_baseLcm_i1_ok
  · exact cells_10_P_baseLcm_i2_ok
  · exact cells_10_P_baseLcm_i3_ok
  · exact cells_10_P_baseLcm_i4_ok

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_11`
(`D = 27720`, `B_scen = 137.5368`, `B_target = 137.5397`,
`31` primes in `[13..151]`). -/
theorem lonelyRunnerPosInt_W_10_P_baseLcm_p_gt_11 {S₁ : ℕ}
    (hD : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_10_P_baseLcm_p_gt_11.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_10 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_10 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_10 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_10_P_baseLcm, ∀ v : Fin 10 → ℕ, ∀ k₀ : Fin 10, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_10 : ℝ) →
      (∀ q ∈ primes_10_P_baseLcm_p_gt_11.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_10_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / (10 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_10 tables_10_P_baseLcm
    StagedCellsLow.strictDmaxBScen_10 B_target_10_P_baseLcm B_scen_10_P_baseLcm 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11
    138 1 46 100 modulus_10_P_baseLcm_p_gt_11 primes_10_P_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `P/baseLcm/B113`
(`D = 27720`, `B_scen = 137.5368`, `B_target = 137.5397`,
`25` primes in `[113..251]`). -/
theorem lonelyRunnerPosInt_W_10_P_baseLcm_B113 {S₁ : ℕ}
    (hD : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_10_P_baseLcm_B113.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_10 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_10 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_10 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_10_P_baseLcm, ∀ v : Fin 10 → ℕ, ∀ k₀ : Fin 10, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_10 : ℝ) →
      (∀ q ∈ primes_10_P_baseLcm_B113.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_10_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / (10 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_10 tables_10_P_baseLcm
    StagedCellsLow.strictDmaxBScen_10 B_target_10_P_baseLcm B_scen_10_P_baseLcm 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113
    138 1 46 100 modulus_10_P_baseLcm_B113 primes_10_P_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_10_P_baseLcm

/-! ### `n = 10` (`k = 11`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 123.3548`, `B_target = 123.3651`, `4` intervals) -/

section Track_10_B_baseLcm

def B_scen_10_B_baseLcm : ℚ := (3824 : ℚ) / 31
def B_target_10_B_baseLcm : ℚ := (1233651 : ℚ) / 10000
theorem B_scen_le_target_10_B_baseLcm : B_scen_10_B_baseLcm ≤ B_target_10_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_11` (`28` primes, `[13..137]`). -/
def primes_10_B_baseLcm_p_gt_11 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137
]
def NQ_10_B_baseLcm_p_gt_11 : ℕ := 31189531441649350859600838181350836392806797636801
def modulus_10_B_baseLcm_p_gt_11 : ℕ := 864573811562520005828135234387045184808604430492123720

theorem primes_10_B_baseLcm_p_gt_11_prod_eq : (primes_10_B_baseLcm_p_gt_11.prod : ℕ) = NQ_10_B_baseLcm_p_gt_11 := by decide +kernel

theorem primes_10_B_baseLcm_p_gt_11_primeCert_ok :
    checkPrimeCert 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11 124 1 63 100 modulus_10_B_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_B_baseLcm_p_gt_11 :
    (B_target_10_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_B_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11 124 1 63 100 modulus_10_B_baseLcm_p_gt_11
    primes_10_B_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B113` (`22` primes, `[113..233]`). -/
def primes_10_B_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233
]
def NQ_10_B_baseLcm_B113 : ℕ := 15890883285392536667017852506137619225971387020049
def modulus_10_B_baseLcm_B113 : ℕ := 440495284671081116409734871470134804943926848195758280

theorem primes_10_B_baseLcm_B113_prod_eq : (primes_10_B_baseLcm_B113.prod : ℕ) = NQ_10_B_baseLcm_B113 := by decide +kernel

theorem primes_10_B_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113 124 1 63 100 modulus_10_B_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_B_baseLcm_B113 :
    (B_target_10_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_B_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113 124 1 63 100 modulus_10_B_baseLcm_B113
    primes_10_B_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_B_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(264196 : ℚ) / 160300921, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (3709476 : ℚ) / 23961025, (268324 : ℚ) / 1046529, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(1 : ℚ) / 607, (7 : ℚ) / 549, (11 : ℚ) / 647, (5 : ℚ) / 204, (14 : ℚ) / 367, (9 : ℚ) / 163, (12 : ℚ) / 163, (16 : ℚ) / 163, (39 : ℚ) / 112], (3824 : ℚ) / 31, ⟨246, 18, (22 : ℚ) / 31⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 123.3548`). -/
theorem cells_10_B_baseLcm_i0_ok :
            cells_10_B_baseLcm_i0.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def prevCells_10_B_baseLcm_i0_s6 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (900 : ℚ) / 5929, (268324 : ℚ) / 1046529, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (8 : ℚ) / 627, (9 : ℚ) / 529, (5 : ℚ) / 204, (14 : ℚ) / 367, (9 : ℚ) / 163, (12 : ℚ) / 163, (16 : ℚ) / 163, (39 : ℚ) / 112], (8761 : ℚ) / 71, ⟨246, 18, (56 : ℚ) / 71⟩⟩
]

theorem prevCells_10_B_baseLcm_i0_s6_ok :
    prevCells_10_B_baseLcm_i0_s6.all (checkCellRow 10 ((8761 : ℚ) / 71)) = true := by
  decide +kernel

def lam_10_B_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (21726293951591 : ℚ))]

theorem lam_10_B_baseLcm_i0_s6_ok :
    prevCells_10_B_baseLcm_i0_s6.all (checkCellLambdaRow lam_10_B_baseLcm_i0_s6) = true := by
  decide +kernel

def dmaxW_10_B_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 8, 129, 2, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨244, 18, (11 : ℚ) / 74⟩⟩,
  ⟨1, 9, 129, 1, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨229, 18, (21 : ℚ) / 31⟩⟩
]

theorem dmaxW_10_B_baseLcm_i0_s6_ok :
    dmaxW_10_B_baseLcm_i0_s6.all (checkDmaxWitnessCellRowQ 128 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_B_baseLcm lam_10_B_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_10_B_baseLcm_i0_s6 : ℚ := (8761 : ℚ) / 71

def pdW_10_B_baseLcm_i0_s6 : List PddWitness := [
  ⟨6, 2, 195, (26 : ℚ), ⟨238, 18, (9 : ℚ) / 109⟩, 124, 1, 60, 100⟩,
  ⟨6, 3, 195, (42 : ℚ), ⟨233, 18, (80 : ℚ) / 241⟩, 124, 1, 60, 100⟩,
  ⟨6, 4, 195, (56 : ℚ), ⟨228, 18, (5 : ℚ) / 8⟩, 124, 1, 60, 100⟩
]

theorem pdW_10_B_baseLcm_i0_s6_ok :
    pdW_10_B_baseLcm_i0_s6.all (checkPddWitnessRowQ 128 10 B_prior_10_B_baseLcm_i0_s6 StagedCellsLow.sharpM_10 lam_10_B_baseLcm_i0_s6 NQ_10_B_baseLcm_p_gt_11 facsBase_10) = true := by
  decide +kernel

def cells_10_B_baseLcm_i1 : List CellRow := [
  ⟨0, 9, 1, (20000 : ℚ) / 24383, [(264196 : ℚ) / 160300921, (320356 : ℚ) / 21446161, (470596 : ℚ) / 15768841, (2477476 : ℚ) / 46662561, (3062500 : ℚ) / 34374769, (910116 : ℚ) / 6235009, (264196 : ℚ) / 1092025, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(1 : ℚ) / 607, (9 : ℚ) / 745, (12 : ℚ) / 745, (32 : ℚ) / 1377, (14 : ℚ) / 389, (7 : ℚ) / 124, (7 : ℚ) / 93, (28 : ℚ) / 279, (39 : ℚ) / 112], (25405 : ℚ) / 206, ⟨246, 18, (67 : ℚ) / 103⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 5/4]` (`B ≤ 123.3252`). -/
theorem cells_10_B_baseLcm_i1_ok :
            cells_10_B_baseLcm_i1.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def cells_10_B_baseLcm_i2 : List CellRow := [
  ⟨0, 9, 1, (5000 : ℚ) / 9177, [(264196 : ℚ) / 160300921, (4900 : ℚ) / 339889, (111556 : ℚ) / 4141225, (586756 : ℚ) / 12467961, (2924100 : ℚ) / 37002889, (54756 : ℚ) / 421201, (2116 : ℚ) / 9801, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(1 : ℚ) / 607, (7 : ℚ) / 646, (5 : ℚ) / 346, (7 : ℚ) / 348, (10 : ℚ) / 313, (8 : ℚ) / 157, (19 : ℚ) / 232, (19 : ℚ) / 174, (39 : ℚ) / 112], (4564 : ℚ) / 37, ⟨246, 18, (26 : ℚ) / 37⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 5/2]` (`B ≤ 123.3514`). -/
theorem cells_10_B_baseLcm_i2_ok :
            cells_10_B_baseLcm_i2.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def cells_10_B_baseLcm_i3 : List CellRow := [
  ⟨0, 9, 1, (800 : ℚ) / 3497, [(16 : ℚ) / 9801, (272484 : ℚ) / 23746129, (1758276 : ℚ) / 67158025, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (14884 : ℚ) / 88209, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (8 : ℚ) / 813, (7 : ℚ) / 477, (10 : ℚ) / 511, (7 : ℚ) / 240, (8 : ℚ) / 199, (23 : ℚ) / 429, (30 : ℚ) / 233, (29 : ℚ) / 78], (13443 : ℚ) / 110, ⟨244, 18, (23 : ℚ) / 55⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/2, 5/1]` (`B ≤ 122.2091`). -/
theorem cells_10_B_baseLcm_i3_ok :
            cells_10_B_baseLcm_i3.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def tables_10_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_10_B_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (5 : ℚ) / 4, cells_10_B_baseLcm_i1⟩,
  ⟨(5 : ℚ) / 4, (5 : ℚ) / 2, cells_10_B_baseLcm_i2⟩,
  ⟨(5 : ℚ) / 2, (5 : ℚ), cells_10_B_baseLcm_i3⟩
]

theorem tables_10_B_baseLcm_cover :
    checkWCover 10 (tables_10_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_10_B_baseLcm_all_ok :
    ∀ t ∈ tables_10_B_baseLcm, t.rows.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
  intro t ht
  simp only [tables_10_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_10_B_baseLcm_i0_ok
  · exact cells_10_B_baseLcm_i1_ok
  · exact cells_10_B_baseLcm_i2_ok
  · exact cells_10_B_baseLcm_i3_ok

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_11`
(`D = 27720`, `B_scen = 123.3548`, `B_target = 123.3651`,
`28` primes in `[13..137]`). -/
theorem lonelyRunnerPosInt_W_10_B_baseLcm_p_gt_11 {S₁ : ℕ}
    (hD : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_10_B_baseLcm_p_gt_11.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_10 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_10 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_10 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_10_B_baseLcm, ∀ v : Fin 10 → ℕ, ∀ k₀ : Fin 10, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_10 : ℝ) →
      (∀ q ∈ primes_10_B_baseLcm_p_gt_11.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_10_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / (10 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_10 tables_10_B_baseLcm
    StagedCellsLow.B_allok_10 B_target_10_B_baseLcm B_scen_10_B_baseLcm 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11
    124 1 63 100 modulus_10_B_baseLcm_p_gt_11 primes_10_B_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_B_baseLcm
    StagedCellsLow.allokCells_ok_10 tables_10_B_baseLcm_cover tables_10_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `B/baseLcm/B113`
(`D = 27720`, `B_scen = 123.3548`, `B_target = 123.3651`,
`22` primes in `[113..233]`). -/
theorem lonelyRunnerPosInt_W_10_B_baseLcm_B113 {S₁ : ℕ}
    (hD : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_10_B_baseLcm_B113.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_10 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 10 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_10 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_10 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_10_B_baseLcm, ∀ v : Fin 10 → ℕ, ∀ k₀ : Fin 10, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_10 : ℝ) →
      (∀ q ∈ primes_10_B_baseLcm_B113.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_10_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / (10 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_10 tables_10_B_baseLcm
    StagedCellsLow.B_allok_10 B_target_10_B_baseLcm B_scen_10_B_baseLcm 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113
    124 1 63 100 modulus_10_B_baseLcm_B113 primes_10_B_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_B_baseLcm
    StagedCellsLow.allokCells_ok_10 tables_10_B_baseLcm_cover tables_10_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_10_B_baseLcm

/-! ### `n = 11` (`k = 12`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 177.4342`, `B_target = 177.4459`, `6` intervals) -/

section Track_11_P_baseLcm

def B_scen_11_P_baseLcm : ℚ := (13485 : ℚ) / 76
def B_target_11_P_baseLcm : ℚ := (1774459 : ℚ) / 10000
theorem B_scen_le_target_11_P_baseLcm : B_scen_11_P_baseLcm ≤ B_target_11_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_12` (`38` primes, `[13..193]`). -/
def primes_11_P_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193
]
def NQ_11_P_baseLcm_p_gt_12 : ℕ := 4533205203729573516528030338238440501315434101659171980227932925391066543
def modulus_11_P_baseLcm_p_gt_12 : ℕ := 125660448247383777878157000975969570696463833297992247291918300691840364571960

theorem primes_11_P_baseLcm_p_gt_12_prod_eq : (primes_11_P_baseLcm_p_gt_12.prod : ℕ) = NQ_11_P_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_P_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 178 4 13 100 modulus_11_P_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_p_gt_12 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 178 4 13 100 modulus_11_P_baseLcm_p_gt_12
    primes_11_P_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B47` (`35` primes, `[47..227]`). -/
def primes_11_P_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227
]
def NQ_11_P_baseLcm_B47 : ℕ := 6368014138049675051787843595335525837466033084509148912410463104418984837
def modulus_11_P_baseLcm_B47 : ℕ := 176521351906736992435559024462700776214558437102593607852018037254494259681640

theorem primes_11_P_baseLcm_B47_prod_eq : (primes_11_P_baseLcm_B47.prod : ℕ) = NQ_11_P_baseLcm_B47 := by decide +kernel

theorem primes_11_P_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 178 1 55 100 modulus_11_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B47 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 178 1 55 100 modulus_11_P_baseLcm_B47
    primes_11_P_baseLcm_B47_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B137` (`32` primes, `[137..311]`). -/
def primes_11_P_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311
]
def NQ_11_P_baseLcm_B137 : ℕ := 371050135773072183173603421545293047846486740373564243612520331884726384859
def modulus_11_P_baseLcm_B137 : ℕ := 10285509763629560917572286845235523286304612443155200832939063599844615388291480

theorem primes_11_P_baseLcm_B137_prod_eq : (primes_11_P_baseLcm_B137.prod : ℕ) = NQ_11_P_baseLcm_B137 := by decide +kernel

theorem primes_11_P_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 178 1 55 100 modulus_11_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B137 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 178 1 55 100 modulus_11_P_baseLcm_B137
    primes_11_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_P_baseLcm_i0 : List CellRow := [
  ⟨0, 10, 1, (242 : ℚ) / 265, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (368449 : ℚ) / 31069476, (60025 : ℚ) / 2566404, (78961 : ℚ) / 1920996, (169 : ℚ) / 2500, (259081 : ℚ) / 2414916, (1194649 : ℚ) / 7064964, (9409 : ℚ) / 34596, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 291, (4 : ℚ) / 347, (11 : ℚ) / 621, (4 : ℚ) / 151, (5 : ℚ) / 126, (11 : ℚ) / 178, (18 : ℚ) / 175, (49 : ℚ) / 116], (40095 : ℚ) / 226, ⟨354, 18, (93 : ℚ) / 113⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 177.4115`). -/
theorem cells_11_P_baseLcm_i0_ok :
            cells_11_P_baseLcm_i0.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i1 : List CellRow := [
  ⟨0, 10, 1, (24200 : ℚ) / 31807, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257, (13 : ℚ) / 215, (30 : ℚ) / 299, (104 : ℚ) / 243], (22849 : ℚ) / 129, ⟨354, 18, (32 : ℚ) / 129⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 177.124`). -/
theorem cells_11_P_baseLcm_i1_ok :
            cells_11_P_baseLcm_i1.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i2 : List CellRow := [
  ⟨0, 10, 1, (24200 : ℚ) / 37381, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436, (1338649 : ℚ) / 5171076, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771, (11 : ℚ) / 435, (15 : ℚ) / 398, (7 : ℚ) / 120, (31 : ℚ) / 316, (27 : ℚ) / 62], (14893 : ℚ) / 84, ⟨354, 18, (25 : ℚ) / 42⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 19/16]` (`B ≤ 177.2976`). -/
theorem cells_11_P_baseLcm_i2_ok :
            cells_11_P_baseLcm_i2.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i3 : List CellRow := [
  ⟨0, 10, 1, (24200 : ℚ) / 46287, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284, (1371241 : ℚ) / 4796100, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314, (19 : ℚ) / 139, (29 : ℚ) / 71], (15247 : ℚ) / 86, ⟨354, 18, (25 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 15/8]` (`B ≤ 177.2907`). -/
theorem cells_11_P_baseLcm_i3_ok :
            cells_11_P_baseLcm_i3.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i4 : List CellRow := [
  ⟨0, 10, 1, (12100 : ℚ) / 42599, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (801025 : ℚ) / 14791716, (60025 : ℚ) / 695556, (279841 : ℚ) / 2056356, (1343281 : ℚ) / 5116644, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (8 : ℚ) / 391, (8 : ℚ) / 249, (11 : ℚ) / 221, (11 : ℚ) / 87, (19 : ℚ) / 44], (13485 : ℚ) / 76, ⟨354, 18, (33 : ℚ) / 38⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 27/8]` (`B ≤ 177.4342`). -/
theorem cells_11_P_baseLcm_i4_ok :
            cells_11_P_baseLcm_i4.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def prevCells_11_P_baseLcm_i4_s2 : List CellRow := [
  ⟨0, 10, 1, (12100 : ℚ) / 42599, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (801025 : ℚ) / 14791716, (60025 : ℚ) / 695556, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4, (25 : ℚ) / 36], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (8 : ℚ) / 391, (15 : ℚ) / 499, (17 : ℚ) / 424, (24 : ℚ) / 191, (4 : ℚ) / 9], (11366 : ℚ) / 63, ⟨360, 18, (52 : ℚ) / 63⟩⟩
]

theorem prevCells_11_P_baseLcm_i4_s2_ok :
    prevCells_11_P_baseLcm_i4_s2.all (checkCellRow 11 ((11366 : ℚ) / 63)) = true := by
  decide +kernel

def lam_11_P_baseLcm_i4_s2 : List (ℕ × ℚ) := [(0, (300128034310996531 : ℚ))]

theorem lam_11_P_baseLcm_i4_s2_ok :
    prevCells_11_P_baseLcm_i4_s2.all (checkCellLambdaRow lam_11_P_baseLcm_i4_s2) = true := by
  decide +kernel

def dmaxW_11_P_baseLcm_i4_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 8, 201, 6, (208849 : ℚ) / 41912676, (1 : ℚ), ⟨351, 18, (29 : ℚ) / 74⟩⟩,
  ⟨2, 9, 201, 2, (208849 : ℚ) / 41912676, (1 : ℚ), ⟨327, 18, (13 : ℚ) / 56⟩⟩
]

theorem dmaxW_11_P_baseLcm_i4_s2_ok :
    dmaxW_11_P_baseLcm_i4_s2.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_P_baseLcm lam_11_P_baseLcm_i4_s2) = true := by
  decide +kernel

def B_prior_11_P_baseLcm_i4_s2 : ℚ := (11366 : ℚ) / 63

def pdW_11_P_baseLcm_i4_s2 : List PddWitness := [
  ⟨2, 7, 201, (4 : ℚ), ⟨349, 18, (80 : ℚ) / 83⟩, 181, 1, 58, 100⟩,
  ⟨8, 2, 34, (179 : ℚ), ⟨354, 18, (13 : ℚ) / 17⟩, 181, 1, 58, 100⟩,
  ⟨8, 3, 34, (429 : ℚ), ⟨347, 18, (9 : ℚ) / 43⟩, 181, 1, 58, 100⟩,
  ⟨9, 2, 7, (136 : ℚ), ⟨356, 18, (41 : ℚ) / 67⟩, 181, 1, 58, 100⟩
]

theorem pdW_11_P_baseLcm_i4_s2_ok :
    pdW_11_P_baseLcm_i4_s2.all (checkPddWitnessRowQ 128 11 B_prior_11_P_baseLcm_i4_s2 StagedCellsLow.sharpM_11 lam_11_P_baseLcm_i4_s2 NQ_11_P_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_P_baseLcm_i5 : List CellRow := [
  ⟨0, 10, 1, (968 : ℚ) / 8573, [(1 : ℚ) / 900, (167281 : ℚ) / 45724644, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 1178, (11 : ℚ) / 1552, (5 : ℚ) / 529, (5 : ℚ) / 371, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 269, (24 : ℚ) / 191, (4 : ℚ) / 9], (37477 : ℚ) / 214, ⟨350, 18, (27 : ℚ) / 107⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[27/8, 11/2]` (`B ≤ 175.1262`). -/
theorem cells_11_P_baseLcm_i5_ok :
            cells_11_P_baseLcm_i5.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def tables_11_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_11_P_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_11_P_baseLcm_i1⟩,
  ⟨(1 : ℚ), (19 : ℚ) / 16, cells_11_P_baseLcm_i2⟩,
  ⟨(19 : ℚ) / 16, (15 : ℚ) / 8, cells_11_P_baseLcm_i3⟩,
  ⟨(15 : ℚ) / 8, (27 : ℚ) / 8, cells_11_P_baseLcm_i4⟩,
  ⟨(27 : ℚ) / 8, (11 : ℚ) / 2, cells_11_P_baseLcm_i5⟩
]

theorem tables_11_P_baseLcm_cover :
    checkWCover 11 (tables_11_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_P_baseLcm_all_ok :
    ∀ t ∈ tables_11_P_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
  intro t ht
  simp only [tables_11_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_11_P_baseLcm_i0_ok
  · exact cells_11_P_baseLcm_i1_ok
  · exact cells_11_P_baseLcm_i2_ok
  · exact cells_11_P_baseLcm_i3_ok
  · exact cells_11_P_baseLcm_i4_ok
  · exact cells_11_P_baseLcm_i5_ok

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 177.4342`, `B_target = 177.4459`,
`38` primes in `[13..193]`). -/
theorem lonelyRunnerPosInt_W_11_P_baseLcm_p_gt_12 {S₁ : ℕ}
    (hD : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_P_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_11 : ℝ) →
      (∀ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_11 tables_11_P_baseLcm
    StagedCellsLow.strictDmaxBScen_11 B_target_11_P_baseLcm B_scen_11_P_baseLcm 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12
    178 4 13 100 modulus_11_P_baseLcm_p_gt_12 primes_11_P_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 27720`, `B_scen = 177.4342`, `B_target = 177.4459`,
`35` primes in `[47..227]`). -/
theorem lonelyRunnerPosInt_W_11_P_baseLcm_B47 {S₁ : ℕ}
    (hD : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_11_P_baseLcm_B47.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_P_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_11 : ℝ) →
      (∀ q ∈ primes_11_P_baseLcm_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_11 tables_11_P_baseLcm
    StagedCellsLow.strictDmaxBScen_11 B_target_11_P_baseLcm B_scen_11_P_baseLcm 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47
    178 1 55 100 modulus_11_P_baseLcm_B47 primes_11_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 27720`, `B_scen = 177.4342`, `B_target = 177.4459`,
`32` primes in `[137..311]`). -/
theorem lonelyRunnerPosInt_W_11_P_baseLcm_B137 {S₁ : ℕ}
    (hD : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_11_P_baseLcm_B137.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_P_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_11 : ℝ) →
      (∀ q ∈ primes_11_P_baseLcm_B137.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_11 tables_11_P_baseLcm
    StagedCellsLow.strictDmaxBScen_11 B_target_11_P_baseLcm B_scen_11_P_baseLcm 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137
    178 1 55 100 modulus_11_P_baseLcm_B137 primes_11_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_P_baseLcm

/-! ### `n = 11` (`k = 12`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2765`, `3` intervals) -/

section Track_11_B_baseLcm

def B_scen_11_B_baseLcm : ℚ := (19797 : ℚ) / 122
def B_target_11_B_baseLcm : ℚ := (324553 : ℚ) / 2000
theorem B_scen_le_target_11_B_baseLcm : B_scen_11_B_baseLcm ≤ B_target_11_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_12` (`36` primes, `[13..179]`). -/
def primes_11_B_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179
]
def NQ_11_B_baseLcm_p_gt_12 : ℕ := 12908914622481045138169893276108411198669052475100692773335991962839
def modulus_11_B_baseLcm_p_gt_12 : ℕ := 357835113335174571230069441613725158427106134609791203676873697209897080

theorem primes_11_B_baseLcm_p_gt_12_prod_eq : (primes_11_B_baseLcm_p_gt_12.prod : ℕ) = NQ_11_B_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_B_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 163 1 72 100 modulus_11_B_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_p_gt_12 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 163 1 72 100 modulus_11_B_baseLcm_p_gt_12
    primes_11_B_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`32` primes, `[47..211]`). -/
def primes_11_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211
]
def NQ_11_B_baseLcm_B47 : ℕ := 1113255514833148412082614213824568913818871052415573604576376117369
def modulus_11_B_baseLcm_B47 : ℕ := 30859442871174873982930066007217050291059105572959700318857145973468680

theorem primes_11_B_baseLcm_B47_prod_eq : (primes_11_B_baseLcm_B47.prod : ℕ) = NQ_11_B_baseLcm_B47 := by decide +kernel

theorem primes_11_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 163 16 45 1000 modulus_11_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B47 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 163 16 45 1000 modulus_11_B_baseLcm_B47
    primes_11_B_baseLcm_B47_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B137` (`29` primes, `[137..283]`). -/
def primes_11_B_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283
]
def NQ_11_B_baseLcm_B137 : ℕ := 13263746409596571108278759612827185470735093692974329382564531360419
def modulus_11_B_baseLcm_B137 : ℕ := 367671050474016951121487216467569581248776797169248410484688809310814680

theorem primes_11_B_baseLcm_B137_prod_eq : (primes_11_B_baseLcm_B137.prod : ℕ) = NQ_11_B_baseLcm_B137 := by decide +kernel

theorem primes_11_B_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137 163 1 72 100 modulus_11_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B137 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137 163 1 72 100 modulus_11_B_baseLcm_B137
    primes_11_B_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_B_baseLcm_i0 : List CellRow := [
  ⟨2, 8, 9, (9680 : ℚ) / 421, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302, (21 : ℚ) / 223], (45571 : ℚ) / 284, ⟨320, 18, (131 : ℚ) / 142⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302, (20 : ℚ) / 111], (7506 : ℚ) / 47, ⟨319, 18, (19 : ℚ) / 47⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (15 : ℚ) / 148, (5 : ℚ) / 37], (25130 : ℚ) / 159, ⟨316, 18, (16 : ℚ) / 159⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (23 : ℚ) / 346, (18 : ℚ) / 203, (24 : ℚ) / 203], (15159 : ℚ) / 97, ⟨312, 18, (54 : ℚ) / 97⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 283, (28 : ℚ) / 457, (54 : ℚ) / 661, (72 : ℚ) / 661], (16649 : ℚ) / 108, ⟨308, 18, (17 : ℚ) / 54⟩⟩,
  ⟨3, 7, 27, (261360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302], (21993 : ℚ) / 142, ⟨309, 18, (54 : ℚ) / 71⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302], (4573 : ℚ) / 29, ⟨315, 18, (11 : ℚ) / 29⟩⟩,
  ⟨3, 7, 75, (726000 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 113], (8375 : ℚ) / 54, ⟨310, 18, (5 : ℚ) / 27⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (11 : ℚ) / 137, (44 : ℚ) / 411], (2318 : ℚ) / 15, ⟨309, 18, (1 : ℚ) / 15⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 258, (17 : ℚ) / 253, (21 : ℚ) / 223], (10200 : ℚ) / 67, ⟨304, 18, (32 : ℚ) / 67⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259, (21 : ℚ) / 223], (14843 : ℚ) / 98, ⟨302, 18, (45 : ℚ) / 49⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302, (21 : ℚ) / 223], (70069 : ℚ) / 470, ⟨298, 18, (39 : ℚ) / 235⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217, (17 : ℚ) / 302, (21 : ℚ) / 223], (37243 : ℚ) / 250, ⟨297, 18, (118 : ℚ) / 125⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (7318 : ℚ) / 49, ⟨298, 18, (34 : ℚ) / 49⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (7731 : ℚ) / 49, ⟨315, 18, (27 : ℚ) / 49⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (15 : ℚ) / 161], (11435 : ℚ) / 74, ⟨309, 18, (2 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 258, (17 : ℚ) / 253], (5823 : ℚ) / 38, ⟨306, 18, (9 : ℚ) / 19⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259], (18491 : ℚ) / 122, ⟨303, 18, (8 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302], (5553 : ℚ) / 37, ⟨300, 18, (6 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217, (17 : ℚ) / 302], (40515 : ℚ) / 271, ⟨299, 18, (1 : ℚ) / 271⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491], (19199 : ℚ) / 128, ⟨299, 18, (63 : ℚ) / 64⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491], (10629 : ℚ) / 70, ⟨303, 18, (24 : ℚ) / 35⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (16 : ℚ) / 261], (8224 : ℚ) / 55, ⟨299, 18, (3 : ℚ) / 55⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (16 : ℚ) / 481, (11 : ℚ) / 248], (16471 : ℚ) / 110, ⟨299, 18, (26 : ℚ) / 55⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288], (8059 : ℚ) / 54, ⟨298, 18, (13 : ℚ) / 27⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217], (14036 : ℚ) / 95, ⟨295, 18, (47 : ℚ) / 95⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551], (4398 : ℚ) / 31, ⟨283, 18, (23 : ℚ) / 31⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551], (10106 : ℚ) / 69, ⟨292, 18, (64 : ℚ) / 69⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (17 : ℚ) / 417], (1165 : ℚ) / 8, ⟨291, 18, (1 : ℚ) / 4⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (8 : ℚ) / 807, (14 : ℚ) / 635, (56 : ℚ) / 1905], (9693 : ℚ) / 67, ⟨289, 18, (23 : ℚ) / 67⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603], (8616 : ℚ) / 59, ⟨292, 18, (4 : ℚ) / 59⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614], (10835 : ℚ) / 79, ⟨274, 18, (24 : ℚ) / 79⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614], (25917 : ℚ) / 184, ⟨281, 18, (65 : ℚ) / 92⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (8 : ℚ) / 807, (46 : ℚ) / 1703], (14893 : ℚ) / 108, ⟨275, 18, (43 : ℚ) / 54⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (6 : ℚ) / 379, (8 : ℚ) / 379], (11500 : ℚ) / 81, ⟨283, 18, (77 : ℚ) / 81⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 23/16]` (`B ≤ 160.4613`). -/
theorem cells_11_B_baseLcm_i0_ok :
            cells_11_B_baseLcm_i0.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def cells_11_B_baseLcm_i1 : List CellRow := [
  ⟨2, 8, 9, (27225 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215, (13 : ℚ) / 151], (19797 : ℚ) / 122, ⟨324, 18, (33 : ℚ) / 61⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215, (23 : ℚ) / 117], (24723 : ℚ) / 154, ⟨321, 18, (6 : ℚ) / 77⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (143641 : ℚ) / 636804, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (19 : ℚ) / 179, (31 : ℚ) / 219], (24383 : ℚ) / 154, ⟨316, 18, (51 : ℚ) / 77⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (3 : ℚ) / 44, (1 : ℚ) / 11, (4 : ℚ) / 33], (10607 : ℚ) / 68, ⟨311, 18, (33 : ℚ) / 34⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (7 : ℚ) / 155, (28 : ℚ) / 465, (23 : ℚ) / 273, (51 : ℚ) / 454], (1381 : ℚ) / 9, ⟨306, 18, (8 : ℚ) / 9⟩⟩,
  ⟨3, 7, 27, (326700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (18363 : ℚ) / 116, ⟨316, 18, (35 : ℚ) / 58⟩⟩,
  ⟨3, 7, 45, (544500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (62189 : ℚ) / 386, ⟨322, 18, (43 : ℚ) / 193⟩⟩,
  ⟨3, 7, 75, (907500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (7 : ℚ) / 51], (11570 : ℚ) / 73, ⟨316, 18, (72 : ℚ) / 73⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (15 : ℚ) / 206, (10 : ℚ) / 103], (27779 : ℚ) / 176, ⟨315, 18, (59 : ℚ) / 88⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (7 : ℚ) / 155, (28 : ℚ) / 465, (13 : ℚ) / 151], (15859 : ℚ) / 102, ⟨310, 18, (49 : ℚ) / 51⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737, (13 : ℚ) / 151], (9575 : ℚ) / 62, ⟨308, 18, (27 : ℚ) / 31⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215, (13 : ℚ) / 151], (11708 : ℚ) / 77, ⟨304, 18, (8 : ℚ) / 77⟩⟩,
  ⟨3, 7, 165, (1996500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337, (11 : ℚ) / 215, (13 : ℚ) / 151], (11575 : ℚ) / 76, ⟨304, 18, (23 : ℚ) / 38⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337], (12513 : ℚ) / 82, ⟨305, 18, (8 : ℚ) / 41⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337], (30917 : ℚ) / 192, ⟨322, 18, (5 : ℚ) / 96⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (15 : ℚ) / 179], (10723 : ℚ) / 68, ⟨315, 18, (13 : ℚ) / 34⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (7 : ℚ) / 155, (28 : ℚ) / 465], (8286 : ℚ) / 53, ⟨312, 18, (36 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737], (10345 : ℚ) / 67, ⟨308, 18, (54 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215], (6881 : ℚ) / 45, ⟨305, 18, (37 : ℚ) / 45⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337, (11 : ℚ) / 215], (9467 : ℚ) / 62, ⟨305, 18, (12 : ℚ) / 31⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139], (11443 : ℚ) / 75, ⟨305, 18, (11 : ℚ) / 75⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139], (14207 : ℚ) / 92, ⟨308, 18, (39 : ℚ) / 46⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (9 : ℚ) / 166], (116813 : ℚ) / 768, ⟨304, 18, (77 : ℚ) / 384⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (7 : ℚ) / 240, (7 : ℚ) / 180], (16123 : ℚ) / 106, ⟨304, 18, (11 : ℚ) / 53⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389], (53647 : ℚ) / 354, ⟨303, 18, (16 : ℚ) / 177⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337], (4362 : ℚ) / 29, ⟨300, 18, (24 : ℚ) / 29⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058], (11789 : ℚ) / 82, ⟨287, 18, (22 : ℚ) / 41⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058], (5341 : ℚ) / 36, ⟨296, 18, (13 : ℚ) / 18⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (17 : ℚ) / 480], (3683 : ℚ) / 25, ⟨294, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (4 : ℚ) / 411, (7 : ℚ) / 366, (14 : ℚ) / 549], (15219 : ℚ) / 104, ⟨292, 18, (35 : ℚ) / 52⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638], (14507 : ℚ) / 98, ⟨296, 18, (3 : ℚ) / 49⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (13255 : ℚ) / 96, ⟨276, 18, (7 : ℚ) / 48⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (4395 : ℚ) / 31, ⟨283, 18, (17 : ℚ) / 31⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (4 : ℚ) / 411, (8 : ℚ) / 347], (11804 : ℚ) / 85, ⟨277, 18, (63 : ℚ) / 85⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 356, (5 : ℚ) / 267], (22067 : ℚ) / 154, ⟨286, 18, (45 : ℚ) / 77⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 23/8]` (`B ≤ 162.2705`). -/
theorem cells_11_B_baseLcm_i1_ok :
            cells_11_B_baseLcm_i1.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def prevCells_11_B_baseLcm_i1_s5 : List CellRow := [
  ⟨2, 8, 9, (27225 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (5 : ℚ) / 168, (5 : ℚ) / 126, (13 : ℚ) / 142], (14469 : ℚ) / 88, ⟨328, 18, (37 : ℚ) / 44⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (5 : ℚ) / 168, (5 : ℚ) / 126, (27 : ℚ) / 128], (9921 : ℚ) / 61, ⟨325, 18, (17 : ℚ) / 61⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (142129 : ℚ) / 656100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337, (19 : ℚ) / 179, (31 : ℚ) / 219], (9217 : ℚ) / 58, ⟨317, 18, (24 : ℚ) / 29⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (841 : ℚ) / 6724, (142129 : ℚ) / 656100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (3 : ℚ) / 44, (1 : ℚ) / 11, (4 : ℚ) / 33], (12682 : ℚ) / 81, ⟨313, 18, (11 : ℚ) / 81⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (142129 : ℚ) / 656100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (11 : ℚ) / 282, (22 : ℚ) / 423, (16 : ℚ) / 177, (27 : ℚ) / 224], (42123 : ℚ) / 272, ⟨309, 18, (99 : ℚ) / 136⟩⟩,
  ⟨3, 7, 27, (326700 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (5 : ℚ) / 168, (5 : ℚ) / 126], (22189 : ℚ) / 138, ⟨321, 18, (40 : ℚ) / 69⟩⟩,
  ⟨3, 7, 45, (544500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (5 : ℚ) / 168, (5 : ℚ) / 126], (44499 : ℚ) / 272, ⟨327, 18, (27 : ℚ) / 136⟩⟩,
  ⟨3, 7, 75, (907500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337, (24 : ℚ) / 187], (20409 : ℚ) / 128, ⟨318, 18, (57 : ℚ) / 64⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (841 : ℚ) / 6724, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (69 : ℚ) / 1000, (23 : ℚ) / 250], (16219 : ℚ) / 102, ⟨318, 18, (1 : ℚ) / 51⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (11 : ℚ) / 282, (22 : ℚ) / 423, (13 : ℚ) / 142], (16363 : ℚ) / 104, ⟨314, 18, (35 : ℚ) / 52⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (14 : ℚ) / 549, (22 : ℚ) / 647, (18 : ℚ) / 397, (13 : ℚ) / 142], (6742 : ℚ) / 43, ⟨313, 18, (25 : ℚ) / 43⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (7 : ℚ) / 709, (6 : ℚ) / 341, (8 : ℚ) / 341, (23 : ℚ) / 735, (61 : ℚ) / 1462, (13 : ℚ) / 142], (319505 : ℚ) / 2068, ⟨308, 18, (1033 : ℚ) / 1034⟩⟩,
  ⟨3, 7, 165, (1996500 : ℚ) / 3937, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724, (142129 : ℚ) / 656100], [(1 : ℚ) / 900, (5 : ℚ) / 389, (20 : ℚ) / 1167, (21 : ℚ) / 919, (11 : ℚ) / 361, (18 : ℚ) / 443, (13 : ℚ) / 142], (12224 : ℚ) / 79, ⟨309, 18, (37 : ℚ) / 79⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337], (26347 : ℚ) / 172, ⟨306, 18, (31 : ℚ) / 86⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337], (3717 : ℚ) / 23, ⟨323, 18, (5 : ℚ) / 23⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (5 : ℚ) / 72], (18161 : ℚ) / 114, ⟨318, 18, (35 : ℚ) / 57⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (11 : ℚ) / 282, (22 : ℚ) / 423], (23463 : ℚ) / 148, ⟨317, 18, (5 : ℚ) / 74⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (14 : ℚ) / 549, (22 : ℚ) / 647, (18 : ℚ) / 397], (13039 : ℚ) / 83, ⟨314, 18, (16 : ℚ) / 83⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (7 : ℚ) / 709, (6 : ℚ) / 341, (8 : ℚ) / 341, (23 : ℚ) / 735, (61 : ℚ) / 1462], (5138 : ℚ) / 33, ⟨311, 18, (13 : ℚ) / 33⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (841 : ℚ) / 6724], [(1 : ℚ) / 900, (5 : ℚ) / 389, (20 : ℚ) / 1167, (21 : ℚ) / 919, (11 : ℚ) / 361, (18 : ℚ) / 443], (8395 : ℚ) / 54, ⟨310, 18, (25 : ℚ) / 27⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139], (28487 : ℚ) / 186, ⟨306, 18, (29 : ℚ) / 93⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139], (23251 : ℚ) / 150, ⟨310, 18, (1 : ℚ) / 75⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (9 : ℚ) / 166], (15879 : ℚ) / 104, ⟨305, 18, (19 : ℚ) / 52⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (7 : ℚ) / 240, (7 : ℚ) / 180], (6107 : ℚ) / 40, ⟨305, 18, (7 : ℚ) / 20⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 709, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389], (18863 : ℚ) / 124, ⟨304, 18, (15 : ℚ) / 62⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 528, (7 : ℚ) / 396, (7 : ℚ) / 297, (11 : ℚ) / 337], (16915 : ℚ) / 112, ⟨302, 18, (3 : ℚ) / 56⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545], (13569 : ℚ) / 94, ⟨288, 18, (33 : ℚ) / 47⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545], (23831 : ℚ) / 160, ⟨297, 18, (71 : ℚ) / 80⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (17 : ℚ) / 480], (6803 : ℚ) / 46, ⟨295, 18, (18 : ℚ) / 23⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 709, (7 : ℚ) / 366, (14 : ℚ) / 549], (8374 : ℚ) / 57, ⟨293, 18, (47 : ℚ) / 57⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 528, (7 : ℚ) / 396, (7 : ℚ) / 297], (23783 : ℚ) / 160, ⟨297, 18, (23 : ℚ) / 80⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (14419 : ℚ) / 104, ⟨277, 18, (15 : ℚ) / 52⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (7829 : ℚ) / 55, ⟨284, 18, (38 : ℚ) / 55⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 709, (8 : ℚ) / 347], (9064 : ℚ) / 65, ⟨278, 18, (58 : ℚ) / 65⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (8 : ℚ) / 567, (13 : ℚ) / 691], (15253 : ℚ) / 106, ⟨287, 18, (42 : ℚ) / 53⟩⟩
]

theorem prevCells_11_B_baseLcm_i1_s5_ok :
    prevCells_11_B_baseLcm_i1_s5.all (checkCellRow 11 ((14469 : ℚ) / 88)) = true := by
  decide +kernel

def lam_11_B_baseLcm_i1_s5 : List (ℕ × ℚ) := [(2, (2849883518768389 : ℚ)), (3, (1304524145915108 : ℚ)), (4, (655566908296327 : ℚ)), (5, (149788284684918 : ℚ)), (6, (37257842230290 : ℚ)), (7, (11011475405034 : ℚ))]

theorem lam_11_B_baseLcm_i1_s5_ok_p1 :
    (prevCells_11_B_baseLcm_i1_s5.take 17).all (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) = true := by
  decide +kernel

theorem lam_11_B_baseLcm_i1_s5_ok_p2 :
    (prevCells_11_B_baseLcm_i1_s5.drop 17).all (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) = true := by
  decide +kernel

theorem lam_11_B_baseLcm_i1_s5_ok :
    prevCells_11_B_baseLcm_i1_s5.all (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) = true :=
  StagedCells.list_all_of_split 17 prevCells_11_B_baseLcm_i1_s5 (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) lam_11_B_baseLcm_i1_s5_ok_p1 lam_11_B_baseLcm_i1_s5_ok_p2

def dmaxW_11_B_baseLcm_i1_s5 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨309, 18, (43 : ℚ) / 46⟩⟩
]

theorem dmaxW_11_B_baseLcm_i1_s5_ok :
    dmaxW_11_B_baseLcm_i1_s5.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_B_baseLcm lam_11_B_baseLcm_i1_s5) = true := by
  decide +kernel

def B_prior_11_B_baseLcm_i1_s5 : ℚ := (14469 : ℚ) / 88

def pdW_11_B_baseLcm_i1_s5 : List PddWitness := [
  ⟨1, 9, 141, (3 : ℚ) / 2, ⟨325, 18, (6 : ℚ) / 53⟩, 165, 1, 57, 100⟩,
  ⟨7, 2, 166, (36 : ℚ), ⟨320, 18, (13 : ℚ) / 67⟩, 165, 1, 57, 100⟩,
  ⟨7, 3, 166, (107 : ℚ), ⟨315, 18, (16 : ℚ) / 77⟩, 165, 1, 57, 100⟩,
  ⟨7, 4, 166, (200 : ℚ), ⟨310, 20, (14093 : ℚ) / 26624⟩, 165, 1, 57, 100⟩,
  ⟨8, 2, 113, (43 : ℚ), ⟨320, 18, (1 : ℚ) / 56⟩, 165, 1, 57, 100⟩,
  ⟨8, 3, 113, (133 : ℚ), ⟨315, 18, (13 : ℚ) / 71⟩, 165, 1, 57, 100⟩
]

theorem pdW_11_B_baseLcm_i1_s5_ok :
    pdW_11_B_baseLcm_i1_s5.all (checkPddWitnessRowQ 128 11 B_prior_11_B_baseLcm_i1_s5 StagedCellsLow.sharpM_11 lam_11_B_baseLcm_i1_s5 NQ_11_B_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_B_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 9, (435600 : ℚ) / 81679, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234, (7 : ℚ) / 87], (12739 : ℚ) / 80, ⟨318, 18, (19 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234, (37 : ℚ) / 180], (21023 : ℚ) / 134, ⟨313, 18, (52 : ℚ) / 67⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (21 : ℚ) / 194, (14 : ℚ) / 97], (16967 : ℚ) / 110, ⟨308, 18, (27 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (6 : ℚ) / 89, (8 : ℚ) / 89, (122 : ℚ) / 975], (23039 : ℚ) / 152, ⟨303, 18, (11 : ℚ) / 76⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (8 : ℚ) / 193, (11 : ℚ) / 199, (7 : ℚ) / 87, (122 : ℚ) / 975], (7014 : ℚ) / 47, ⟨298, 18, (22 : ℚ) / 47⟩⟩,
  ⟨3, 7, 27, (19800 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (19559 : ℚ) / 126, ⟨310, 18, (29 : ℚ) / 63⟩⟩,
  ⟨3, 7, 45, (33000 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (19913 : ℚ) / 126, ⟨316, 18, (5 : ℚ) / 63⟩⟩,
  ⟨3, 7, 75, (55000 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (13 : ℚ) / 102], (1709 : ℚ) / 11, ⟨310, 18, (8 : ℚ) / 11⟩⟩,
  ⟨3, 7, 105, (77000 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (6 : ℚ) / 89, (8 : ℚ) / 89], (4021 : ℚ) / 26, ⟨309, 18, (4 : ℚ) / 13⟩⟩,
  ⟨3, 7, 105, (77000 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (8 : ℚ) / 193, (11 : ℚ) / 199, (7 : ℚ) / 87], (31377 : ℚ) / 206, ⟨304, 18, (65 : ℚ) / 103⟩⟩,
  ⟨3, 7, 135, (99000 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923, (7 : ℚ) / 87], (9843 : ℚ) / 65, ⟨302, 18, (56 : ℚ) / 65⟩⟩,
  ⟨3, 7, 135, (99000 : ℚ) / 619, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (7 : ℚ) / 709, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798, (11 : ℚ) / 234, (7 : ℚ) / 87], (25379 : ℚ) / 170, ⟨298, 18, (49 : ℚ) / 85⟩⟩,
  ⟨3, 7, 165, (121000 : ℚ) / 619, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 234, (7 : ℚ) / 87], (62261 : ℚ) / 416, ⟨299, 18, (69 : ℚ) / 208⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (29611 : ℚ) / 196, ⟨302, 18, (15 : ℚ) / 98⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (14834 : ℚ) / 93, ⟨319, 18, (1 : ℚ) / 93⟩⟩,
  ⟨4, 6, 875, (21175000 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (62 : ℚ) / 807], (17958 : ℚ) / 115, ⟨312, 18, (36 : ℚ) / 115⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (8 : ℚ) / 193, (11 : ℚ) / 199], (14553 : ℚ) / 94, ⟨309, 18, (30 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1125, (27225000 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923], (10713 : ℚ) / 70, ⟨306, 18, (3 : ℚ) / 35⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (7 : ℚ) / 709, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798, (11 : ℚ) / 234], (41591 : ℚ) / 274, ⟨303, 18, (80 : ℚ) / 137⟩⟩,
  ⟨4, 6, 1485, (35937000 : ℚ) / 10217, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 234], (24879 : ℚ) / 164, ⟨303, 18, (33 : ℚ) / 82⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 511, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (24151 : ℚ) / 158, ⟨305, 18, (56 : ℚ) / 79⟩⟩,
  ⟨5, 5, 4375, (1512500 : ℚ) / 73, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (9437 : ℚ) / 61, ⟨309, 18, (25 : ℚ) / 61⟩⟩,
  ⟨5, 5, 7203, (2490180 : ℚ) / 73, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (9 : ℚ) / 181], (8992 : ℚ) / 59, ⟨304, 18, (48 : ℚ) / 59⟩⟩,
  ⟨5, 5, 11025, (3811500 : ℚ) / 73, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (11 : ℚ) / 406, (22 : ℚ) / 609], (31731 : ℚ) / 208, ⟨305, 18, (11 : ℚ) / 104⟩⟩,
  ⟨5, 5, 15309, (5292540 : ℚ) / 73, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (7 : ℚ) / 709, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (10201 : ℚ) / 67, ⟨304, 18, (34 : ℚ) / 67⟩⟩,
  ⟨5, 5, 14553, (5031180 : ℚ) / 73, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764], (74717 : ℚ) / 494, ⟨302, 18, (123 : ℚ) / 247⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71], (8961 : ℚ) / 62, ⟨289, 18, (2 : ℚ) / 31⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71], (58308 : ℚ) / 391, ⟨298, 18, (98 : ℚ) / 391⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (28 : ℚ) / 839], (11561 : ℚ) / 78, ⟨296, 18, (17 : ℚ) / 39⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (7 : ℚ) / 709, (5 : ℚ) / 274, (10 : ℚ) / 411], (41575 : ℚ) / 282, ⟨294, 18, (121 : ℚ) / 141⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (8 : ℚ) / 627, (9 : ℚ) / 529, (12 : ℚ) / 529], (10300 : ℚ) / 69, ⟨298, 18, (38 : ℚ) / 69⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (14419 : ℚ) / 104, ⟨277, 18, (15 : ℚ) / 52⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (7829 : ℚ) / 55, ⟨284, 18, (38 : ℚ) / 55⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (7 : ℚ) / 709, (15 : ℚ) / 661], (2093 : ℚ) / 15, ⟨279, 18, (1 : ℚ) / 15⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (11 : ℚ) / 788, (11 : ℚ) / 591], (10225 : ℚ) / 71, ⟨288, 18, (2 : ℚ) / 71⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/8, 11/2]` (`B ≤ 159.5054`). -/
theorem cells_11_B_baseLcm_i2_ok :
            cells_11_B_baseLcm_i2.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def tables_11_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (23 : ℚ) / 16, cells_11_B_baseLcm_i0⟩,
  ⟨(23 : ℚ) / 16, (23 : ℚ) / 8, cells_11_B_baseLcm_i1⟩,
  ⟨(23 : ℚ) / 8, (11 : ℚ) / 2, cells_11_B_baseLcm_i2⟩
]

theorem tables_11_B_baseLcm_cover :
    checkWCover 11 (tables_11_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_B_baseLcm_all_ok :
    ∀ t ∈ tables_11_B_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
  intro t ht
  simp only [tables_11_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cells_11_B_baseLcm_i0_ok
  · exact cells_11_B_baseLcm_i1_ok
  · exact cells_11_B_baseLcm_i2_ok

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2765`,
`36` primes in `[13..179]`). -/
theorem lonelyRunnerPosInt_W_11_B_baseLcm_p_gt_12 {S₁ : ℕ}
    (hD : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_11_B_baseLcm_p_gt_12.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_11 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_11 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_B_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_11 : ℝ) →
      (∀ q ∈ primes_11_B_baseLcm_p_gt_12.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_11 tables_11_B_baseLcm
    StagedCellsLow.B_allok_11 B_target_11_B_baseLcm B_scen_11_B_baseLcm 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12
    163 1 72 100 modulus_11_B_baseLcm_p_gt_12 primes_11_B_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2765`,
`32` primes in `[47..211]`). -/
theorem lonelyRunnerPosInt_W_11_B_baseLcm_B47 {S₁ : ℕ}
    (hD : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_11_B_baseLcm_B47.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_11 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_11 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_B_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_11 : ℝ) →
      (∀ q ∈ primes_11_B_baseLcm_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_11 tables_11_B_baseLcm
    StagedCellsLow.B_allok_11 B_target_11_B_baseLcm B_scen_11_B_baseLcm 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47
    163 16 45 1000 modulus_11_B_baseLcm_B47 primes_11_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2765`,
`29` primes in `[137..283]`). -/
theorem lonelyRunnerPosInt_W_11_B_baseLcm_B137 {S₁ : ℕ}
    (hD : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
    (hq : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_11_B_baseLcm_B137.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_11 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_11 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_11_B_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_11 : ℝ) →
      (∀ q ∈ primes_11_B_baseLcm_B137.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_11_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_11 tables_11_B_baseLcm
    StagedCellsLow.B_allok_11 B_target_11_B_baseLcm B_scen_11_B_baseLcm 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137
    163 1 72 100 modulus_11_B_baseLcm_B137 primes_11_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_B_baseLcm

/-! ### `n = 12` (`k = 13`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 222.9076`, `B_target = 222.9366`, `8` intervals) -/

section Track_12_P_baseLcm

def B_scen_12_P_baseLcm : ℚ := (41015 : ℚ) / 184
def B_target_12_P_baseLcm : ℚ := (1114683 : ℚ) / 5000
theorem B_scen_le_target_12_P_baseLcm : B_scen_12_P_baseLcm ≤ B_target_12_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_13` (`46` primes, `[17..239]`). -/
def primes_12_P_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239
]
def NQ_12_P_baseLcm_p_gt_13 : ℕ := 35378336606062348309105845815372084622920453267126104907003726068940867956431055321453714351
def modulus_12_P_baseLcm_p_gt_13 : ℕ := 12748937379360627836669382598027484414715614539341563164287862726203531176779495095639060503526360

theorem primes_12_P_baseLcm_p_gt_13_prod_eq : (primes_12_P_baseLcm_p_gt_13.prod : ℕ) = NQ_12_P_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_P_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 223 1 6 100 modulus_12_P_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_p_gt_13 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 223 1 6 100 modulus_12_P_baseLcm_p_gt_13
    primes_12_P_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B157` (`38` primes, `[157..373]`). -/
def primes_12_P_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353, 359, 367, 373
]
def NQ_12_P_baseLcm_B157 : ℕ := 20136985526329653317522826690424706684118674586724599055957558193848397366738002871349475199
def modulus_12_P_baseLcm_B157 : ℕ := 7256564104268153869502525826161447300689005574072076515804865670735208475077706714719496882711640

theorem primes_12_P_baseLcm_B157_prod_eq : (primes_12_P_baseLcm_B157.prod : ℕ) = NQ_12_P_baseLcm_B157 := by decide +kernel

theorem primes_12_P_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 223 1 6 100 modulus_12_P_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B157 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 223 1 6 100 modulus_12_P_baseLcm_B157
    primes_12_P_baseLcm_B157_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B167` (`38` primes, `[167..383]`). -/
def primes_12_P_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383
]
def NQ_12_P_baseLcm_B167 : ℕ := 114220796688110409386567971314211212853996109842725279401572086856490634073056476214156374173
def modulus_12_P_baseLcm_B167 : ℕ := 41160606294527467126543634142789152664066038142924481685150517219604964894566631768533390996982280

theorem primes_12_P_baseLcm_B167_prod_eq : (primes_12_P_baseLcm_B167.prod : ℕ) = NQ_12_P_baseLcm_B167 := by decide +kernel

theorem primes_12_P_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 223 1 6 100 modulus_12_P_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B167 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 223 1 6 100 modulus_12_P_baseLcm_B167
    primes_12_P_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_P_baseLcm_i0 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (25 : ℚ) / 2704, (2402500 : ℚ) / 133564249, (3161284 : ℚ) / 101505625, (1444 : ℚ) / 28561, (1153476 : ℚ) / 14707225, (81 : ℚ) / 676, (93636 : ℚ) / 511225, (6687396 : ℚ) / 23261329, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 747, (5 : ℚ) / 572, (22 : ℚ) / 1673, (15 : ℚ) / 773, (9 : ℚ) / 323, (6 : ℚ) / 145, (19 : ℚ) / 300, (17 : ℚ) / 163, (206 : ℚ) / 481], (46363 : ℚ) / 208, ⟨445, 18, (83 : ℚ) / 104⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 222.899`). -/
theorem cells_12_P_baseLcm_i0_ok :
            cells_12_P_baseLcm_i0.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i1 : List CellRow := [
  ⟨0, 11, 1, (7200 : ℚ) / 9829, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (9604 : ℚ) / 1054729, (148996 : ℚ) / 8404201, (784996 : ℚ) / 25573249, (60516 : ℚ) / 1221025, (1144900 : ℚ) / 14907321, (329476 : ℚ) / 2812329, (372100 : ℚ) / 2082249, (6646084 : ℚ) / 23765625, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 767, (1 : ℚ) / 116, (7 : ℚ) / 540, (31 : ℚ) / 1644, (7 : ℚ) / 257, (14 : ℚ) / 347, (4 : ℚ) / 65, (11 : ℚ) / 109, (41 : ℚ) / 94], (21843 : ℚ) / 98, ⟨445, 18, (38 : ℚ) / 49⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 222.8878`). -/
theorem cells_12_P_baseLcm_i1_ok :
            cells_12_P_baseLcm_i1.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i2 : List CellRow := [
  ⟨0, 11, 1, (28800 : ℚ) / 45533, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (401956 : ℚ) / 44823025, (2365444 : ℚ) / 135373225, (3118756 : ℚ) / 103083409, (3849444 : ℚ) / 78836641, (4553956 : ℚ) / 60233121, (5244100 : ℚ) / 45522009, (5924356 : ℚ) / 33767721, (1653796 : ℚ) / 6036849, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 197, (5 : ℚ) / 588, (4 : ℚ) / 313, (7 : ℚ) / 377, (14 : ℚ) / 523, (15 : ℚ) / 379, (5 : ℚ) / 83, (13 : ℚ) / 132, (19 : ℚ) / 43], (18719 : ℚ) / 84, ⟨445, 18, (29 : ℚ) / 42⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 9/8]` (`B ≤ 222.8452`). -/
theorem cells_12_P_baseLcm_i2_ok :
            cells_12_P_baseLcm_i2.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i3 : List CellRow := [
  ⟨0, 11, 1, (9600 : ℚ) / 17729, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1592644 : ℚ) / 180338041, (586756 : ℚ) / 34070569, (3090564 : ℚ) / 104142025, (3818116 : ℚ) / 79762761, (70756 : ℚ) / 950625, (1304164 : ℚ) / 11512449, (1473796 : ℚ) / 8555625, (412164 : ℚ) / 1525225, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1012, (5 : ℚ) / 596, (10 : ℚ) / 803, (33 : ℚ) / 1814, (17 : ℚ) / 640, (4 : ℚ) / 103, (23 : ℚ) / 390, (19 : ℚ) / 194, (41 : ℚ) / 92], (33851 : ℚ) / 152, ⟨445, 18, (31 : ℚ) / 76⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[9/8, 5/4]` (`B ≤ 222.7039`). -/
theorem cells_12_P_baseLcm_i3_ok :
            cells_12_P_baseLcm_i3.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i4 : List CellRow := [
  ⟨0, 11, 1, (5760 : ℚ) / 12271, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321, (6563844 : ℚ) / 24790441, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383, (13 : ℚ) / 341, (22 : ℚ) / 381, (13 : ℚ) / 136, (23 : ℚ) / 51], (58339 : ℚ) / 262, ⟨445, 18, (44 : ℚ) / 131⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 11/8]` (`B ≤ 222.6679`). -/
theorem cells_12_P_baseLcm_i4_ok :
            cells_12_P_baseLcm_i4.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i5 : List CellRow := [
  ⟨0, 11, 1, (28800 : ℚ) / 70067, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361, (6728836 : ℚ) / 22762441, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065, (15 : ℚ) / 424, (11 : ℚ) / 200, (83 : ℚ) / 609, (29 : ℚ) / 69], (7799 : ℚ) / 35, ⟨445, 18, (23 : ℚ) / 35⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 2/1]` (`B ≤ 222.8286`). -/
theorem cells_12_P_baseLcm_i5_ok :
            cells_12_P_baseLcm_i5.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i6 : List CellRow := [
  ⟨0, 11, 1, (5760 : ℚ) / 24589, [(77284 : ℚ) / 81162081, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3572100 : ℚ) / 87366409, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (352836 : ℚ) / 2393209, (39204 : ℚ) / 142129, (121 : ℚ) / 169], [(2 : ℚ) / 2101, (2 : ℚ) / 681, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (5 : ℚ) / 329, (1 : ℚ) / 45, (11 : ℚ) / 334, (15 : ℚ) / 292, (19 : ℚ) / 148, (11 : ℚ) / 25], (41015 : ℚ) / 184, ⟨445, 18, (75 : ℚ) / 92⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[2/1, 53/16]` (`B ≤ 222.9076`). -/
theorem cells_12_P_baseLcm_i6_ok :
            cells_12_P_baseLcm_i6.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def prevCells_12_P_baseLcm_i6_s10 : List CellRow := [
  ⟨0, 11, 1, (5760 : ℚ) / 24589, [(306916 : ℚ) / 325116961, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3572100 : ℚ) / 87366409, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (352836 : ℚ) / 2393209, (39204 : ℚ) / 142129, (121 : ℚ) / 169], [(2 : ℚ) / 2119, (2 : ℚ) / 679, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (5 : ℚ) / 329, (1 : ℚ) / 45, (11 : ℚ) / 334, (15 : ℚ) / 292, (19 : ℚ) / 148, (11 : ℚ) / 25], (3790 : ℚ) / 17, ⟨445, 18, (15 : ℚ) / 17⟩⟩
]

theorem prevCells_12_P_baseLcm_i6_s10_ok :
    prevCells_12_P_baseLcm_i6_s10.all (checkCellRow 12 ((3790 : ℚ) / 17)) = true := by
  decide +kernel

def lam_12_P_baseLcm_i6_s10 : List (ℕ × ℚ) := [(0, (33709036271621605956 : ℚ))]

theorem lam_12_P_baseLcm_i6_s10_ok :
    prevCells_12_P_baseLcm_i6_s10.all (checkCellLambdaRow lam_12_P_baseLcm_i6_s10) = true := by
  decide +kernel

def dmaxW_12_P_baseLcm_i6_s10 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 150, 1, (77284 : ℚ) / 81162081, (1 : ℚ), ⟨436, 18, (9 : ℚ) / 13⟩⟩
]

theorem dmaxW_12_P_baseLcm_i6_s10_ok :
    dmaxW_12_P_baseLcm_i6_s10.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_P_baseLcm lam_12_P_baseLcm_i6_s10) = true := by
  decide +kernel

def B_prior_12_P_baseLcm_i6_s10 : ℚ := (3790 : ℚ) / 17

def pdW_12_P_baseLcm_i6_s10 : List PddWitness := [
  ⟨1, 10, 150, (5 : ℚ) / 4, ⟨444, 18, (19 : ℚ) / 24⟩, 223, 1, 5, 100⟩
]

theorem pdW_12_P_baseLcm_i6_s10_ok :
    pdW_12_P_baseLcm_i6_s10.all (checkPddWitnessRowQ 128 12 B_prior_12_P_baseLcm_i6_s10 StagedCellsLow.sharpM_12 lam_12_P_baseLcm_i6_s10 NQ_12_P_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_P_baseLcm_i7 : List CellRow := [
  ⟨0, 11, 1, (2880 : ℚ) / 30193, [(1156 : ℚ) / 1279161, (722500 : ℚ) / 259435449, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409, (400 : ℚ) / 1521, (121 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 1595, (4 : ℚ) / 731, (16 : ℚ) / 2193, (4 : ℚ) / 395, (7 : ℚ) / 486, (12 : ℚ) / 613, (13 : ℚ) / 424, (11 : ℚ) / 269, (27 : ℚ) / 205, (24 : ℚ) / 53], (34609 : ℚ) / 156, ⟨443, 18, (55 : ℚ) / 78⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[53/16, 6/1]` (`B ≤ 221.8526`). -/
theorem cells_12_P_baseLcm_i7_ok :
            cells_12_P_baseLcm_i7.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def tables_12_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_12_P_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_12_P_baseLcm_i1⟩,
  ⟨(1 : ℚ), (9 : ℚ) / 8, cells_12_P_baseLcm_i2⟩,
  ⟨(9 : ℚ) / 8, (5 : ℚ) / 4, cells_12_P_baseLcm_i3⟩,
  ⟨(5 : ℚ) / 4, (11 : ℚ) / 8, cells_12_P_baseLcm_i4⟩,
  ⟨(11 : ℚ) / 8, (2 : ℚ), cells_12_P_baseLcm_i5⟩,
  ⟨(2 : ℚ), (53 : ℚ) / 16, cells_12_P_baseLcm_i6⟩,
  ⟨(53 : ℚ) / 16, (6 : ℚ), cells_12_P_baseLcm_i7⟩
]

theorem tables_12_P_baseLcm_cover :
    checkWCover 12 (tables_12_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_P_baseLcm_all_ok :
    ∀ t ∈ tables_12_P_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
  intro t ht
  simp only [tables_12_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_12_P_baseLcm_i0_ok
  · exact cells_12_P_baseLcm_i1_ok
  · exact cells_12_P_baseLcm_i2_ok
  · exact cells_12_P_baseLcm_i3_ok
  · exact cells_12_P_baseLcm_i4_ok
  · exact cells_12_P_baseLcm_i5_ok
  · exact cells_12_P_baseLcm_i6_ok
  · exact cells_12_P_baseLcm_i7_ok

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_13`
(`D = 360360`, `B_scen = 222.9076`, `B_target = 222.9366`,
`46` primes in `[17..239]`). -/
theorem lonelyRunnerPosInt_W_12_P_baseLcm_p_gt_13 {S₁ : ℕ}
    (hD : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_12_P_baseLcm_p_gt_13.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_12 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_12 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_12_P_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_12 : ℝ) →
      (∀ q ∈ primes_12_P_baseLcm_p_gt_13.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_12_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_12 tables_12_P_baseLcm
    StagedCellsLow.strictDmaxBScen_12 B_target_12_P_baseLcm B_scen_12_P_baseLcm 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13
    223 1 6 100 modulus_12_P_baseLcm_p_gt_13 primes_12_P_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B157`
(`D = 360360`, `B_scen = 222.9076`, `B_target = 222.9366`,
`38` primes in `[157..373]`). -/
theorem lonelyRunnerPosInt_W_12_P_baseLcm_B157 {S₁ : ℕ}
    (hD : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_12_P_baseLcm_B157.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_12 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_12 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_12_P_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_12 : ℝ) →
      (∀ q ∈ primes_12_P_baseLcm_B157.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_12_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_12 tables_12_P_baseLcm
    StagedCellsLow.strictDmaxBScen_12 B_target_12_P_baseLcm B_scen_12_P_baseLcm 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157
    223 1 6 100 modulus_12_P_baseLcm_B157 primes_12_P_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B167`
(`D = 360360`, `B_scen = 222.9076`, `B_target = 222.9366`,
`38` primes in `[167..383]`). -/
theorem lonelyRunnerPosInt_W_12_P_baseLcm_B167 {S₁ : ℕ}
    (hD : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_12_P_baseLcm_B167.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_12 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_12 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_12_P_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_12 : ℝ) →
      (∀ q ∈ primes_12_P_baseLcm_B167.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_12_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_12 tables_12_P_baseLcm
    StagedCellsLow.strictDmaxBScen_12 B_target_12_P_baseLcm B_scen_12_P_baseLcm 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167
    223 1 6 100 modulus_12_P_baseLcm_B167 primes_12_P_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_P_baseLcm

/-! ### `n = 12` (`k = 13`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2532`, `3` intervals) -/

section Track_12_B_baseLcm

def B_scen_12_B_baseLcm : ℚ := (25447 : ℚ) / 124
def B_target_12_B_baseLcm : ℚ := (513133 : ℚ) / 2500
theorem B_scen_le_target_12_B_baseLcm : B_scen_12_B_baseLcm ≤ B_target_12_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_13` (`43` primes, `[17..227]`). -/
def primes_12_B_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227
]
def NQ_12_B_baseLcm_p_gt_13 : ℕ := 2774266038122022811773654558104596678026462572123220601219379878390852235818607740837
def modulus_12_B_baseLcm_p_gt_13 : ℕ := 999734509497652140450754156558572458893616052490323775855415732976927511699593485488021320

theorem primes_12_B_baseLcm_p_gt_13_prod_eq : (primes_12_B_baseLcm_p_gt_13.prod : ℕ) = NQ_12_B_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_B_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 206 1 74 100 modulus_12_B_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_p_gt_13 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 206 1 74 100 modulus_12_B_baseLcm_p_gt_13
    primes_12_B_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B157` (`35` primes, `[157..353]`). -/
def primes_12_B_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353
]
def NQ_12_B_baseLcm_B157 : ℕ := 409755803441720335806747871040123167431499432548230971720145969659987441500342654571
def modulus_12_B_baseLcm_B157 : ℕ := 147659601328258340211319662808018784615615135513080512969071801626673074419063479001205560

theorem primes_12_B_baseLcm_B157_prod_eq : (primes_12_B_baseLcm_B157.prod : ℕ) = NQ_12_B_baseLcm_B157 := by decide +kernel

theorem primes_12_B_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 206 4 186 1000 modulus_12_B_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B157 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 206 4 186 1000 modulus_12_B_baseLcm_B157
    primes_12_B_baseLcm_B157_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B167` (`35` primes, `[167..367]`). -/
def primes_12_B_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367
]
def NQ_12_B_baseLcm_B167 : ℕ := 2109591511502363307551344310622849739306879165977377797547746939963749966003463943093
def modulus_12_B_baseLcm_B167 : ℕ := 760212397084991641509202435776050132056626976251607863124306087285336937749008266532993480

theorem primes_12_B_baseLcm_B167_prod_eq : (primes_12_B_baseLcm_B167.prod : ℕ) = NQ_12_B_baseLcm_B167 := by decide +kernel

theorem primes_12_B_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 206 1 74 100 modulus_12_B_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B167 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 206 1 74 100 modulus_12_B_baseLcm_B167
    primes_12_B_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_B_baseLcm_i0 : List CellRow := [
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141, (5 : ℚ) / 54], (33719 : ℚ) / 165, ⟨408, 18, (118 : ℚ) / 165⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141, (11 : ℚ) / 60], (22429 : ℚ) / 112, ⟨400, 18, (29 : ℚ) / 56⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (25 : ℚ) / 243, (38 : ℚ) / 277], (41273 : ℚ) / 208, ⟨396, 18, (89 : ℚ) / 104⟩⟩,
  ⟨3, 8, 27, (155520 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (8123 : ℚ) / 41, ⟨396, 18, (10 : ℚ) / 41⟩⟩,
  ⟨3, 8, 45, (259200 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (39835 : ℚ) / 198, ⟨402, 18, (37 : ℚ) / 99⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (23 : ℚ) / 154], (53977 : ℚ) / 272, ⟨396, 18, (121 : ℚ) / 136⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (17 : ℚ) / 213, (28 : ℚ) / 263], (27273 : ℚ) / 140, ⟨389, 18, (43 : ℚ) / 70⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147, (5 : ℚ) / 54], (24629 : ℚ) / 128, ⟨384, 18, (53 : ℚ) / 64⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271, (5 : ℚ) / 54], (24929 : ℚ) / 130, ⟨383, 18, (34 : ℚ) / 65⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141, (5 : ℚ) / 54], (17821 : ℚ) / 94, ⟨379, 18, (8 : ℚ) / 47⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141, (5 : ℚ) / 54], (33893 : ℚ) / 180, ⟨376, 18, (53 : ℚ) / 90⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (8 : ℚ) / 141, (5 : ℚ) / 54], (52769 : ℚ) / 282, ⟨374, 18, (35 : ℚ) / 141⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379], (23433 : ℚ) / 122, ⟨384, 18, (9 : ℚ) / 61⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379], (21737 : ℚ) / 108, ⟨402, 18, (29 : ℚ) / 54⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (34 : ℚ) / 363], (4866 : ℚ) / 25, ⟨389, 18, (7 : ℚ) / 25⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147], (13024 : ℚ) / 67, ⟨388, 18, (52 : ℚ) / 67⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271], (26143 : ℚ) / 136, ⟨384, 18, (31 : ℚ) / 68⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141], (77521 : ℚ) / 408, ⟨380, 18, (1 : ℚ) / 204⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141], (9813 : ℚ) / 52, ⟨377, 18, (11 : ℚ) / 26⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (8 : ℚ) / 141], (20007 : ℚ) / 106, ⟨377, 18, (26 : ℚ) / 53⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (7516 : ℚ) / 39, ⟨385, 18, (17 : ℚ) / 39⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (3700 : ℚ) / 19, ⟨389, 18, (9 : ℚ) / 19⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (21 : ℚ) / 337], (24361 : ℚ) / 128, ⟨380, 18, (41 : ℚ) / 64⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (4 : ℚ) / 117, (15 : ℚ) / 329], (16619 : ℚ) / 86, ⟨386, 18, (21 : ℚ) / 43⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126], (14487 : ℚ) / 76, ⟨381, 18, (9 : ℚ) / 38⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379], (11457 : ℚ) / 61, ⟨375, 18, (39 : ℚ) / 61⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379], (347251 : ℚ) / 1852, ⟨375, 18, (1 : ℚ) / 926⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573], (15825 : ℚ) / 86, ⟨368, 18, (1 : ℚ) / 43⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573], (26703 : ℚ) / 142, ⟨376, 18, (7 : ℚ) / 71⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (20 : ℚ) / 467], (29737 : ℚ) / 158, ⟨376, 18, (33 : ℚ) / 79⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 298, (12 : ℚ) / 383], (14097 : ℚ) / 76, ⟨370, 18, (37 : ℚ) / 38⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221], (6841 : ℚ) / 37, ⟨369, 18, (29 : ℚ) / 37⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233], (23521 : ℚ) / 128, ⟨367, 18, (33 : ℚ) / 64⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584], (31889 : ℚ) / 180, ⟨354, 18, (29 : ℚ) / 90⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584], (13703 : ℚ) / 75, ⟨365, 18, (31 : ℚ) / 75⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (29 : ℚ) / 985], (14261 : ℚ) / 80, ⟨356, 18, (21 : ℚ) / 40⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (5 : ℚ) / 312, (5 : ℚ) / 234], (23613 : ℚ) / 128, ⟨368, 18, (61 : ℚ) / 64⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 274, (2 : ℚ) / 137, (8 : ℚ) / 411], (21277 : ℚ) / 116, ⟨366, 18, (49 : ℚ) / 58⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797], (6465 : ℚ) / 38, ⟨340, 18, (5 : ℚ) / 19⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797], (20305 : ℚ) / 118, ⟨344, 18, (9 : ℚ) / 59⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (7 : ℚ) / 351], (12779 : ℚ) / 73, ⟨350, 18, (8 : ℚ) / 73⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 254, (2 : ℚ) / 127], (5563 : ℚ) / 32, ⟨347, 18, (11 : ℚ) / 16⟩⟩
]

theorem cells_12_B_baseLcm_i0_ok_p1 :
    (cells_12_B_baseLcm_i0.take 21).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i0_ok_p2 :
    (cells_12_B_baseLcm_i0.drop 21).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i0_ok :
    cells_12_B_baseLcm_i0.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_12_B_baseLcm_i0 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i0_ok_p1 cells_12_B_baseLcm_i0_ok_p2

def cells_12_B_baseLcm_i1 : List CellRow := [
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (25447 : ℚ) / 124, ⟨410, 18, (27 : ℚ) / 62⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212, (24 : ℚ) / 121], (33237 : ℚ) / 166, ⟨400, 18, (37 : ℚ) / 83⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (28 : ℚ) / 261, (106 : ℚ) / 741], (17013 : ℚ) / 86, ⟨395, 18, (28 : ℚ) / 43⟩⟩,
  ⟨3, 8, 27, (1555200 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212], (10841 : ℚ) / 54, ⟨401, 18, (14 : ℚ) / 27⟩⟩,
  ⟨3, 8, 45, (2592000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212], (22013 : ℚ) / 108, ⟨407, 18, (35 : ℚ) / 54⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (21 : ℚ) / 152], (15277 : ℚ) / 76, ⟨402, 18, (1 : ℚ) / 38⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (7 : ℚ) / 95, (28 : ℚ) / 285], (28415 : ℚ) / 144, ⟨394, 18, (47 : ℚ) / 72⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210, (22 : ℚ) / 255], (12471 : ℚ) / 64, ⟨389, 18, (23 : ℚ) / 32⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354, (22 : ℚ) / 255], (11845 : ℚ) / 61, ⟨388, 18, (22 : ℚ) / 61⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212, (22 : ℚ) / 255], (47937 : ℚ) / 250, ⟨383, 18, (62 : ℚ) / 125⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (23995 : ℚ) / 126, ⟨380, 18, (55 : ℚ) / 63⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (72437 : ℚ) / 382, ⟨379, 18, (48 : ℚ) / 191⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (17611 : ℚ) / 90, ⟨391, 18, (16 : ℚ) / 45⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (20897 : ℚ) / 102, ⟨409, 18, (38 : ℚ) / 51⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (25 : ℚ) / 292], (28943 : ℚ) / 146, ⟨396, 18, (35 : ℚ) / 73⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210], (15833 : ℚ) / 80, ⟨395, 18, (33 : ℚ) / 40⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354], (32099 : ℚ) / 164, ⟨391, 18, (37 : ℚ) / 82⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212], (16619 : ℚ) / 86, ⟨386, 18, (21 : ℚ) / 43⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212], (19961 : ℚ) / 104, ⟨383, 18, (45 : ℚ) / 52⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212], (8270 : ℚ) / 43, ⟨384, 18, (28 : ℚ) / 43⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (20361 : ℚ) / 104, ⟨391, 18, (29 : ℚ) / 52⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (16615 : ℚ) / 84, ⟨395, 18, (25 : ℚ) / 42⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (7 : ℚ) / 124], (16431 : ℚ) / 85, ⟨386, 18, (52 : ℚ) / 85⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (13 : ℚ) / 420, (13 : ℚ) / 315], (9811 : ℚ) / 50, ⟨392, 18, (11 : ℚ) / 25⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28], (13726 : ℚ) / 71, ⟨386, 18, (46 : ℚ) / 71⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326], (41149 : ℚ) / 216, ⟨381, 18, (1 : ℚ) / 108⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326], (17149 : ℚ) / 90, ⟨381, 18, (4 : ℚ) / 45⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571], (8761 : ℚ) / 47, ⟨372, 18, (38 : ℚ) / 47⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571], (26281 : ℚ) / 138, ⟨380, 18, (61 : ℚ) / 69⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (1 : ℚ) / 26], (14107 : ℚ) / 74, ⟨381, 18, (10 : ℚ) / 37⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 430, (6 : ℚ) / 215], (7695 : ℚ) / 41, ⟨375, 18, (15 : ℚ) / 41⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911], (16646 : ℚ) / 89, ⟨374, 18, (6 : ℚ) / 89⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388], (10803 : ℚ) / 58, ⟨372, 18, (15 : ℚ) / 29⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927], (21831 : ℚ) / 122, ⟨357, 18, (54 : ℚ) / 61⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927], (15497 : ℚ) / 84, ⟨368, 18, (41 : ℚ) / 42⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (15 : ℚ) / 574], (8450 : ℚ) / 47, ⟨359, 18, (27 : ℚ) / 47⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (7 : ℚ) / 493, (28 : ℚ) / 1479], (5393 : ℚ) / 29, ⟨371, 18, (27 : ℚ) / 29⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (1 : ℚ) / 101, (4 : ℚ) / 303, (16 : ℚ) / 909], (5557 : ℚ) / 30, ⟨370, 18, (7 : ℚ) / 15⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (20171 : ℚ) / 118, ⟨341, 18, (52 : ℚ) / 59⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (16597 : ℚ) / 96, ⟨345, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 288], (48203 : ℚ) / 274, ⟨351, 18, (116 : ℚ) / 137⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (7 : ℚ) / 655, (6 : ℚ) / 421], (12253 : ℚ) / 70, ⟨350, 18, (3 : ℚ) / 35⟩⟩
]

theorem cells_12_B_baseLcm_i1_ok_p1 :
    (cells_12_B_baseLcm_i1.take 21).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i1_ok_p2 :
    (cells_12_B_baseLcm_i1.drop 21).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i1_ok :
    cells_12_B_baseLcm_i1.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_12_B_baseLcm_i1 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i1_ok_p1 cells_12_B_baseLcm_i1_ok_p2

def prevCells_12_B_baseLcm_i1_s4 : List CellRow := [
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49, (2 : ℚ) / 23], (13498 : ℚ) / 65, ⟨415, 18, (21 : ℚ) / 65⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49, (17 : ℚ) / 86], (12975 : ℚ) / 64, ⟨405, 18, (15 : ℚ) / 32⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (23 : ℚ) / 228, (23 : ℚ) / 171], (18908 : ℚ) / 95, ⟨398, 18, (6 : ℚ) / 95⟩⟩,
  ⟨3, 8, 27, (1555200 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49], (206909 : ℚ) / 1018, ⟨406, 18, (255 : ℚ) / 509⟩⟩,
  ⟨3, 8, 45, (2592000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49], (18981 : ℚ) / 92, ⟨412, 18, (29 : ℚ) / 46⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (42 : ℚ) / 337], (26677 : ℚ) / 132, ⟨404, 18, (13 : ℚ) / 66⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 162, (22 : ℚ) / 243], (6162 : ℚ) / 31, ⟨397, 18, (17 : ℚ) / 31⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (9 : ℚ) / 223, (12 : ℚ) / 223, (2 : ℚ) / 23], (14969 : ℚ) / 76, ⟨393, 18, (35 : ℚ) / 38⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (5 : ℚ) / 187, (20 : ℚ) / 561, (27 : ℚ) / 568, (2 : ℚ) / 23], (2755 : ℚ) / 14, ⟨393, 18, (4 : ℚ) / 7⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 431, (32 : ℚ) / 1293, (23 : ℚ) / 697, (11 : ℚ) / 250, (2 : ℚ) / 23], (16733 : ℚ) / 86, ⟨389, 18, (6 : ℚ) / 43⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (4 : ℚ) / 303, (16 : ℚ) / 909, (23 : ℚ) / 980, (22 : ℚ) / 703, (29 : ℚ) / 695, (2 : ℚ) / 23], (11394 : ℚ) / 59, ⟨386, 18, (14 : ℚ) / 59⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 308, (1 : ℚ) / 77, (4 : ℚ) / 231, (16 : ℚ) / 693, (31 : ℚ) / 1007, (91 : ℚ) / 2217, (2 : ℚ) / 23], (1153 : ℚ) / 6, ⟨384, 18, (1 : ℚ) / 3⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (13534 : ℚ) / 69, ⟨392, 18, (20 : ℚ) / 69⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (10883 : ℚ) / 53, ⟨410, 18, (36 : ℚ) / 53⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (1 : ℚ) / 14], (45553 : ℚ) / 228, ⟨399, 18, (67 : ℚ) / 114⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (9 : ℚ) / 223, (12 : ℚ) / 223], (16405 : ℚ) / 82, ⟨400, 18, (5 : ℚ) / 41⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (5 : ℚ) / 187, (20 : ℚ) / 561, (27 : ℚ) / 568], (7340 : ℚ) / 37, ⟨396, 18, (28 : ℚ) / 37⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 431, (32 : ℚ) / 1293, (23 : ℚ) / 697, (11 : ℚ) / 250], (12159 : ℚ) / 62, ⟨392, 18, (7 : ℚ) / 31⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (4 : ℚ) / 303, (16 : ℚ) / 909, (23 : ℚ) / 980, (22 : ℚ) / 703, (29 : ℚ) / 695], (13821 : ℚ) / 71, ⟨389, 18, (23 : ℚ) / 71⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 308, (1 : ℚ) / 77, (4 : ℚ) / 231, (16 : ℚ) / 693, (31 : ℚ) / 1007, (91 : ℚ) / 2217], (24949 : ℚ) / 128, ⟨389, 18, (53 : ℚ) / 64⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057], (11971 : ℚ) / 61, ⟨392, 18, (30 : ℚ) / 61⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057], (6741 : ℚ) / 34, ⟨396, 18, (9 : ℚ) / 17⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (7 : ℚ) / 124], (31585 : ℚ) / 163, ⟨387, 18, (89 : ℚ) / 163⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (13 : ℚ) / 420, (13 : ℚ) / 315], (42091 : ℚ) / 214, ⟨393, 18, (40 : ℚ) / 107⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28], (11433 : ℚ) / 59, ⟨387, 18, (33 : ℚ) / 59⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326], (14704 : ℚ) / 77, ⟨381, 18, (71 : ℚ) / 77⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (10 : ℚ) / 1021, (7 : ℚ) / 536, (7 : ℚ) / 402, (14 : ℚ) / 603, (11 : ℚ) / 326], (8979 : ℚ) / 47, ⟨382, 18, (4 : ℚ) / 47⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571], (13081 : ℚ) / 70, ⟨373, 18, (26 : ℚ) / 35⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571], (2100 : ℚ) / 11, ⟨381, 18, (9 : ℚ) / 11⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (1 : ℚ) / 26], (16817 : ℚ) / 88, ⟨382, 18, (9 : ℚ) / 44⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (9 : ℚ) / 430, (6 : ℚ) / 215], (19002 : ℚ) / 101, ⟨376, 18, (28 : ℚ) / 101⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911], (9562 : ℚ) / 51, ⟨374, 18, (50 : ℚ) / 51⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (10 : ℚ) / 1021, (7 : ℚ) / 536, (7 : ℚ) / 402, (14 : ℚ) / 603], (6910 : ℚ) / 37, ⟨373, 18, (19 : ℚ) / 37⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462], (10944 : ℚ) / 61, ⟨358, 18, (50 : ℚ) / 61⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462], (20715 : ℚ) / 112, ⟨369, 18, (51 : ℚ) / 56⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (15 : ℚ) / 574], (12617 : ℚ) / 70, ⟨360, 18, (17 : ℚ) / 35⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (7 : ℚ) / 493, (28 : ℚ) / 1479], (28709 : ℚ) / 154, ⟨372, 18, (65 : ℚ) / 77⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (5 : ℚ) / 504, (5 : ℚ) / 378, (10 : ℚ) / 567], (13186 : ℚ) / 71, ⟨371, 18, (31 : ℚ) / 71⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (9941 : ℚ) / 58, ⟨342, 18, (23 : ℚ) / 29⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (21841 : ℚ) / 126, ⟨346, 18, (43 : ℚ) / 63⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (5 : ℚ) / 288], (13934 : ℚ) / 79, ⟨352, 18, (60 : ℚ) / 79⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (4 : ℚ) / 373, (13 : ℚ) / 909], (23871 : ℚ) / 136, ⟨351, 18, (3 : ℚ) / 68⟩⟩
]

theorem prevCells_12_B_baseLcm_i1_s4_ok_p1 :
    (prevCells_12_B_baseLcm_i1_s4.take 21).all (checkCellRow 12 ((13498 : ℚ) / 65)) = true := by
  decide +kernel

theorem prevCells_12_B_baseLcm_i1_s4_ok_p2 :
    (prevCells_12_B_baseLcm_i1_s4.drop 21).all (checkCellRow 12 ((13498 : ℚ) / 65)) = true := by
  decide +kernel

theorem prevCells_12_B_baseLcm_i1_s4_ok :
    prevCells_12_B_baseLcm_i1_s4.all (checkCellRow 12 ((13498 : ℚ) / 65)) = true :=
  StagedCells.list_all_of_split 21 prevCells_12_B_baseLcm_i1_s4 (checkCellRow 12 ((13498 : ℚ) / 65)) prevCells_12_B_baseLcm_i1_s4_ok_p1 prevCells_12_B_baseLcm_i1_s4_ok_p2

def lam_12_B_baseLcm_i1_s4 : List (ℕ × ℚ) := [(2, (479513439863749872 : ℚ)), (3, (208484104288586901 : ℚ)), (4, (107224606537174110 : ℚ)), (5, (25326057372277321 : ℚ)), (6, (5819828760732987 : ℚ)), (7, (2000796487908031 : ℚ)), (8, (278810347253680 : ℚ))]

theorem lam_12_B_baseLcm_i1_s4_ok_p1_p1 :
    ((prevCells_12_B_baseLcm_i1_s4.take 21).take 10).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p1_p2 :
    ((prevCells_12_B_baseLcm_i1_s4.take 21).drop 10).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p1 :
    (prevCells_12_B_baseLcm_i1_s4.take 21).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 10 (prevCells_12_B_baseLcm_i1_s4.take 21) (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) lam_12_B_baseLcm_i1_s4_ok_p1_p1 lam_12_B_baseLcm_i1_s4_ok_p1_p2

theorem lam_12_B_baseLcm_i1_s4_ok_p2_p1 :
    ((prevCells_12_B_baseLcm_i1_s4.drop 21).take 10).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p2_p2 :
    ((prevCells_12_B_baseLcm_i1_s4.drop 21).drop 10).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p2 :
    (prevCells_12_B_baseLcm_i1_s4.drop 21).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 10 (prevCells_12_B_baseLcm_i1_s4.drop 21) (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) lam_12_B_baseLcm_i1_s4_ok_p2_p1 lam_12_B_baseLcm_i1_s4_ok_p2_p2

theorem lam_12_B_baseLcm_i1_s4_ok :
    prevCells_12_B_baseLcm_i1_s4.all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 21 prevCells_12_B_baseLcm_i1_s4 (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) lam_12_B_baseLcm_i1_s4_ok_p1 lam_12_B_baseLcm_i1_s4_ok_p2

def dmaxW_12_B_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨395, 18, (2 : ℚ) / 41⟩⟩
]

theorem dmaxW_12_B_baseLcm_i1_s4_ok :
    dmaxW_12_B_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_B_baseLcm lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_12_B_baseLcm_i1_s4 : ℚ := (13498 : ℚ) / 65

def pdW_12_B_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 10, 154, (3 : ℚ) / 2, ⟨411, 18, (70 : ℚ) / 187⟩, 208, 1, 33, 100⟩,
  ⟨8, 2, 167, (99 : ℚ), ⟨406, 18, (61 : ℚ) / 123⟩, 208, 1, 33, 100⟩,
  ⟨8, 3, 167, (380 : ℚ), ⟨401, 18, (53 : ℚ) / 93⟩, 208, 1, 33, 100⟩,
  ⟨8, 4, 167, (805 : ℚ), ⟨396, 18, (66 : ℚ) / 71⟩, 208, 1, 33, 100⟩,
  ⟨9, 2, 112, (111 : ℚ), ⟨406, 18, (71 : ℚ) / 160⟩, 208, 1, 33, 100⟩,
  ⟨9, 3, 112, (432 : ℚ), ⟨401, 18, (23 : ℚ) / 40⟩, 208, 1, 33, 100⟩,
  ⟨10, 2, 40, (117 : ℚ), ⟨406, 18, (8 : ℚ) / 19⟩, 208, 1, 33, 100⟩
]

theorem pdW_12_B_baseLcm_i1_s4_ok :
    pdW_12_B_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 12 B_prior_12_B_baseLcm_i1_s4 StagedCellsLow.sharpM_12 lam_12_B_baseLcm_i1_s4 NQ_12_B_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_B_baseLcm_i2 : List CellRow := [
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (13975 : ℚ) / 69, ⟨405, 18, (5 : ℚ) / 69⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589, (40 : ℚ) / 191], (29131 : ℚ) / 148, ⟨393, 18, (49 : ℚ) / 74⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (12 : ℚ) / 109, (16 : ℚ) / 109], (28313 : ℚ) / 146, ⟨387, 18, (62 : ℚ) / 73⟩⟩,
  ⟨3, 8, 27, (777600 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589], (104253 : ℚ) / 526, ⟨396, 18, (105 : ℚ) / 263⟩⟩,
  ⟨3, 8, 45, (1296000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589], (6843 : ℚ) / 34, ⟨402, 18, (9 : ℚ) / 17⟩⟩,
  ⟨3, 8, 75, (2160000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (14 : ℚ) / 109], (22217 : ℚ) / 112, ⟨396, 18, (41 : ℚ) / 56⟩⟩,
  ⟨3, 8, 63, (1814400 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (14 : ℚ) / 205, (49 : ℚ) / 538], (40871 : ℚ) / 210, ⟨389, 18, (26 : ℚ) / 105⟩⟩,
  ⟨3, 8, 63, (1814400 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283, (14 : ℚ) / 173], (5571 : ℚ) / 29, ⟨384, 18, (6 : ℚ) / 29⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102, (14 : ℚ) / 173], (42497 : ℚ) / 222, ⟨382, 18, (95 : ℚ) / 111⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589, (14 : ℚ) / 173], (11353 : ℚ) / 60, ⟨378, 18, (13 : ℚ) / 30⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (40275 : ℚ) / 214, ⟨376, 18, (43 : ℚ) / 107⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (12759 : ℚ) / 68, ⟨375, 18, (9 : ℚ) / 34⟩⟩,
  ⟨4, 7, 135, (2592000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356], (21311 : ℚ) / 110, ⟨387, 18, (26 : ℚ) / 55⟩⟩,
  ⟨4, 7, 625, (12000000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356], (32469 : ℚ) / 160, ⟨405, 18, (69 : ℚ) / 80⟩⟩,
  ⟨4, 7, 525, (10080000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (4 : ℚ) / 51], (19237 : ℚ) / 98, ⟨392, 18, (29 : ℚ) / 49⟩⟩,
  ⟨4, 7, 735, (14112000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283], (30171 : ℚ) / 154, ⟨391, 18, (64 : ℚ) / 77⟩⟩,
  ⟨4, 7, 735, (14112000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102], (13755 : ℚ) / 71, ⟨387, 18, (33 : ℚ) / 71⟩⟩,
  ⟨4, 7, 729, (13996800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589], (10148 : ℚ) / 53, ⟨382, 18, (50 : ℚ) / 53⟩⟩,
  ⟨4, 7, 891, (1555200 : ℚ) / 907, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589], (10856 : ℚ) / 57, ⟨380, 18, (52 : ℚ) / 57⟩⟩,
  ⟨4, 7, 1089, (1900800 : ℚ) / 907, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589], (22931 : ℚ) / 120, ⟨382, 18, (11 : ℚ) / 60⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (18413 : ℚ) / 94, ⟨391, 18, (36 : ℚ) / 47⟩⟩,
  ⟨5, 6, 4375, (252000000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (10093 : ℚ) / 51, ⟨395, 18, (41 : ℚ) / 51⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (13 : ℚ) / 253], (7541 : ℚ) / 39, ⟨386, 18, (28 : ℚ) / 39⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (13 : ℚ) / 461, (27 : ℚ) / 718], (25517 : ℚ) / 130, ⟨392, 18, (37 : ℚ) / 65⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335], (106093 : ℚ) / 548, ⟨387, 18, (55 : ℚ) / 274⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356], (37451 : ℚ) / 196, ⟨382, 18, (15 : ℚ) / 98⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356], (27173 : ℚ) / 142, ⟨382, 18, (51 : ℚ) / 71⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (7691 : ℚ) / 41, ⟨375, 18, (7 : ℚ) / 41⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (24911 : ℚ) / 130, ⟨383, 18, (16 : ℚ) / 65⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (20 : ℚ) / 573], (36453 : ℚ) / 190, ⟨383, 18, (68 : ℚ) / 95⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (6 : ℚ) / 311, (7 : ℚ) / 272], (8321 : ℚ) / 44, ⟨378, 18, (5 : ℚ) / 22⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489], (18877 : ℚ) / 100, ⟨377, 18, (27 : ℚ) / 50⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733], (22965 : ℚ) / 122, ⟨376, 18, (29 : ℚ) / 61⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (52079 : ℚ) / 290, ⟨359, 18, (24 : ℚ) / 145⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (27399 : ℚ) / 148, ⟨370, 18, (19 : ℚ) / 74⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (13 : ℚ) / 530], (11018 : ℚ) / 61, ⟨361, 18, (15 : ℚ) / 61⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (24 : ℚ) / 1777, (17 : ℚ) / 944], (8416 : ℚ) / 45, ⟨374, 18, (2 : ℚ) / 45⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (11 : ℚ) / 1154, (22 : ℚ) / 1731, (88 : ℚ) / 5193], (2983 : ℚ) / 16, ⟨372, 18, (7 : ℚ) / 8⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (9941 : ℚ) / 58, ⟨342, 18, (23 : ℚ) / 29⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (21841 : ℚ) / 126, ⟨346, 18, (43 : ℚ) / 63⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (7 : ℚ) / 409], (10235 : ℚ) / 58, ⟨352, 18, (27 : ℚ) / 29⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (5 : ℚ) / 471, (8 : ℚ) / 565], (46194 : ℚ) / 263, ⟨351, 18, (75 : ℚ) / 263⟩⟩
]

theorem cells_12_B_baseLcm_i2_ok_p1 :
    (cells_12_B_baseLcm_i2.take 21).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i2_ok_p2 :
    (cells_12_B_baseLcm_i2.drop 21).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i2_ok :
    cells_12_B_baseLcm_i2.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_12_B_baseLcm_i2 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i2_ok_p1 cells_12_B_baseLcm_i2_ok_p2

def tables_12_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (13 : ℚ) / 8, cells_12_B_baseLcm_i0⟩,
  ⟨(13 : ℚ) / 8, (47 : ℚ) / 16, cells_12_B_baseLcm_i1⟩,
  ⟨(47 : ℚ) / 16, (6 : ℚ), cells_12_B_baseLcm_i2⟩
]

theorem tables_12_B_baseLcm_cover :
    checkWCover 12 (tables_12_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_B_baseLcm_all_ok :
    ∀ t ∈ tables_12_B_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  intro t ht
  simp only [tables_12_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cells_12_B_baseLcm_i0_ok
  · exact cells_12_B_baseLcm_i1_ok
  · exact cells_12_B_baseLcm_i2_ok

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_13`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2532`,
`43` primes in `[17..227]`). -/
theorem lonelyRunnerPosInt_W_12_B_baseLcm_p_gt_13 {S₁ : ℕ}
    (hD : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_12_B_baseLcm_p_gt_13.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_12_B_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
      (∀ q ∈ primes_12_B_baseLcm_p_gt_13.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_12_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_12 tables_12_B_baseLcm
    StagedCellsLow.B_allok_12 B_target_12_B_baseLcm B_scen_12_B_baseLcm 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13
    206 1 74 100 modulus_12_B_baseLcm_p_gt_13 primes_12_B_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B157`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2532`,
`35` primes in `[157..353]`). -/
theorem lonelyRunnerPosInt_W_12_B_baseLcm_B157 {S₁ : ℕ}
    (hD : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_12_B_baseLcm_B157.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_12_B_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
      (∀ q ∈ primes_12_B_baseLcm_B157.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_12_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_12 tables_12_B_baseLcm
    StagedCellsLow.B_allok_12 B_target_12_B_baseLcm B_scen_12_B_baseLcm 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157
    206 4 186 1000 modulus_12_B_baseLcm_B157 primes_12_B_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B167`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2532`,
`35` primes in `[167..367]`). -/
theorem lonelyRunnerPosInt_W_12_B_baseLcm_B167 {S₁ : ℕ}
    (hD : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_12_B_baseLcm_B167.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_12_B_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
      (∀ q ∈ primes_12_B_baseLcm_B167.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_12_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_12 tables_12_B_baseLcm
    StagedCellsLow.B_allok_12 B_target_12_B_baseLcm B_scen_12_B_baseLcm 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167
    206 1 74 100 modulus_12_B_baseLcm_B167 primes_12_B_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_B_baseLcm

/-! ### `n = 13` (`k = 14`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5328`, `4` intervals) -/

section Track_13_P_baseLcm

def B_scen_13_P_baseLcm : ℚ := (11804 : ℚ) / 43
def B_target_13_P_baseLcm : ℚ := (171583 : ℚ) / 625
theorem B_scen_le_target_13_P_baseLcm : B_scen_13_P_baseLcm ≤ B_target_13_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_14` (`55` primes, `[17..293]`). -/
def primes_13_P_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293
]
def NQ_13_P_baseLcm_p_gt_14 : ℕ := 489625424456875134998667526931774234453458097938644866133713135903734228734838383982960434509277617910703380273913
def modulus_13_P_baseLcm_p_gt_14 : ℕ := 176441417957279523648119830005134163127648160173170063959944865654269666666886360052099622179763282390301070115507288680

theorem primes_13_P_baseLcm_p_gt_14_prod_eq : (primes_13_P_baseLcm_p_gt_14.prod : ℕ) = NQ_13_P_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_P_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 275 4 116 1000 modulus_13_P_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_p_gt_14 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 275 4 116 1000 modulus_13_P_baseLcm_p_gt_14
    primes_13_P_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B191` (`46` primes, `[191..457]`). -/
def primes_13_P_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457
]
def NQ_13_P_baseLcm_B191 : ℕ := 4060232156928483941461708955528127303091462120666603494850434394570386325771056445031492020652442263766346510703573
def modulus_13_P_baseLcm_B191 : ℕ := 1463145260070748473145141439214115954942039289803417235404302538427384416354857900531548464562314094170840628597139566280

theorem primes_13_P_baseLcm_B191_prod_eq : (primes_13_P_baseLcm_B191.prod : ℕ) = NQ_13_P_baseLcm_B191 := by decide +kernel

theorem primes_13_P_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191 275 1 46 100 modulus_13_P_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_B191 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191 275 1 46 100 modulus_13_P_baseLcm_B191
    primes_13_P_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_P_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541], (43933 : ℚ) / 162, ⟨542, 18, (31 : ℚ) / 81⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541], (11804 : ℚ) / 43, ⟨549, 18, (1 : ℚ) / 43⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (3 : ℚ) / 32], (14497 : ℚ) / 54, ⟨536, 18, (25 : ℚ) / 27⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555], (18243 : ℚ) / 68, ⟨536, 18, (19 : ℚ) / 34⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385], (47367 : ℚ) / 178, ⟨532, 18, (19 : ℚ) / 89⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (30011 : ℚ) / 113, ⟨531, 18, (19 : ℚ) / 113⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529, (9 : ℚ) / 238, (18 : ℚ) / 317], (41882 : ℚ) / 159, ⟨526, 18, (130 : ℚ) / 159⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (31827 : ℚ) / 122, ⟨521, 18, (46 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (20 : ℚ) / 541, (18 : ℚ) / 317], (52087 : ℚ) / 202, ⟨515, 18, (72 : ℚ) / 101⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541, (18 : ℚ) / 317], (36918 : ℚ) / 145, ⟨509, 18, (31 : ℚ) / 145⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (22778 : ℚ) / 87, ⟨523, 18, (55 : ℚ) / 87⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (21745 : ℚ) / 81, ⟨536, 18, (74 : ℚ) / 81⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (44503 : ℚ) / 168, ⟨529, 18, (67 : ℚ) / 84⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (14 : ℚ) / 353, (11 : ℚ) / 208], (28327 : ℚ) / 109, ⟨519, 18, (83 : ℚ) / 109⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458, (4 : ℚ) / 83], (6221 : ℚ) / 24, ⟨518, 18, (5 : ℚ) / 12⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557, (4 : ℚ) / 83], (11129 : ℚ) / 43, ⟨517, 18, (27 : ℚ) / 43⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (4 : ℚ) / 83], (36077 : ℚ) / 140, ⟨515, 18, (27 : ℚ) / 70⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (32765 : ℚ) / 128, ⟨511, 18, (61 : ℚ) / 64⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (29291 : ℚ) / 116, ⟨505, 18, (1 : ℚ) / 58⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (22348 : ℚ) / 87, ⟨513, 18, (65 : ℚ) / 87⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (17433 : ℚ) / 67, ⟨520, 18, (26 : ℚ) / 67⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (11 : ℚ) / 248], (33875 : ℚ) / 132, ⟨513, 18, (17 : ℚ) / 66⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458], (7699 : ℚ) / 30, ⟨513, 18, (4 : ℚ) / 15⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557], (34177 : ℚ) / 134, ⟨510, 18, (7 : ℚ) / 67⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981], (7364 : ℚ) / 29, ⟨507, 18, (25 : ℚ) / 29⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192], (13183 : ℚ) / 52, ⟨507, 18, (1 : ℚ) / 26⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (11311 : ℚ) / 45, ⟨502, 18, (32 : ℚ) / 45⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (8203 : ℚ) / 33, ⟨497, 18, (5 : ℚ) / 33⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (14795 : ℚ) / 59, ⟨501, 18, (31 : ℚ) / 59⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (32 : ℚ) / 1023], (28117 : ℚ) / 112, ⟨502, 18, (5 : ℚ) / 56⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (5 : ℚ) / 289, (20 : ℚ) / 867], (14682 : ℚ) / 59, ⟨497, 18, (41 : ℚ) / 59⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (60113 : ℚ) / 242, ⟨496, 18, (97 : ℚ) / 121⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362], (13345 : ℚ) / 54, ⟨494, 18, (7 : ℚ) / 27⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437], (14453 : ℚ) / 59, ⟨489, 18, (55 : ℚ) / 59⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (13981 : ℚ) / 59, ⟨473, 18, (55 : ℚ) / 59⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (28929 : ℚ) / 118, ⟨490, 18, (19 : ℚ) / 59⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (3 : ℚ) / 136], (17675 : ℚ) / 74, ⟨477, 18, (26 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (1 : ℚ) / 83, (4 : ℚ) / 249], (6575 : ℚ) / 27, ⟨487, 18, (1 : ℚ) / 27⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 129, (4 : ℚ) / 387, (9 : ℚ) / 653], (13577 : ℚ) / 56, ⟨484, 18, (25 : ℚ) / 28⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540], (10525 : ℚ) / 44, ⟨478, 18, (9 : ℚ) / 22⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827], (11915 : ℚ) / 52, ⟨458, 18, (7 : ℚ) / 26⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827], (65381 : ℚ) / 284, ⟨460, 18, (61 : ℚ) / 142⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (18 : ℚ) / 1189], (14889 : ℚ) / 64, ⟨465, 18, (9 : ℚ) / 32⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 617, (11 : ℚ) / 1018], (16033 : ℚ) / 69, ⟨464, 18, (50 : ℚ) / 69⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980], (12222 : ℚ) / 53, ⟨461, 18, (11 : ℚ) / 53⟩⟩
]

theorem cells_13_P_baseLcm_i0_ok_p1 :
    (cells_13_P_baseLcm_i0.take 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i0_ok_p2 :
    (cells_13_P_baseLcm_i0.drop 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i0_ok :
    cells_13_P_baseLcm_i0.all (checkCellRow 13 B_scen_13_P_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_P_baseLcm_i0 (checkCellRow 13 B_scen_13_P_baseLcm) cells_13_P_baseLcm_i0_ok_p1 cells_13_P_baseLcm_i0_ok_p2

def prevCells_13_P_baseLcm_i0_s13 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383, (10 : ℚ) / 199], (31409 : ℚ) / 114, ⟨551, 18, (2 : ℚ) / 57⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383, (10 : ℚ) / 199], (10317 : ℚ) / 37, ⟨557, 18, (25 : ℚ) / 37⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383, (19 : ℚ) / 261], (155353 : ℚ) / 562, ⟨552, 18, (241 : ℚ) / 281⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (8 : ℚ) / 223, (21 : ℚ) / 439], (15841 : ℚ) / 58, ⟨546, 18, (7 : ℚ) / 29⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (10 : ℚ) / 403, (9 : ℚ) / 272, (3 : ℚ) / 68], (34841 : ℚ) / 128, ⟨544, 18, (25 : ℚ) / 64⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (8 : ℚ) / 451, (11 : ℚ) / 465, (27 : ℚ) / 856, (9 : ℚ) / 214], (17727 : ℚ) / 65, ⟨545, 18, (29 : ℚ) / 65⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (15 : ℚ) / 481, (20 : ℚ) / 481], (11681 : ℚ) / 43, ⟨543, 18, (13 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (16 : ℚ) / 1809, (9 : ℚ) / 763, (7 : ℚ) / 445, (28 : ℚ) / 1335, (15 : ℚ) / 481, (20 : ℚ) / 481], (13784 : ℚ) / 51, ⟨540, 18, (28 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 789, (3 : ℚ) / 355, (4 : ℚ) / 355, (9 : ℚ) / 599, (12 : ℚ) / 599, (15 : ℚ) / 481, (20 : ℚ) / 481], (45573 : ℚ) / 170, ⟨536, 18, (13 : ℚ) / 85⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 655, (4 : ℚ) / 655, (5 : ℚ) / 614, (10 : ℚ) / 921, (14 : ℚ) / 967, (5 : ℚ) / 259, (15 : ℚ) / 481, (20 : ℚ) / 481], (7949 : ℚ) / 30, ⟨529, 18, (14 : ℚ) / 15⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383], (21451 : ℚ) / 80, ⟨536, 18, (11 : ℚ) / 40⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383], (63199 : ℚ) / 230, ⟨549, 18, (64 : ℚ) / 115⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (2025 : ℚ) / 17689], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (17 : ℚ) / 278], (43505 : ℚ) / 164, ⟨530, 18, (45 : ℚ) / 82⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (5 : ℚ) / 171, (24 : ℚ) / 379], (14087 : ℚ) / 54, ⟨521, 18, (20 : ℚ) / 27⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 387, (13 : ℚ) / 539, (24 : ℚ) / 379], (26159 : ℚ) / 100, ⟨523, 18, (9 : ℚ) / 50⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (24 : ℚ) / 379], (10228 : ℚ) / 39, ⟨524, 18, (20 : ℚ) / 39⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (16 : ℚ) / 1809, (9 : ℚ) / 763, (7 : ℚ) / 445, (28 : ℚ) / 1335, (24 : ℚ) / 379], (35657 : ℚ) / 136, ⟨524, 18, (25 : ℚ) / 68⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 789, (3 : ℚ) / 355, (4 : ℚ) / 355, (9 : ℚ) / 599, (12 : ℚ) / 599, (24 : ℚ) / 379], (38671 : ℚ) / 148, ⟨522, 18, (43 : ℚ) / 74⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 655, (4 : ℚ) / 655, (5 : ℚ) / 614, (10 : ℚ) / 921, (14 : ℚ) / 967, (5 : ℚ) / 259, (24 : ℚ) / 379], (34051 : ℚ) / 132, ⟨515, 18, (61 : ℚ) / 66⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (43699 : ℚ) / 170, ⟨514, 18, (9 : ℚ) / 85⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (36973 : ℚ) / 142, ⟨520, 18, (53 : ℚ) / 71⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (5 : ℚ) / 171], (15571 : ℚ) / 60, ⟨519, 18, (1 : ℚ) / 30⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 387, (13 : ℚ) / 539], (35989 : ℚ) / 138, ⟨521, 18, (40 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631], (39561 : ℚ) / 152, ⟨520, 18, (41 : ℚ) / 76⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (16 : ℚ) / 1809, (9 : ℚ) / 763, (7 : ℚ) / 445, (28 : ℚ) / 1335], (18474 : ℚ) / 71, ⟨520, 18, (28 : ℚ) / 71⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 789, (3 : ℚ) / 355, (4 : ℚ) / 355, (9 : ℚ) / 599, (12 : ℚ) / 599], (19285 : ℚ) / 74, ⟨521, 18, (8 : ℚ) / 37⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (3 : ℚ) / 655, (4 : ℚ) / 655, (5 : ℚ) / 614, (10 : ℚ) / 921, (14 : ℚ) / 967, (5 : ℚ) / 259], (29220 : ℚ) / 113, ⟨517, 18, (19 : ℚ) / 113⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (25373 : ℚ) / 102, ⟨497, 18, (26 : ℚ) / 51⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (17315 : ℚ) / 69, ⟨501, 18, (61 : ℚ) / 69⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (32 : ℚ) / 1023], (16832 : ℚ) / 67, ⟨502, 18, (30 : ℚ) / 67⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (5 : ℚ) / 289, (20 : ℚ) / 867], (18677 : ℚ) / 75, ⟨498, 18, (4 : ℚ) / 75⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (12429 : ℚ) / 50, ⟨497, 18, (4 : ℚ) / 25⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362], (44021 : ℚ) / 178, ⟨494, 18, (55 : ℚ) / 89⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (3 : ℚ) / 580, (1 : ℚ) / 145, (4 : ℚ) / 435, (7 : ℚ) / 540, (8 : ℚ) / 437], (47569 : ℚ) / 194, ⟨490, 18, (39 : ℚ) / 97⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (13043 : ℚ) / 55, ⟨474, 18, (16 : ℚ) / 55⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (35329 : ℚ) / 144, ⟨490, 18, (49 : ℚ) / 72⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (3 : ℚ) / 136], (23425 : ℚ) / 98, ⟨478, 18, (3 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (1 : ℚ) / 83, (4 : ℚ) / 249], (10479 : ℚ) / 43, ⟨487, 18, (17 : ℚ) / 43⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (1 : ℚ) / 129, (4 : ℚ) / 387, (9 : ℚ) / 653], (41489 : ℚ) / 171, ⟨485, 18, (43 : ℚ) / 171⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (3 : ℚ) / 580, (1 : ℚ) / 145, (4 : ℚ) / 435, (7 : ℚ) / 540], (15803 : ℚ) / 66, ⟨478, 18, (29 : ℚ) / 33⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827], (19721 : ℚ) / 86, ⟨458, 18, (27 : ℚ) / 43⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827], (7603 : ℚ) / 33, ⟨460, 18, (26 : ℚ) / 33⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (18 : ℚ) / 1189], (40045 : ℚ) / 172, ⟨465, 18, (55 : ℚ) / 86⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 617, (11 : ℚ) / 1018], (5581 : ℚ) / 24, ⟨465, 18, (1 : ℚ) / 12⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (3 : ℚ) / 580, (1 : ℚ) / 145, (4 : ℚ) / 435], (7156 : ℚ) / 31, ⟨461, 18, (21 : ℚ) / 31⟩⟩
]

theorem prevCells_13_P_baseLcm_i0_s13_ok_p1 :
    (prevCells_13_P_baseLcm_i0_s13.take 22).all (checkCellRow 13 ((10317 : ℚ) / 37)) = true := by
  decide +kernel

theorem prevCells_13_P_baseLcm_i0_s13_ok_p2 :
    (prevCells_13_P_baseLcm_i0_s13.drop 22).all (checkCellRow 13 ((10317 : ℚ) / 37)) = true := by
  decide +kernel

theorem prevCells_13_P_baseLcm_i0_s13_ok :
    prevCells_13_P_baseLcm_i0_s13.all (checkCellRow 13 ((10317 : ℚ) / 37)) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_P_baseLcm_i0_s13 (checkCellRow 13 ((10317 : ℚ) / 37)) prevCells_13_P_baseLcm_i0_s13_ok_p1 prevCells_13_P_baseLcm_i0_s13_ok_p2

def lam_13_P_baseLcm_i0_s13 : List (ℕ × ℚ) := [(3, (1020495581051068997267 : ℚ)), (4, (427343208145338776075 : ℚ)), (5, (38433127037869687689 : ℚ)), (6, (6753728283253554131 : ℚ)), (7, (2070351114006172606 : ℚ)), (8, (226146941785623128 : ℚ))]

theorem lam_13_P_baseLcm_i0_s13_ok_p1_p1 :
    ((prevCells_13_P_baseLcm_i0_s13.take 22).take 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s13_ok_p1_p2 :
    ((prevCells_13_P_baseLcm_i0_s13.take 22).drop 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s13_ok_p1 :
    (prevCells_13_P_baseLcm_i0_s13.take 22).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_P_baseLcm_i0_s13.take 22) (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) lam_13_P_baseLcm_i0_s13_ok_p1_p1 lam_13_P_baseLcm_i0_s13_ok_p1_p2

theorem lam_13_P_baseLcm_i0_s13_ok_p2_p1 :
    ((prevCells_13_P_baseLcm_i0_s13.drop 22).take 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s13_ok_p2_p2 :
    ((prevCells_13_P_baseLcm_i0_s13.drop 22).drop 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s13_ok_p2 :
    (prevCells_13_P_baseLcm_i0_s13.drop 22).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_P_baseLcm_i0_s13.drop 22) (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) lam_13_P_baseLcm_i0_s13_ok_p2_p1 lam_13_P_baseLcm_i0_s13_ok_p2_p2

theorem lam_13_P_baseLcm_i0_s13_ok :
    prevCells_13_P_baseLcm_i0_s13.all (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_P_baseLcm_i0_s13 (checkCellLambdaRow lam_13_P_baseLcm_i0_s13) lam_13_P_baseLcm_i0_s13_ok_p1 lam_13_P_baseLcm_i0_s13_ok_p2

def dmaxW_13_P_baseLcm_i0_s13 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 165, 2, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨547, 18, (13 : ℚ) / 32⟩⟩,
  ⟨1, 12, 165, 1, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨523, 18, (57 : ℚ) / 97⟩⟩
]

theorem dmaxW_13_P_baseLcm_i0_s13_ok :
    dmaxW_13_P_baseLcm_i0_s13.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_P_baseLcm lam_13_P_baseLcm_i0_s13) = true := by
  decide +kernel

def B_prior_13_P_baseLcm_i0_s13 : ℚ := (10317 : ℚ) / 37

def pdW_13_P_baseLcm_i0_s13 : List PddWitness := [
  ⟨1, 10, 165, (7 : ℚ) / 3, ⟨557, 18, (1 : ℚ) / 41⟩, 279, 1, 16, 100⟩,
  ⟨8, 3, 165, (7486 : ℚ), ⟨543, 18, (82 : ℚ) / 93⟩, 279, 1, 16, 100⟩,
  ⟨8, 4, 165, (13939 : ℚ), ⟨539, 18, (15 : ℚ) / 58⟩, 279, 1, 16, 100⟩,
  ⟨8, 5, 165, (20783 : ℚ), ⟨534, 18, (79 : ℚ) / 122⟩, 279, 1, 16, 100⟩,
  ⟨9, 3, 111, (16110 : ℚ), ⟨543, 18, (67 : ℚ) / 77⟩, 279, 1, 16, 100⟩,
  ⟨9, 4, 111, (30045 : ℚ), ⟨539, 18, (11 : ℚ) / 43⟩, 279, 1, 16, 100⟩,
  ⟨10, 2, 54, (7623 : ℚ), ⟨548, 18, (41 : ℚ) / 61⟩, 279, 1, 16, 100⟩,
  ⟨10, 3, 54, (23227 : ℚ), ⟨543, 18, (98 : ℚ) / 113⟩, 279, 1, 16, 100⟩,
  ⟨11, 2, 19, (2963 : ℚ), ⟨549, 18, (1 : ℚ) / 47⟩, 279, 1, 16, 100⟩
]

theorem pdW_13_P_baseLcm_i0_s13_ok :
    pdW_13_P_baseLcm_i0_s13.all (checkPddWitnessRowQ 128 13 B_prior_13_P_baseLcm_i0_s13 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s13 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_P_baseLcm_i1 : List CellRow := [
  ⟨3, 9, 27, (202800 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197], (11116 : ℚ) / 41, ⟨542, 18, (10 : ℚ) / 41⟩⟩,
  ⟨3, 9, 45, (338000 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197], (14271 : ℚ) / 52, ⟨548, 18, (23 : ℚ) / 26⟩⟩,
  ⟨3, 9, 45, (338000 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (23 : ℚ) / 257], (43487 : ℚ) / 162, ⟨536, 18, (71 : ℚ) / 81⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (29 : ℚ) / 594, (58 : ℚ) / 891], (40763 : ℚ) / 152, ⟨536, 18, (27 : ℚ) / 76⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (14 : ℚ) / 439, (29 : ℚ) / 682, (11 : ℚ) / 194], (46811 : ℚ) / 176, ⟨531, 18, (83 : ℚ) / 88⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681, (19 : ℚ) / 352], (42469 : ℚ) / 160, ⟨530, 18, (69 : ℚ) / 80⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (5 : ℚ) / 331, (11 : ℚ) / 546, (22 : ℚ) / 819, (25 : ℚ) / 698, (19 : ℚ) / 352], (11581 : ℚ) / 44, ⟨526, 18, (9 : ℚ) / 22⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197, (19 : ℚ) / 352], (17721 : ℚ) / 68, ⟨521, 18, (7 : ℚ) / 34⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (7 : ℚ) / 197, (19 : ℚ) / 352], (19595 : ℚ) / 76, ⟨515, 18, (25 : ℚ) / 38⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197, (19 : ℚ) / 352], (22937 : ℚ) / 90, ⟨509, 18, (32 : ℚ) / 45⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (27921 : ℚ) / 106, ⟨526, 18, (43 : ℚ) / 53⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (29165 : ℚ) / 108, ⟨540, 18, (5 : ℚ) / 54⟩⟩,
  ⟨4, 8, 525, (35490000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (13 : ℚ) / 217], (11721 : ℚ) / 44, ⟨532, 18, (17 : ℚ) / 22⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (7 : ℚ) / 173, (28 : ℚ) / 519], (31767 : ℚ) / 122, ⟨520, 18, (47 : ℚ) / 61⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812, (17 : ℚ) / 322], (49885 : ℚ) / 192, ⟨519, 18, (61 : ℚ) / 96⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593, (17 : ℚ) / 322], (32427 : ℚ) / 125, ⟨518, 18, (104 : ℚ) / 125⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (17 : ℚ) / 322], (11617 : ℚ) / 45, ⟨516, 18, (14 : ℚ) / 45⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (17 : ℚ) / 322], (8984 : ℚ) / 35, ⟨513, 18, (13 : ℚ) / 35⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (17 : ℚ) / 322], (40559 : ℚ) / 160, ⟨506, 18, (79 : ℚ) / 80⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (34669 : ℚ) / 134, ⟨517, 18, (30 : ℚ) / 67⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (41403 : ℚ) / 158, ⟨524, 18, (7 : ℚ) / 79⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (26 : ℚ) / 625], (104435 : ℚ) / 404, ⟨517, 18, (1 : ℚ) / 202⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812], (23009 : ℚ) / 89, ⟨517, 18, (5 : ℚ) / 89⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593], (29805 : ℚ) / 116, ⟨513, 18, (51 : ℚ) / 58⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369], (13551 : ℚ) / 53, ⟨511, 18, (19 : ℚ) / 53⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108], (18397 : ℚ) / 72, ⟨511, 18, (1 : ℚ) / 36⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (25109 : ℚ) / 99, ⟨507, 18, (25 : ℚ) / 99⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (38505 : ℚ) / 154, ⟨500, 18, (5 : ℚ) / 77⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (10341 : ℚ) / 41, ⟨504, 18, (18 : ℚ) / 41⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (10 : ℚ) / 339], (28787 : ℚ) / 114, ⟨505, 18, (2 : ℚ) / 57⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 491, (32 : ℚ) / 1473], (31537 : ℚ) / 126, ⟨500, 18, (37 : ℚ) / 63⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 850, (6 : ℚ) / 425, (8 : ℚ) / 425], (14733 : ℚ) / 59, ⟨499, 18, (25 : ℚ) / 59⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405], (67147 : ℚ) / 270, ⟨497, 18, (52 : ℚ) / 135⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683], (10119 : ℚ) / 41, ⟨493, 18, (25 : ℚ) / 41⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (12379 : ℚ) / 52, ⟨476, 18, (3 : ℚ) / 26⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (23394 : ℚ) / 95, ⟨492, 18, (48 : ℚ) / 95⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 385], (63815 : ℚ) / 266, ⟨479, 18, (108 : ℚ) / 133⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 355, (16 : ℚ) / 1065], (37645 : ℚ) / 154, ⟨488, 18, (69 : ℚ) / 77⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 137, (4 : ℚ) / 411, (16 : ℚ) / 1233], (26311 : ℚ) / 108, ⟨487, 18, (13 : ℚ) / 54⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408], (4813 : ℚ) / 20, ⟨481, 18, (3 : ℚ) / 10⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (47339 : ℚ) / 206, ⟨459, 18, (62 : ℚ) / 103⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (9697 : ℚ) / 42, ⟨461, 18, (16 : ℚ) / 21⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 499], (17956 : ℚ) / 77, ⟨466, 18, (30 : ℚ) / 77⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 657, (11 : ℚ) / 1084], (37775 : ℚ) / 162, ⟨466, 18, (29 : ℚ) / 81⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921], (31509 : ℚ) / 136, ⟨463, 18, (25 : ℚ) / 68⟩⟩
]

theorem cells_13_P_baseLcm_i1_ok_p1 :
    (cells_13_P_baseLcm_i1.take 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i1_ok_p2 :
    (cells_13_P_baseLcm_i1.drop 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i1_ok :
    cells_13_P_baseLcm_i1.all (checkCellRow 13 B_scen_13_P_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_P_baseLcm_i1 (checkCellRow 13 B_scen_13_P_baseLcm) cells_13_P_baseLcm_i1_ok_p1 cells_13_P_baseLcm_i1_ok_p2

def cells_13_P_baseLcm_i2 : List CellRow := [
  ⟨3, 9, 27, (73008 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901, (17 : ℚ) / 519], (44473 : ℚ) / 164, ⟨542, 18, (29 : ℚ) / 82⟩⟩,
  ⟨3, 9, 45, (121680 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901, (17 : ℚ) / 519], (45292 : ℚ) / 165, ⟨548, 18, (164 : ℚ) / 165⟩⟩,
  ⟨3, 9, 45, (121680 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901, (41 : ℚ) / 595], (24809 : ℚ) / 92, ⟨539, 18, (15 : ℚ) / 46⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (5 : ℚ) / 128, (5 : ℚ) / 96], (64259 : ℚ) / 238, ⟨539, 18, (118 : ℚ) / 119⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (15283 : ℚ) / 57, ⟨536, 18, (14 : ℚ) / 57⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (39633 : ℚ) / 148, ⟨535, 18, (43 : ℚ) / 74⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318], (4516 : ℚ) / 17, ⟨531, 18, (5 : ℚ) / 17⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 958, (6 : ℚ) / 479, (8 : ℚ) / 479, (21 : ℚ) / 943, (28 : ℚ) / 943, (31 : ℚ) / 783], (68417 : ℚ) / 260, ⟨526, 18, (37 : ℚ) / 130⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (8 : ℚ) / 361, (6 : ℚ) / 203, (8 : ℚ) / 203], (22951 : ℚ) / 88, ⟨521, 18, (27 : ℚ) / 44⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (8 : ℚ) / 361, (6 : ℚ) / 203, (8 : ℚ) / 203], (3095 : ℚ) / 12, ⟨515, 18, (5 : ℚ) / 6⟩⟩,
  ⟨4, 8, 135, (1140750 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901], (21113 : ℚ) / 80, ⟨527, 18, (33 : ℚ) / 40⟩⟩,
  ⟨4, 8, 375, (3168750 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901], (12716 : ℚ) / 47, ⟨541, 18, (5 : ℚ) / 47⟩⟩,
  ⟨4, 8, 525, (4436250 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (95481 : ℚ) / 946729], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (21 : ℚ) / 382], (29353 : ℚ) / 110, ⟨533, 18, (38 : ℚ) / 55⟩⟩,
  ⟨4, 8, 441, (3726450 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (13 : ℚ) / 349, (11 : ℚ) / 185], (17374 : ℚ) / 67, ⟨518, 18, (42 : ℚ) / 67⟩⟩,
  ⟨4, 8, 567, (4791150 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (12 : ℚ) / 583, (16 : ℚ) / 583, (11 : ℚ) / 185], (64163 : ℚ) / 248, ⟨517, 18, (55 : ℚ) / 124⟩⟩,
  ⟨4, 8, 729, (6160050 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (7 : ℚ) / 516, (7 : ℚ) / 387, (11 : ℚ) / 456, (11 : ℚ) / 185], (67701 : ℚ) / 262, ⟨516, 18, (105 : ℚ) / 131⟩⟩,
  ⟨4, 8, 891, (7528950 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (6 : ℚ) / 635, (8 : ℚ) / 635, (17 : ℚ) / 1012, (17 : ℚ) / 759, (11 : ℚ) / 185], (125695 : ℚ) / 488, ⟨515, 18, (35 : ℚ) / 244⟩⟩,
  ⟨4, 8, 1089, (9202050 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (20 : ℚ) / 901, (11 : ℚ) / 185], (23609 : ℚ) / 92, ⟨513, 18, (11 : ℚ) / 46⟩⟩,
  ⟨4, 8, 1053, (8897850 : ℚ) / 3923, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (20 : ℚ) / 901, (11 : ℚ) / 185], (11408 : ℚ) / 45, ⟨507, 18, (1 : ℚ) / 45⟩⟩,
  ⟨5, 7, 1875, (25350000 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (98779 : ℚ) / 380, ⟨519, 18, (169 : ℚ) / 190⟩⟩,
  ⟨5, 7, 3125, (42250000 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (21851 : ℚ) / 83, ⟨526, 18, (44 : ℚ) / 83⟩⟩,
  ⟨5, 7, 4375, (8450000 : ℚ) / 509, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (13 : ℚ) / 349], (26735 : ℚ) / 103, ⟨519, 18, (13 : ℚ) / 103⟩⟩,
  ⟨5, 7, 6125, (11830000 : ℚ) / 509, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (12 : ℚ) / 583, (16 : ℚ) / 583], (10381 : ℚ) / 40, ⟨519, 18, (1 : ℚ) / 20⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (7 : ℚ) / 516, (7 : ℚ) / 387, (11 : ℚ) / 456], (14965 : ℚ) / 58, ⟨516, 18, (1 : ℚ) / 29⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (6 : ℚ) / 635, (8 : ℚ) / 635, (17 : ℚ) / 1012, (17 : ℚ) / 759], (39607 : ℚ) / 154, ⟨514, 18, (29 : ℚ) / 77⟩⟩,
  ⟨5, 7, 11979, (161956080 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (20 : ℚ) / 901], (9529 : ℚ) / 37, ⟨515, 18, (3 : ℚ) / 37⟩⟩,
  ⟨5, 7, 14157, (191402640 : ℚ) / 3563, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (20 : ℚ) / 901], (28131 : ℚ) / 110, ⟨511, 18, (26 : ℚ) / 55⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (16866 : ℚ) / 67, ⟨503, 18, (31 : ℚ) / 67⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (12442 : ℚ) / 49, ⟨507, 18, (41 : ℚ) / 49⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 426], (30509 : ℚ) / 120, ⟨508, 18, (29 : ℚ) / 60⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 139, (8 : ℚ) / 417], (12860 : ℚ) / 51, ⟨504, 18, (16 : ℚ) / 51⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (39819 : ℚ) / 158, ⟨504, 18, (3 : ℚ) / 79⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023], (20369 : ℚ) / 81, ⟨502, 18, (76 : ℚ) / 81⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (43941 : ℚ) / 176, ⟨499, 18, (29 : ℚ) / 88⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (2867 : ℚ) / 12, ⟨477, 18, (5 : ℚ) / 6⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (68697 : ℚ) / 278, ⟨494, 18, (31 : ℚ) / 139⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (36 : ℚ) / 1943], (14213 : ℚ) / 59, ⟨481, 18, (47 : ℚ) / 59⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 292, (1 : ℚ) / 73], (7129 : ℚ) / 29, ⟨491, 18, (19 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 742, (7 : ℚ) / 779, (11 : ℚ) / 918], (25517 : ℚ) / 104, ⟨490, 18, (37 : ℚ) / 52⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (34939 : ℚ) / 144, ⟨485, 18, (19 : ℚ) / 72⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (43249 : ℚ) / 188, ⟨460, 18, (9 : ℚ) / 94⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (10863 : ℚ) / 47, ⟨462, 18, (12 : ℚ) / 47⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 530], (14961 : ℚ) / 64, ⟨467, 18, (17 : ℚ) / 32⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 551, (16 : ℚ) / 1653], (41647 : ℚ) / 178, ⟨467, 18, (84 : ℚ) / 89⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (11404 : ℚ) / 49, ⟨465, 18, (23 : ℚ) / 49⟩⟩
]

theorem cells_13_P_baseLcm_i2_ok_p1 :
    (cells_13_P_baseLcm_i2.take 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i2_ok_p2 :
    (cells_13_P_baseLcm_i2.drop 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i2_ok :
    cells_13_P_baseLcm_i2.all (checkCellRow 13 B_scen_13_P_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_P_baseLcm_i2 (checkCellRow 13 B_scen_13_P_baseLcm) cells_13_P_baseLcm_i2_ok_p1 cells_13_P_baseLcm_i2_ok_p2

def cells_13_P_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 27, (121680 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (9759 : ℚ) / 37, ⟨527, 18, (19 : ℚ) / 37⟩⟩,
  ⟨3, 9, 45, (202800 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (72645 : ℚ) / 272, ⟨534, 18, (21 : ℚ) / 136⟩⟩,
  ⟨3, 9, 45, (202800 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330, (17 : ℚ) / 214], (45413 : ℚ) / 174, ⟨521, 18, (86 : ℚ) / 87⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (11 : ℚ) / 255, (13 : ℚ) / 226], (103745 : ℚ) / 398, ⟨521, 18, (66 : ℚ) / 199⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (13 : ℚ) / 462, (17 : ℚ) / 453, (58 : ℚ) / 1159], (18864 : ℚ) / 73, ⟨516, 18, (60 : ℚ) / 73⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207, (7 : ℚ) / 145], (19087 : ℚ) / 74, ⟨515, 18, (32 : ℚ) / 37⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986, (7 : ℚ) / 145], (32751 : ℚ) / 128, ⟨511, 18, (47 : ℚ) / 64⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 353, (7 : ℚ) / 145], (14973 : ℚ) / 59, ⟨507, 18, (33 : ℚ) / 59⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 14393, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330, (11 : ℚ) / 353, (7 : ℚ) / 145], (4525 : ℚ) / 18, ⟨502, 18, (7 : ℚ) / 9⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 14393, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353, (7 : ℚ) / 145], (99151 : ℚ) / 399, ⟨496, 18, (398 : ℚ) / 399⟩⟩,
  ⟨4, 8, 135, (608400 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330], (24336 : ℚ) / 95, ⟨512, 18, (32 : ℚ) / 95⟩⟩,
  ⟨4, 8, 375, (1690000 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330], (28909 : ℚ) / 110, ⟨525, 18, (34 : ℚ) / 55⟩⟩,
  ⟨4, 8, 525, (2366000 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (11 : ℚ) / 210], (27985 : ℚ) / 108, ⟨518, 18, (13 : ℚ) / 54⟩⟩,
  ⟨4, 8, 441, (1987440 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193, (11 : ℚ) / 182], (21364 : ℚ) / 85, ⟨502, 18, (58 : ℚ) / 85⟩⟩,
  ⟨4, 8, 567, (2555280 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186, (11 : ℚ) / 182], (34115 : ℚ) / 136, ⟨501, 18, (47 : ℚ) / 68⟩⟩,
  ⟨4, 8, 729, (3285360 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211, (11 : ℚ) / 182], (12029 : ℚ) / 48, ⟨501, 18, (5 : ℚ) / 24⟩⟩,
  ⟨4, 8, 891, (4015440 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 182], (22487 : ℚ) / 90, ⟨499, 18, (32 : ℚ) / 45⟩⟩,
  ⟨4, 8, 1089, (4907760 : ℚ) / 7207, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330, (11 : ℚ) / 182], (3234 : ℚ) / 13, ⟨497, 18, (7 : ℚ) / 13⟩⟩,
  ⟨4, 8, 1053, (4745520 : ℚ) / 7207, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 182], (13757 : ℚ) / 56, ⟨491, 18, (9 : ℚ) / 28⟩⟩,
  ⟨5, 7, 1875, (8450000 : ℚ) / 3609, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (29821 : ℚ) / 118, ⟨505, 18, (26 : ℚ) / 59⟩⟩,
  ⟨5, 7, 3125, (42250000 : ℚ) / 10827, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (18947 : ℚ) / 74, ⟨512, 18, (3 : ℚ) / 37⟩⟩,
  ⟨5, 7, 4375, (59150000 : ℚ) / 10827, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193], (21211 : ℚ) / 84, ⟨505, 18, (1 : ℚ) / 42⟩⟩,
  ⟨5, 7, 6125, (82810000 : ℚ) / 10827, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186], (25257 : ℚ) / 100, ⟨505, 18, (7 : ℚ) / 50⟩⟩,
  ⟨5, 7, 6561, (3285360 : ℚ) / 401, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (40685 : ℚ) / 162, ⟨502, 18, (23 : ℚ) / 81⟩⟩,
  ⟨5, 7, 8019, (4015440 : ℚ) / 401, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590], (37559 : ℚ) / 150, ⟨500, 18, (59 : ℚ) / 75⟩⟩,
  ⟨5, 7, 11979, (17995120 : ℚ) / 1203, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330], (34835 : ℚ) / 139, ⟨501, 18, (31 : ℚ) / 139⟩⟩,
  ⟨5, 7, 14157, (21266960 : ℚ) / 1203, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (34833 : ℚ) / 140, ⟨497, 18, (43 : ℚ) / 70⟩⟩,
  ⟨6, 6, 21875, (369687500 : ℚ) / 6777, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (24591 : ℚ) / 100, ⟨491, 18, (41 : ℚ) / 50⟩⟩,
  ⟨6, 6, 30625, (517562500 : ℚ) / 6777, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (33245 : ℚ) / 134, ⟨496, 18, (13 : ℚ) / 67⟩⟩,
  ⟨6, 6, 77175, (144917500 : ℚ) / 753, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 426], (21861 : ℚ) / 88, ⟨496, 18, (37 : ℚ) / 44⟩⟩,
  ⟨6, 6, 77175, (144917500 : ℚ) / 753, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 139, (8 : ℚ) / 417], (35965 : ℚ) / 146, ⟨492, 18, (49 : ℚ) / 73⟩⟩,
  ⟨6, 6, 101871, (63763700 : ℚ) / 251, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (21173 : ℚ) / 86, ⟨492, 18, (17 : ℚ) / 43⟩⟩,
  ⟨6, 6, 131769, (247432900 : ℚ) / 753, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023], (21617 : ℚ) / 88, ⟨491, 18, (13 : ℚ) / 44⟩⟩,
  ⟨6, 6, 155727, (292420700 : ℚ) / 753, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (48281 : ℚ) / 198, ⟨487, 18, (68 : ℚ) / 99⟩⟩,
  ⟨7, 5, 214375, (7245875000 : ℚ) / 6787, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (4480 : ℚ) / 19, ⟨471, 18, (11 : ℚ) / 19⟩⟩,
  ⟨7, 5, 756315, (25563447000 : ℚ) / 6787, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (15371 : ℚ) / 63, ⟨487, 18, (61 : ℚ) / 63⟩⟩,
  ⟨7, 5, 694575, (23476635000 : ℚ) / 6787, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (36 : ℚ) / 1943], (28057 : ℚ) / 118, ⟨475, 18, (32 : ℚ) / 59⟩⟩,
  ⟨7, 5, 2066715, (69854967000 : ℚ) / 6787, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 292, (1 : ℚ) / 73], (127175 : ℚ) / 524, ⟨485, 18, (105 : ℚ) / 262⟩⟩,
  ⟨7, 5, 2657205, (89813529000 : ℚ) / 6787, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 742, (7 : ℚ) / 779, (11 : ℚ) / 918], (8478 : ℚ) / 35, ⟨484, 18, (16 : ℚ) / 35⟩⟩,
  ⟨7, 5, 2657205, (89813529000 : ℚ) / 6787, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (50775 : ℚ) / 212, ⟨479, 18, (1 : ℚ) / 106⟩⟩,
  ⟨8, 4, 5294205, (51126894000 : ℚ) / 971, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (13084 : ℚ) / 57, ⟨459, 18, (5 : ℚ) / 57⟩⟩,
  ⟨8, 4, 6251175, (60368490000 : ℚ) / 971, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (48431 : ℚ) / 210, ⟨461, 18, (26 : ℚ) / 105⟩⟩,
  ⟨8, 4, 22733865, (219544182000 : ℚ) / 971, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 530], (9797 : ℚ) / 42, ⟨466, 18, (11 : ℚ) / 21⟩⟩,
  ⟨8, 4, 33480783, (323328704400 : ℚ) / 971, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 551, (16 : ℚ) / 1653], (10973 : ℚ) / 47, ⟨466, 18, (44 : ℚ) / 47⟩⟩,
  ⟨8, 4, 40920957, (395179527600 : ℚ) / 971, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (3019 : ℚ) / 13, ⟨464, 18, (6 : ℚ) / 13⟩⟩
]

theorem cells_13_P_baseLcm_i3_ok_p1 :
    (cells_13_P_baseLcm_i3.take 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i3_ok_p2 :
    (cells_13_P_baseLcm_i3.drop 22).all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  decide +kernel

theorem cells_13_P_baseLcm_i3_ok :
    cells_13_P_baseLcm_i3.all (checkCellRow 13 B_scen_13_P_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_P_baseLcm_i3 (checkCellRow 13 B_scen_13_P_baseLcm) cells_13_P_baseLcm_i3_ok_p1 cells_13_P_baseLcm_i3_ok_p2

def tables_13_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 4, cells_13_P_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 4, (39 : ℚ) / 16, cells_13_P_baseLcm_i1⟩,
  ⟨(39 : ℚ) / 16, (35 : ℚ) / 8, cells_13_P_baseLcm_i2⟩,
  ⟨(35 : ℚ) / 8, (13 : ℚ) / 2, cells_13_P_baseLcm_i3⟩
]

theorem tables_13_P_baseLcm_cover :
    checkWCover 13 (tables_13_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_13_P_baseLcm_all_ok :
    ∀ t ∈ tables_13_P_baseLcm, t.rows.all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  intro t ht
  simp only [tables_13_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_13_P_baseLcm_i0_ok
  · exact cells_13_P_baseLcm_i1_ok
  · exact cells_13_P_baseLcm_i2_ok
  · exact cells_13_P_baseLcm_i3_ok

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_14`
(`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5328`,
`55` primes in `[17..293]`). -/
theorem lonelyRunnerPosInt_W_13_P_baseLcm_p_gt_14 {S₁ : ℕ}
    (hD : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_13_P_baseLcm_p_gt_14.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_13 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_13 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_13 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_13_P_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_13 : ℝ) →
      (∀ q ∈ primes_13_P_baseLcm_p_gt_14.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_13_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_13 tables_13_P_baseLcm
    StagedCellsLow.strictDmaxBScen_13 B_target_13_P_baseLcm B_scen_13_P_baseLcm 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14
    275 4 116 1000 modulus_13_P_baseLcm_p_gt_14 primes_13_P_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `P/baseLcm/B191`
(`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5328`,
`46` primes in `[191..457]`). -/
theorem lonelyRunnerPosInt_W_13_P_baseLcm_B191 {S₁ : ℕ}
    (hD : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_13_P_baseLcm_B191.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_13 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_13 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_13 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_13_P_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_13 : ℝ) →
      (∀ q ∈ primes_13_P_baseLcm_B191.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_13_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_13 tables_13_P_baseLcm
    StagedCellsLow.strictDmaxBScen_13 B_target_13_P_baseLcm B_scen_13_P_baseLcm 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191
    275 1 46 100 modulus_13_P_baseLcm_B191 primes_13_P_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_P_baseLcm

/-! ### `n = 13` (`k = 14`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 250.2005`, `B_target = 250.2246`, `5` intervals) -/

section Track_13_B_baseLcm

def B_scen_13_B_baseLcm : ℚ := (96077 : ℚ) / 384
def B_target_13_B_baseLcm : ℚ := (1251123 : ℚ) / 5000
theorem B_scen_le_target_13_B_baseLcm : B_scen_13_B_baseLcm ≤ B_target_13_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_14` (`51` primes, `[17..269]`). -/
def primes_13_B_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269
]
def NQ_13_B_baseLcm_p_gt_14 : ℕ := 38910725246635554611627482210259622749831635834989017587073852920284977393528112528286613282859561128839
def modulus_13_B_baseLcm_p_gt_14 : ℕ := 14021868949877588459846079489289157654129328289496642377677933638353894453531790630693363962611271448388422040

theorem primes_13_B_baseLcm_p_gt_14_prod_eq : (primes_13_B_baseLcm_p_gt_14.prod : ℕ) = NQ_13_B_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_B_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 251 1 77 100 modulus_13_B_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_p_gt_14 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 251 1 77 100 modulus_13_B_baseLcm_p_gt_14
    primes_13_B_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B191` (`42` primes, `[191..433]`). -/
def primes_13_B_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433
]
def NQ_13_B_baseLcm_B191 : ℕ := 101746640610038447863287689439785664844943015369080987858698589408338581928449261297625188298765529916993
def modulus_13_B_baseLcm_B191 : ℕ := 36665419410233455072014351766521162183523665018402024784760623679188891383735975801212212855343146360887597480

theorem primes_13_B_baseLcm_B191_prod_eq : (primes_13_B_baseLcm_B191.prod : ℕ) = NQ_13_B_baseLcm_B191 := by decide +kernel

theorem primes_13_B_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 251 1 77 100 modulus_13_B_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_B191 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 251 1 77 100 modulus_13_B_baseLcm_B191
    primes_13_B_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_B_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (43929 : ℚ) / 178, ⟨493, 18, (52 : ℚ) / 89⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (20009 : ℚ) / 80, ⟨500, 18, (9 : ℚ) / 40⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289, (30 : ℚ) / 199], (32667 : ℚ) / 134, ⟨487, 18, (38 : ℚ) / 67⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (14 : ℚ) / 173, (56 : ℚ) / 519], (29189 : ℚ) / 120, ⟨486, 18, (29 : ℚ) / 60⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159, (53 : ℚ) / 565], (10350 : ℚ) / 43, ⟨481, 18, (17 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480, (53 : ℚ) / 565], (32183 : ℚ) / 134, ⟨480, 18, (23 : ℚ) / 67⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281, (53 : ℚ) / 565], (12137 : ℚ) / 51, ⟨475, 18, (49 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511, (16 : ℚ) / 281, (53 : ℚ) / 565], (41971 : ℚ) / 178, ⟨471, 18, (52 : ℚ) / 89⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281, (53 : ℚ) / 565], (12361 : ℚ) / 53, ⟨466, 18, (24 : ℚ) / 53⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281, (53 : ℚ) / 565], (51053 : ℚ) / 220, ⟨464, 18, (13 : ℚ) / 110⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289], (13933 : ℚ) / 58, ⟨480, 18, (13 : ℚ) / 29⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289], (9134 : ℚ) / 37, ⟨493, 18, (27 : ℚ) / 37⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (19 : ℚ) / 200], (18233 : ℚ) / 75, ⟨486, 18, (16 : ℚ) / 75⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159], (21321 : ℚ) / 89, ⟨479, 18, (11 : ℚ) / 89⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480], (26533 : ℚ) / 111, ⟨478, 18, (8 : ℚ) / 111⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281], (43403 : ℚ) / 182, ⟨476, 18, (87 : ℚ) / 91⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511, (16 : ℚ) / 281], (16394 : ℚ) / 69, ⟨475, 18, (13 : ℚ) / 69⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281], (159761 : ℚ) / 676, ⟨472, 18, (225 : ℚ) / 338⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (31013 : ℚ) / 132, ⟨469, 18, (59 : ℚ) / 66⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (42557 : ℚ) / 179, ⟨475, 18, (89 : ℚ) / 179⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (45321 : ℚ) / 188, ⟨482, 18, (13 : ℚ) / 94⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 265], (34661 : ℚ) / 146, ⟨474, 18, (59 : ℚ) / 73⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 141, (20 : ℚ) / 423], (65041 : ℚ) / 274, ⟨474, 18, (103 : ℚ) / 137⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627], (76871 : ℚ) / 326, ⟨471, 18, (98 : ℚ) / 163⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511], (2819 : ℚ) / 12, ⟨469, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289], (29135 : ℚ) / 124, ⟨469, 18, (57 : ℚ) / 62⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289], (9630 : ℚ) / 41, ⟨469, 18, (31 : ℚ) / 41⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269], (103592 : ℚ) / 447, ⟨463, 18, (223 : ℚ) / 447⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269], (33219 : ℚ) / 142, ⟨467, 18, (62 : ℚ) / 71⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (13 : ℚ) / 291], (10541 : ℚ) / 45, ⟨468, 18, (22 : ℚ) / 45⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (11 : ℚ) / 444, (11 : ℚ) / 333], (13461 : ℚ) / 58, ⟨464, 18, (5 : ℚ) / 29⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (7 : ℚ) / 429, (18 : ℚ) / 827, (24 : ℚ) / 827], (38957 : ℚ) / 168, ⟨463, 18, (65 : ℚ) / 84⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821], (6238 : ℚ) / 27, ⟨462, 18, (2 : ℚ) / 27⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652], (25867 : ℚ) / 112, ⟨461, 18, (51 : ℚ) / 56⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913], (25363 : ℚ) / 114, ⟨444, 18, (55 : ℚ) / 57⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913], (7151 : ℚ) / 31, ⟨461, 18, (11 : ℚ) / 31⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (2 : ℚ) / 63], (16605 : ℚ) / 74, ⟨448, 18, (29 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (9 : ℚ) / 512, (3 : ℚ) / 128], (18801 : ℚ) / 82, ⟨458, 18, (23 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (7 : ℚ) / 610, (14 : ℚ) / 915, (56 : ℚ) / 2745], (2514 : ℚ) / 11, ⟨457, 18, (1 : ℚ) / 11⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283], (15697 : ℚ) / 69, ⟨454, 18, (68 : ℚ) / 69⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537], (21053 : ℚ) / 97, ⟨434, 18, (8 : ℚ) / 97⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537], (30537 : ℚ) / 140, ⟨436, 18, (17 : ℚ) / 70⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (5 : ℚ) / 223], (32231 : ℚ) / 146, ⟨441, 18, (38 : ℚ) / 73⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (8 : ℚ) / 653, (14 : ℚ) / 857], (4194 : ℚ) / 19, ⟨441, 18, (9 : ℚ) / 19⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (7 : ℚ) / 830, (10 : ℚ) / 889, (40 : ℚ) / 2667], (18788 : ℚ) / 85, ⟨442, 18, (6 : ℚ) / 85⟩⟩
]

theorem cells_13_B_baseLcm_i0_ok_p1 :
    (cells_13_B_baseLcm_i0.take 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i0_ok_p2 :
    (cells_13_B_baseLcm_i0.drop 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i0_ok :
    cells_13_B_baseLcm_i0.all (checkCellRow 13 B_scen_13_B_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_B_baseLcm_i0 (checkCellRow 13 B_scen_13_B_baseLcm) cells_13_B_baseLcm_i0_ok_p1 cells_13_B_baseLcm_i0_ok_p2

def cells_13_B_baseLcm_i1 : List CellRow := [
  ⟨3, 9, 27, (1825200 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192, (10 : ℚ) / 181], (13071 : ℚ) / 53, ⟨493, 18, (13 : ℚ) / 53⟩⟩,
  ⟨3, 9, 45, (3042000 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192, (10 : ℚ) / 181], (39491 : ℚ) / 158, ⟨499, 18, (70 : ℚ) / 79⟩⟩,
  ⟨3, 9, 45, (3042000 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192, (41 : ℚ) / 280], (19245 : ℚ) / 79, ⟨487, 18, (17 : ℚ) / 79⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (21 : ℚ) / 268, (7 : ℚ) / 67], (15796 : ℚ) / 65, ⟨486, 18, (2 : ℚ) / 65⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (15 : ℚ) / 299, (20 : ℚ) / 299, (31 : ℚ) / 340], (21163 : ℚ) / 88, ⟨480, 18, (43 : ℚ) / 44⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (29 : ℚ) / 885, (17 : ℚ) / 389, (25 : ℚ) / 429, (31 : ℚ) / 340], (18953 : ℚ) / 79, ⟨479, 18, (65 : ℚ) / 79⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351, (10 : ℚ) / 181, (31 : ℚ) / 340], (34237 : ℚ) / 144, ⟨475, 18, (37 : ℚ) / 72⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (19 : ℚ) / 1217, (26 : ℚ) / 1249, (35 : ℚ) / 1261, (47 : ℚ) / 1270, (10 : ℚ) / 181, (31 : ℚ) / 340], (7069 : ℚ) / 30, ⟨471, 18, (4 : ℚ) / 15⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192, (10 : ℚ) / 181, (31 : ℚ) / 340], (25621 : ℚ) / 110, ⟨465, 18, (46 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671, (7 : ℚ) / 192, (10 : ℚ) / 181, (31 : ℚ) / 340], (2783 : ℚ) / 12, ⟨463, 18, (5 : ℚ) / 6⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192], (22235 : ℚ) / 92, ⟨483, 18, (17 : ℚ) / 46⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192], (10678 : ℚ) / 43, ⟨496, 18, (28 : ℚ) / 43⟩⟩,
  ⟨4, 8, 525, (35490000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (21 : ℚ) / 229], (7091 : ℚ) / 29, ⟨489, 18, (1 : ℚ) / 29⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (15 : ℚ) / 299, (20 : ℚ) / 299], (40487 : ℚ) / 168, ⟨481, 18, (83 : ℚ) / 84⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (29 : ℚ) / 885, (17 : ℚ) / 389, (25 : ℚ) / 429], (98571 : ℚ) / 410, ⟨480, 18, (171 : ℚ) / 205⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351, (10 : ℚ) / 181], (48459 : ℚ) / 202, ⟨479, 18, (80 : ℚ) / 101⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (19 : ℚ) / 1217, (26 : ℚ) / 1249, (35 : ℚ) / 1261, (47 : ℚ) / 1270, (10 : ℚ) / 181], (59291 : ℚ) / 248, ⟨478, 18, (19 : ℚ) / 124⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192, (10 : ℚ) / 181], (81757 : ℚ) / 344, ⟨475, 18, (57 : ℚ) / 172⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671, (7 : ℚ) / 192, (10 : ℚ) / 181], (17497 : ℚ) / 74, ⟨472, 18, (33 : ℚ) / 37⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (18171 : ℚ) / 76, ⟨478, 18, (7 : ℚ) / 38⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (27635 : ℚ) / 114, ⟨484, 18, (47 : ℚ) / 57⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (11 : ℚ) / 178], (13373 : ℚ) / 56, ⟨477, 18, (17 : ℚ) / 28⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (14 : ℚ) / 411, (56 : ℚ) / 1233], (4536 : ℚ) / 19, ⟨477, 18, (9 : ℚ) / 19⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351], (21821 : ℚ) / 92, ⟨474, 18, (17 : ℚ) / 46⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (19 : ℚ) / 1217, (26 : ℚ) / 1249, (35 : ℚ) / 1261, (47 : ℚ) / 1270], (31673 : ℚ) / 134, ⟨472, 18, (49 : ℚ) / 67⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192], (39219 : ℚ) / 166, ⟨472, 18, (43 : ℚ) / 83⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671, (7 : ℚ) / 192], (54359 : ℚ) / 230, ⟨472, 18, (79 : ℚ) / 115⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113], (61953 : ℚ) / 266, ⟨465, 18, (108 : ℚ) / 133⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113], (27741 : ℚ) / 118, ⟨470, 18, (11 : ℚ) / 59⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (17 : ℚ) / 395], (48477 : ℚ) / 206, ⟨470, 18, (67 : ℚ) / 103⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 293, (13 : ℚ) / 408], (11426 : ℚ) / 49, ⟨466, 18, (18 : ℚ) / 49⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (26099 : ℚ) / 112, ⟨466, 18, (3 : ℚ) / 56⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589], (12299 : ℚ) / 53, ⟨464, 18, (6 : ℚ) / 53⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671], (18107 : ℚ) / 78, ⟨464, 18, (11 : ℚ) / 39⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393], (11836 : ℚ) / 53, ⟨446, 18, (34 : ℚ) / 53⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393], (14817 : ℚ) / 64, ⟨463, 18, (1 : ℚ) / 32⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (8 : ℚ) / 263], (6083 : ℚ) / 27, ⟨450, 18, (16 : ℚ) / 27⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (5 : ℚ) / 296, (5 : ℚ) / 222], (25787 : ℚ) / 112, ⟨460, 18, (27 : ℚ) / 56⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (13 : ℚ) / 1182, (21 : ℚ) / 1432, (7 : ℚ) / 358], (19041 : ℚ) / 83, ⟨458, 18, (68 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160], (27419 : ℚ) / 120, ⟨456, 18, (59 : ℚ) / 60⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442], (47887 : ℚ) / 220, ⟨435, 18, (37 : ℚ) / 110⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442], (54687 : ℚ) / 250, ⟨437, 18, (62 : ℚ) / 125⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (20 : ℚ) / 921], (19927 : ℚ) / 90, ⟨442, 18, (37 : ℚ) / 45⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (6 : ℚ) / 509, (8 : ℚ) / 509], (8851 : ℚ) / 40, ⟨442, 18, (11 : ℚ) / 20⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (2 : ℚ) / 245, (7 : ℚ) / 643, (9 : ℚ) / 620], (13522 : ℚ) / 61, ⟨443, 18, (21 : ℚ) / 61⟩⟩
]

theorem cells_13_B_baseLcm_i1_ok_p1 :
    (cells_13_B_baseLcm_i1.take 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i1_ok_p2 :
    (cells_13_B_baseLcm_i1.drop 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i1_ok :
    cells_13_B_baseLcm_i1.all (checkCellRow 13 B_scen_13_B_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_B_baseLcm_i1 (checkCellRow 13 B_scen_13_B_baseLcm) cells_13_B_baseLcm_i1_ok_p1 cells_13_B_baseLcm_i1_ok_p2

def cells_13_B_baseLcm_i2 : List CellRow := [
  ⟨3, 9, 27, (912600 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (6172 : ℚ) / 25, ⟨493, 18, (19 : ℚ) / 25⟩⟩,
  ⟨3, 9, 45, (1521000 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (96077 : ℚ) / 384, ⟨500, 18, (77 : ℚ) / 192⟩⟩,
  ⟨3, 9, 45, (1521000 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769, (12 : ℚ) / 85], (28532 : ℚ) / 117, ⟨487, 18, (85 : ℚ) / 117⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (17 : ℚ) / 225, (27 : ℚ) / 268], (14839 : ℚ) / 61, ⟨486, 18, (32 : ℚ) / 61⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (4 : ℚ) / 83, (16 : ℚ) / 249, (27 : ℚ) / 307], (18293 : ℚ) / 76, ⟨481, 18, (15 : ℚ) / 38⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357, (27 : ℚ) / 307], (32177 : ℚ) / 134, ⟨480, 18, (17 : ℚ) / 67⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169, (27 : ℚ) / 307], (51407 : ℚ) / 216, ⟨475, 18, (107 : ℚ) / 108⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169, (27 : ℚ) / 307], (20964 : ℚ) / 89, ⟨471, 18, (9 : ℚ) / 89⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (17233 : ℚ) / 74, ⟨465, 18, (28 : ℚ) / 37⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (26917 : ℚ) / 116, ⟨464, 18, (5 : ℚ) / 58⟩⟩,
  ⟨4, 8, 135, (1014000 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (13081 : ℚ) / 54, ⟨484, 18, (13 : ℚ) / 27⟩⟩,
  ⟨4, 8, 375, (8450000 : ℚ) / 8043, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (18915 : ℚ) / 76, ⟨497, 18, (29 : ℚ) / 38⟩⟩,
  ⟨4, 8, 525, (1690000 : ℚ) / 1149, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (19 : ℚ) / 215], (39211 : ℚ) / 160, ⟨490, 18, (11 : ℚ) / 80⟩⟩,
  ⟨4, 8, 441, (473200 : ℚ) / 383, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (4 : ℚ) / 83, (16 : ℚ) / 249], (20045 : ℚ) / 83, ⟨483, 18, (1 : ℚ) / 83⟩⟩,
  ⟨4, 8, 567, (608400 : ℚ) / 383, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357], (7469 : ℚ) / 31, ⟨481, 18, (27 : ℚ) / 31⟩⟩,
  ⟨4, 8, 729, (5475600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169], (48328 : ℚ) / 201, ⟨480, 18, (176 : ℚ) / 201⟩⟩,
  ⟨4, 8, 891, (6692400 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169], (33023 : ℚ) / 138, ⟨478, 18, (41 : ℚ) / 69⟩⟩,
  ⟨4, 8, 1089, (8179600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169], (20224 : ℚ) / 85, ⟨475, 18, (73 : ℚ) / 85⟩⟩,
  ⟨4, 8, 1053, (7909200 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (40032 : ℚ) / 169, ⟨473, 18, (127 : ℚ) / 169⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (46253 : ℚ) / 192, ⟨481, 18, (77 : ℚ) / 96⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (29795 : ℚ) / 122, ⟨488, 18, (27 : ℚ) / 61⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (9 : ℚ) / 152], (15637 : ℚ) / 65, ⟨481, 18, (9 : ℚ) / 65⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (17 : ℚ) / 520, (17 : ℚ) / 390], (22609 : ℚ) / 94, ⟨481, 18, (2 : ℚ) / 47⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209], (16490 : ℚ) / 69, ⟨477, 18, (67 : ℚ) / 69⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537], (13795 : ℚ) / 58, ⟨475, 18, (20 : ℚ) / 29⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769], (48983 : ℚ) / 206, ⟨475, 18, (58 : ℚ) / 103⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705, (27 : ℚ) / 769], (37133 : ℚ) / 156, ⟨476, 18, (5 : ℚ) / 78⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293], (37503 : ℚ) / 160, ⟨468, 18, (63 : ℚ) / 80⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293], (32175 : ℚ) / 136, ⟨473, 18, (11 : ℚ) / 68⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (7 : ℚ) / 170], (29371 : ℚ) / 124, ⟨473, 18, (45 : ℚ) / 62⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (13 : ℚ) / 568, (13 : ℚ) / 426], (26291 : ℚ) / 112, ⟨469, 18, (27 : ℚ) / 56⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75], (58103 : ℚ) / 248, ⟨468, 18, (71 : ℚ) / 124⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692], (88667 : ℚ) / 380, ⟨466, 18, (127 : ℚ) / 190⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705], (27563 : ℚ) / 118, ⟨467, 18, (10 : ℚ) / 59⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572], (113633 : ℚ) / 506, ⟨449, 18, (36 : ℚ) / 253⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572], (10940 : ℚ) / 47, ⟨465, 18, (25 : ℚ) / 47⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (8 : ℚ) / 273], (9288 : ℚ) / 41, ⟨453, 18, (3 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (7 : ℚ) / 435, (28 : ℚ) / 1305], (36989 : ℚ) / 160, ⟨462, 18, (29 : ℚ) / 80⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 191, (8 : ℚ) / 573, (7 : ℚ) / 376], (29487 : ℚ) / 128, ⟨460, 18, (47 : ℚ) / 64⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891], (13088 : ℚ) / 57, ⟨459, 18, (13 : ℚ) / 57⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467], (88341 : ℚ) / 404, ⟨437, 18, (67 : ℚ) / 202⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467], (26809 : ℚ) / 122, ⟨439, 18, (30 : ℚ) / 61⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (6 : ℚ) / 293], (10883 : ℚ) / 49, ⟨444, 18, (10 : ℚ) / 49⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 449, (3 : ℚ) / 202], (16873 : ℚ) / 76, ⟨444, 18, (1 : ℚ) / 38⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (7 : ℚ) / 898, (5 : ℚ) / 481, (20 : ℚ) / 1443], (18251 : ℚ) / 82, ⟨445, 18, (6 : ℚ) / 41⟩⟩
]

theorem cells_13_B_baseLcm_i2_ok_p1 :
    (cells_13_B_baseLcm_i2.take 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i2_ok_p2 :
    (cells_13_B_baseLcm_i2.drop 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i2_ok :
    cells_13_B_baseLcm_i2.all (checkCellRow 13 B_scen_13_B_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_B_baseLcm_i2 (checkCellRow 13 B_scen_13_B_baseLcm) cells_13_B_baseLcm_i2_ok_p1 cells_13_B_baseLcm_i2_ok_p2

def prevCells_13_B_baseLcm_i2_s4 : List CellRow := [
  ⟨3, 9, 27, (912600 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (10871 : ℚ) / 44, ⟨494, 18, (3 : ℚ) / 22⟩⟩,
  ⟨3, 9, 45, (1521000 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (65101 : ℚ) / 260, ⟨500, 18, (101 : ℚ) / 130⟩⟩,
  ⟨3, 9, 45, (1521000 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769, (12 : ℚ) / 85], (33191 : ℚ) / 136, ⟨488, 18, (7 : ℚ) / 68⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (17 : ℚ) / 225, (27 : ℚ) / 268], (27023 : ℚ) / 111, ⟨486, 18, (100 : ℚ) / 111⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (4 : ℚ) / 83, (16 : ℚ) / 249, (27 : ℚ) / 307], (23125 : ℚ) / 96, ⟨481, 18, (37 : ℚ) / 48⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357, (27 : ℚ) / 307], (12977 : ℚ) / 54, ⟨480, 18, (17 : ℚ) / 27⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169, (27 : ℚ) / 307], (11671 : ℚ) / 49, ⟨476, 18, (18 : ℚ) / 49⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169, (27 : ℚ) / 307], (33003 : ℚ) / 140, ⟨471, 18, (33 : ℚ) / 70⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (15149 : ℚ) / 65, ⟨466, 18, (8 : ℚ) / 65⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (40873 : ℚ) / 176, ⟨464, 18, (41 : ℚ) / 88⟩⟩,
  ⟨4, 8, 135, (1014000 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (68365 : ℚ) / 282, ⟨484, 18, (121 : ℚ) / 141⟩⟩,
  ⟨4, 8, 375, (8450000 : ℚ) / 8043, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (10710 : ℚ) / 43, ⟨498, 18, (6 : ℚ) / 43⟩⟩,
  ⟨4, 8, 525, (1690000 : ℚ) / 1149, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (19 : ℚ) / 215], (35317 : ℚ) / 144, ⟨490, 18, (37 : ℚ) / 72⟩⟩,
  ⟨4, 8, 441, (473200 : ℚ) / 383, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (4 : ℚ) / 83, (16 : ℚ) / 249], (32387 : ℚ) / 134, ⟨483, 18, (26 : ℚ) / 67⟩⟩,
  ⟨4, 8, 567, (608400 : ℚ) / 383, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357], (19531 : ℚ) / 81, ⟨482, 18, (20 : ℚ) / 81⟩⟩,
  ⟨4, 8, 729, (5475600 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169], (31522 : ℚ) / 131, ⟨481, 18, (33 : ℚ) / 131⟩⟩,
  ⟨4, 8, 891, (6692400 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169], (13411 : ℚ) / 56, ⟨478, 18, (27 : ℚ) / 28⟩⟩,
  ⟨4, 8, 1089, (8179600 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169], (19049 : ℚ) / 80, ⟨476, 18, (9 : ℚ) / 40⟩⟩,
  ⟨4, 8, 1053, (7909200 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (14461 : ℚ) / 61, ⟨474, 18, (8 : ℚ) / 61⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (35199 : ℚ) / 146, ⟨482, 18, (13 : ℚ) / 73⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (25663 : ℚ) / 105, ⟨488, 18, (86 : ℚ) / 105⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (9 : ℚ) / 152], (32743 : ℚ) / 136, ⟨481, 18, (35 : ℚ) / 68⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (17 : ℚ) / 520, (17 : ℚ) / 390], (35625 : ℚ) / 148, ⟨481, 18, (31 : ℚ) / 74⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209], (34441 : ℚ) / 144, ⟨478, 18, (25 : ℚ) / 72⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537], (23803 : ℚ) / 100, ⟨476, 18, (3 : ℚ) / 50⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769], (33791 : ℚ) / 142, ⟨475, 18, (66 : ℚ) / 71⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705, (27 : ℚ) / 769], (67655 : ℚ) / 284, ⟨476, 18, (63 : ℚ) / 142⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293], (12902 : ℚ) / 55, ⟨469, 18, (9 : ℚ) / 55⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293], (50195 : ℚ) / 212, ⟨473, 18, (57 : ℚ) / 106⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (7 : ℚ) / 170], (9245 : ℚ) / 39, ⟨474, 18, (4 : ℚ) / 39⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (13 : ℚ) / 568, (13 : ℚ) / 426], (23258 : ℚ) / 99, ⟨469, 18, (85 : ℚ) / 99⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75], (16413 : ℚ) / 70, ⟨468, 18, (33 : ℚ) / 35⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692], (6772 : ℚ) / 29, ⟨467, 18, (1 : ℚ) / 29⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705], (23845 : ℚ) / 102, ⟨467, 18, (28 : ℚ) / 51⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572], (17756 : ℚ) / 79, ⟨449, 18, (41 : ℚ) / 79⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572], (45659 : ℚ) / 196, ⟨465, 18, (89 : ℚ) / 98⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (8 : ℚ) / 273], (24713 : ℚ) / 109, ⟨453, 18, (49 : ℚ) / 109⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (7 : ℚ) / 435, (28 : ℚ) / 1305], (53677 : ℚ) / 232, ⟨462, 18, (85 : ℚ) / 116⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 191, (8 : ℚ) / 573, (7 : ℚ) / 376], (29741 : ℚ) / 129, ⟨461, 18, (13 : ℚ) / 129⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391], (11720 : ℚ) / 51, ⟨459, 18, (31 : ℚ) / 51⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583], (10505 : ℚ) / 48, ⟨437, 18, (17 : ℚ) / 24⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583], (16715 : ℚ) / 76, ⟨439, 18, (33 : ℚ) / 38⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (6 : ℚ) / 293], (20895 : ℚ) / 94, ⟨444, 18, (27 : ℚ) / 47⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 449, (3 : ℚ) / 202], (35107 : ℚ) / 158, ⟨444, 18, (31 : ℚ) / 79⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (5 : ℚ) / 641, (7 : ℚ) / 673, (10 : ℚ) / 721], (17599 : ℚ) / 79, ⟨445, 18, (43 : ℚ) / 79⟩⟩
]

theorem prevCells_13_B_baseLcm_i2_s4_ok_p1 :
    (prevCells_13_B_baseLcm_i2_s4.take 22).all (checkCellRow 13 ((65101 : ℚ) / 260)) = true := by
  decide +kernel

theorem prevCells_13_B_baseLcm_i2_s4_ok_p2 :
    (prevCells_13_B_baseLcm_i2_s4.drop 22).all (checkCellRow 13 ((65101 : ℚ) / 260)) = true := by
  decide +kernel

theorem prevCells_13_B_baseLcm_i2_s4_ok :
    prevCells_13_B_baseLcm_i2_s4.all (checkCellRow 13 ((65101 : ℚ) / 260)) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_B_baseLcm_i2_s4 (checkCellRow 13 ((65101 : ℚ) / 260)) prevCells_13_B_baseLcm_i2_s4_ok_p1 prevCells_13_B_baseLcm_i2_s4_ok_p2

def lam_13_B_baseLcm_i2_s4 : List (ℕ × ℚ) := [(3, (23814029694552846696 : ℚ)), (4, (10568356373322269244 : ℚ)), (5, (3092171890763992952 : ℚ)), (6, (763138412230494300 : ℚ)), (7, (307948794582422994 : ℚ)), (8, (48202085418099374 : ℚ))]

theorem lam_13_B_baseLcm_i2_s4_ok_p1_p1 :
    ((prevCells_13_B_baseLcm_i2_s4.take 22).take 11).all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i2_s4_ok_p1_p2 :
    ((prevCells_13_B_baseLcm_i2_s4.take 22).drop 11).all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i2_s4_ok_p1 :
    (prevCells_13_B_baseLcm_i2_s4.take 22).all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_B_baseLcm_i2_s4.take 22) (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) lam_13_B_baseLcm_i2_s4_ok_p1_p1 lam_13_B_baseLcm_i2_s4_ok_p1_p2

theorem lam_13_B_baseLcm_i2_s4_ok_p2_p1 :
    ((prevCells_13_B_baseLcm_i2_s4.drop 22).take 11).all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i2_s4_ok_p2_p2 :
    ((prevCells_13_B_baseLcm_i2_s4.drop 22).drop 11).all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i2_s4_ok_p2 :
    (prevCells_13_B_baseLcm_i2_s4.drop 22).all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_B_baseLcm_i2_s4.drop 22) (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) lam_13_B_baseLcm_i2_s4_ok_p2_p1 lam_13_B_baseLcm_i2_s4_ok_p2_p2

theorem lam_13_B_baseLcm_i2_s4_ok :
    prevCells_13_B_baseLcm_i2_s4.all (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_B_baseLcm_i2_s4 (checkCellLambdaRow lam_13_B_baseLcm_i2_s4) lam_13_B_baseLcm_i2_s4_ok_p1 lam_13_B_baseLcm_i2_s4_ok_p2

def dmaxW_13_B_baseLcm_i2_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 165, 2, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨498, 18, (5 : ℚ) / 9⟩⟩,
  ⟨1, 12, 165, 1, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨474, 18, (14 : ℚ) / 19⟩⟩
]

theorem dmaxW_13_B_baseLcm_i2_s4_ok :
    dmaxW_13_B_baseLcm_i2_s4.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_B_baseLcm lam_13_B_baseLcm_i2_s4) = true := by
  decide +kernel

def B_prior_13_B_baseLcm_i2_s4 : ℚ := (65101 : ℚ) / 260

def pdW_13_B_baseLcm_i2_s4 : List PddWitness := [
  ⟨1, 10, 165, (3 : ℚ) / 2, ⟨499, 18, (37 : ℚ) / 129⟩, 251, 1, 61, 100⟩
]

theorem pdW_13_B_baseLcm_i2_s4_ok :
    pdW_13_B_baseLcm_i2_s4.all (checkPddWitnessRowQ 128 13 B_prior_13_B_baseLcm_i2_s4 StagedCellsLow.sharpM_13 lam_13_B_baseLcm_i2_s4 NQ_13_B_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_B_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 27, (114075 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (28615 : ℚ) / 116, ⟨493, 18, (21 : ℚ) / 58⟩⟩,
  ⟨3, 9, 45, (190125 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (164501 : ℚ) / 658, ⟨500, 18, (1 : ℚ) / 329⟩⟩,
  ⟨3, 9, 45, (190125 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271, (3 : ℚ) / 22], (34109 : ℚ) / 140, ⟨487, 18, (19 : ℚ) / 70⟩⟩,
  ⟨3, 9, 63, (266175 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (17 : ℚ) / 234, (25 : ℚ) / 258], (10933 : ℚ) / 45, ⟨485, 18, (41 : ℚ) / 45⟩⟩,
  ⟨3, 9, 63, (266175 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (21 : ℚ) / 457, (19 : ℚ) / 310, (4 : ℚ) / 47], (32207 : ℚ) / 134, ⟨480, 18, (47 : ℚ) / 67⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (11 : ℚ) / 367, (44 : ℚ) / 1101, (17 : ℚ) / 319, (4 : ℚ) / 47], (23732 : ℚ) / 99, ⟨479, 18, (43 : ℚ) / 99⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199, (19 : ℚ) / 371, (4 : ℚ) / 47], (13765 : ℚ) / 58, ⟨474, 18, (19 : ℚ) / 29⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (28649 : ℚ) / 122, ⟨469, 18, (40 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (9763 : ℚ) / 42, ⟨464, 18, (19 : ℚ) / 21⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 4493, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2651, (3 : ℚ) / 421, (4 : ℚ) / 421, (12 : ℚ) / 947, (16 : ℚ) / 947, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (48931 : ℚ) / 211, ⟨463, 18, (169 : ℚ) / 211⟩⟩,
  ⟨4, 8, 135, (4563000 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271], (62519 : ℚ) / 258, ⟨484, 18, (83 : ℚ) / 129⟩⟩,
  ⟨4, 8, 375, (12675000 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271], (13195 : ℚ) / 53, ⟨497, 18, (49 : ℚ) / 53⟩⟩,
  ⟨4, 8, 525, (17745000 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570, (13 : ℚ) / 154], (8578 : ℚ) / 35, ⟨490, 18, (6 : ℚ) / 35⟩⟩,
  ⟨4, 8, 441, (14905800 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (21 : ℚ) / 457, (19 : ℚ) / 310], (35739 : ℚ) / 148, ⟨482, 18, (71 : ℚ) / 74⟩⟩,
  ⟨4, 8, 567, (19164600 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (11 : ℚ) / 367, (44 : ℚ) / 1101, (17 : ℚ) / 319], (67437 : ℚ) / 280, ⟨481, 18, (97 : ℚ) / 140⟩⟩,
  ⟨4, 8, 729, (24640200 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199, (19 : ℚ) / 371], (29291 : ℚ) / 122, ⟨480, 18, (11 : ℚ) / 61⟩⟩,
  ⟨4, 8, 891, (30115800 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271, (19 : ℚ) / 371], (4539 : ℚ) / 19, ⟨477, 18, (15 : ℚ) / 19⟩⟩,
  ⟨4, 8, 1089, (36808200 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271, (19 : ℚ) / 371], (41857 : ℚ) / 176, ⟨475, 18, (57 : ℚ) / 88⟩⟩,
  ⟨4, 8, 1053, (35591400 : ℚ) / 17999, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2651, (3 : ℚ) / 421, (4 : ℚ) / 421, (12 : ℚ) / 947, (16 : ℚ) / 947, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (22283 : ℚ) / 94, ⟨474, 18, (5 : ℚ) / 47⟩⟩,
  ⟨5, 7, 1875, (63375000 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570], (19343 : ℚ) / 80, ⟨483, 18, (23 : ℚ) / 40⟩⟩,
  ⟨5, 7, 3125, (105625000 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (13 : ℚ) / 570], (25001 : ℚ) / 102, ⟨490, 18, (11 : ℚ) / 51⟩⟩,
  ⟨5, 7, 4375, (147875000 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938, (7 : ℚ) / 125], (13763 : ℚ) / 57, ⟨482, 18, (52 : ℚ) / 57⟩⟩,
  ⟨5, 7, 6125, (207025000 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (5 : ℚ) / 162, (10 : ℚ) / 243], (18827 : ℚ) / 78, ⟨482, 18, (29 : ℚ) / 39⟩⟩,
  ⟨5, 7, 6561, (221761800 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199], (32579 : ℚ) / 136, ⟨479, 18, (7 : ℚ) / 68⟩⟩,
  ⟨5, 7, 8019, (271042200 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271], (14063 : ℚ) / 59, ⟨476, 18, (42 : ℚ) / 59⟩⟩,
  ⟨5, 7, 11979, (404890200 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271], (13361 : ℚ) / 56, ⟨477, 18, (5 : ℚ) / 28⟩⟩,
  ⟨5, 7, 14157, (478506600 : ℚ) / 9013, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2651, (3 : ℚ) / 421, (4 : ℚ) / 421, (12 : ℚ) / 947, (16 : ℚ) / 947, (13 : ℚ) / 570, (9 : ℚ) / 271], (15543 : ℚ) / 65, ⟨478, 18, (16 : ℚ) / 65⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938], (22217 : ℚ) / 94, ⟨472, 18, (33 : ℚ) / 47⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (15 : ℚ) / 938], (56295 : ℚ) / 236, ⟨477, 18, (9 : ℚ) / 118⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (9 : ℚ) / 232], (3343 : ℚ) / 14, ⟨477, 18, (4 : ℚ) / 7⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (14 : ℚ) / 657, (51 : ℚ) / 1795], (25531 : ℚ) / 108, ⟨472, 18, (43 : ℚ) / 54⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161], (19581 : ℚ) / 83, ⟨471, 18, (69 : ℚ) / 83⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347], (14348 : ℚ) / 61, ⟨470, 18, (26 : ℚ) / 61⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2651, (3 : ℚ) / 421, (4 : ℚ) / 421, (12 : ℚ) / 947, (16 : ℚ) / 947, (13 : ℚ) / 570], (36305 : ℚ) / 154, ⟨471, 18, (38 : ℚ) / 77⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815], (10627 : ℚ) / 47, ⟨452, 18, (10 : ℚ) / 47⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2651, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815], (19447 : ℚ) / 83, ⟨468, 18, (50 : ℚ) / 83⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (6 : ℚ) / 223], (11391 : ℚ) / 50, ⟨455, 18, (16 : ℚ) / 25⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (3 : ℚ) / 202, (2 : ℚ) / 101], (4417 : ℚ) / 19, ⟨464, 18, (18 : ℚ) / 19⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807], (22265 : ℚ) / 96, ⟨463, 18, (41 : ℚ) / 48⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2651, (3 : ℚ) / 421, (4 : ℚ) / 421, (12 : ℚ) / 947, (16 : ℚ) / 947], (16199 : ℚ) / 70, ⟨462, 18, (29 : ℚ) / 35⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959], (22817 : ℚ) / 104, ⟨438, 18, (41 : ℚ) / 52⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959], (25575 : ℚ) / 116, ⟨440, 18, (55 : ℚ) / 58⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (7 : ℚ) / 375], (9587 : ℚ) / 43, ⟨445, 18, (39 : ℚ) / 43⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (4 : ℚ) / 387, (16 : ℚ) / 1161], (85473 : ℚ) / 383, ⟨446, 18, (128 : ℚ) / 383⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2651, (6 : ℚ) / 817, (8 : ℚ) / 817, (7 : ℚ) / 536], (38519 : ℚ) / 172, ⟨447, 18, (77 : ℚ) / 86⟩⟩
]

theorem cells_13_B_baseLcm_i3_ok_p1 :
    (cells_13_B_baseLcm_i3.take 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i3_ok_p2 :
    (cells_13_B_baseLcm_i3.drop 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i3_ok :
    cells_13_B_baseLcm_i3.all (checkCellRow 13 B_scen_13_B_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_B_baseLcm_i3 (checkCellRow 13 B_scen_13_B_baseLcm) cells_13_B_baseLcm_i3_ok_p1 cells_13_B_baseLcm_i3_ok_p2

def cells_13_B_baseLcm_i4 : List CellRow := [
  ⟨3, 9, 27, (45630 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (8 : ℚ) / 267, (32 : ℚ) / 801], (27141 : ℚ) / 110, ⟨493, 18, (26 : ℚ) / 55⟩⟩,
  ⟨3, 9, 45, (76050 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (8 : ℚ) / 267, (32 : ℚ) / 801], (22005 : ℚ) / 88, ⟨500, 18, (5 : ℚ) / 44⟩⟩,
  ⟨3, 9, 45, (76050 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (11 : ℚ) / 353, (21 : ℚ) / 202], (9987 : ℚ) / 41, ⟨487, 18, (7 : ℚ) / 41⟩⟩,
  ⟨3, 9, 63, (106470 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (15 : ℚ) / 259, (19 : ℚ) / 246], (47273 : ℚ) / 194, ⟨487, 18, (34 : ℚ) / 97⟩⟩,
  ⟨3, 9, 63, (106470 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (10 : ℚ) / 263, (18 : ℚ) / 355, (19 : ℚ) / 281], (22953 : ℚ) / 95, ⟨483, 18, (21 : ℚ) / 95⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675, (3 : ℚ) / 46], (23635 : ℚ) / 98, ⟨482, 18, (17 : ℚ) / 49⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491, (3 : ℚ) / 46], (19119 : ℚ) / 80, ⟨477, 18, (39 : ℚ) / 40⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318, (3 : ℚ) / 46], (34561 : ℚ) / 146, ⟨473, 18, (32 : ℚ) / 73⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 937, (12 : ℚ) / 937, (9 : ℚ) / 527, (11 : ℚ) / 483, (14 : ℚ) / 461, (23 : ℚ) / 568, (3 : ℚ) / 46], (30229 : ℚ) / 128, ⟨472, 18, (21 : ℚ) / 64⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (8 : ℚ) / 267, (32 : ℚ) / 801, (3 : ℚ) / 46], (28819 : ℚ) / 124, ⟨464, 18, (51 : ℚ) / 62⟩⟩,
  ⟨4, 8, 135, (2281500 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (11 : ℚ) / 353], (30785 : ℚ) / 128, ⟨481, 18, (1 : ℚ) / 64⟩⟩,
  ⟨4, 8, 375, (6337500 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (11 : ℚ) / 353], (31635 : ℚ) / 128, ⟨494, 18, (19 : ℚ) / 64⟩⟩,
  ⟨4, 8, 525, (8872500 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (10 : ℚ) / 143], (20991 : ℚ) / 86, ⟨488, 18, (7 : ℚ) / 43⟩⟩,
  ⟨4, 8, 441, (7452900 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (5 : ℚ) / 128, (5 : ℚ) / 96], (52515 : ℚ) / 218, ⟨481, 18, (86 : ℚ) / 109⟩⟩,
  ⟨4, 8, 567, (9582300 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (33199 : ℚ) / 138, ⟨481, 18, (10 : ℚ) / 69⟩⟩,
  ⟨4, 8, 729, (12320100 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (12001 : ℚ) / 50, ⟨480, 18, (1 : ℚ) / 25⟩⟩,
  ⟨4, 8, 891, (15057900 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318], (46855 : ℚ) / 196, ⟨478, 18, (11 : ℚ) / 98⟩⟩,
  ⟨4, 8, 1089, (18404100 : ℚ) / 18773, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 937, (12 : ℚ) / 937, (9 : ℚ) / 527, (11 : ℚ) / 483, (14 : ℚ) / 461, (23 : ℚ) / 568], (18465 : ℚ) / 77, ⟨479, 18, (47 : ℚ) / 77⟩⟩,
  ⟨4, 8, 1053, (17795700 : ℚ) / 18773, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (8 : ℚ) / 267, (32 : ℚ) / 801], (49761 : ℚ) / 211, ⟨471, 18, (141 : ℚ) / 211⟩⟩,
  ⟨5, 7, 1875, (21125000 : ℚ) / 6267, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330], (44079 : ℚ) / 184, ⟨479, 18, (11 : ℚ) / 92⟩⟩,
  ⟨5, 7, 3125, (105625000 : ℚ) / 18801, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330], (34489 : ℚ) / 142, ⟨485, 18, (54 : ℚ) / 71⟩⟩,
  ⟨5, 7, 4375, (147875000 : ℚ) / 18801, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (11 : ℚ) / 210], (11242 : ℚ) / 47, ⟨478, 18, (18 : ℚ) / 47⟩⟩,
  ⟨5, 7, 6125, (207025000 : ℚ) / 18801, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (5 : ℚ) / 173, (19 : ℚ) / 493], (14104 : ℚ) / 59, ⟨478, 18, (6 : ℚ) / 59⟩⟩,
  ⟨5, 7, 6561, (24640200 : ℚ) / 2089, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207], (14474 : ℚ) / 61, ⟨474, 18, (34 : ℚ) / 61⟩⟩,
  ⟨5, 7, 8019, (30115800 : ℚ) / 2089, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986], (31913 : ℚ) / 135, ⟨472, 18, (106 : ℚ) / 135⟩⟩,
  ⟨5, 7, 11979, (44987800 : ℚ) / 2089, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (7 : ℚ) / 718, (10 : ℚ) / 769, (40 : ℚ) / 2307, (43 : ℚ) / 1860, (11 : ℚ) / 353], (7870 : ℚ) / 33, ⟨476, 18, (32 : ℚ) / 33⟩⟩,
  ⟨5, 7, 14157, (53167400 : ℚ) / 2089, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353], (33989 : ℚ) / 144, ⟨472, 18, (5 : ℚ) / 72⟩⟩,
  ⟨6, 6, 21875, (1478750000 : ℚ) / 18829, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409], (11044 : ℚ) / 47, ⟨469, 18, (45 : ℚ) / 47⟩⟩,
  ⟨6, 6, 30625, (2070250000 : ℚ) / 18829, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409], (78739 : ℚ) / 332, ⟨474, 18, (55 : ℚ) / 166⟩⟩,
  ⟨6, 6, 77175, (5217030000 : ℚ) / 18829, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (7 : ℚ) / 193], (228355 : ℚ) / 962, ⟨474, 18, (361 : ℚ) / 481⟩⟩,
  ⟨6, 6, 77175, (5217030000 : ℚ) / 18829, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (5 : ℚ) / 248, (5 : ℚ) / 186], (27263 : ℚ) / 116, ⟨470, 18, (3 : ℚ) / 58⟩⟩,
  ⟨6, 6, 101871, (6886479600 : ℚ) / 18829, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (29119 : ℚ) / 124, ⟨469, 18, (41 : ℚ) / 62⟩⟩,
  ⟨6, 6, 131769, (8907584400 : ℚ) / 18829, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (7 : ℚ) / 718, (10 : ℚ) / 769, (40 : ℚ) / 2307, (43 : ℚ) / 1860], (11093 : ℚ) / 47, ⟨472, 18, (2 : ℚ) / 47⟩⟩,
  ⟨6, 6, 155727, (10527145200 : ℚ) / 18829, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667], (62597 : ℚ) / 268, ⟨467, 18, (19 : ℚ) / 134⟩⟩,
  ⟨7, 5, 214375, (3622937500 : ℚ) / 2357, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601], (24057 : ℚ) / 106, ⟨453, 18, (48 : ℚ) / 53⟩⟩,
  ⟨7, 5, 756315, (12781723500 : ℚ) / 2357, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601], (20693 : ℚ) / 88, ⟨470, 18, (13 : ℚ) / 44⟩⟩,
  ⟨7, 5, 694575, (11738317500 : ℚ) / 2357, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (11 : ℚ) / 426], (6632 : ℚ) / 29, ⟨457, 18, (11 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2066715, (34927483500 : ℚ) / 2357, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (2 : ℚ) / 139, (8 : ℚ) / 417], (8642 : ℚ) / 37, ⟨467, 18, (5 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2657205, (44906764500 : ℚ) / 2357, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 881, (12 : ℚ) / 881, (16 : ℚ) / 881], (19476 : ℚ) / 83, ⟨469, 18, (25 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (44906764500 : ℚ) / 2357, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 431, (4 : ℚ) / 431, (5 : ℚ) / 404, (5 : ℚ) / 303], (6477 : ℚ) / 28, ⟨462, 18, (9 : ℚ) / 14⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433], (11700 : ℚ) / 53, ⟨441, 18, (27 : ℚ) / 53⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433], (25511 : ℚ) / 115, ⟨443, 18, (77 : ℚ) / 115⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (36 : ℚ) / 1943], (11671 : ℚ) / 52, ⟨448, 18, (23 : ℚ) / 26⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 693, (24 : ℚ) / 1559], (28037 : ℚ) / 124, ⟨452, 18, (13 : ℚ) / 62⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846], (10532 : ℚ) / 47, ⟨448, 18, (8 : ℚ) / 47⟩⟩
]

theorem cells_13_B_baseLcm_i4_ok_p1 :
    (cells_13_B_baseLcm_i4.take 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i4_ok_p2 :
    (cells_13_B_baseLcm_i4.drop 22).all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  decide +kernel

theorem cells_13_B_baseLcm_i4_ok :
    cells_13_B_baseLcm_i4.all (checkCellRow 13 B_scen_13_B_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_13_B_baseLcm_i4 (checkCellRow 13 B_scen_13_B_baseLcm) cells_13_B_baseLcm_i4_ok_p1 cells_13_B_baseLcm_i4_ok_p2

def tables_13_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (13 : ℚ) / 8, cells_13_B_baseLcm_i0⟩,
  ⟨(13 : ℚ) / 8, (2 : ℚ), cells_13_B_baseLcm_i1⟩,
  ⟨(2 : ℚ), (21 : ℚ) / 8, cells_13_B_baseLcm_i2⟩,
  ⟨(21 : ℚ) / 8, (15 : ℚ) / 4, cells_13_B_baseLcm_i3⟩,
  ⟨(15 : ℚ) / 4, (13 : ℚ) / 2, cells_13_B_baseLcm_i4⟩
]

theorem tables_13_B_baseLcm_cover :
    checkWCover 13 (tables_13_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_13_B_baseLcm_all_ok :
    ∀ t ∈ tables_13_B_baseLcm, t.rows.all (checkCellRow 13 B_scen_13_B_baseLcm) = true := by
  intro t ht
  simp only [tables_13_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_13_B_baseLcm_i0_ok
  · exact cells_13_B_baseLcm_i1_ok
  · exact cells_13_B_baseLcm_i2_ok
  · exact cells_13_B_baseLcm_i3_ok
  · exact cells_13_B_baseLcm_i4_ok

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_14`
(`D = 360360`, `B_scen = 250.2005`, `B_target = 250.2246`,
`51` primes in `[17..269]`). -/
theorem lonelyRunnerPosInt_W_13_B_baseLcm_p_gt_14 {S₁ : ℕ}
    (hD : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_13_B_baseLcm_p_gt_14.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_13 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_13_B_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_13 : ℝ) →
      (∀ q ∈ primes_13_B_baseLcm_p_gt_14.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_13_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_13 tables_13_B_baseLcm
    StagedCellsLow.B_allok_13 B_target_13_B_baseLcm B_scen_13_B_baseLcm 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14
    251 1 77 100 modulus_13_B_baseLcm_p_gt_14 primes_13_B_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `B/baseLcm/B191`
(`D = 360360`, `B_scen = 250.2005`, `B_target = 250.2246`,
`42` primes in `[191..433]`). -/
theorem lonelyRunnerPosInt_W_13_B_baseLcm_B191 {S₁ : ℕ}
    (hD : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_13_B_baseLcm_B191.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_13 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_13_B_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_13 : ℝ) →
      (∀ q ∈ primes_13_B_baseLcm_B191.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_13_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_13 tables_13_B_baseLcm
    StagedCellsLow.B_allok_13 B_target_13_B_baseLcm B_scen_13_B_baseLcm 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191
    251 1 77 100 modulus_13_B_baseLcm_B191 primes_13_B_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_B_baseLcm

/-! ### `n = 14` (`k = 15`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 332.9675`, `B_target = 333.0665`, `4` intervals) -/

section Track_14_P_baseLcm

def B_scen_14_P_baseLcm : ℚ := (51277 : ℚ) / 154
def B_target_14_P_baseLcm : ℚ := (666133 : ℚ) / 2000
theorem B_scen_le_target_14_P_baseLcm : B_scen_14_P_baseLcm ≤ B_target_14_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_15` (`65` primes, `[17..359]`). -/
def primes_14_P_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359
]
def NQ_14_P_baseLcm_p_gt_15 : ℕ := 12401467209164485154187230915527483294890146550845774485161484872412112634961949300984880980819888716278597324780971279401445657760710565097
def modulus_14_P_baseLcm_p_gt_15 : ℕ := 4468992723494513870162910532719483880146613211062783293472792688622428909134888050102911710248255097798155331958070810245104957230649659238354920

theorem primes_14_P_baseLcm_p_gt_15_prod_eq : (primes_14_P_baseLcm_p_gt_15.prod : ℕ) = NQ_14_P_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_P_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 256 1867 512000 modulus_14_P_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_p_gt_15 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 256 1867 512000 modulus_14_P_baseLcm_p_gt_15
    primes_14_P_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B211` (`55` primes, `[211..547]`). -/
def primes_14_P_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 541, 547
]
def NQ_14_P_baseLcm_B211 : ℕ := 330442552345355984730962526195072910684334237609103406522862254002947378808571753951164450328937916752245461539422516440981943357711349831983
def modulus_14_P_baseLcm_B211 : ℕ := 119078278163172482657649655939656474094206685864816503574578641852502117427456917253841621320536067680839174520346298024672253108384862025453393880

theorem primes_14_P_baseLcm_B211_prod_eq : (primes_14_P_baseLcm_B211.prod : ℕ) = NQ_14_P_baseLcm_B211 := by decide +kernel

theorem primes_14_P_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 93 100 modulus_14_P_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_B211 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 93 100 modulus_14_P_baseLcm_B211
    primes_14_P_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_P_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80], (21731 : ℚ) / 66, ⟨658, 18, (17 : ℚ) / 33⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80], (1997 : ℚ) / 6, ⟨665, 18, (2 : ℚ) / 3⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (4 : ℚ) / 43], (6203 : ℚ) / 19, ⟨652, 18, (18 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (11 : ℚ) / 215, (26 : ℚ) / 381], (46657 : ℚ) / 144, ⟨648, 18, (1 : ℚ) / 72⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (4 : ℚ) / 119, (16 : ℚ) / 357, (15 : ℚ) / 251], (37327 : ℚ) / 116, ⟨643, 18, (33 : ℚ) / 58⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (10 : ℚ) / 427, (40 : ℚ) / 1281, (54 : ℚ) / 1297, (72 : ℚ) / 1297], (27481 : ℚ) / 86, ⟨639, 18, (4 : ℚ) / 43⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (1 : ℚ) / 61, (4 : ℚ) / 183, (10 : ℚ) / 343, (29 : ℚ) / 746, (54 : ℚ) / 973], (36831 : ℚ) / 116, ⟨635, 18, (1 : ℚ) / 58⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 80, (54 : ℚ) / 973], (24275 : ℚ) / 77, ⟨630, 18, (40 : ℚ) / 77⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (43413 : ℚ) / 136, ⟨638, 18, (29 : ℚ) / 68⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (24151 : ℚ) / 74, ⟨652, 18, (27 : ℚ) / 37⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (98096 : ℚ) / 303, ⟨647, 18, (151 : ℚ) / 303⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (17 : ℚ) / 424, (17 : ℚ) / 318], (29821 : ℚ) / 94, ⟨634, 18, (23 : ℚ) / 47⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387, (3 : ℚ) / 62], (27185 : ℚ) / 86, ⟨632, 18, (9 : ℚ) / 43⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269, (3 : ℚ) / 62], (48699 : ℚ) / 155, ⟨628, 18, (58 : ℚ) / 155⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 62], (29611 : ℚ) / 95, ⟨623, 18, (37 : ℚ) / 95⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 62], (12670 : ℚ) / 41, ⟨618, 18, (2 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (8905 : ℚ) / 29, ⟨614, 18, (4 : ℚ) / 29⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (23981 : ℚ) / 79, ⟨607, 18, (9 : ℚ) / 79⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (45833 : ℚ) / 146, ⟨627, 18, (62 : ℚ) / 73⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (471171 : ℚ) / 1484, ⟨635, 18, (1 : ℚ) / 742⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (31249 : ℚ) / 100, ⟨624, 18, (49 : ℚ) / 50⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387], (15631 : ℚ) / 50, ⟨625, 18, (6 : ℚ) / 25⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269], (25573 : ℚ) / 82, ⟨623, 18, (30 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541], (22279 : ℚ) / 72, ⟨618, 18, (31 : ℚ) / 36⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478], (44787 : ℚ) / 146, ⟨613, 18, (38 : ℚ) / 73⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379], (62705 : ℚ) / 206, ⟨608, 18, (81 : ℚ) / 103⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (29903 : ℚ) / 99, ⟨604, 18, (10 : ℚ) / 99⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220], (46375 : ℚ) / 152, ⟨610, 18, (15 : ℚ) / 76⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220], (56347 : ℚ) / 184, ⟨612, 18, (43 : ℚ) / 92⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (7 : ℚ) / 216], (23443 : ℚ) / 76, ⟨616, 18, (35 : ℚ) / 38⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (14 : ℚ) / 771, (7 : ℚ) / 289], (36073 : ℚ) / 118, ⟨611, 18, (24 : ℚ) / 59⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (28240 : ℚ) / 93, ⟨607, 18, (29 : ℚ) / 93⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617], (32537 : ℚ) / 108, ⟨602, 18, (29 : ℚ) / 54⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586], (27461 : ℚ) / 92, ⟨596, 18, (45 : ℚ) / 46⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (52753 : ℚ) / 178, ⟨592, 18, (65 : ℚ) / 89⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301], (85167 : ℚ) / 292, ⟨583, 18, (49 : ℚ) / 146⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301], (41033 : ℚ) / 136, ⟨603, 18, (29 : ℚ) / 68⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (11 : ℚ) / 466], (14459 : ℚ) / 49, ⟨590, 18, (8 : ℚ) / 49⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (7 : ℚ) / 533, (10 : ℚ) / 571], (47451 : ℚ) / 160, ⟨593, 18, (11 : ℚ) / 80⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 582, (7 : ℚ) / 611, (11 : ℚ) / 720], (25009 : ℚ) / 85, ⟨588, 18, (38 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209], (35579 : ℚ) / 122, ⟨583, 18, (16 : ℚ) / 61⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220], (7796 : ℚ) / 27, ⟨577, 18, (13 : ℚ) / 27⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142], (26793 : ℚ) / 94, ⟨570, 18, (3 : ℚ) / 47⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142], (33771 : ℚ) / 118, ⟨572, 18, (23 : ℚ) / 59⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (9 : ℚ) / 529], (32545 : ℚ) / 114, ⟨570, 18, (55 : ℚ) / 57⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 538, (10 : ℚ) / 807], (30653 : ℚ) / 106, ⟨578, 18, (19 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 665, (16 : ℚ) / 1995, (33 : ℚ) / 3086], (59011 : ℚ) / 206, ⟨572, 18, (95 : ℚ) / 103⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301], (24345 : ℚ) / 86, ⟨566, 18, (7 : ℚ) / 43⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283], (44101 : ℚ) / 164, ⟨537, 18, (67 : ℚ) / 82⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283], (7408 : ℚ) / 27, ⟨548, 18, (20 : ℚ) / 27⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 256], (44973 : ℚ) / 164, ⟨548, 18, (37 : ℚ) / 82⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1107, (5 : ℚ) / 593], (30137 : ℚ) / 110, ⟨547, 18, (52 : ℚ) / 55⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781], (29860 : ℚ) / 109, ⟨547, 18, (97 : ℚ) / 109⟩⟩
]

theorem cells_14_P_baseLcm_i0_ok_p1 :
    (cells_14_P_baseLcm_i0.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i0_ok_p2 :
    (cells_14_P_baseLcm_i0.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i0_ok :
    cells_14_P_baseLcm_i0.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i0 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i0_ok_p1 cells_14_P_baseLcm_i0_ok_p2

def cells_14_P_baseLcm_i1 : List CellRow := [
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (11 : ℚ) / 310], (39527 : ℚ) / 120, ⟨658, 18, (47 : ℚ) / 60⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (11 : ℚ) / 310], (51277 : ℚ) / 154, ⟨665, 18, (72 : ℚ) / 77⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (8421604 : ℚ) / 49491225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (29 : ℚ) / 326], (28735 : ℚ) / 88, ⟨653, 18, (3 : ℚ) / 44⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 308, (5 : ℚ) / 77], (27863 : ℚ) / 86, ⟨647, 18, (42 : ℚ) / 43⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (15 : ℚ) / 469, (9 : ℚ) / 211, (12 : ℚ) / 211], (14801 : ℚ) / 46, ⟨643, 18, (12 : ℚ) / 23⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 407, (12 : ℚ) / 407, (16 : ℚ) / 407, (7 : ℚ) / 131], (43457 : ℚ) / 136, ⟨639, 18, (5 : ℚ) / 68⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (11 : ℚ) / 711, (21 : ℚ) / 1018, (14 : ℚ) / 509, (56 : ℚ) / 1527, (7 : ℚ) / 131], (44447 : ℚ) / 140, ⟨634, 18, (67 : ℚ) / 70⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (11 : ℚ) / 310, (7 : ℚ) / 131], (14182 : ℚ) / 45, ⟨630, 18, (14 : ℚ) / 45⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (18927 : ℚ) / 59, ⟨641, 18, (35 : ℚ) / 59⟩⟩,
  ⟨4, 9, 375, (1400000 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (25252 : ℚ) / 77, ⟨655, 18, (69 : ℚ) / 77⟩⟩,
  ⟨4, 9, 625, (7000000 : ℚ) / 4437, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (13 : ℚ) / 216], (45541 : ℚ) / 140, ⟨650, 18, (41 : ℚ) / 70⟩⟩,
  ⟨4, 9, 441, (548800 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (11 : ℚ) / 268, (11 : ℚ) / 201], (5083 : ℚ) / 16, ⟨635, 18, (3 : ℚ) / 8⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379, (14 : ℚ) / 263], (37361 : ℚ) / 118, ⟨633, 18, (14 : ℚ) / 59⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355, (14 : ℚ) / 263], (57273 : ℚ) / 182, ⟨629, 18, (34 : ℚ) / 91⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (14 : ℚ) / 263], (49937 : ℚ) / 160, ⟨624, 18, (17 : ℚ) / 80⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129, (14 : ℚ) / 263], (28157 : ℚ) / 91, ⟨618, 18, (76 : ℚ) / 91⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (63405 : ℚ) / 206, ⟨615, 18, (60 : ℚ) / 103⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (3959 : ℚ) / 13, ⟨609, 18, (1 : ℚ) / 13⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (6007 : ℚ) / 19, ⟨632, 18, (6 : ℚ) / 19⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (49239 : ℚ) / 154, ⟨639, 18, (36 : ℚ) / 77⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (2 : ℚ) / 47], (85307 : ℚ) / 271, ⟨629, 18, (155 : ℚ) / 271⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379], (17635 : ℚ) / 56, ⟨629, 18, (23 : ℚ) / 28⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355], (50891 : ℚ) / 162, ⟨628, 18, (23 : ℚ) / 81⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033], (49859 : ℚ) / 160, ⟨623, 18, (19 : ℚ) / 80⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129], (30893 : ℚ) / 100, ⟨617, 18, (43 : ℚ) / 50⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607], (11355 : ℚ) / 37, ⟨613, 18, (29 : ℚ) / 37⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (14326 : ℚ) / 47, ⟨609, 18, (29 : ℚ) / 47⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (14121 : ℚ) / 46, ⟨613, 18, (22 : ℚ) / 23⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (19103 : ℚ) / 62, ⟨616, 18, (7 : ℚ) / 31⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (7 : ℚ) / 228], (19549 : ℚ) / 63, ⟨620, 18, (38 : ℚ) / 63⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (4 : ℚ) / 233, (16 : ℚ) / 699], (10148 : ℚ) / 33, ⟨615, 18, (1 : ℚ) / 33⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 618, (14 : ℚ) / 927, (32 : ℚ) / 1589], (40919 : ℚ) / 134, ⟨610, 18, (49 : ℚ) / 67⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (28 : ℚ) / 1503], (37567 : ℚ) / 124, ⟨605, 18, (57 : ℚ) / 62⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681], (5109 : ℚ) / 17, ⟨601, 18, (1 : ℚ) / 17⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (48981 : ℚ) / 164, ⟨597, 18, (27 : ℚ) / 82⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (42797 : ℚ) / 146, ⟨586, 18, (19 : ℚ) / 73⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (32743 : ℚ) / 108, ⟨606, 18, (19 : ℚ) / 54⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (24 : ℚ) / 1081], (26095 : ℚ) / 88, ⟨593, 18, (3 : ℚ) / 44⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 569, (18 : ℚ) / 1097], (28007 : ℚ) / 94, ⟨595, 18, (42 : ℚ) / 47⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188], (15371 : ℚ) / 52, ⟨591, 18, (5 : ℚ) / 26⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665], (43411 : ℚ) / 148, ⟨586, 18, (47 : ℚ) / 74⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467], (19476 : ℚ) / 67, ⟨581, 18, (25 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (26031 : ℚ) / 91, ⟨572, 18, (10 : ℚ) / 91⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (15797 : ℚ) / 55, ⟨574, 18, (24 : ℚ) / 55⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (16 : ℚ) / 1009], (18905 : ℚ) / 66, ⟨572, 18, (29 : ℚ) / 33⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 807, (11 : ℚ) / 951], (26113 : ℚ) / 90, ⟨580, 18, (13 : ℚ) / 45⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 530, (2 : ℚ) / 265, (3 : ℚ) / 298], (14099 : ℚ) / 49, ⟨575, 18, (23 : ℚ) / 49⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641], (21915 : ℚ) / 77, ⟨569, 18, (17 : ℚ) / 77⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (33941 : ℚ) / 126, ⟨538, 18, (47 : ℚ) / 63⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (28308 : ℚ) / 103, ⟨549, 18, (69 : ℚ) / 103⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (11 : ℚ) / 1011], (29123 : ℚ) / 106, ⟨549, 18, (26 : ℚ) / 53⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 503, (4 : ℚ) / 503], (6595 : ℚ) / 24, ⟨549, 18, (7 : ℚ) / 12⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611], (7976 : ℚ) / 29, ⟨550, 18, (2 : ℚ) / 29⟩⟩
]

theorem cells_14_P_baseLcm_i1_ok_p1 :
    (cells_14_P_baseLcm_i1.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i1_ok_p2 :
    (cells_14_P_baseLcm_i1.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i1_ok :
    cells_14_P_baseLcm_i1.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i1 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i1_ok_p1 cells_14_P_baseLcm_i1_ok_p2

def prevCells_14_P_baseLcm_i1_s9 : List CellRow := [
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (11 : ℚ) / 310], (20463 : ℚ) / 62, ⟨660, 18, (3 : ℚ) / 31⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (11 : ℚ) / 310], (44372 : ℚ) / 133, ⟨667, 18, (33 : ℚ) / 133⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (53 : ℚ) / 874], (38925 : ℚ) / 118, ⟨659, 18, (44 : ℚ) / 59⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (20 : ℚ) / 547, (41 : ℚ) / 841], (39439 : ℚ) / 120, ⟨657, 18, (19 : ℚ) / 60⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (6 : ℚ) / 239, (8 : ℚ) / 239, (32 : ℚ) / 717], (27183 : ℚ) / 83, ⟨655, 18, (1 : ℚ) / 83⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (7 : ℚ) / 391, (9 : ℚ) / 377, (12 : ℚ) / 377, (16 : ℚ) / 377], (50241 : ℚ) / 154, ⟨652, 18, (37 : ℚ) / 77⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (9 : ℚ) / 692, (3 : ℚ) / 173, (4 : ℚ) / 173, (16 : ℚ) / 519, (37 : ℚ) / 900], (26961 : ℚ) / 83, ⟨649, 18, (55 : ℚ) / 83⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (13 : ℚ) / 1366, (5 : ℚ) / 394, (10 : ℚ) / 591, (16 : ℚ) / 709, (30 : ℚ) / 997, (40 : ℚ) / 997], (51683 : ℚ) / 160, ⟨646, 18, (3 : ℚ) / 80⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (20573 : ℚ) / 64, ⟨642, 18, (29 : ℚ) / 32⟩⟩,
  ⟨4, 9, 375, (1400000 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (14130 : ℚ) / 43, ⟨657, 18, (9 : ℚ) / 43⟩⟩,
  ⟨4, 9, 625, (7000000 : ℚ) / 4437, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (13 : ℚ) / 216], (58019 : ℚ) / 178, ⟨651, 18, (80 : ℚ) / 89⟩⟩,
  ⟨4, 9, 441, (548800 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (11 : ℚ) / 268, (11 : ℚ) / 201], (49025 : ℚ) / 154, ⟨636, 18, (53 : ℚ) / 77⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379, (14 : ℚ) / 263], (21892 : ℚ) / 69, ⟨634, 18, (38 : ℚ) / 69⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355, (14 : ℚ) / 263], (31219 : ℚ) / 99, ⟨630, 18, (68 : ℚ) / 99⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (14 : ℚ) / 263], (48791 : ℚ) / 156, ⟨625, 18, (41 : ℚ) / 78⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129, (14 : ℚ) / 263], (8372 : ℚ) / 27, ⟨620, 18, (4 : ℚ) / 27⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (29611 : ℚ) / 96, ⟨616, 18, (43 : ℚ) / 48⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (24431 : ℚ) / 80, ⟨610, 18, (31 : ℚ) / 40⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (39285 : ℚ) / 124, ⟨633, 18, (39 : ℚ) / 62⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (13136 : ℚ) / 41, ⟨640, 18, (32 : ℚ) / 41⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (2 : ℚ) / 47], (19242 : ℚ) / 61, ⟨630, 18, (54 : ℚ) / 61⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379], (32819 : ℚ) / 104, ⟨631, 18, (7 : ℚ) / 52⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355], (45331 : ℚ) / 144, ⟨629, 18, (43 : ℚ) / 72⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033], (30603 : ℚ) / 98, ⟨624, 18, (27 : ℚ) / 49⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129], (23219 : ℚ) / 75, ⟨619, 18, (13 : ℚ) / 75⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607], (25219 : ℚ) / 82, ⟨615, 18, (4 : ℚ) / 41⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (22313 : ℚ) / 73, ⟨611, 18, (23 : ℚ) / 73⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (19381 : ℚ) / 63, ⟨615, 18, (17 : ℚ) / 63⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (46933 : ℚ) / 152, ⟨617, 18, (41 : ℚ) / 76⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (7 : ℚ) / 228], (44467 : ℚ) / 143, ⟨621, 18, (131 : ℚ) / 143⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (4 : ℚ) / 233, (16 : ℚ) / 699], (41295 : ℚ) / 134, ⟨616, 18, (23 : ℚ) / 67⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 618, (14 : ℚ) / 927, (32 : ℚ) / 1589], (13771 : ℚ) / 45, ⟨612, 18, (2 : ℚ) / 45⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (28 : ℚ) / 1503], (22164 : ℚ) / 73, ⟨607, 18, (17 : ℚ) / 73⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681], (12951 : ℚ) / 43, ⟨602, 18, (16 : ℚ) / 43⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (11082 : ℚ) / 37, ⟨599, 18, (1 : ℚ) / 37⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (31729 : ℚ) / 108, ⟨587, 18, (31 : ℚ) / 54⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (54386 : ℚ) / 179, ⟨607, 18, (119 : ℚ) / 179⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (24 : ℚ) / 1081], (57655 : ℚ) / 194, ⟨594, 18, (37 : ℚ) / 97⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 569, (18 : ℚ) / 1097], (17319 : ℚ) / 58, ⟨597, 18, (6 : ℚ) / 29⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188], (50363 : ℚ) / 170, ⟨592, 18, (43 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665], (11465 : ℚ) / 39, ⟨587, 18, (37 : ℚ) / 39⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467], (37025 : ℚ) / 127, ⟨583, 18, (9 : ℚ) / 127⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (48741 : ℚ) / 170, ⟨573, 18, (36 : ℚ) / 85⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (232027 : ℚ) / 806, ⟨575, 18, (302 : ℚ) / 403⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (16 : ℚ) / 1009], (20958 : ℚ) / 73, ⟨574, 18, (14 : ℚ) / 73⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (7 : ℚ) / 807, (11 : ℚ) / 951], (48273 : ℚ) / 166, ⟨581, 18, (50 : ℚ) / 83⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 530, (2 : ℚ) / 265, (3 : ℚ) / 298], (6633 : ℚ) / 23, ⟨576, 18, (18 : ℚ) / 23⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641], (10562 : ℚ) / 37, ⟨570, 18, (34 : ℚ) / 37⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457], (45365 : ℚ) / 168, ⟨540, 18, (5 : ℚ) / 84⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457], (16254 : ℚ) / 59, ⟨550, 18, (58 : ℚ) / 59⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (11 : ℚ) / 1011], (28091 : ℚ) / 102, ⟨550, 18, (41 : ℚ) / 51⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 503, (4 : ℚ) / 503], (7988 : ℚ) / 29, ⟨550, 18, (26 : ℚ) / 29⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583], (16553 : ℚ) / 60, ⟨551, 18, (23 : ℚ) / 30⟩⟩
]

theorem prevCells_14_P_baseLcm_i1_s9_ok_p1 :
    (prevCells_14_P_baseLcm_i1_s9.take 26).all (checkCellRow 14 ((44372 : ℚ) / 133)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i1_s9_ok_p2 :
    (prevCells_14_P_baseLcm_i1_s9.drop 26).all (checkCellRow 14 ((44372 : ℚ) / 133)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i1_s9_ok :
    prevCells_14_P_baseLcm_i1_s9.all (checkCellRow 14 ((44372 : ℚ) / 133)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i1_s9 (checkCellRow 14 ((44372 : ℚ) / 133)) prevCells_14_P_baseLcm_i1_s9_ok_p1 prevCells_14_P_baseLcm_i1_s9_ok_p2

def lam_14_P_baseLcm_i1_s9 : List (ℕ × ℚ) := [(3, (256241486610181776862890 : ℚ)), (4, (75770332062150525416446 : ℚ)), (5, (15603445647065594196138 : ℚ)), (6, (3133685537669870387498 : ℚ)), (7, (865886793303516817598 : ℚ)), (8, (101757871811858715021 : ℚ)), (9, (9046281527249063360 : ℚ))]

theorem lam_14_P_baseLcm_i1_s9_ok_p1_p1 :
    ((prevCells_14_P_baseLcm_i1_s9.take 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s9_ok_p1_p2 :
    ((prevCells_14_P_baseLcm_i1_s9.take 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s9_ok_p1 :
    (prevCells_14_P_baseLcm_i1_s9.take 26).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i1_s9.take 26) (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) lam_14_P_baseLcm_i1_s9_ok_p1_p1 lam_14_P_baseLcm_i1_s9_ok_p1_p2

theorem lam_14_P_baseLcm_i1_s9_ok_p2_p1 :
    ((prevCells_14_P_baseLcm_i1_s9.drop 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s9_ok_p2_p2 :
    ((prevCells_14_P_baseLcm_i1_s9.drop 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s9_ok_p2 :
    (prevCells_14_P_baseLcm_i1_s9.drop 26).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i1_s9.drop 26) (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) lam_14_P_baseLcm_i1_s9_ok_p2_p1 lam_14_P_baseLcm_i1_s9_ok_p2_p2

theorem lam_14_P_baseLcm_i1_s9_ok :
    prevCells_14_P_baseLcm_i1_s9.all (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i1_s9 (checkCellLambdaRow lam_14_P_baseLcm_i1_s9) lam_14_P_baseLcm_i1_s9_ok_p1 lam_14_P_baseLcm_i1_s9_ok_p2

def dmaxW_14_P_baseLcm_i1_s9 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨662, 18, (9 : ℚ) / 67⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨636, 18, (49 : ℚ) / 76⟩⟩
]

theorem dmaxW_14_P_baseLcm_i1_s9_ok :
    dmaxW_14_P_baseLcm_i1_s9.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_P_baseLcm lam_14_P_baseLcm_i1_s9) = true := by
  decide +kernel

def B_prior_14_P_baseLcm_i1_s9 : ℚ := (44372 : ℚ) / 133

def pdW_14_P_baseLcm_i1_s9 : List PddWitness := [
  ⟨1, 11, 177, (3 : ℚ) / 2, ⟨662, 18, (29 : ℚ) / 49⟩, 334, 1, 37, 100⟩,
  ⟨11, 2, 43, (8725 : ℚ), ⟨658, 18, (2 : ℚ) / 47⟩, 334, 1, 37, 100⟩,
  ⟨11, 3, 43, (54961 : ℚ), ⟨653, 18, (13 : ℚ) / 30⟩, 334, 1, 37, 100⟩,
  ⟨12, 2, 9, (2695 : ℚ), ⟨658, 18, (4 : ℚ) / 75⟩, 334, 1, 37, 100⟩
]

theorem pdW_14_P_baseLcm_i1_s9_ok :
    pdW_14_P_baseLcm_i1_s9.all (checkPddWitnessRowQ 128 14 B_prior_14_P_baseLcm_i1_s9 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i1_s9 NQ_14_P_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_P_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 27, (1058400 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391, (15 : ℚ) / 452], (62557 : ℚ) / 190, ⟨658, 18, (47 : ℚ) / 95⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391, (15 : ℚ) / 452], (54583 : ℚ) / 164, ⟨665, 18, (53 : ℚ) / 82⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391, (1 : ℚ) / 12], (26763 : ℚ) / 82, ⟨652, 18, (31 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (16 : ℚ) / 351, (42 : ℚ) / 691], (47923 : ℚ) / 148, ⟨647, 18, (45 : ℚ) / 74⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (13 : ℚ) / 436, (7 : ℚ) / 176, (7 : ℚ) / 132], (15752 : ℚ) / 49, ⟨642, 18, (46 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (10 : ℚ) / 491, (11 : ℚ) / 405, (18 : ℚ) / 497, (17 : ℚ) / 339], (45303 : ℚ) / 142, ⟨638, 18, (5 : ℚ) / 71⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (8 : ℚ) / 563, (9 : ℚ) / 475, (12 : ℚ) / 475, (16 : ℚ) / 475, (17 : ℚ) / 339], (16159 : ℚ) / 51, ⟨633, 18, (35 : ℚ) / 51⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 698, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 452, (17 : ℚ) / 339], (16365 : ℚ) / 52, ⟨629, 18, (11 : ℚ) / 26⟩⟩,
  ⟨4, 9, 135, (10584000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391], (41155 : ℚ) / 128, ⟨643, 18, (3 : ℚ) / 64⟩⟩,
  ⟨4, 9, 375, (29400000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391], (13147 : ℚ) / 40, ⟨657, 18, (7 : ℚ) / 20⟩⟩,
  ⟨4, 9, 625, (49000000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (1865956 : ℚ) / 17264025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (19 : ℚ) / 338], (395765 : ℚ) / 1214, ⟨652, 18, (1 : ℚ) / 607⟩⟩,
  ⟨4, 9, 441, (34574400 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (11 : ℚ) / 280, (24 : ℚ) / 403], (16483 : ℚ) / 52, ⟨633, 18, (25 : ℚ) / 26⟩⟩,
  ⟨4, 9, 525, (41160000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 323, (28 : ℚ) / 969, (24 : ℚ) / 403], (7263 : ℚ) / 23, ⟨631, 18, (13 : ℚ) / 23⟩⟩,
  ⟨4, 9, 525, (41160000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (9 : ℚ) / 628, (3 : ℚ) / 157, (4 : ℚ) / 157, (24 : ℚ) / 403], (23533 : ℚ) / 75, ⟨627, 18, (41 : ℚ) / 75⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 698, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (24 : ℚ) / 403], (37979 : ℚ) / 122, ⟨622, 18, (37 : ℚ) / 61⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (14 : ℚ) / 1959, (37 : ℚ) / 3883, (55 : ℚ) / 4329, (63 : ℚ) / 3719, (9 : ℚ) / 391, (24 : ℚ) / 403], (8964 : ℚ) / 29, ⟨618, 18, (6 : ℚ) / 29⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661, (2 : ℚ) / 123, (9 : ℚ) / 391, (24 : ℚ) / 403], (61589 : ℚ) / 200, ⟨615, 18, (89 : ℚ) / 100⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 47711, [(5476 : ℚ) / 9272025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1694, (2 : ℚ) / 551, (5 : ℚ) / 1033, (13 : ℚ) / 2014, (21 : ℚ) / 2440, (7 : ℚ) / 610, (2 : ℚ) / 123, (9 : ℚ) / 391, (24 : ℚ) / 403], (7014 : ℚ) / 23, ⟨609, 18, (21 : ℚ) / 23⟩⟩,
  ⟨5, 8, 1875, (49000000 : ℚ) / 8163, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123], (13683 : ℚ) / 43, ⟨636, 18, (18 : ℚ) / 43⟩⟩,
  ⟨5, 8, 3125, (245000000 : ℚ) / 24489, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123], (64357 : ℚ) / 200, ⟨643, 18, (57 : ℚ) / 100⟩⟩,
  ⟨5, 8, 3675, (96040000 : ℚ) / 8163, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (11 : ℚ) / 280], (31041 : ℚ) / 98, ⟨633, 18, (24 : ℚ) / 49⟩⟩,
  ⟨5, 8, 5145, (134456000 : ℚ) / 8163, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 323, (28 : ℚ) / 969], (56686 : ℚ) / 179, ⟨633, 18, (65 : ℚ) / 179⟩⟩,
  ⟨5, 8, 6075, (17640000 : ℚ) / 907, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (9 : ℚ) / 628, (3 : ℚ) / 157, (4 : ℚ) / 157], (24951 : ℚ) / 79, ⟨631, 18, (53 : ℚ) / 79⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 8163, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 698, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673], (85251 : ℚ) / 272, ⟨626, 18, (115 : ℚ) / 136⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 8163, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (14 : ℚ) / 1959, (37 : ℚ) / 3883, (55 : ℚ) / 4329, (63 : ℚ) / 3719, (9 : ℚ) / 391], (40459 : ℚ) / 130, ⟨622, 18, (29 : ℚ) / 65⟩⟩,
  ⟨5, 8, 6435, (56056000 : ℚ) / 2721, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661, (2 : ℚ) / 123, (9 : ℚ) / 391], (36539 : ℚ) / 118, ⟨619, 18, (18 : ℚ) / 59⟩⟩,
  ⟨5, 8, 7605, (66248000 : ℚ) / 2721, [(5476 : ℚ) / 9272025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1694, (2 : ℚ) / 551, (5 : ℚ) / 1033, (13 : ℚ) / 2014, (21 : ℚ) / 2440, (7 : ℚ) / 610, (2 : ℚ) / 123, (9 : ℚ) / 391], (320147 : ℚ) / 1040, ⟨615, 18, (347 : ℚ) / 520⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (17645 : ℚ) / 57, ⟨619, 18, (7 : ℚ) / 57⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (24545 : ℚ) / 79, ⟨621, 18, (31 : ℚ) / 79⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (10 : ℚ) / 363], (20015 : ℚ) / 64, ⟨625, 18, (15 : ℚ) / 32⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (1 : ℚ) / 65, (4 : ℚ) / 195], (23555 : ℚ) / 76, ⟨619, 18, (33 : ℚ) / 38⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (13 : ℚ) / 1273, (25 : ℚ) / 1836, (25 : ℚ) / 1377], (41265 : ℚ) / 134, ⟨615, 18, (60 : ℚ) / 67⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (14 : ℚ) / 1959, (37 : ℚ) / 3883, (55 : ℚ) / 4329, (63 : ℚ) / 3719], (66699 : ℚ) / 218, ⟨611, 18, (100 : ℚ) / 109⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661, (2 : ℚ) / 123], (12767 : ℚ) / 42, ⟨607, 18, (20 : ℚ) / 21⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(5476 : ℚ) / 9272025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1694, (2 : ℚ) / 551, (5 : ℚ) / 1033, (13 : ℚ) / 2014, (21 : ℚ) / 2440, (7 : ℚ) / 610, (2 : ℚ) / 123], (68337 : ℚ) / 226, ⟨604, 18, (85 : ℚ) / 113⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (25648 : ℚ) / 87, ⟨589, 18, (53 : ℚ) / 87⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (120111 : ℚ) / 394, ⟨609, 18, (138 : ℚ) / 197⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (10 : ℚ) / 509], (21774 : ℚ) / 73, ⟨596, 18, (40 : ℚ) / 73⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 363, (16 : ℚ) / 1089], (43785 : ℚ) / 146, ⟨599, 18, (58 : ℚ) / 73⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (26518 : ℚ) / 89, ⟨595, 18, (81 : ℚ) / 89⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661], (18359 : ℚ) / 62, ⟨592, 18, (7 : ℚ) / 31⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(5476 : ℚ) / 9272025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1694, (2 : ℚ) / 551, (5 : ℚ) / 1033, (13 : ℚ) / 2014, (21 : ℚ) / 2440, (7 : ℚ) / 610], (19681 : ℚ) / 67, ⟨587, 18, (33 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (42467 : ℚ) / 148, ⟨573, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (25353 : ℚ) / 88, ⟨576, 18, (9 : ℚ) / 44⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (65551 : ℚ) / 228, ⟨575, 18, (1 : ℚ) / 114⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (10787 : ℚ) / 37, ⟨583, 18, (3 : ℚ) / 37⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (20550 : ℚ) / 71, ⟨578, 18, (62 : ℚ) / 71⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(5476 : ℚ) / 9272025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1694, (3 : ℚ) / 820, (1 : ℚ) / 205, (4 : ℚ) / 615, (7 : ℚ) / 807], (19493 : ℚ) / 68, ⟨573, 18, (11 : ℚ) / 34⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923], (20773 : ℚ) / 77, ⟨539, 18, (43 : ℚ) / 77⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (4 : ℚ) / 923], (30827 : ℚ) / 112, ⟨550, 18, (27 : ℚ) / 56⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (6 : ℚ) / 1975, (8 : ℚ) / 769], (17350 : ℚ) / 63, ⟨550, 18, (50 : ℚ) / 63⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(5476 : ℚ) / 9272025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1694, (2 : ℚ) / 1045, (5 : ℚ) / 868, (5 : ℚ) / 651], (23703 : ℚ) / 86, ⟨551, 18, (10 : ℚ) / 43⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(5476 : ℚ) / 9272025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1694, (3 : ℚ) / 803, (4 : ℚ) / 803, (9 : ℚ) / 1355], (27059 : ℚ) / 98, ⟨552, 18, (11 : ℚ) / 49⟩⟩
]

theorem cells_14_P_baseLcm_i2_ok_p1 :
    (cells_14_P_baseLcm_i2.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i2_ok_p2 :
    (cells_14_P_baseLcm_i2.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i2_ok :
    cells_14_P_baseLcm_i2.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i2 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i2_ok_p1 cells_14_P_baseLcm_i2_ok_p2

def cells_14_P_baseLcm_i3 : List CellRow := [
  ⟨3, 10, 27, (423360 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349], (30582 : ℚ) / 95, ⟨643, 18, (79 : ℚ) / 95⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349], (39059 : ℚ) / 120, ⟨650, 18, (59 : ℚ) / 60⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185, (31 : ℚ) / 449], (113281 : ℚ) / 354, ⟨640, 18, (1 : ℚ) / 177⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (19 : ℚ) / 489, (43 : ℚ) / 830], (31791 : ℚ) / 100, ⟨635, 18, (41 : ℚ) / 50⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (10 : ℚ) / 387, (40 : ℚ) / 1161, (30 : ℚ) / 653], (33501 : ℚ) / 106, ⟨632, 18, (5 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (6 : ℚ) / 331, (8 : ℚ) / 331, (32 : ℚ) / 993, (11 : ℚ) / 256], (40209 : ℚ) / 128, ⟨628, 18, (17 : ℚ) / 64⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 383, (9 : ℚ) / 517, (12 : ℚ) / 517, (16 : ℚ) / 517, (30 : ℚ) / 727], (23411 : ℚ) / 75, ⟨624, 18, (22 : ℚ) / 75⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (1 : ℚ) / 105, (4 : ℚ) / 315, (16 : ℚ) / 945, (27 : ℚ) / 1196, (9 : ℚ) / 299, (12 : ℚ) / 299], (39366 : ℚ) / 127, ⟨619, 18, (119 : ℚ) / 127⟩⟩,
  ⟨4, 9, 135, (39200 : ℚ) / 617, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185], (46447 : ℚ) / 148, ⟨627, 18, (49 : ℚ) / 74⟩⟩,
  ⟨4, 9, 375, (980000 : ℚ) / 5553, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185], (18617 : ℚ) / 58, ⟨641, 18, (28 : ℚ) / 29⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 16659, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (11 : ℚ) / 207], (22915 : ℚ) / 72, ⟨636, 18, (19 : ℚ) / 36⟩⟩,
  ⟨4, 9, 441, (384160 : ℚ) / 1851, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242, (22 : ℚ) / 357], (29017 : ℚ) / 94, ⟨617, 18, (18 : ℚ) / 47⟩⟩,
  ⟨4, 9, 525, (1372000 : ℚ) / 5553, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361, (22 : ℚ) / 357], (25847 : ℚ) / 84, ⟨615, 18, (17 : ℚ) / 42⟩⟩,
  ⟨4, 9, 525, (1372000 : ℚ) / 5553, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (22 : ℚ) / 357], (31809 : ℚ) / 104, ⟨611, 18, (37 : ℚ) / 52⟩⟩,
  ⟨4, 9, 495, (431200 : ℚ) / 1851, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (22 : ℚ) / 357], (21552 : ℚ) / 71, ⟨607, 18, (7 : ℚ) / 71⟩⟩,
  ⟨4, 9, 495, (431200 : ℚ) / 1851, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633, (22 : ℚ) / 357], (35567 : ℚ) / 118, ⟨602, 18, (49 : ℚ) / 59⟩⟩,
  ⟨4, 9, 585, (509600 : ℚ) / 1851, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185, (22 : ℚ) / 357], (33619 : ℚ) / 112, ⟨600, 18, (19 : ℚ) / 56⟩⟩,
  ⟨4, 9, 585, (509600 : ℚ) / 1851, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578, (4 : ℚ) / 185, (22 : ℚ) / 357], (25553 : ℚ) / 86, ⟨594, 18, (11 : ℚ) / 43⟩⟩,
  ⟨5, 8, 1875, (147000000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (32267 : ℚ) / 104, ⟨620, 18, (27 : ℚ) / 52⟩⟩,
  ⟨5, 8, 3125, (245000000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (47703 : ℚ) / 152, ⟨627, 18, (51 : ℚ) / 76⟩⟩,
  ⟨5, 8, 3675, (288120000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242], (82161 : ℚ) / 266, ⟨617, 18, (100 : ℚ) / 133⟩⟩,
  ⟨5, 8, 5145, (403368000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361], (43263 : ℚ) / 140, ⟨618, 18, (3 : ℚ) / 70⟩⟩,
  ⟨5, 8, 6075, (476280000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (22817 : ℚ) / 74, ⟨616, 18, (25 : ℚ) / 37⟩⟩,
  ⟨5, 8, 5775, (452760000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (13774 : ℚ) / 45, ⟨612, 18, (8 : ℚ) / 45⟩⟩,
  ⟨5, 8, 5775, (452760000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633], (27052 : ℚ) / 89, ⟨607, 18, (81 : ℚ) / 89⟩⟩,
  ⟨5, 8, 6435, (504504000 : ℚ) / 83327, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185], (11185 : ℚ) / 37, ⟨604, 18, (22 : ℚ) / 37⟩⟩,
  ⟨5, 8, 7605, (596232000 : ℚ) / 83327, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578, (4 : ℚ) / 185], (12017 : ℚ) / 40, ⟨600, 18, (17 : ℚ) / 20⟩⟩,
  ⟨6, 7, 21875, (1715000000 : ℚ) / 41679, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (16068 : ℚ) / 53, ⟨606, 18, (18 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (672280000 : ℚ) / 13893, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (38951 : ℚ) / 128, ⟨608, 18, (39 : ℚ) / 64⟩⟩,
  ⟨6, 7, 84035, (6588344000 : ℚ) / 41679, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 633], (14713 : ℚ) / 48, ⟨613, 18, (1 : ℚ) / 24⟩⟩,
  ⟨6, 7, 77175, (672280000 : ℚ) / 4631, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (4 : ℚ) / 265, (16 : ℚ) / 795], (46179 : ℚ) / 152, ⟨607, 18, (47 : ℚ) / 76⟩⟩,
  ⟨6, 7, 76545, (666792000 : ℚ) / 4631, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (12982 : ℚ) / 43, ⟨603, 18, (35 : ℚ) / 43⟩⟩,
  ⟨6, 7, 77175, (672280000 : ℚ) / 4631, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1279, (7 : ℚ) / 746, (10 : ℚ) / 799, (40 : ℚ) / 2397], (43799 : ℚ) / 146, ⟨599, 18, (72 : ℚ) / 73⟩⟩,
  ⟨6, 7, 81081, (64209600 : ℚ) / 421, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003], (47091 : ℚ) / 158, ⟨596, 18, (7 : ℚ) / 79⟩⟩,
  ⟨6, 7, 98865, (861224000 : ℚ) / 4631, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578], (18969 : ℚ) / 64, ⟨592, 18, (25 : ℚ) / 32⟩⟩,
  ⟨7, 6, 180075, (4705960000 : ℚ) / 6949, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (3788 : ℚ) / 13, ⟨582, 18, (10 : ℚ) / 13⟩⟩,
  ⟨7, 6, 756315, (19765032000 : ℚ) / 6949, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (25923 : ℚ) / 86, ⟨602, 18, (37 : ℚ) / 43⟩⟩,
  ⟨7, 6, 694575, (18151560000 : ℚ) / 6949, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (10 : ℚ) / 509], (14153 : ℚ) / 48, ⟨589, 18, (17 : ℚ) / 24⟩⟩,
  ⟨7, 6, 1188495, (31059336000 : ℚ) / 6949, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 363, (16 : ℚ) / 1089], (13045 : ℚ) / 44, ⟨592, 18, (21 : ℚ) / 22⟩⟩,
  ⟨7, 6, 1188495, (31059336000 : ℚ) / 6949, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (33577 : ℚ) / 114, ⟨589, 18, (4 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1240029, (32406091200 : ℚ) / 6949, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661], (33367 : ℚ) / 114, ⟨585, 18, (22 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1355211, (35416180800 : ℚ) / 6949, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219], (41241 : ℚ) / 142, ⟨580, 18, (61 : ℚ) / 71⟩⟩,
  ⟨8, 5, 5294205, (415065672000 : ℚ) / 10427, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (32651 : ℚ) / 114, ⟨572, 18, (47 : ℚ) / 57⟩⟩,
  ⟨8, 5, 6251175, (490092120000 : ℚ) / 10427, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (20993 : ℚ) / 73, ⟨575, 18, (11 : ℚ) / 73⟩⟩,
  ⟨8, 5, 13640319, (1069401009600 : ℚ) / 10427, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (12627 : ℚ) / 44, ⟨573, 18, (21 : ℚ) / 22⟩⟩,
  ⟨8, 5, 33480783, (2624893387200 : ℚ) / 10427, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (21244 : ℚ) / 73, ⟨582, 18, (2 : ℚ) / 73⟩⟩,
  ⟨8, 5, 33480783, (2624893387200 : ℚ) / 10427, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (41603 : ℚ) / 144, ⟨577, 18, (59 : ℚ) / 72⟩⟩,
  ⟨8, 5, 33480783, (2624893387200 : ℚ) / 10427, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381], (69550 : ℚ) / 243, ⟨572, 18, (104 : ℚ) / 243⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923], (30251 : ℚ) / 112, ⟨540, 18, (11 : ℚ) / 56⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923], (6889 : ℚ) / 25, ⟨551, 18, (3 : ℚ) / 25⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (8 : ℚ) / 769], (24263 : ℚ) / 88, ⟨551, 18, (19 : ℚ) / 44⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 868, (5 : ℚ) / 651], (29801 : ℚ) / 108, ⟨551, 18, (47 : ℚ) / 54⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 267, (4 : ℚ) / 801, (11 : ℚ) / 1652], (23227 : ℚ) / 84, ⟨553, 18, (1 : ℚ) / 42⟩⟩
]

theorem cells_14_P_baseLcm_i3_ok_p1 :
    (cells_14_P_baseLcm_i3.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i3_ok_p2 :
    (cells_14_P_baseLcm_i3.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i3_ok :
    cells_14_P_baseLcm_i3.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i3 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i3_ok_p1 cells_14_P_baseLcm_i3_ok_p2

def tables_14_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (31 : ℚ) / 16, cells_14_P_baseLcm_i0⟩,
  ⟨(31 : ℚ) / 16, (43 : ℚ) / 16, cells_14_P_baseLcm_i1⟩,
  ⟨(43 : ℚ) / 16, (9 : ℚ) / 2, cells_14_P_baseLcm_i2⟩,
  ⟨(9 : ℚ) / 2, (7 : ℚ), cells_14_P_baseLcm_i3⟩
]

theorem tables_14_P_baseLcm_cover :
    checkWCover 14 (tables_14_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_P_baseLcm_all_ok :
    ∀ t ∈ tables_14_P_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  intro t ht
  simp only [tables_14_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_14_P_baseLcm_i0_ok
  · exact cells_14_P_baseLcm_i1_ok
  · exact cells_14_P_baseLcm_i2_ok
  · exact cells_14_P_baseLcm_i3_ok

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_15`
(`D = 360360`, `B_scen = 332.9675`, `B_target = 333.0665`,
`65` primes in `[17..359]`). -/
theorem lonelyRunnerPosInt_W_14_P_baseLcm_p_gt_15 {S₁ : ℕ}
    (hD : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_14_P_baseLcm_p_gt_15.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_14 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_14 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_14 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_14_P_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_14 : ℝ) →
      (∀ q ∈ primes_14_P_baseLcm_p_gt_15.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_14_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_14 tables_14_P_baseLcm
    StagedCellsLow.strictDmaxBScen_14 B_target_14_P_baseLcm B_scen_14_P_baseLcm 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15
    334 256 1867 512000 modulus_14_P_baseLcm_p_gt_15 primes_14_P_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/B211`
(`D = 360360`, `B_scen = 332.9675`, `B_target = 333.0665`,
`55` primes in `[211..547]`). -/
theorem lonelyRunnerPosInt_W_14_P_baseLcm_B211 {S₁ : ℕ}
    (hD : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_14_P_baseLcm_B211.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_14 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_14 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBScen_14 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_14_P_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_14 : ℝ) →
      (∀ q ∈ primes_14_P_baseLcm_B211.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_14_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_14 tables_14_P_baseLcm
    StagedCellsLow.strictDmaxBScen_14 B_target_14_P_baseLcm B_scen_14_P_baseLcm 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211
    334 1 93 100 modulus_14_P_baseLcm_B211 primes_14_P_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_P_baseLcm

/-! ### `n = 14` (`k = 15`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 306.0069`, `B_target = 306.0353`, `4` intervals) -/

section Track_14_B_baseLcm

def B_scen_14_B_baseLcm : ℚ := (44065 : ℚ) / 144
def B_target_14_B_baseLcm : ℚ := (3060353 : ℚ) / 10000
theorem B_scen_le_target_14_B_baseLcm : B_scen_14_B_baseLcm ≤ B_target_14_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_15` (`61` primes, `[17..331]`). -/
def primes_14_B_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331
]
def NQ_14_B_baseLcm_p_gt_15 : ℕ := 213407225377022060176791265167411853058988315343362890615757727575929706773977585956746239359495780940396034579861740510627252489
def modulus_14_B_baseLcm_p_gt_15 : ℕ := 76903427736863669605308500315728535368337029317134251262294454709262029133070562875373074815587899619681115021198976810409636706936040

theorem primes_14_B_baseLcm_p_gt_15_prod_eq : (primes_14_B_baseLcm_p_gt_15.prod : ℕ) = NQ_14_B_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_B_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 307 1 96 100 modulus_14_B_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_p_gt_15 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 307 1 96 100 modulus_14_B_baseLcm_p_gt_15
    primes_14_B_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B211` (`51` primes, `[211..509]`). -/
def primes_14_B_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509
]
def NQ_14_B_baseLcm_B211 : ℕ := 4098000097485341397760008937734569603717099011039972720336277332134788038107557779364703963566578392626688571646491470423265475363
def modulus_14_B_baseLcm_B211 : ℕ := 1476755315129817626096796820802029502395493799618364569500380899408092217412439521371864720310852189566953493678529666281727946701810680

theorem primes_14_B_baseLcm_B211_prod_eq : (primes_14_B_baseLcm_B211.prod : ℕ) = NQ_14_B_baseLcm_B211 := by decide +kernel

theorem primes_14_B_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 307 1 96 100 modulus_14_B_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_B211 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 307 1 96 100 modulus_14_B_baseLcm_B211
    primes_14_B_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_B_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80, (54 : ℚ) / 973], (18445 : ℚ) / 61, ⟨604, 18, (46 : ℚ) / 61⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80, (54 : ℚ) / 973], (32431 : ℚ) / 106, ⟨611, 18, (48 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (9351364 : ℚ) / 34398225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80, (39 : ℚ) / 263], (12262 : ℚ) / 41, ⟨598, 18, (6 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (21316 : ℚ) / 119025, (9351364 : ℚ) / 34398225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (16 : ℚ) / 201, (19 : ℚ) / 179], (22507 : ℚ) / 76, ⟨592, 18, (11 : ℚ) / 38⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025, (9351364 : ℚ) / 34398225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (11 : ℚ) / 215, (26 : ℚ) / 381, (23 : ℚ) / 248], (45791 : ℚ) / 156, ⟨587, 18, (5 : ℚ) / 78⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025, (9351364 : ℚ) / 34398225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (4 : ℚ) / 119, (16 : ℚ) / 357, (15 : ℚ) / 251, (23 : ℚ) / 248], (12235 : ℚ) / 42, ⟨582, 18, (13 : ℚ) / 21⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025, (9351364 : ℚ) / 34398225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (10 : ℚ) / 427, (40 : ℚ) / 1281, (54 : ℚ) / 1297, (72 : ℚ) / 1297, (23 : ℚ) / 248], (60416 : ℚ) / 209, ⟨578, 18, (30 : ℚ) / 209⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025, (9351364 : ℚ) / 34398225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (1 : ℚ) / 61, (4 : ℚ) / 183, (10 : ℚ) / 343, (29 : ℚ) / 746, (54 : ℚ) / 973, (23 : ℚ) / 248], (42481 : ℚ) / 148, ⟨574, 18, (5 : ℚ) / 74⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80], (3836 : ℚ) / 13, ⟨590, 18, (2 : ℚ) / 13⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80], (48961 : ℚ) / 162, ⟨604, 18, (37 : ℚ) / 81⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (4 : ℚ) / 43], (113789 : ℚ) / 380, ⟨598, 18, (169 : ℚ) / 190⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (11 : ℚ) / 215, (26 : ℚ) / 381], (40057 : ℚ) / 136, ⟨589, 18, (5 : ℚ) / 68⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (4 : ℚ) / 119, (16 : ℚ) / 357, (15 : ℚ) / 251], (12622 : ℚ) / 43, ⟨587, 18, (3 : ℚ) / 43⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (10 : ℚ) / 427, (40 : ℚ) / 1281, (54 : ℚ) / 1297, (72 : ℚ) / 1297], (18643 : ℚ) / 64, ⟨582, 18, (19 : ℚ) / 32⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (1 : ℚ) / 61, (4 : ℚ) / 183, (10 : ℚ) / 343, (29 : ℚ) / 746, (54 : ℚ) / 973], (28307 : ℚ) / 98, ⟨577, 18, (34 : ℚ) / 49⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 80, (54 : ℚ) / 973], (36103 : ℚ) / 126, ⟨573, 18, (4 : ℚ) / 63⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 80, (54 : ℚ) / 973], (9971 : ℚ) / 35, ⟨569, 18, (27 : ℚ) / 35⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672, (10 : ℚ) / 379, (3 : ℚ) / 80, (54 : ℚ) / 973], (14199 : ℚ) / 50, ⟨567, 18, (24 : ℚ) / 25⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (68094 : ℚ) / 233, ⟨584, 18, (116 : ℚ) / 233⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (28695 : ℚ) / 97, ⟨591, 18, (63 : ℚ) / 97⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (23843 : ℚ) / 82, ⟨581, 18, (22 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (9 : ℚ) / 254, (6 : ℚ) / 127], (29079 : ℚ) / 100, ⟨581, 18, (29 : ℚ) / 50⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (10 : ℚ) / 427, (40 : ℚ) / 1281, (54 : ℚ) / 1297], (36822 : ℚ) / 127, ⟨579, 18, (111 : ℚ) / 127⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (1 : ℚ) / 61, (4 : ℚ) / 183, (10 : ℚ) / 343, (29 : ℚ) / 746], (10064 : ℚ) / 35, ⟨575, 18, (3 : ℚ) / 35⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 80], (63891 : ℚ) / 224, ⟨570, 18, (51 : ℚ) / 112⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 80], (31715 : ℚ) / 112, ⟨566, 18, (19 : ℚ) / 56⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672, (10 : ℚ) / 379, (3 : ℚ) / 80], (8503 : ℚ) / 30, ⟨566, 18, (13 : ℚ) / 15⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (8860 : ℚ) / 31, ⟨571, 18, (19 : ℚ) / 31⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (4878 : ℚ) / 17, ⟨573, 18, (15 : ℚ) / 17⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (38737 : ℚ) / 134, ⟨578, 18, (11 : ℚ) / 67⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387], (6584 : ℚ) / 23, ⟨572, 18, (12 : ℚ) / 23⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269], (78463 : ℚ) / 276, ⟨568, 18, (79 : ℚ) / 138⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541], (44587 : ℚ) / 158, ⟨564, 18, (31 : ℚ) / 79⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478], (29651 : ℚ) / 106, ⟨559, 18, (24 : ℚ) / 53⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672, (10 : ℚ) / 379], (18774 : ℚ) / 67, ⟨560, 18, (28 : ℚ) / 67⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220], (21969 : ℚ) / 80, ⟨549, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220], (10817 : ℚ) / 38, ⟨569, 18, (6 : ℚ) / 19⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (7 : ℚ) / 216], (111201 : ℚ) / 400, ⟨556, 18, (1 : ℚ) / 200⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (14 : ℚ) / 771, (7 : ℚ) / 289], (38585 : ℚ) / 138, ⟨559, 18, (14 : ℚ) / 69⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (37191 : ℚ) / 134, ⟨555, 18, (6 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617], (62207 : ℚ) / 226, ⟨550, 18, (57 : ℚ) / 113⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672], (8524 : ℚ) / 31, ⟨549, 18, (29 : ℚ) / 31⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301], (20533 : ℚ) / 76, ⟨540, 18, (13 : ℚ) / 38⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301], (101479 : ℚ) / 374, ⟨542, 18, (125 : ℚ) / 187⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (11 : ℚ) / 466], (25993 : ℚ) / 96, ⟨541, 18, (25 : ℚ) / 48⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (7 : ℚ) / 533, (10 : ℚ) / 571], (25273 : ℚ) / 92, ⟨549, 18, (19 : ℚ) / 46⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 582, (7 : ℚ) / 611, (11 : ℚ) / 720], (10072 : ℚ) / 37, ⟨544, 18, (16 : ℚ) / 37⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (8 : ℚ) / 1289, (5 : ℚ) / 604, (5 : ℚ) / 453, (18 : ℚ) / 1223], (40161 : ℚ) / 148, ⟨542, 18, (53 : ℚ) / 74⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781], (12311 : ℚ) / 48, ⟨512, 18, (23 : ℚ) / 24⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781], (39815 : ℚ) / 152, ⟨523, 18, (67 : ℚ) / 76⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (9 : ℚ) / 529], (18077 : ℚ) / 69, ⟨523, 18, (67 : ℚ) / 69⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 538, (10 : ℚ) / 807], (34561 : ℚ) / 132, ⟨523, 18, (43 : ℚ) / 66⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (5 : ℚ) / 773, (11 : ℚ) / 1275, (14 : ℚ) / 1217], (12940 : ℚ) / 49, ⟨528, 18, (8 : ℚ) / 49⟩⟩
]

theorem cells_14_B_baseLcm_i0_ok_p1 :
    (cells_14_B_baseLcm_i0.take 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i0_ok_p2 :
    (cells_14_B_baseLcm_i0.drop 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i0_ok :
    cells_14_B_baseLcm_i0.all (checkCellRow 14 B_scen_14_B_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_B_baseLcm_i0 (checkCellRow 14 B_scen_14_B_baseLcm) cells_14_B_baseLcm_i0_ok_p1 cells_14_B_baseLcm_i0_ok_p2

def cells_14_B_baseLcm_i1 : List CellRow := [
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538, (12 : ℚ) / 223], (17541 : ℚ) / 58, ⟨604, 18, (25 : ℚ) / 29⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538, (12 : ℚ) / 223], (44065 : ℚ) / 144, ⟨612, 18, (1 : ℚ) / 72⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538, (80 : ℚ) / 561], (27525 : ℚ) / 92, ⟨598, 18, (17 : ℚ) / 46⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (9 : ℚ) / 118, (6 : ℚ) / 59], (20139 : ℚ) / 68, ⟨592, 18, (11 : ℚ) / 34⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (11 : ℚ) / 225, (44 : ℚ) / 675, (27 : ℚ) / 304], (22600 : ℚ) / 77, ⟨587, 18, (1 : ℚ) / 77⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (9 : ℚ) / 280, (3 : ℚ) / 70, (2 : ℚ) / 35, (27 : ℚ) / 304], (29713 : ℚ) / 102, ⟨582, 18, (31 : ℚ) / 51⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76, (12 : ℚ) / 223, (27 : ℚ) / 304], (28911 : ℚ) / 100, ⟨578, 18, (11 : ℚ) / 50⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190, (12 : ℚ) / 223, (27 : ℚ) / 304], (18947 : ℚ) / 66, ⟨574, 18, (5 : ℚ) / 33⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (167961 : ℚ) / 566, ⟨593, 18, (142 : ℚ) / 283⟩⟩,
  ⟨4, 9, 375, (1400000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (12460 : ℚ) / 41, ⟨607, 18, (33 : ℚ) / 41⟩⟩,
  ⟨4, 9, 625, (7000000 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (9 : ℚ) / 101], (437051 : ℚ) / 1452, ⟨601, 18, (725 : ℚ) / 726⟩⟩,
  ⟨4, 9, 441, (548800 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (11 : ℚ) / 225, (44 : ℚ) / 675], (20131 : ℚ) / 68, ⟨592, 18, (3 : ℚ) / 34⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (9 : ℚ) / 280, (3 : ℚ) / 70, (2 : ℚ) / 35], (42784 : ℚ) / 145, ⟨590, 18, (18 : ℚ) / 145⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76, (12 : ℚ) / 223], (11129 : ℚ) / 38, ⟨585, 18, (14 : ℚ) / 19⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190, (12 : ℚ) / 223], (44725 : ℚ) / 154, ⟨580, 18, (65 : ℚ) / 77⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488, (19 : ℚ) / 538, (12 : ℚ) / 223], (42619 : ℚ) / 148, ⟨575, 18, (69 : ℚ) / 74⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348, (19 : ℚ) / 1011, (76 : ℚ) / 3033, (19 : ℚ) / 538, (12 : ℚ) / 223], (38933 : ℚ) / 136, ⟨572, 18, (37 : ℚ) / 68⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881, (19 : ℚ) / 538, (12 : ℚ) / 223], (37123 : ℚ) / 130, ⟨571, 18, (8 : ℚ) / 65⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (65993 : ℚ) / 224, ⟨589, 18, (25 : ℚ) / 112⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (55761 : ℚ) / 187, ⟨596, 18, (70 : ℚ) / 187⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (12 : ℚ) / 199], (36937 : ℚ) / 126, ⟨586, 18, (19 : ℚ) / 63⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (5 : ℚ) / 149, (20 : ℚ) / 447], (30791 : ℚ) / 105, ⟨586, 18, (52 : ℚ) / 105⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76], (78363 : ℚ) / 268, ⟨584, 18, (107 : ℚ) / 134⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190], (27841 : ℚ) / 96, ⟨580, 18, (1 : ℚ) / 48⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488, (19 : ℚ) / 538], (31631 : ℚ) / 110, ⟨575, 18, (6 : ℚ) / 55⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348, (19 : ℚ) / 1011, (76 : ℚ) / 3033, (19 : ℚ) / 538], (22265 : ℚ) / 78, ⟨570, 18, (35 : ℚ) / 39⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881, (19 : ℚ) / 538], (15439 : ℚ) / 54, ⟨571, 18, (22 : ℚ) / 27⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (17267 : ℚ) / 60, ⟨575, 18, (17 : ℚ) / 30⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (31781 : ℚ) / 110, ⟨577, 18, (46 : ℚ) / 55⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (4 : ℚ) / 93], (41339 : ℚ) / 142, ⟨582, 18, (17 : ℚ) / 71⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (13 : ℚ) / 542, (15 : ℚ) / 469], (28829 : ℚ) / 100, ⟨576, 18, (29 : ℚ) / 50⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 440, (7 : ℚ) / 330, (14 : ℚ) / 495], (20900 : ℚ) / 73, ⟨572, 18, (44 : ℚ) / 73⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488], (35797 : ℚ) / 126, ⟨568, 18, (13 : ℚ) / 63⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348, (19 : ℚ) / 1011, (76 : ℚ) / 3033], (11545 : ℚ) / 41, ⟨563, 18, (7 : ℚ) / 41⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881], (44033 : ℚ) / 156, ⟨564, 18, (41 : ℚ) / 78⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (25973 : ℚ) / 94, ⟨552, 18, (29 : ℚ) / 47⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (13745 : ℚ) / 48, ⟨572, 18, (17 : ℚ) / 24⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (15 : ℚ) / 484], (46423 : ℚ) / 166, ⟨559, 18, (26 : ℚ) / 83⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 404, (7 : ℚ) / 303], (23904 : ℚ) / 85, ⟨562, 18, (38 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 262, (2 : ℚ) / 131, (8 : ℚ) / 393], (5302 : ℚ) / 19, ⟨558, 18, (2 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (1 : ℚ) / 126, (2 : ℚ) / 189, (7 : ℚ) / 496, (7 : ℚ) / 372], (59217 : ℚ) / 214, ⟨553, 18, (46 : ℚ) / 107⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433], (3043 : ℚ) / 11, ⟨553, 18, (3 : ℚ) / 11⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (21721 : ℚ) / 80, ⟨543, 18, (1 : ℚ) / 40⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (10089 : ℚ) / 37, ⟨545, 18, (13 : ℚ) / 37⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (8 : ℚ) / 357], (21767 : ℚ) / 80, ⟨544, 18, (7 : ℚ) / 40⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 241, (4 : ℚ) / 241], (36425 : ℚ) / 132, ⟨551, 18, (59 : ℚ) / 66⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (1 : ℚ) / 123, (4 : ℚ) / 369, (11 : ℚ) / 761], (20507 : ℚ) / 75, ⟨546, 18, (64 : ℚ) / 75⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (9 : ℚ) / 1522, (5 : ℚ) / 634, (10 : ℚ) / 951, (16 : ℚ) / 1141], (3546 : ℚ) / 13, ⟨545, 18, (7 : ℚ) / 13⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (35527 : ℚ) / 138, ⟨514, 18, (61 : ℚ) / 69⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (13671 : ℚ) / 52, ⟨525, 18, (21 : ℚ) / 26⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 311], (34699 : ℚ) / 132, ⟨525, 18, (49 : ℚ) / 66⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (10 : ℚ) / 1141, (7 : ℚ) / 599], (20753 : ℚ) / 79, ⟨525, 18, (31 : ℚ) / 79⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (11 : ℚ) / 1783, (9 : ℚ) / 1094, (6 : ℚ) / 547], (17764 : ℚ) / 67, ⟨530, 18, (18 : ℚ) / 67⟩⟩
]

theorem cells_14_B_baseLcm_i1_ok_p1 :
    (cells_14_B_baseLcm_i1.take 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i1_ok_p2 :
    (cells_14_B_baseLcm_i1.drop 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i1_ok :
    cells_14_B_baseLcm_i1.all (checkCellRow 14 B_scen_14_B_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_B_baseLcm_i1 (checkCellRow 14 B_scen_14_B_baseLcm) cells_14_B_baseLcm_i1_ok_p1 cells_14_B_baseLcm_i1_ok_p2

def prevCells_14_B_baseLcm_i1_s3 : List CellRow := [
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (4 : ℚ) / 1047, (7 : ℚ) / 1374, (5 : ℚ) / 736, (5 : ℚ) / 552, (5 : ℚ) / 414, (10 : ℚ) / 621, (40 : ℚ) / 1863, (29 : ℚ) / 1013, (106 : ℚ) / 2777], (22883 : ℚ) / 74, ⟨618, 18, (17 : ℚ) / 37⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (4 : ℚ) / 1047, (7 : ℚ) / 1374, (5 : ℚ) / 736, (5 : ℚ) / 552, (5 : ℚ) / 414, (10 : ℚ) / 621, (40 : ℚ) / 1863, (29 : ℚ) / 1013, (106 : ℚ) / 2777], (11261 : ℚ) / 36, ⟨625, 18, (11 : ℚ) / 18⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538, (16 : ℚ) / 171], (15711 : ℚ) / 52, ⟨604, 18, (7 : ℚ) / 26⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (10 : ℚ) / 181, (40 : ℚ) / 543], (21348 : ℚ) / 71, ⟨601, 18, (25 : ℚ) / 71⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (33 : ℚ) / 908, (11 : ℚ) / 227, (23 : ℚ) / 333], (36529 : ℚ) / 122, ⟨598, 18, (51 : ℚ) / 61⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (27 : ℚ) / 1079, (36 : ℚ) / 1079, (48 : ℚ) / 1079, (23 : ℚ) / 333], (26849 : ℚ) / 90, ⟨596, 18, (29 : ℚ) / 45⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 1175, (27 : ℚ) / 1133, (36 : ℚ) / 1133, (48 : ℚ) / 1133, (23 : ℚ) / 333], (128347 : ℚ) / 432, ⟨594, 18, (43 : ℚ) / 216⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (25 : ℚ) / 1924, (25 : ℚ) / 1443, (100 : ℚ) / 4329, (169 : ℚ) / 5487, (174 : ℚ) / 4237, (23 : ℚ) / 333], (21293 : ℚ) / 72, ⟨591, 18, (17 : ℚ) / 36⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (167961 : ℚ) / 566, ⟨593, 18, (142 : ℚ) / 283⟩⟩,
  ⟨4, 9, 375, (1400000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (12460 : ℚ) / 41, ⟨607, 18, (33 : ℚ) / 41⟩⟩,
  ⟨4, 9, 625, (7000000 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (7 : ℚ) / 117], (35847 : ℚ) / 118, ⟨607, 18, (34 : ℚ) / 59⟩⟩,
  ⟨4, 9, 441, (548800 : ℚ) / 493, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (33 : ℚ) / 908, (11 : ℚ) / 227], (13809 : ℚ) / 46, ⟨600, 18, (9 : ℚ) / 23⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (27 : ℚ) / 1079, (36 : ℚ) / 1079, (48 : ℚ) / 1079], (38441 : ℚ) / 128, ⟨600, 18, (41 : ℚ) / 64⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 1175, (27 : ℚ) / 1133, (36 : ℚ) / 1133, (48 : ℚ) / 1133], (27517 : ℚ) / 92, ⟨598, 18, (9 : ℚ) / 46⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (25 : ℚ) / 1924, (25 : ℚ) / 1443, (100 : ℚ) / 4329, (169 : ℚ) / 5487, (174 : ℚ) / 4237], (26759 : ℚ) / 90, ⟨594, 18, (29 : ℚ) / 45⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (13 : ℚ) / 1366, (5 : ℚ) / 394, (10 : ℚ) / 591, (16 : ℚ) / 709, (30 : ℚ) / 997, (40 : ℚ) / 997], (59099 : ℚ) / 200, ⟨590, 18, (99 : ℚ) / 100⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (5 : ℚ) / 712, (5 : ℚ) / 534, (10 : ℚ) / 801, (27 : ℚ) / 1622, (18 : ℚ) / 811, (24 : ℚ) / 811, (32 : ℚ) / 811], (31229 : ℚ) / 106, ⟨589, 18, (12 : ℚ) / 53⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 191, (4 : ℚ) / 573, (7 : ℚ) / 752, (7 : ℚ) / 564, (7 : ℚ) / 423, (19 : ℚ) / 861, (70 : ℚ) / 2379, (139 : ℚ) / 3543], (12632 : ℚ) / 43, ⟨587, 18, (23 : ℚ) / 43⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (65993 : ℚ) / 224, ⟨589, 18, (25 : ℚ) / 112⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (55761 : ℚ) / 187, ⟨596, 18, (70 : ℚ) / 187⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (12 : ℚ) / 199], (36937 : ℚ) / 126, ⟨586, 18, (19 : ℚ) / 63⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (5 : ℚ) / 149, (20 : ℚ) / 447], (30791 : ℚ) / 105, ⟨586, 18, (52 : ℚ) / 105⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76], (78363 : ℚ) / 268, ⟨584, 18, (107 : ℚ) / 134⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190], (27841 : ℚ) / 96, ⟨580, 18, (1 : ℚ) / 48⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488, (19 : ℚ) / 538], (31631 : ℚ) / 110, ⟨575, 18, (6 : ℚ) / 55⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (10 : ℚ) / 529, (40 : ℚ) / 1587, (19 : ℚ) / 538], (16298 : ℚ) / 57, ⟨571, 18, (49 : ℚ) / 57⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881, (19 : ℚ) / 538], (15439 : ℚ) / 54, ⟨571, 18, (22 : ℚ) / 27⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (17267 : ℚ) / 60, ⟨575, 18, (17 : ℚ) / 30⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (31781 : ℚ) / 110, ⟨577, 18, (46 : ℚ) / 55⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (4 : ℚ) / 93], (41339 : ℚ) / 142, ⟨582, 18, (17 : ℚ) / 71⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (13 : ℚ) / 542, (15 : ℚ) / 469], (28829 : ℚ) / 100, ⟨576, 18, (29 : ℚ) / 50⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 440, (7 : ℚ) / 330, (14 : ℚ) / 495], (20900 : ℚ) / 73, ⟨572, 18, (44 : ℚ) / 73⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488], (35797 : ℚ) / 126, ⟨568, 18, (13 : ℚ) / 63⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (10 : ℚ) / 529, (40 : ℚ) / 1587], (63747 : ℚ) / 226, ⟨564, 18, (15 : ℚ) / 113⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881], (44033 : ℚ) / 156, ⟨564, 18, (41 : ℚ) / 78⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (25973 : ℚ) / 94, ⟨552, 18, (29 : ℚ) / 47⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (13745 : ℚ) / 48, ⟨572, 18, (17 : ℚ) / 24⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (15 : ℚ) / 484], (46423 : ℚ) / 166, ⟨559, 18, (26 : ℚ) / 83⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 404, (7 : ℚ) / 303], (23904 : ℚ) / 85, ⟨562, 18, (38 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 262, (2 : ℚ) / 131, (8 : ℚ) / 393], (5302 : ℚ) / 19, ⟨558, 18, (2 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (6 : ℚ) / 749, (8 : ℚ) / 749, (32 : ℚ) / 2247, (95 : ℚ) / 5003], (17183 : ℚ) / 62, ⟨554, 18, (9 : ℚ) / 31⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433], (3043 : ℚ) / 11, ⟨553, 18, (3 : ℚ) / 11⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (21721 : ℚ) / 80, ⟨543, 18, (1 : ℚ) / 40⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (10089 : ℚ) / 37, ⟨545, 18, (13 : ℚ) / 37⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (8 : ℚ) / 357], (21767 : ℚ) / 80, ⟨544, 18, (7 : ℚ) / 40⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 241, (4 : ℚ) / 241], (36425 : ℚ) / 132, ⟨551, 18, (59 : ℚ) / 66⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273], (17525 : ℚ) / 64, ⟨547, 18, (21 : ℚ) / 32⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (9 : ℚ) / 1522, (5 : ℚ) / 634, (10 : ℚ) / 951, (16 : ℚ) / 1141], (3546 : ℚ) / 13, ⟨545, 18, (7 : ℚ) / 13⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (35527 : ℚ) / 138, ⟨514, 18, (61 : ℚ) / 69⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (13671 : ℚ) / 52, ⟨525, 18, (21 : ℚ) / 26⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 311], (34699 : ℚ) / 132, ⟨525, 18, (49 : ℚ) / 66⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (7 : ℚ) / 781, (3 : ℚ) / 251], (34199 : ℚ) / 130, ⟨526, 18, (9 : ℚ) / 65⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (11 : ℚ) / 1783, (9 : ℚ) / 1094, (6 : ℚ) / 547], (17764 : ℚ) / 67, ⟨530, 18, (18 : ℚ) / 67⟩⟩
]

theorem prevCells_14_B_baseLcm_i1_s3_ok_p1 :
    (prevCells_14_B_baseLcm_i1_s3.take 26).all (checkCellRow 14 ((11261 : ℚ) / 36)) = true := by
  decide +kernel

theorem prevCells_14_B_baseLcm_i1_s3_ok_p2 :
    (prevCells_14_B_baseLcm_i1_s3.drop 26).all (checkCellRow 14 ((11261 : ℚ) / 36)) = true := by
  decide +kernel

theorem prevCells_14_B_baseLcm_i1_s3_ok :
    prevCells_14_B_baseLcm_i1_s3.all (checkCellRow 14 ((11261 : ℚ) / 36)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_B_baseLcm_i1_s3 (checkCellRow 14 ((11261 : ℚ) / 36)) prevCells_14_B_baseLcm_i1_s3_ok_p1 prevCells_14_B_baseLcm_i1_s3_ok_p2

def lam_14_B_baseLcm_i1_s3 : List (ℕ × ℚ) := [(3, (13092366886987380621881 : ℚ)), (4, (2222841447388323431150 : ℚ)), (5, (654181962521346734694 : ℚ)), (6, (184179516205229344800 : ℚ)), (7, (71295296595572649600 : ℚ)), (8, (12189682607041309860 : ℚ)), (9, (1947975593823593095 : ℚ))]

theorem lam_14_B_baseLcm_i1_s3_ok_p1_p1 :
    ((prevCells_14_B_baseLcm_i1_s3.take 26).take 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s3_ok_p1_p2 :
    ((prevCells_14_B_baseLcm_i1_s3.take 26).drop 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s3_ok_p1 :
    (prevCells_14_B_baseLcm_i1_s3.take 26).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_B_baseLcm_i1_s3.take 26) (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) lam_14_B_baseLcm_i1_s3_ok_p1_p1 lam_14_B_baseLcm_i1_s3_ok_p1_p2

theorem lam_14_B_baseLcm_i1_s3_ok_p2_p1 :
    ((prevCells_14_B_baseLcm_i1_s3.drop 26).take 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s3_ok_p2_p2 :
    ((prevCells_14_B_baseLcm_i1_s3.drop 26).drop 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s3_ok_p2 :
    (prevCells_14_B_baseLcm_i1_s3.drop 26).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_B_baseLcm_i1_s3.drop 26) (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) lam_14_B_baseLcm_i1_s3_ok_p2_p1 lam_14_B_baseLcm_i1_s3_ok_p2_p2

theorem lam_14_B_baseLcm_i1_s3_ok :
    prevCells_14_B_baseLcm_i1_s3.all (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_B_baseLcm_i1_s3 (checkCellLambdaRow lam_14_B_baseLcm_i1_s3) lam_14_B_baseLcm_i1_s3_ok_p1 lam_14_B_baseLcm_i1_s3_ok_p2

def dmaxW_14_B_baseLcm_i1_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 432, 6, (7396 : ℚ) / 1334025, (1 : ℚ), ⟨610, 18, (16 : ℚ) / 31⟩⟩,
  ⟨2, 12, 432, 2, (7396 : ℚ) / 1334025, (1 : ℚ), ⟨575, 18, (231 : ℚ) / 289⟩⟩
]

theorem dmaxW_14_B_baseLcm_i1_s3_ok :
    dmaxW_14_B_baseLcm_i1_s3.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_B_baseLcm lam_14_B_baseLcm_i1_s3) = true := by
  decide +kernel

def B_prior_14_B_baseLcm_i1_s3 : ℚ := (11261 : ℚ) / 36

def pdW_14_B_baseLcm_i1_s3 : List PddWitness := [
  ⟨2, 8, 432, (4 : ℚ), ⟨618, 18, (13 : ℚ) / 29⟩, 313, 1, 19, 100⟩,
  ⟨2, 9, 432, (3 : ℚ), ⟨608, 18, (47 : ℚ) / 55⟩, 313, 1, 19, 100⟩,
  ⟨2, 10, 432, (3 : ℚ), ⟨603, 18, (46 : ℚ) / 61⟩, 313, 1, 19, 100⟩,
  ⟨10, 2, 172, (1423 : ℚ), ⟨618, 18, (6 : ℚ) / 49⟩, 313, 1, 19, 100⟩,
  ⟨10, 3, 172, (5866 : ℚ), ⟨611, 18, (67 : ℚ) / 81⟩, 313, 1, 19, 100⟩,
  ⟨10, 4, 172, (15299 : ℚ), ⟨607, 18, (9 : ℚ) / 46⟩, 313, 1, 19, 100⟩,
  ⟨11, 2, 114, (1344 : ℚ), ⟨618, 18, (27 : ℚ) / 109⟩, 313, 1, 19, 100⟩,
  ⟨11, 3, 114, (5371 : ℚ), ⟨611, 18, (34 : ℚ) / 41⟩, 313, 1, 19, 100⟩,
  ⟨12, 2, 38, (1315 : ℚ), ⟨618, 18, (16 : ℚ) / 53⟩, 313, 1, 19, 100⟩
]

theorem pdW_14_B_baseLcm_i1_s3_ok :
    pdW_14_B_baseLcm_i1_s3.all (checkPddWitnessRowQ 128 14 B_prior_14_B_baseLcm_i1_s3 StagedCellsLow.sharpM_14 lam_14_B_baseLcm_i1_s3 NQ_14_B_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_B_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 27, (39200 : ℚ) / 1601, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (7 : ℚ) / 207, (10 : ℚ) / 193], (18745 : ℚ) / 62, ⟨604, 18, (21 : ℚ) / 31⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (7 : ℚ) / 207, (10 : ℚ) / 193], (25085 : ℚ) / 82, ⟨611, 18, (34 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (40804 : ℚ) / 164025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (7 : ℚ) / 207, (47 : ℚ) / 341], (31701 : ℚ) / 106, ⟨598, 18, (7 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (925444 : ℚ) / 5688225, (40804 : ℚ) / 164025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (22 : ℚ) / 299, (26 : ℚ) / 265], (84065 : ℚ) / 284, ⟨592, 18, (1 : ℚ) / 142⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225, (40804 : ℚ) / 164025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (8 : ℚ) / 171, (32 : ℚ) / 513, (21 : ℚ) / 244], (47509 : ℚ) / 162, ⟨586, 18, (43 : ℚ) / 81⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225, (40804 : ℚ) / 164025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (11 : ℚ) / 359, (17 : ℚ) / 416, (17 : ℚ) / 312, (21 : ℚ) / 244], (16003 : ℚ) / 55, ⟨581, 18, (51 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225, (40804 : ℚ) / 164025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (7 : ℚ) / 333, (3 : ℚ) / 107, (4 : ℚ) / 107, (10 : ℚ) / 193, (21 : ℚ) / 244], (22237 : ℚ) / 77, ⟨577, 18, (45 : ℚ) / 77⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 4803, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225, (40804 : ℚ) / 164025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 683, (9 : ℚ) / 461, (12 : ℚ) / 461, (16 : ℚ) / 461, (10 : ℚ) / 193, (21 : ℚ) / 244], (21765 : ℚ) / 76, ⟨572, 18, (29 : ℚ) / 38⟩⟩,
  ⟨4, 9, 135, (10584000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (7 : ℚ) / 207], (63715 : ℚ) / 214, ⟨595, 18, (50 : ℚ) / 107⟩⟩,
  ⟨4, 9, 375, (29400000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (7 : ℚ) / 207], (45123 : ℚ) / 148, ⟨609, 18, (57 : ℚ) / 74⟩⟩,
  ⟨4, 9, 625, (49000000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (22 : ℚ) / 257], (22345 : ℚ) / 74, ⟨603, 18, (34 : ℚ) / 37⟩⟩,
  ⟨4, 9, 441, (34574400 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (8 : ℚ) / 171, (32 : ℚ) / 513], (3860 : ℚ) / 13, ⟨593, 18, (11 : ℚ) / 13⟩⟩,
  ⟨4, 9, 525, (41160000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (11 : ℚ) / 359, (17 : ℚ) / 416, (17 : ℚ) / 312], (35501 : ℚ) / 120, ⟨591, 18, (41 : ℚ) / 60⟩⟩,
  ⟨4, 9, 525, (41160000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (7 : ℚ) / 333, (3 : ℚ) / 107, (4 : ℚ) / 107, (10 : ℚ) / 193], (27605 : ℚ) / 94, ⟨587, 18, (16 : ℚ) / 47⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 683, (9 : ℚ) / 461, (12 : ℚ) / 461, (16 : ℚ) / 461, (10 : ℚ) / 193], (13379 : ℚ) / 46, ⟨581, 18, (16 : ℚ) / 23⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (24 : ℚ) / 977, (7 : ℚ) / 207, (10 : ℚ) / 193], (13548 : ℚ) / 47, ⟨576, 18, (24 : ℚ) / 47⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (2 : ℚ) / 85, (7 : ℚ) / 207, (10 : ℚ) / 193], (60821 : ℚ) / 212, ⟨573, 18, (83 : ℚ) / 106⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923, (2 : ℚ) / 85, (7 : ℚ) / 207, (10 : ℚ) / 193], (19479 : ℚ) / 68, ⟨572, 18, (31 : ℚ) / 34⟩⟩,
  ⟨5, 8, 1875, (29400000 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85], (50991 : ℚ) / 172, ⟨592, 18, (79 : ℚ) / 86⟩⟩,
  ⟨5, 8, 3125, (49000000 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85], (17102 : ℚ) / 57, ⟨600, 18, (4 : ℚ) / 57⟩⟩,
  ⟨5, 8, 3675, (57624000 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (9 : ℚ) / 157], (18581 : ℚ) / 63, ⟨589, 18, (55 : ℚ) / 63⟩⟩,
  ⟨5, 8, 5145, (80673600 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (13 : ℚ) / 409, (27 : ℚ) / 637], (18877 : ℚ) / 64, ⟨589, 18, (29 : ℚ) / 32⟩⟩,
  ⟨5, 8, 6075, (95256000 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (7 : ℚ) / 333, (3 : ℚ) / 107, (4 : ℚ) / 107], (47645 : ℚ) / 162, ⟨588, 18, (17 : ℚ) / 81⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 443, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 683, (9 : ℚ) / 461, (12 : ℚ) / 461, (16 : ℚ) / 461], (14567 : ℚ) / 50, ⟨582, 18, (17 : ℚ) / 25⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 443, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (24 : ℚ) / 977, (7 : ℚ) / 207], (56017 : ℚ) / 194, ⟨577, 18, (48 : ℚ) / 97⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (2 : ℚ) / 85, (7 : ℚ) / 207], (30419 : ℚ) / 106, ⟨573, 18, (50 : ℚ) / 53⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923, (2 : ℚ) / 85, (7 : ℚ) / 207], (51787 : ℚ) / 180, ⟨575, 18, (37 : ℚ) / 90⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416], (23229 : ℚ) / 80, ⟨580, 18, (29 : ℚ) / 40⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416], (54510 : ℚ) / 187, ⟨582, 18, (186 : ℚ) / 187⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (9 : ℚ) / 223], (14683 : ℚ) / 50, ⟨587, 18, (8 : ℚ) / 25⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (3 : ℚ) / 133, (4 : ℚ) / 133], (35485 : ℚ) / 122, ⟨581, 18, (44 : ℚ) / 61⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (7 : ℚ) / 471, (28 : ℚ) / 1413, (112 : ℚ) / 4239], (16447 : ℚ) / 57, ⟨577, 18, (5 : ℚ) / 57⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (24 : ℚ) / 977], (16310 : ℚ) / 57, ⟨572, 18, (16 : ℚ) / 57⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (2 : ℚ) / 85], (42025 : ℚ) / 148, ⟨567, 18, (67 : ℚ) / 74⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923, (2 : ℚ) / 85], (21083 : ℚ) / 74, ⟨569, 18, (30 : ℚ) / 37⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163], (17261 : ℚ) / 62, ⟨556, 18, (25 : ℚ) / 31⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163], (22499 : ℚ) / 78, ⟨576, 18, (35 : ℚ) / 39⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (8 : ℚ) / 275], (40017 : ℚ) / 142, ⟨563, 18, (44 : ℚ) / 71⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (7 : ℚ) / 435, (5 : ℚ) / 233], (36233 : ℚ) / 128, ⟨566, 18, (9 : ℚ) / 64⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (4 : ℚ) / 377, (3 : ℚ) / 212, (1 : ℚ) / 53], (95443 : ℚ) / 340, ⟨561, 18, (73 : ℚ) / 170⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57], (19786 : ℚ) / 71, ⟨557, 18, (25 : ℚ) / 71⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923], (38483 : ℚ) / 138, ⟨557, 18, (50 : ℚ) / 69⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299], (50273 : ℚ) / 184, ⟨546, 18, (41 : ℚ) / 92⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299], (19207 : ℚ) / 70, ⟨548, 18, (27 : ℚ) / 35⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (4 : ℚ) / 193], (36095 : ℚ) / 132, ⟨546, 18, (59 : ℚ) / 66⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (13 : ℚ) / 1132, (7 : ℚ) / 457], (27991 : ℚ) / 101, ⟨554, 18, (28 : ℚ) / 101⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (14 : ℚ) / 1849, (19 : ℚ) / 1882, (7 : ℚ) / 520], (10447 : ℚ) / 38, ⟨549, 18, (16 : ℚ) / 19⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (4 : ℚ) / 719, (16 : ℚ) / 2157, (64 : ℚ) / 6471, (125 : ℚ) / 9479], (17567 : ℚ) / 64, ⟨548, 18, (31 : ℚ) / 32⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (13171 : ℚ) / 51, ⟨516, 18, (26 : ℚ) / 51⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (15823 : ℚ) / 60, ⟨527, 18, (13 : ℚ) / 30⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 344], (58265 : ℚ) / 221, ⟨527, 18, (63 : ℚ) / 221⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (3 : ℚ) / 371, (4 : ℚ) / 371], (55403 : ℚ) / 210, ⟨527, 18, (68 : ℚ) / 105⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (6 : ℚ) / 1037, (8 : ℚ) / 1037, (14 : ℚ) / 1361], (31445 : ℚ) / 118, ⟨532, 18, (57 : ℚ) / 59⟩⟩
]

theorem cells_14_B_baseLcm_i2_ok_p1 :
    (cells_14_B_baseLcm_i2.take 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i2_ok_p2 :
    (cells_14_B_baseLcm_i2.drop 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i2_ok :
    cells_14_B_baseLcm_i2.all (checkCellRow 14 B_scen_14_B_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_B_baseLcm_i2 (checkCellRow 14 B_scen_14_B_baseLcm) cells_14_B_baseLcm_i2_ok_p1 cells_14_B_baseLcm_i2_ok_p2

def cells_14_B_baseLcm_i3 : List CellRow := [
  ⟨3, 10, 27, (60480 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (5 : ℚ) / 169, (20 : ℚ) / 507], (39277 : ℚ) / 130, ⟨604, 18, (17 : ℚ) / 65⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (5 : ℚ) / 169, (20 : ℚ) / 507], (28125 : ℚ) / 92, ⟨611, 18, (19 : ℚ) / 46⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (11 : ℚ) / 349, (13 : ℚ) / 122], (3878 : ℚ) / 13, ⟨596, 18, (8 : ℚ) / 13⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (10 : ℚ) / 169, (40 : ℚ) / 507], (113665 : ℚ) / 384, ⟨592, 18, (1 : ℚ) / 192⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (19 : ℚ) / 489, (43 : ℚ) / 830, (86 : ℚ) / 1245], (42889 : ℚ) / 146, ⟨587, 18, (38 : ℚ) / 73⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (10 : ℚ) / 2029, (23 : ℚ) / 3500, (23 : ℚ) / 2625, (87 : ℚ) / 7447, (10 : ℚ) / 387, (40 : ℚ) / 1161, (30 : ℚ) / 653, (23 : ℚ) / 333], (28605 : ℚ) / 98, ⟨583, 18, (38 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791, (6 : ℚ) / 331, (8 : ℚ) / 331, (32 : ℚ) / 993, (11 : ℚ) / 256, (23 : ℚ) / 333], (31879 : ℚ) / 110, ⟨579, 18, (34 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427, (5 : ℚ) / 383, (9 : ℚ) / 517, (12 : ℚ) / 517, (16 : ℚ) / 517, (30 : ℚ) / 727, (23 : ℚ) / 333], (17545 : ℚ) / 61, ⟨575, 18, (15 : ℚ) / 61⟩⟩,
  ⟨4, 9, 135, (5292000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (11 : ℚ) / 349], (6789 : ℚ) / 23, ⟨590, 18, (8 : ℚ) / 23⟩⟩,
  ⟨4, 9, 375, (14700000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (11 : ℚ) / 349], (38093 : ℚ) / 126, ⟨604, 18, (41 : ℚ) / 63⟩⟩,
  ⟨4, 9, 625, (24500000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185, (31 : ℚ) / 449], (34247 : ℚ) / 114, ⟨600, 18, (47 : ℚ) / 57⟩⟩,
  ⟨4, 9, 441, (17287200 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (19 : ℚ) / 489, (43 : ℚ) / 830], (41423 : ℚ) / 140, ⟨591, 18, (53 : ℚ) / 70⟩⟩,
  ⟨4, 9, 525, (20580000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (10 : ℚ) / 2029, (23 : ℚ) / 3500, (23 : ℚ) / 2625, (87 : ℚ) / 7447, (10 : ℚ) / 387, (40 : ℚ) / 1161, (30 : ℚ) / 653], (48417 : ℚ) / 164, ⟨590, 18, (37 : ℚ) / 82⟩⟩,
  ⟨4, 9, 525, (20580000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791, (6 : ℚ) / 331, (8 : ℚ) / 331, (32 : ℚ) / 993, (11 : ℚ) / 256], (9967 : ℚ) / 34, ⟨586, 18, (5 : ℚ) / 17⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427, (5 : ℚ) / 383, (9 : ℚ) / 517, (12 : ℚ) / 517, (16 : ℚ) / 517, (30 : ℚ) / 727], (14818 : ℚ) / 51, ⟨581, 18, (5 : ℚ) / 51⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 643, (1 : ℚ) / 105, (4 : ℚ) / 315, (16 : ℚ) / 945, (27 : ℚ) / 1196, (9 : ℚ) / 299, (12 : ℚ) / 299], (26517 : ℚ) / 92, ⟨576, 18, (21 : ℚ) / 46⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (14 : ℚ) / 1973, (23 : ℚ) / 2431, (37 : ℚ) / 2933, (42 : ℚ) / 2497, (56 : ℚ) / 2497, (224 : ℚ) / 7491, (221 : ℚ) / 5543], (21079 : ℚ) / 73, ⟨577, 18, (37 : ℚ) / 73⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (5 : ℚ) / 169, (20 : ℚ) / 507], (33731 : ℚ) / 118, ⟨571, 18, (42 : ℚ) / 59⟩⟩,
  ⟨5, 8, 1875, (29400000 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185], (15889 : ℚ) / 54, ⟨588, 18, (13 : ℚ) / 27⟩⟩,
  ⟨5, 8, 3125, (49000000 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (4 : ℚ) / 185], (47055 : ℚ) / 158, ⟨595, 18, (50 : ℚ) / 79⟩⟩,
  ⟨5, 8, 3675, (57624000 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899, (11 : ℚ) / 207], (19608 : ℚ) / 67, ⟨585, 18, (21 : ℚ) / 67⟩⟩,
  ⟨5, 8, 5145, (80673600 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (10 : ℚ) / 2029, (23 : ℚ) / 3500, (23 : ℚ) / 2625, (87 : ℚ) / 7447, (21 : ℚ) / 713, (28 : ℚ) / 713], (29851 : ℚ) / 102, ⟨585, 18, (16 : ℚ) / 51⟩⟩,
  ⟨5, 8, 6075, (95256000 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791, (5 : ℚ) / 257, (11 : ℚ) / 424, (11 : ℚ) / 318], (34411 : ℚ) / 118, ⟨583, 18, (14 : ℚ) / 59⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 893, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427, (8 : ℚ) / 587, (32 : ℚ) / 1761, (11 : ℚ) / 454, (17 : ℚ) / 526], (26595 : ℚ) / 92, ⟨578, 18, (7 : ℚ) / 46⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 893, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 643, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (11 : ℚ) / 349], (43611 : ℚ) / 152, ⟨573, 18, (63 : ℚ) / 76⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 893, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353, (11 : ℚ) / 349], (37036 : ℚ) / 129, ⟨574, 18, (26 : ℚ) / 129⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (11 : ℚ) / 349], (32557 : ℚ) / 114, ⟨571, 18, (10 : ℚ) / 57⟩⟩,
  ⟨6, 7, 21875, (1715000000 : ℚ) / 24567, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899], (22577 : ℚ) / 78, ⟨578, 18, (35 : ℚ) / 39⟩⟩,
  ⟨6, 7, 25725, (672280000 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 203, (4 : ℚ) / 609, (6 : ℚ) / 685, (8 : ℚ) / 685, (14 : ℚ) / 899], (71193 : ℚ) / 245, ⟨581, 18, (41 : ℚ) / 245⟩⟩,
  ⟨6, 7, 84035, (6588344000 : ℚ) / 24567, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (10 : ℚ) / 2029, (23 : ℚ) / 3500, (23 : ℚ) / 2625, (87 : ℚ) / 7447, (9 : ℚ) / 242], (48599 : ℚ) / 166, ⟨585, 18, (44 : ℚ) / 83⟩⟩,
  ⟨6, 7, 77175, (2016840000 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791, (7 : ℚ) / 337, (10 : ℚ) / 361], (35355 : ℚ) / 122, ⟨579, 18, (36 : ℚ) / 61⟩⟩,
  ⟨6, 7, 76545, (2000376000 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (15823 : ℚ) / 55, ⟨575, 18, (21 : ℚ) / 55⟩⟩,
  ⟨6, 7, 77175, (2016840000 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 643, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (40571 : ℚ) / 142, ⟨571, 18, (30 : ℚ) / 71⟩⟩,
  ⟨6, 7, 81081, (2118916800 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353], (9992 : ℚ) / 35, ⟨570, 18, (34 : ℚ) / 35⟩⟩,
  ⟨6, 7, 98865, (2583672000 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729], (13357 : ℚ) / 47, ⟨568, 18, (18 : ℚ) / 47⟩⟩,
  ⟨7, 6, 180075, (672280000 : ℚ) / 587, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (10 : ℚ) / 2029, (23 : ℚ) / 3500, (23 : ℚ) / 2625, (87 : ℚ) / 7447], (17073 : ℚ) / 61, ⟨559, 18, (47 : ℚ) / 61⟩⟩,
  ⟨7, 6, 756315, (2823576000 : ℚ) / 587, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (10 : ℚ) / 2029, (23 : ℚ) / 3500, (23 : ℚ) / 2625, (87 : ℚ) / 7447], (37691 : ℚ) / 130, ⟨579, 18, (56 : ℚ) / 65⟩⟩,
  ⟨7, 6, 694575, (2593080000 : ℚ) / 587, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791, (17 : ℚ) / 633], (104181 : ℚ) / 368, ⟨566, 18, (37 : ℚ) / 184⟩⟩,
  ⟨7, 6, 1188495, (4437048000 : ℚ) / 587, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427, (4 : ℚ) / 265, (16 : ℚ) / 795], (38129 : ℚ) / 134, ⟨569, 18, (6 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1188495, (4437048000 : ℚ) / 587, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 643, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (17236 : ℚ) / 61, ⟨565, 18, (7 : ℚ) / 61⟩⟩,
  ⟨7, 6, 1240029, (4629441600 : ℚ) / 587, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 682, (10 : ℚ) / 1023, (29 : ℚ) / 2225, (116 : ℚ) / 6675], (63229 : ℚ) / 224, ⟨564, 18, (61 : ℚ) / 112⟩⟩,
  ⟨7, 6, 1355211, (5059454400 : ℚ) / 587, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (5 : ℚ) / 954, (10 : ℚ) / 1431, (13 : ℚ) / 1395, (23 : ℚ) / 1851, (53 : ℚ) / 3199], (22431 : ℚ) / 80, ⟨560, 18, (31 : ℚ) / 40⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791], (18359 : ℚ) / 67, ⟨548, 18, (2 : ℚ) / 67⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (1 : ℚ) / 199, (4 : ℚ) / 597, (16 : ℚ) / 1791], (32471 : ℚ) / 118, ⟨550, 18, (21 : ℚ) / 59⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427, (10 : ℚ) / 509], (34033 : ℚ) / 124, ⟨548, 18, (57 : ℚ) / 62⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 643, (4 : ℚ) / 363, (16 : ℚ) / 1089], (24505 : ℚ) / 88, ⟨556, 18, (41 : ℚ) / 44⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 515, (9 : ℚ) / 869, (5 : ℚ) / 362], (33889 : ℚ) / 122, ⟨555, 18, (34 : ℚ) / 61⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (5 : ℚ) / 927, (20 : ℚ) / 2781, (7 : ℚ) / 730, (5 : ℚ) / 391], (17347 : ℚ) / 63, ⟨550, 18, (44 : ℚ) / 63⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427], (31585 : ℚ) / 122, ⟨517, 18, (48 : ℚ) / 61⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (5 : ℚ) / 949, (3 : ℚ) / 427], (20091 : ℚ) / 76, ⟨528, 18, (27 : ℚ) / 38⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (4 : ℚ) / 643, (7 : ℚ) / 485], (34377 : ℚ) / 130, ⟨528, 18, (57 : ℚ) / 65⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1435204 : ℚ) / 392634225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (2 : ℚ) / 661, (18 : ℚ) / 2033, (24 : ℚ) / 2033], (36169 : ℚ) / 136, ⟨531, 18, (61 : ℚ) / 68⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (5 : ℚ) / 868, (5 : ℚ) / 651, (11 : ℚ) / 1074], (28257 : ℚ) / 106, ⟨533, 18, (8 : ℚ) / 53⟩⟩
]

theorem cells_14_B_baseLcm_i3_ok_p1 :
    (cells_14_B_baseLcm_i3.take 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i3_ok_p2 :
    (cells_14_B_baseLcm_i3.drop 26).all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  decide +kernel

theorem cells_14_B_baseLcm_i3_ok :
    cells_14_B_baseLcm_i3.all (checkCellRow 14 B_scen_14_B_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_B_baseLcm_i3 (checkCellRow 14 B_scen_14_B_baseLcm) cells_14_B_baseLcm_i3_ok_p1 cells_14_B_baseLcm_i3_ok_p2

def tables_14_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (31 : ℚ) / 16, cells_14_B_baseLcm_i0⟩,
  ⟨(31 : ℚ) / 16, (41 : ℚ) / 16, cells_14_B_baseLcm_i1⟩,
  ⟨(41 : ℚ) / 16, (59 : ℚ) / 16, cells_14_B_baseLcm_i2⟩,
  ⟨(59 : ℚ) / 16, (7 : ℚ), cells_14_B_baseLcm_i3⟩
]

theorem tables_14_B_baseLcm_cover :
    checkWCover 14 (tables_14_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_B_baseLcm_all_ok :
    ∀ t ∈ tables_14_B_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  intro t ht
  simp only [tables_14_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_14_B_baseLcm_i0_ok
  · exact cells_14_B_baseLcm_i1_ok
  · exact cells_14_B_baseLcm_i2_ok
  · exact cells_14_B_baseLcm_i3_ok

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_15`
(`D = 360360`, `B_scen = 306.0069`, `B_target = 306.0353`,
`61` primes in `[17..331]`). -/
theorem lonelyRunnerPosInt_W_14_B_baseLcm_p_gt_15 {S₁ : ℕ}
    (hD : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_14_B_baseLcm_p_gt_15.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_14 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_14 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_14 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_14_B_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_14 : ℝ) →
      (∀ q ∈ primes_14_B_baseLcm_p_gt_15.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_14_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_14 tables_14_B_baseLcm
    StagedCellsLow.B_allok_14 B_target_14_B_baseLcm B_scen_14_B_baseLcm 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15
    307 1 96 100 modulus_14_B_baseLcm_p_gt_15 primes_14_B_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `B/baseLcm/B211`
(`D = 360360`, `B_scen = 306.0069`, `B_target = 306.0353`,
`51` primes in `[211..509]`). -/
theorem lonelyRunnerPosInt_W_14_B_baseLcm_B211 {S₁ : ℕ}
    (hD : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
    (hq : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_14_B_baseLcm_B211.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_14 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 14 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_14 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_14 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_14_B_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_14 : ℝ) →
      (∀ q ∈ primes_14_B_baseLcm_B211.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_14_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_14 tables_14_B_baseLcm
    StagedCellsLow.B_allok_14 B_target_14_B_baseLcm B_scen_14_B_baseLcm 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211
    307 1 96 100 modulus_14_B_baseLcm_B211 primes_14_B_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_B_baseLcm

end LonelyRunner.StagedCellsWLow
