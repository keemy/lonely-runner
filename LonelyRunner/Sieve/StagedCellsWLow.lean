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

/-! ### `n = 6` (`k = 7`) Track `P` / `baseLcm` (`D = 420`, `B_scen = 32.7021`, `B_target = 33.3673`, `1` intervals) -/

section Track_6_P_baseLcm

def B_scen_6_P_baseLcm : ℚ := (1537 : ℚ) / 47
def B_target_6_P_baseLcm : ℚ := (333673 : ℚ) / 10000
theorem B_scen_le_target_6_P_baseLcm : B_scen_6_P_baseLcm ≤ B_target_6_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_7` (`9` primes, `[11..47]`). -/
def primes_6_P_baseLcm_p_gt_7 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 41, 47
]
def NQ_6_P_baseLcm_p_gt_7 : ℕ := 1840381259431
def modulus_6_P_baseLcm_p_gt_7 : ℕ := 772960128961020

theorem primes_6_P_baseLcm_p_gt_7_prod_eq : (primes_6_P_baseLcm_p_gt_7.prod : ℕ) = NQ_6_P_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_P_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 34 1 63 100 modulus_6_P_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_p_gt_7 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 34 1 63 100 modulus_6_P_baseLcm_p_gt_7
    primes_6_P_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B43` (`7` primes, `[43..83]`). -/
def primes_6_P_baseLcm_B43 : List ℕ := [
  43, 47, 53, 59, 61, 67, 83
]
def NQ_6_P_baseLcm_B43 : ℕ := 2143763759407
def modulus_6_P_baseLcm_B43 : ℕ := 900380778950940

theorem primes_6_P_baseLcm_B43_prod_eq : (primes_6_P_baseLcm_B43.prod : ℕ) = NQ_6_P_baseLcm_B43 := by decide +kernel

theorem primes_6_P_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 34 1 63 100 modulus_6_P_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_B43 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 34 1 63 100 modulus_6_P_baseLcm_B43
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
(`D = 420`, `B_scen = 32.7021`, `B_target = 33.3673`,
`9` primes in `[11..47]`). -/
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
    34 1 63 100 modulus_6_P_baseLcm_p_gt_7 primes_6_P_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `P/baseLcm/B43`
(`D = 420`, `B_scen = 32.7021`, `B_target = 33.3673`,
`7` primes in `[43..83]`). -/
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
    34 1 63 100 modulus_6_P_baseLcm_B43 primes_6_P_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_6_P_baseLcm

/-! ### `n = 6` (`k = 7`) Track `B` / `baseLcm` (`D = 420`, `B_scen = 29.0632`, `B_target = 29.2864`, `1` intervals) -/

section Track_6_B_baseLcm

def B_scen_6_B_baseLcm : ℚ := (2761 : ℚ) / 95
def B_target_6_B_baseLcm : ℚ := (18304 : ℚ) / 625
theorem B_scen_le_target_6_B_baseLcm : B_scen_6_B_baseLcm ≤ B_target_6_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_7` (`8` primes, `[11..41]`). -/
def primes_6_B_baseLcm_p_gt_7 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 41
]
def NQ_6_B_baseLcm_p_gt_7 : ℕ := 39157048073
def modulus_6_B_baseLcm_p_gt_7 : ℕ := 16445960190660

theorem primes_6_B_baseLcm_p_gt_7_prod_eq : (primes_6_B_baseLcm_p_gt_7.prod : ℕ) = NQ_6_B_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_B_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7 30 1 71 100 modulus_6_B_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_B_baseLcm_p_gt_7 :
    (B_target_6_B_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_B_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7 30 1 71 100 modulus_6_B_baseLcm_p_gt_7
    primes_6_B_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B43` (`6` primes, `[43..67]`). -/
def primes_6_B_baseLcm_B43 : List ℕ := [
  43, 47, 53, 59, 61, 67
]
def NQ_6_B_baseLcm_B43 : ℕ := 25828479029
def modulus_6_B_baseLcm_B43 : ℕ := 10847961192180

theorem primes_6_B_baseLcm_B43_prod_eq : (primes_6_B_baseLcm_B43.prod : ℕ) = NQ_6_B_baseLcm_B43 := by decide +kernel

theorem primes_6_B_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43 30 1 71 100 modulus_6_B_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_B_baseLcm_B43 :
    (B_target_6_B_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_B_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43 30 1 71 100 modulus_6_B_baseLcm_B43
    primes_6_B_baseLcm_B43_primeCert_ok).2.2.2

def cells_6_B_baseLcm_i0 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(2500 : ℚ) / 370881, (900 : ℚ) / 14161, (14884 : ℚ) / 127449, (1249924 : ℚ) / 5564881, (25 : ℚ) / 49], [(5 : ℚ) / 742, (14 : ℚ) / 297, (11 : ℚ) / 175, (18 : ℚ) / 167, (157 : ℚ) / 550], (2761 : ℚ) / 95, ⟨58, 18, (12 : ℚ) / 95⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/1]` (`B ≤ 29.0632`). -/
theorem cells_6_B_baseLcm_i0_ok :
            cells_6_B_baseLcm_i0.all (checkCellRow 6 B_scen_6_B_baseLcm) = true := by
          decide +kernel

def prevCells_6_B_baseLcm_i0_s6 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (900 : ℚ) / 14161, (19044 : ℚ) / 170569, (1249924 : ℚ) / 5564881, (25 : ℚ) / 49], [(4 : ℚ) / 617, (16 : ℚ) / 355, (64 : ℚ) / 1065, (7 : ℚ) / 62, (157 : ℚ) / 550], (4455 : ℚ) / 152, ⟨58, 18, (47 : ℚ) / 76⟩⟩
]

theorem prevCells_6_B_baseLcm_i0_s6_ok :
    prevCells_6_B_baseLcm_i0_s6.all (checkCellRow 6 ((4455 : ℚ) / 152)) = true := by
  decide +kernel

def lam_6_B_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (1767095 : ℚ))]

theorem lam_6_B_baseLcm_i0_s6_ok :
    prevCells_6_B_baseLcm_i0_s6.all (checkCellLambdaRow lam_6_B_baseLcm_i0_s6) = true := by
  decide +kernel

def dmaxW_6_B_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 5, 72, 1, (2500 : ℚ) / 370881, (1 : ℚ), ⟨53, 18, (73 : ℚ) / 220⟩⟩
]

theorem dmaxW_6_B_baseLcm_i0_s6_ok :
    dmaxW_6_B_baseLcm_i0_s6.all (checkDmaxWitnessCellRowQ 128 6 (GcdShiftGen.dmaxTable 6) StagedCellsLow.sharpM_6 B_target_6_B_baseLcm lam_6_B_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_6_B_baseLcm_i0_s6 : ℚ := (4455 : ℚ) / 152

def pdW_6_B_baseLcm_i0_s6 : List PddWitness := [
  ⟨1, 4, 72, (1 : ℚ), ⟨56, 18, (39 : ℚ) / 59⟩, 30, 1, 69, 100⟩,
  ⟨3, 2, 104, (1 : ℚ), ⟨55, 18, (29 : ℚ) / 39⟩, 30, 1, 69, 100⟩,
  ⟨3, 3, 104, (2 : ℚ), ⟨53, 18, (33 : ℚ) / 41⟩, 30, 1, 69, 100⟩
]

theorem pdW_6_B_baseLcm_i0_s6_ok :
    pdW_6_B_baseLcm_i0_s6.all (checkPddWitnessRowQ 128 6 B_prior_6_B_baseLcm_i0_s6 StagedCellsLow.sharpM_6 lam_6_B_baseLcm_i0_s6 NQ_6_B_baseLcm_p_gt_7 facsBase_6) = true := by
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
(`D = 420`, `B_scen = 29.0632`, `B_target = 29.2864`,
`8` primes in `[11..41]`). -/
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
    30 1 71 100 modulus_6_B_baseLcm_p_gt_7 primes_6_B_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_B_baseLcm
    StagedCellsLow.allokCells_ok_6 tables_6_B_baseLcm_cover tables_6_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `B/baseLcm/B43`
(`D = 420`, `B_scen = 29.0632`, `B_target = 29.2864`,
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
    30 1 71 100 modulus_6_B_baseLcm_B43 primes_6_B_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_B_baseLcm
    StagedCellsLow.allokCells_ok_6 tables_6_B_baseLcm_cover tables_6_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_6_B_baseLcm

/-! ### `n = 7` (`k = 8`) Track `P` / `baseLcm` (`D = 840`, `B_scen = 52.0016`, `B_target = 52.0018`, `4` intervals) -/

section Track_7_P_baseLcm

def B_scen_7_P_baseLcm : ℚ := (32761 : ℚ) / 630
def B_target_7_P_baseLcm : ℚ := (260009 : ℚ) / 5000
theorem B_scen_le_target_7_P_baseLcm : B_scen_7_P_baseLcm ≤ B_target_7_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_8` (`13` primes, `[13..71]`). -/
def primes_7_P_baseLcm_p_gt_8 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 71
]
def NQ_7_P_baseLcm_p_gt_8 : ℕ := 61101145179528174773
def modulus_7_P_baseLcm_p_gt_8 : ℕ := 51324961950803666809320

theorem primes_7_P_baseLcm_p_gt_8_prod_eq : (primes_7_P_baseLcm_p_gt_8.prod : ℕ) = NQ_7_P_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_P_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 53 4 24 100 modulus_7_P_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_p_gt_8 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 53 4 24 100 modulus_7_P_baseLcm_p_gt_8
    primes_7_P_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B47` (`11` primes, `[47..103]`). -/
def primes_7_P_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 101, 103
]
def NQ_7_P_baseLcm_B47 : ℕ := 212361296387028635479
def modulus_7_P_baseLcm_B47 : ℕ := 178383488965104053802360

theorem primes_7_P_baseLcm_B47_prod_eq : (primes_7_P_baseLcm_B47.prod : ℕ) = NQ_7_P_baseLcm_B47 := by decide +kernel

theorem primes_7_P_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 53 1 99 100 modulus_7_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B47 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 53 1 99 100 modulus_7_P_baseLcm_B47
    primes_7_P_baseLcm_B47_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B59` (`11` primes, `[59..109]`). -/
def primes_7_P_baseLcm_B59 : List ℕ := [
  59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 109
]
def NQ_7_P_baseLcm_B59 : ℕ := 827024061120258848969
def modulus_7_P_baseLcm_B59 : ℕ := 694700211341017433133960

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
  ⟨1, 5, 87, (3 : ℚ) / 2, ⟨104, 18, (7 : ℚ) / 60⟩, 53, 1, 77, 100⟩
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
`13` primes in `[13..71]`). -/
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
    53 4 24 100 modulus_7_P_baseLcm_p_gt_8 primes_7_P_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 840`, `B_scen = 52.0016`, `B_target = 52.0018`,
`11` primes in `[47..103]`). -/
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
`11` primes in `[59..109]`). -/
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

/-! ### `n = 7` (`k = 8`) Track `B` / `baseLcm` (`D = 840`, `B_scen = 45.4088`, `B_target = 45.8614`, `1` intervals) -/

section Track_7_B_baseLcm

def B_scen_7_B_baseLcm : ℚ := (6221 : ℚ) / 137
def B_target_7_B_baseLcm : ℚ := (229307 : ℚ) / 5000
theorem B_scen_le_target_7_B_baseLcm : B_scen_7_B_baseLcm ≤ B_target_7_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_8` (`12` primes, `[11..53]`). -/
def primes_7_B_baseLcm_p_gt_8 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53
]
def NQ_7_B_baseLcm_p_gt_8 : ℕ := 155186468939000213
def modulus_7_B_baseLcm_p_gt_8 : ℕ := 130356633908760178920

theorem primes_7_B_baseLcm_p_gt_8_prod_eq : (primes_7_B_baseLcm_p_gt_8.prod : ℕ) = NQ_7_B_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_B_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8 46 1 13 100 modulus_7_B_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_p_gt_8 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8 46 1 13 100 modulus_7_B_baseLcm_p_gt_8
    primes_7_B_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`10` primes, `[47..103]`). -/
def primes_7_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 103
]
def NQ_7_B_baseLcm_B47 : ℕ := 2102587092940877579
def modulus_7_B_baseLcm_B47 : ℕ := 1766173158070337166360

theorem primes_7_B_baseLcm_B47_prod_eq : (primes_7_B_baseLcm_B47.prod : ℕ) = NQ_7_B_baseLcm_B47 := by decide +kernel

theorem primes_7_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47 46 1 13 100 modulus_7_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_B47 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47 46 1 13 100 modulus_7_B_baseLcm_B47
    primes_7_B_baseLcm_B47_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B59` (`9` primes, `[59..103]`). -/
def primes_7_B_baseLcm_B59 : List ℕ := [
  59, 61, 67, 71, 79, 83, 89, 101, 103
]
def NQ_7_B_baseLcm_B59 : ℕ := 103936667226374117
def modulus_7_B_baseLcm_B59 : ℕ := 87306800470154258280

theorem primes_7_B_baseLcm_B59_prod_eq : (primes_7_B_baseLcm_B59.prod : ℕ) = NQ_7_B_baseLcm_B59 := by decide +kernel

theorem primes_7_B_baseLcm_B59_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59 46 1 13 100 modulus_7_B_baseLcm_B59 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_B59 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_B59.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59 46 1 13 100 modulus_7_B_baseLcm_B59
    primes_7_B_baseLcm_B59_primeCert_ok).2.2.2

def cells_7_B_baseLcm_i0 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(46225 : ℚ) / 10471696, (198025 : ℚ) / 5363856, (74529 : ℚ) / 913936, (24649 : ℚ) / 156816, (117649 : ℚ) / 456976, (9 : ℚ) / 16], [(5 : ℚ) / 1133, (9 : ℚ) / 277, (12 : ℚ) / 269, (15 : ℚ) / 199, (20 : ℚ) / 199, (43 : ℚ) / 141], (6221 : ℚ) / 137, ⟨90, 18, (112 : ℚ) / 137⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/2]` (`B ≤ 45.4088`). -/
theorem cells_7_B_baseLcm_i0_ok :
            cells_7_B_baseLcm_i0.all (checkCellRow 7 B_scen_7_B_baseLcm) = true := by
          decide +kernel

def prevCells_7_B_baseLcm_i0_s8 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(169 : ℚ) / 41616, (2809 : ℚ) / 90000, (74529 : ℚ) / 913936, (24649 : ℚ) / 156816, (117649 : ℚ) / 456976, (9 : ℚ) / 16], [(3 : ℚ) / 739, (6 : ℚ) / 221, (8 : ℚ) / 159, (15 : ℚ) / 199, (20 : ℚ) / 199, (43 : ℚ) / 141], (6519 : ℚ) / 142, ⟨91, 18, (58 : ℚ) / 71⟩⟩
]

theorem prevCells_7_B_baseLcm_i0_s8_ok :
    prevCells_7_B_baseLcm_i0_s8.all (checkCellRow 7 ((6519 : ℚ) / 142)) = true := by
  decide +kernel

def lam_7_B_baseLcm_i0_s8 : List (ℕ × ℚ) := [(0, (78056110 : ℚ))]

theorem lam_7_B_baseLcm_i0_s8_ok :
    prevCells_7_B_baseLcm_i0_s8.all (checkCellLambdaRow lam_7_B_baseLcm_i0_s8) = true := by
  decide +kernel

def dmaxW_7_B_baseLcm_i0_s8 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 6, 87, 1, (46225 : ℚ) / 10471696, (1 : ℚ), ⟨83, 18, (41 : ℚ) / 42⟩⟩,
  ⟨2, 5, 189, 2, (198025 : ℚ) / 5363856, (1 : ℚ), ⟨84, 18, (57 : ℚ) / 70⟩⟩
]

theorem dmaxW_7_B_baseLcm_i0_s8_ok :
    dmaxW_7_B_baseLcm_i0_s8.all (checkDmaxWitnessCellRowQ 128 7 (GcdShiftGen.dmaxTable 7) StagedCellsLow.sharpM_7 B_target_7_B_baseLcm lam_7_B_baseLcm_i0_s8) = true := by
  decide +kernel

def B_prior_7_B_baseLcm_i0_s8 : ℚ := (6519 : ℚ) / 142

def pdW_7_B_baseLcm_i0_s8 : List PddWitness := [
  ⟨1, 5, 87, (3 : ℚ) / 2, ⟨91, 18, (19 : ℚ) / 54⟩, 46, 1, 9, 100⟩,
  ⟨2, 3, 189, (2 : ℚ), ⟨91, 18, (35 : ℚ) / 53⟩, 46, 1, 9, 100⟩,
  ⟨2, 4, 189, (2 : ℚ), ⟨88, 18, (4 : ℚ) / 11⟩, 46, 1, 9, 100⟩
]

theorem pdW_7_B_baseLcm_i0_s8_ok :
    pdW_7_B_baseLcm_i0_s8.all (checkPddWitnessRowQ 128 7 B_prior_7_B_baseLcm_i0_s8 StagedCellsLow.sharpM_7 lam_7_B_baseLcm_i0_s8 NQ_7_B_baseLcm_p_gt_8 facsBase_7) = true := by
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
(`D = 840`, `B_scen = 45.4088`, `B_target = 45.8614`,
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
    46 1 13 100 modulus_7_B_baseLcm_p_gt_8 primes_7_B_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 840`, `B_scen = 45.4088`, `B_target = 45.8614`,
`10` primes in `[47..103]`). -/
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
    46 1 13 100 modulus_7_B_baseLcm_B47 primes_7_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/B59`
(`D = 840`, `B_scen = 45.4088`, `B_target = 45.8614`,
`9` primes in `[59..103]`). -/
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
    46 1 13 100 modulus_7_B_baseLcm_B59 primes_7_B_baseLcm_B59_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_7_B_baseLcm

/-! ### `n = 8` (`k = 9`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 75.1473`, `B_target = 75.151`, `6` intervals) -/

section Track_8_P_baseLcm

def B_scen_8_P_baseLcm : ℚ := (16833 : ℚ) / 224
def B_target_8_P_baseLcm : ℚ := (75151 : ℚ) / 1000
theorem B_scen_le_target_8_P_baseLcm : B_scen_8_P_baseLcm ≤ B_target_8_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_9` (`19` primes, `[11..97]`). -/
def primes_8_P_baseLcm_p_gt_9 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  79, 89, 97
]
def NQ_8_P_baseLcm_p_gt_9 : ℕ := 1811997865391521801297638418513
def modulus_8_P_baseLcm_p_gt_9 : ℕ := 4566234620786634939270048814652760

theorem primes_8_P_baseLcm_p_gt_9_prod_eq : (primes_8_P_baseLcm_p_gt_9.prod : ℕ) = NQ_8_P_baseLcm_p_gt_9 := by decide +kernel

theorem primes_8_P_baseLcm_p_gt_9_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 76 1 84 100 modulus_8_P_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_p_gt_9 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 76 1 84 100 modulus_8_P_baseLcm_p_gt_9
    primes_8_P_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B53` (`16` primes, `[53..131]`). -/
def primes_8_P_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131
]
def NQ_8_P_baseLcm_B53 : ℕ := 6734405539254133855389950915309
def modulus_8_P_baseLcm_B53 : ℕ := 16970701958920417315582676306578680

theorem primes_8_P_baseLcm_B53_prod_eq : (primes_8_P_baseLcm_B53.prod : ℕ) = NQ_8_P_baseLcm_B53 := by decide +kernel

theorem primes_8_P_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 76 1 84 100 modulus_8_P_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B53 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 76 1 84 100 modulus_8_P_baseLcm_B53
    primes_8_P_baseLcm_B53_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B73` (`15` primes, `[73..151]`). -/
def primes_8_P_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 139, 149, 151
]
def NQ_8_P_baseLcm_B73 : ℕ := 2947746516871741620206448436037
def modulus_8_P_baseLcm_B73 : ℕ := 7428321222516788882920250058813240

theorem primes_8_P_baseLcm_B73_prod_eq : (primes_8_P_baseLcm_B73.prod : ℕ) = NQ_8_P_baseLcm_B73 := by decide +kernel

theorem primes_8_P_baseLcm_B73_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 76 1 84 100 modulus_8_P_baseLcm_B73 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B73 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B73.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 76 1 84 100 modulus_8_P_baseLcm_B73
    primes_8_P_baseLcm_B73_primeCert_ok).2.2.2

def cells_8_P_baseLcm_i0 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(209764 : ℚ) / 69006249, (64516 : ℚ) / 5349969, (252004 : ℚ) / 8555625, (1473796 : ℚ) / 24059025, (3364 : ℚ) / 29241, (37636 : ℚ) / 178929, (49 : ℚ) / 81], [(1 : ℚ) / 329, (8 : ℚ) / 887, (2 : ℚ) / 115, (9 : ℚ) / 283, (5 : ℚ) / 93, (79 : ℚ) / 829, (43 : ℚ) / 109], (7061 : ℚ) / 94, ⟨150, 18, (11 : ℚ) / 47⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 1/1]` (`B ≤ 75.117`). -/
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
  ⟨0, 7, 1, (6400 : ℚ) / 7591, [(4 : ℚ) / 1521, (64516 : ℚ) / 5349969, (3844 : ℚ) / 136161, (2500 : ℚ) / 42849, (52900 : ℚ) / 480249, (592900 : ℚ) / 2954961, (49 : ℚ) / 81], [(3 : ℚ) / 1141, (10 : ℚ) / 1061, (7 : ℚ) / 433, (9 : ℚ) / 299, (13 : ℚ) / 251, (18 : ℚ) / 199, (19 : ℚ) / 47], (16833 : ℚ) / 224, ⟨150, 18, (33 : ℚ) / 112⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 21/16]` (`B ≤ 75.1473`). -/
theorem cells_8_P_baseLcm_i2_ok :
            cells_8_P_baseLcm_i2.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def prevCells_8_P_baseLcm_i2_s9 : List CellRow := [
  ⟨0, 7, 1, (6400 : ℚ) / 7591, [(45796 : ℚ) / 17816841, (64516 : ℚ) / 5349969, (3844 : ℚ) / 136161, (2500 : ℚ) / 42849, (52900 : ℚ) / 480249, (592900 : ℚ) / 2954961, (49 : ℚ) / 81], [(5 : ℚ) / 1946, (5 : ℚ) / 527, (7 : ℚ) / 433, (9 : ℚ) / 299, (13 : ℚ) / 251, (18 : ℚ) / 199, (19 : ℚ) / 47], (8123 : ℚ) / 108, ⟨150, 18, (23 : ℚ) / 54⟩⟩
]

theorem prevCells_8_P_baseLcm_i2_s9_ok :
    prevCells_8_P_baseLcm_i2_s9.all (checkCellRow 8 ((8123 : ℚ) / 108)) = true := by
  decide +kernel

def lam_8_P_baseLcm_i2_s9 : List (ℕ × ℚ) := [(0, (44513031791 : ℚ))]

theorem lam_8_P_baseLcm_i2_s9_ok :
    prevCells_8_P_baseLcm_i2_s9.all (checkCellLambdaRow lam_8_P_baseLcm_i2_s9) = true := by
  decide +kernel

def dmaxW_8_P_baseLcm_i2_s9 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 7, 88, 1, (4 : ℚ) / 1521, (1 : ℚ), ⟨140, 18, (55 : ℚ) / 56⟩⟩
]

theorem dmaxW_8_P_baseLcm_i2_s9_ok :
    dmaxW_8_P_baseLcm_i2_s9.all (checkDmaxWitnessCellRowQ 128 8 (GcdShiftGen.dmaxTable 8) StagedCellsLow.sharpM_8 B_target_8_P_baseLcm lam_8_P_baseLcm_i2_s9) = true := by
  decide +kernel

def B_prior_8_P_baseLcm_i2_s9 : ℚ := (8123 : ℚ) / 108

def pdW_8_P_baseLcm_i2_s9 : List PddWitness := [
  ⟨1, 6, 88, (3 : ℚ) / 2, ⟨149, 18, (7 : ℚ) / 47⟩, 76, 1, 78, 100⟩
]

theorem pdW_8_P_baseLcm_i2_s9_ok :
    pdW_8_P_baseLcm_i2_s9.all (checkPddWitnessRowQ 128 8 B_prior_8_P_baseLcm_i2_s9 StagedCellsLow.sharpM_8 lam_8_P_baseLcm_i2_s9 NQ_8_P_baseLcm_p_gt_9 facsBase_8) = true := by
  decide +kernel

def cells_8_P_baseLcm_i3 : List CellRow := [
  ⟨0, 7, 1, (12800 : ℚ) / 16781, [(676 : ℚ) / 281961, (64516 : ℚ) / 5349969, (12100 : ℚ) / 431649, (1435204 : ℚ) / 24770529, (1898884 : ℚ) / 17363889, (2365444 : ℚ) / 11881809, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 1139, (8 : ℚ) / 501, (9 : ℚ) / 301, (11 : ℚ) / 214, (20 : ℚ) / 223, (28 : ℚ) / 69], (5185 : ℚ) / 69, ⟨150, 18, (20 : ℚ) / 69⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 75.1449`). -/
theorem cells_8_P_baseLcm_i3_ok :
            cells_8_P_baseLcm_i3.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i4 : List CellRow := [
  ⟨0, 7, 1, (640 : ℚ) / 879, [(676 : ℚ) / 281961, (64516 : ℚ) / 5349969, (6724 : ℚ) / 245025, (1378276 : ℚ) / 25857225, (2500 : ℚ) / 25281, (9604 : ℚ) / 42849, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 1139, (26 : ℚ) / 1691, (19 : ℚ) / 735, (16 : ℚ) / 351, (64 : ℚ) / 511, (59 : ℚ) / 155], (10513 : ℚ) / 140, ⟨150, 18, (13 : ℚ) / 70⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 5/2]` (`B ≤ 75.0929`). -/
theorem cells_8_P_baseLcm_i4_ok :
            cells_8_P_baseLcm_i4.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i5 : List CellRow := [
  ⟨0, 7, 1, (3200 : ℚ) / 7991, [(676 : ℚ) / 281961, (56644 : ℚ) / 5688225, (6724 : ℚ) / 245025, (1322500 : ℚ) / 26967249, (196 : ℚ) / 2025, (16 : ℚ) / 81, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (7 : ℚ) / 926, (7 : ℚ) / 418, (9 : ℚ) / 403, (18 : ℚ) / 377, (14 : ℚ) / 139, (11 : ℚ) / 27], (12043 : ℚ) / 162, ⟨148, 18, (55 : ℚ) / 81⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/2, 4/1]` (`B ≤ 74.3395`). -/
theorem cells_8_P_baseLcm_i5_ok :
            cells_8_P_baseLcm_i5.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def tables_8_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (1 : ℚ), cells_8_P_baseLcm_i0⟩,
  ⟨(1 : ℚ), (19 : ℚ) / 16, cells_8_P_baseLcm_i1⟩,
  ⟨(19 : ℚ) / 16, (21 : ℚ) / 16, cells_8_P_baseLcm_i2⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_8_P_baseLcm_i3⟩,
  ⟨(11 : ℚ) / 8, (5 : ℚ) / 2, cells_8_P_baseLcm_i4⟩,
  ⟨(5 : ℚ) / 2, (4 : ℚ), cells_8_P_baseLcm_i5⟩
]

theorem tables_8_P_baseLcm_cover :
    checkWCover 8 (tables_8_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_8_P_baseLcm_all_ok :
    ∀ t ∈ tables_8_P_baseLcm, t.rows.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
  intro t ht
  simp only [tables_8_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_8_P_baseLcm_i0_ok
  · exact cells_8_P_baseLcm_i1_ok
  · exact cells_8_P_baseLcm_i2_ok
  · exact cells_8_P_baseLcm_i3_ok
  · exact cells_8_P_baseLcm_i4_ok
  · exact cells_8_P_baseLcm_i5_ok

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_9`
(`D = 2520`, `B_scen = 75.1473`, `B_target = 75.151`,
`19` primes in `[11..97]`). -/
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
    76 1 84 100 modulus_8_P_baseLcm_p_gt_9 primes_8_P_baseLcm_p_gt_9_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B53`
(`D = 2520`, `B_scen = 75.1473`, `B_target = 75.151`,
`16` primes in `[53..131]`). -/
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
    76 1 84 100 modulus_8_P_baseLcm_B53 primes_8_P_baseLcm_B53_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B73`
(`D = 2520`, `B_scen = 75.1473`, `B_target = 75.151`,
`15` primes in `[73..151]`). -/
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
    76 1 84 100 modulus_8_P_baseLcm_B73 primes_8_P_baseLcm_B73_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_8_P_baseLcm

/-! ### `n = 8` (`k = 9`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7542`, `1` intervals) -/

section Track_8_B_baseLcm

def B_scen_8_B_baseLcm : ℚ := (13025 : ℚ) / 194
def B_target_8_B_baseLcm : ℚ := (338771 : ℚ) / 5000
theorem B_scen_le_target_8_B_baseLcm : B_scen_8_B_baseLcm ≤ B_target_8_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_9` (`17` primes, `[11..79]`). -/
def primes_8_B_baseLcm_p_gt_9 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  79
]
def NQ_8_B_baseLcm_p_gt_9 : ℕ := 209892026571472466268694361
def modulus_8_B_baseLcm_p_gt_9 : ℕ := 528927906960110614997109789720

theorem primes_8_B_baseLcm_p_gt_9_prod_eq : (primes_8_B_baseLcm_p_gt_9.prod : ℕ) = NQ_8_B_baseLcm_p_gt_9 := by decide +kernel

theorem primes_8_B_baseLcm_p_gt_9_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9 68 1 24 100 modulus_8_B_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_p_gt_9 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9 68 1 24 100 modulus_8_B_baseLcm_p_gt_9
    primes_8_B_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B53` (`14` primes, `[53..113]`). -/
def primes_8_B_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113
]
def NQ_8_B_baseLcm_B53 : ℕ := 471630053873109731451078571
def modulus_8_B_baseLcm_B53 : ℕ := 1188507735760236523256717998920

theorem primes_8_B_baseLcm_B53_prod_eq : (primes_8_B_baseLcm_B53.prod : ℕ) = NQ_8_B_baseLcm_B53 := by decide +kernel

theorem primes_8_B_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53 68 1 24 100 modulus_8_B_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_B53 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53 68 1 24 100 modulus_8_B_baseLcm_B53
    primes_8_B_baseLcm_B53_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B73` (`13` primes, `[73..151]`). -/
def primes_8_B_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 139, 151
]
def NQ_8_B_baseLcm_B73 : ℕ := 155775855671497205528005519
def modulus_8_B_baseLcm_B73 : ℕ := 392555156292172957930573907880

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
(`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7542`,
`17` primes in `[11..79]`). -/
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
(`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7542`,
`14` primes in `[53..113]`). -/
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
(`D = 2520`, `B_scen = 67.1392`, `B_target = 67.7542`,
`13` primes in `[73..151]`). -/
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

/-! ### `n = 9` (`k = 10`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3654`, `6` intervals) -/

section Track_9_P_baseLcm

def B_scen_9_P_baseLcm : ℚ := (19019 : ℚ) / 184
def B_target_9_P_baseLcm : ℚ := (516827 : ℚ) / 5000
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
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 104 1 63 100 modulus_9_P_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_p_gt_10 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 104 1 63 100 modulus_9_P_baseLcm_p_gt_10
    primes_9_P_baseLcm_p_gt_10_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B97` (`20` primes, `[97..199]`). -/
def primes_9_P_baseLcm_B97 : List ℕ := [
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 197, 199
]
def NQ_9_P_baseLcm_B97 : ℕ := 8902118910609581305791999560460587175889177
def modulus_9_P_baseLcm_B97 : ℕ := 22433339654736144890595838892360679683240726040

theorem primes_9_P_baseLcm_B97_prod_eq : (primes_9_P_baseLcm_B97.prod : ℕ) = NQ_9_P_baseLcm_B97 := by decide +kernel

theorem primes_9_P_baseLcm_B97_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 104 1 63 100 modulus_9_P_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B97 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 104 1 63 100 modulus_9_P_baseLcm_B97
    primes_9_P_baseLcm_B97_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B137` (`19` primes, `[137..239]`). -/
def primes_9_P_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 239
]
def NQ_9_P_baseLcm_B137 : ℕ := 8670348572828847084109460555083481758699907
def modulus_9_P_baseLcm_B137 : ℕ := 21849278403528694651955840598810374031923765640

theorem primes_9_P_baseLcm_B137_prod_eq : (primes_9_P_baseLcm_B137.prod : ℕ) = NQ_9_P_baseLcm_B137 := by decide +kernel

theorem primes_9_P_baseLcm_B137_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 104 1 63 100 modulus_9_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B137 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 104 1 63 100 modulus_9_P_baseLcm_B137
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
  ⟨0, 8, 1, (540 : ℚ) / 1583, [(9 : ℚ) / 4225, (1 : ℚ) / 121, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (121 : ℚ) / 2025, (39601 : ℚ) / 366025, (49 : ℚ) / 225, (16 : ℚ) / 25], [(2 : ℚ) / 939, (11 : ℚ) / 1794, (7 : ℚ) / 625, (13 : ℚ) / 753, (25 : ℚ) / 1086, (17 : ℚ) / 351, (31 : ℚ) / 283, (19 : ℚ) / 45], (5133 : ℚ) / 50, ⟨205, 18, (8 : ℚ) / 25⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/8, 9/2]` (`B ≤ 102.66`). -/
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
(`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3654`,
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
    104 1 63 100 modulus_9_P_baseLcm_p_gt_10 primes_9_P_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B97`
(`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3654`,
`20` primes in `[97..199]`). -/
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
    104 1 63 100 modulus_9_P_baseLcm_B97 primes_9_P_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 2520`, `B_scen = 103.3641`, `B_target = 103.3654`,
`19` primes in `[137..239]`). -/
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
    104 1 63 100 modulus_9_P_baseLcm_B137 primes_9_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_P_baseLcm

/-! ### `n = 9` (`k = 10`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 92.4452`, `B_target = 92.4479`, `3` intervals) -/

section Track_9_B_baseLcm

def B_scen_9_B_baseLcm : ℚ := (13497 : ℚ) / 146
def B_target_9_B_baseLcm : ℚ := (924479 : ℚ) / 10000
theorem B_scen_le_target_9_B_baseLcm : B_scen_9_B_baseLcm ≤ B_target_9_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_10` (`22` primes, `[13..109]`). -/
def primes_9_B_baseLcm_p_gt_10 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 107, 109
]
def NQ_9_B_baseLcm_p_gt_10 : ℕ := 11640623014500684583504515300575874911
def modulus_9_B_baseLcm_p_gt_10 : ℕ := 29334369996541725150431378557451204775720

theorem primes_9_B_baseLcm_p_gt_10_prod_eq : (primes_9_B_baseLcm_p_gt_10.prod : ℕ) = NQ_9_B_baseLcm_p_gt_10 := by decide +kernel

theorem primes_9_B_baseLcm_p_gt_10_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 93 1 55 100 modulus_9_B_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_p_gt_10 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 93 1 55 100 modulus_9_B_baseLcm_p_gt_10
    primes_9_B_baseLcm_p_gt_10_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B97` (`18` primes, `[97..199]`). -/
def primes_9_B_baseLcm_B97 : List ℕ := [
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 199
]
def NQ_9_B_baseLcm_B97 : ℕ := 249659783790267866219592213603516481361
def modulus_9_B_baseLcm_B97 : ℕ := 629142655151475022873372378280861533029720

theorem primes_9_B_baseLcm_B97_prod_eq : (primes_9_B_baseLcm_B97.prod : ℕ) = NQ_9_B_baseLcm_B97 := by decide +kernel

theorem primes_9_B_baseLcm_B97_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 93 1 55 100 modulus_9_B_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B97 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 93 1 55 100 modulus_9_B_baseLcm_B97
    primes_9_B_baseLcm_B97_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B137` (`17` primes, `[137..239]`). -/
def primes_9_B_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 227, 229,
  239
]
def NQ_9_B_baseLcm_B137 : ℕ := 184267710301762843689232579327215730319
def modulus_9_B_baseLcm_B137 : ℕ := 464354629960442366096866099904583640403880

theorem primes_9_B_baseLcm_B137_prod_eq : (primes_9_B_baseLcm_B137.prod : ℕ) = NQ_9_B_baseLcm_B137 := by decide +kernel

theorem primes_9_B_baseLcm_B137_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 93 1 55 100 modulus_9_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B137 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 93 1 55 100 modulus_9_B_baseLcm_B137
    primes_9_B_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_B_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(3721 : ℚ) / 1677025, (284089 : ℚ) / 13950225, (16641 : ℚ) / 403225, (1369 : ℚ) / 18225, (10609 : ℚ) / 81225, (811801 : ℚ) / 3591025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (9 : ℚ) / 538, (6 : ℚ) / 269, (9 : ℚ) / 266, (36 : ℚ) / 649, (29 : ℚ) / 392, (22 : ℚ) / 223, (34 : ℚ) / 101], (8317 : ℚ) / 90, ⟨184, 18, (37 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 19/16]` (`B ≤ 92.4111`). -/
theorem cells_9_B_baseLcm_i0_ok :
            cells_9_B_baseLcm_i0.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def cells_9_B_baseLcm_i1 : List CellRow := [
  ⟨0, 8, 1, (1080 : ℚ) / 1583, [(3721 : ℚ) / 1677025, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (159201 : ℚ) / 1452025, (772641 : ℚ) / 4020025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (3 : ℚ) / 202, (2 : ℚ) / 101, (11 : ℚ) / 393, (20 : ℚ) / 447, (17 : ℚ) / 206, (214 : ℚ) / 1927, (34 : ℚ) / 101], (13497 : ℚ) / 146, ⟨184, 18, (65 : ℚ) / 73⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 55/16]` (`B ≤ 92.4452`). -/
theorem cells_9_B_baseLcm_i1_ok :
            cells_9_B_baseLcm_i1.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def prevCells_9_B_baseLcm_i1_s4 : List CellRow := [
  ⟨0, 8, 1, (1080 : ℚ) / 1583, [(9 : ℚ) / 4225, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (192721 : ℚ) / 1010025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (6 : ℚ) / 403, (8 : ℚ) / 403, (11 : ℚ) / 393, (11 : ℚ) / 254, (19 : ℚ) / 230, (28 : ℚ) / 249, (34 : ℚ) / 101], (1205 : ℚ) / 13, ⟨185, 18, (5 : ℚ) / 13⟩⟩
]

theorem prevCells_9_B_baseLcm_i1_s4_ok :
    prevCells_9_B_baseLcm_i1_s4.all (checkCellRow 9 ((1205 : ℚ) / 13)) = true := by
  decide +kernel

def lam_9_B_baseLcm_i1_s4 : List (ℕ × ℚ) := [(0, (419086195627 : ℚ))]

theorem lam_9_B_baseLcm_i1_s4_ok :
    prevCells_9_B_baseLcm_i1_s4.all (checkCellLambdaRow lam_9_B_baseLcm_i1_s4) = true := by
  decide +kernel

def dmaxW_9_B_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 8, 116, 1, (3721 : ℚ) / 1677025, (1 : ℚ), ⟨175, 18, (26 : ℚ) / 71⟩⟩
]

theorem dmaxW_9_B_baseLcm_i1_s4_ok :
    dmaxW_9_B_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 9 (GcdShiftGen.dmaxTable 9) StagedCellsLow.sharpM_9 B_target_9_B_baseLcm lam_9_B_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_9_B_baseLcm_i1_s4 : ℚ := (1205 : ℚ) / 13

def pdW_9_B_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 7, 116, (3 : ℚ) / 2, ⟨184, 18, (2 : ℚ) / 9⟩, 93, 1, 30, 100⟩,
  ⟨5, 2, 158, (8 : ℚ), ⟨179, 18, (85 : ℚ) / 341⟩, 93, 1, 30, 100⟩,
  ⟨5, 3, 158, (12 : ℚ), ⟨173, 18, (45 : ℚ) / 77⟩, 93, 1, 30, 100⟩,
  ⟨5, 4, 158, (16 : ℚ), ⟨168, 18, (22 : ℚ) / 85⟩, 93, 1, 30, 100⟩,
  ⟨6, 2, 111, (9 : ℚ), ⟨178, 18, (1 : ℚ) / 66⟩, 93, 1, 30, 100⟩,
  ⟨6, 3, 111, (16 : ℚ), ⟨172, 18, (94 : ℚ) / 125⟩, 93, 1, 30, 100⟩
]

theorem pdW_9_B_baseLcm_i1_s4_ok :
    pdW_9_B_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 9 B_prior_9_B_baseLcm_i1_s4 StagedCellsLow.sharpM_9 lam_9_B_baseLcm_i1_s4 NQ_9_B_baseLcm_p_gt_10 facsBase_9) = true := by
  decide +kernel

def cells_9_B_baseLcm_i2 : List CellRow := [
  ⟨0, 8, 1, (135 : ℚ) / 631, [(9 : ℚ) / 4225, (8649 : ℚ) / 664225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (2809 : ℚ) / 18225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (6 : ℚ) / 551, (15 : ℚ) / 689, (20 : ℚ) / 689, (80 : ℚ) / 2067, (82 : ℚ) / 1589, (27 : ℚ) / 218, (38 : ℚ) / 105], (14787 : ℚ) / 164, ⟨180, 18, (27 : ℚ) / 82⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[55/16, 9/2]` (`B ≤ 90.1646`). -/
theorem cells_9_B_baseLcm_i2_ok :
            cells_9_B_baseLcm_i2.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def tables_9_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (19 : ℚ) / 16, cells_9_B_baseLcm_i0⟩,
  ⟨(19 : ℚ) / 16, (55 : ℚ) / 16, cells_9_B_baseLcm_i1⟩,
  ⟨(55 : ℚ) / 16, (9 : ℚ) / 2, cells_9_B_baseLcm_i2⟩
]

theorem tables_9_B_baseLcm_cover :
    checkWCover 9 (tables_9_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_9_B_baseLcm_all_ok :
    ∀ t ∈ tables_9_B_baseLcm, t.rows.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
  intro t ht
  simp only [tables_9_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cells_9_B_baseLcm_i0_ok
  · exact cells_9_B_baseLcm_i1_ok
  · exact cells_9_B_baseLcm_i2_ok

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_10`
(`D = 2520`, `B_scen = 92.4452`, `B_target = 92.4479`,
`22` primes in `[13..109]`). -/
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
    93 1 55 100 modulus_9_B_baseLcm_p_gt_10 primes_9_B_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B97`
(`D = 2520`, `B_scen = 92.4452`, `B_target = 92.4479`,
`18` primes in `[97..199]`). -/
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
    93 1 55 100 modulus_9_B_baseLcm_B97 primes_9_B_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 2520`, `B_scen = 92.4452`, `B_target = 92.4479`,
`17` primes in `[137..239]`). -/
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
    93 1 55 100 modulus_9_B_baseLcm_B137 primes_9_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_B_baseLcm

/-! ### `n = 10` (`k = 11`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 137.5072`, `B_target = 137.5097`, `5` intervals) -/

section Track_10_P_baseLcm

def B_scen_10_P_baseLcm : ℚ := (9488 : ℚ) / 69
def B_target_10_P_baseLcm : ℚ := (1375097 : ℚ) / 10000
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
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 138 1 49 100 modulus_10_P_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_p_gt_11 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 138 1 49 100 modulus_10_P_baseLcm_p_gt_11
    primes_10_P_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B113` (`25` primes, `[113..263]`). -/
def primes_10_P_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 239, 241, 251, 263
]
def NQ_10_P_baseLcm_B113 : ℕ := 259320308953965882863812580282368589854383125411362818011
def modulus_10_P_baseLcm_B113 : ℕ := 7188358964203934272984884725427257310763500236402977315264920

theorem primes_10_P_baseLcm_B113_prod_eq : (primes_10_P_baseLcm_B113.prod : ℕ) = NQ_10_P_baseLcm_B113 := by decide +kernel

theorem primes_10_P_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 138 1 49 100 modulus_10_P_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_B113 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 138 1 49 100 modulus_10_P_baseLcm_B113
    primes_10_P_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_P_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(264196 : ℚ) / 160300921, (2916 : ℚ) / 450241, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (3709476 : ℚ) / 23961025, (268324 : ℚ) / 1046529, (81 : ℚ) / 121], [(1 : ℚ) / 607, (5 : ℚ) / 1036, (11 : ℚ) / 1198, (2 : ℚ) / 127, (5 : ℚ) / 204, (14 : ℚ) / 367, (17 : ℚ) / 280, (13 : ℚ) / 128, (45 : ℚ) / 109], (9488 : ℚ) / 69, ⟨275, 18, (1 : ℚ) / 69⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 137.5072`). -/
theorem cells_10_P_baseLcm_i0_ok :
            cells_10_P_baseLcm_i0.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def prevCells_10_P_baseLcm_i0_s3 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (2916 : ℚ) / 450241, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (3709476 : ℚ) / 23961025, (268324 : ℚ) / 1046529, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (2 : ℚ) / 413, (11 : ℚ) / 1198, (2 : ℚ) / 127, (5 : ℚ) / 204, (14 : ℚ) / 367, (17 : ℚ) / 280, (13 : ℚ) / 128, (45 : ℚ) / 109], (18705 : ℚ) / 136, ⟨275, 18, (5 : ℚ) / 68⟩⟩
]

theorem prevCells_10_P_baseLcm_i0_s3_ok :
    prevCells_10_P_baseLcm_i0_s3.all (checkCellRow 10 ((18705 : ℚ) / 136)) = true := by
  decide +kernel

def lam_10_P_baseLcm_i0_s3 : List (ℕ × ℚ) := [(0, (367595401313640 : ℚ))]

theorem lam_10_P_baseLcm_i0_s3_ok :
    prevCells_10_P_baseLcm_i0_s3.all (checkCellLambdaRow lam_10_P_baseLcm_i0_s3) = true := by
  decide +kernel

def dmaxW_10_P_baseLcm_i0_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 8, 129, 2, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨272, 18, (13 : ℚ) / 30⟩⟩,
  ⟨1, 9, 129, 1, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨257, 18, (76 : ℚ) / 79⟩⟩
]

theorem dmaxW_10_P_baseLcm_i0_s3_ok :
    dmaxW_10_P_baseLcm_i0_s3.all (checkDmaxWitnessCellRowQ 128 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_P_baseLcm lam_10_P_baseLcm_i0_s3) = true := by
  decide +kernel

def B_prior_10_P_baseLcm_i0_s3 : ℚ := (18705 : ℚ) / 136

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
  ⟨0, 9, 1, (2500 : ℚ) / 4321, [(16 : ℚ) / 9801, (2916 : ℚ) / 450241, (4900 : ℚ) / 339889, (1811716 : ℚ) / 65367225, (599076 : ℚ) / 12159169, (743044 : ℚ) / 9018009, (887364 : ℚ) / 6568969, (4351396 : ℚ) / 16120225, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (2 : ℚ) / 413, (1 : ℚ) / 126, (5 : ℚ) / 376, (5 : ℚ) / 232, (5 : ℚ) / 151, (49 : ℚ) / 930, (12 : ℚ) / 89, (113 : ℚ) / 283], (2885 : ℚ) / 21, ⟨274, 18, (16 : ℚ) / 21⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 31/16]` (`B ≤ 137.381`). -/
theorem cells_10_P_baseLcm_i3_ok :
            cells_10_P_baseLcm_i3.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def cells_10_P_baseLcm_i4 : List CellRow := [
  ⟨0, 9, 1, (5000 : ℚ) / 15659, [(16 : ℚ) / 9801, (729316 : ℚ) / 116445681, (4900 : ℚ) / 339889, (1779556 : ℚ) / 66438801, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (256 : ℚ) / 1089, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (1 : ℚ) / 216, (3 : ℚ) / 368, (7 : ℚ) / 566, (5 : ℚ) / 264, (7 : ℚ) / 240, (33 : ℚ) / 775, (59 : ℚ) / 502, (33 : ℚ) / 76], (8386 : ℚ) / 61, ⟨274, 18, (58 : ℚ) / 61⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[31/16, 5/1]` (`B ≤ 137.4754`). -/
theorem cells_10_P_baseLcm_i4_ok :
            cells_10_P_baseLcm_i4.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def tables_10_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_10_P_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_10_P_baseLcm_i1⟩,
  ⟨(1 : ℚ), (19 : ℚ) / 16, cells_10_P_baseLcm_i2⟩,
  ⟨(19 : ℚ) / 16, (31 : ℚ) / 16, cells_10_P_baseLcm_i3⟩,
  ⟨(31 : ℚ) / 16, (5 : ℚ), cells_10_P_baseLcm_i4⟩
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
(`D = 27720`, `B_scen = 137.5072`, `B_target = 137.5097`,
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
    138 1 49 100 modulus_10_P_baseLcm_p_gt_11 primes_10_P_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `P/baseLcm/B113`
(`D = 27720`, `B_scen = 137.5072`, `B_target = 137.5097`,
`25` primes in `[113..263]`). -/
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
    138 1 49 100 modulus_10_P_baseLcm_B113 primes_10_P_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_10_P_baseLcm

/-! ### `n = 10` (`k = 11`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 123.3548`, `B_target = 123.3551`, `4` intervals) -/

section Track_10_B_baseLcm

def B_scen_10_B_baseLcm : ℚ := (3824 : ℚ) / 31
def B_target_10_B_baseLcm : ℚ := (1233551 : ℚ) / 10000
theorem B_scen_le_target_10_B_baseLcm : B_scen_10_B_baseLcm ≤ B_target_10_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_11` (`28` primes, `[13..139]`). -/
def primes_10_B_baseLcm_p_gt_11 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 139
]
def NQ_10_B_baseLcm_p_gt_11 : ℕ := 31644853068534742842952675235093184369344123149747
def modulus_10_B_baseLcm_p_gt_11 : ℕ := 877195327059783071606648157516783070718219093710986840

theorem primes_10_B_baseLcm_p_gt_11_prod_eq : (primes_10_B_baseLcm_p_gt_11.prod : ℕ) = NQ_10_B_baseLcm_p_gt_11 := by decide +kernel

theorem primes_10_B_baseLcm_p_gt_11_primeCert_ok :
    checkPrimeCert 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11 124 1 64 100 modulus_10_B_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_B_baseLcm_p_gt_11 :
    (B_target_10_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_B_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11 124 1 64 100 modulus_10_B_baseLcm_p_gt_11
    primes_10_B_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B113` (`22` primes, `[113..241]`). -/
def primes_10_B_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 227, 229, 239, 241
]
def NQ_10_B_baseLcm_B113 : ℕ := 17615792958973897101244467493620368555913815142089
def modulus_10_B_baseLcm_B113 : ℕ := 488309780822756427646496638923156616369930955738707080

theorem primes_10_B_baseLcm_B113_prod_eq : (primes_10_B_baseLcm_B113.prod : ℕ) = NQ_10_B_baseLcm_B113 := by decide +kernel

theorem primes_10_B_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113 124 1 64 100 modulus_10_B_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_B_baseLcm_B113 :
    (B_target_10_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_B_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113 124 1 64 100 modulus_10_B_baseLcm_B113
    primes_10_B_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_B_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(264196 : ℚ) / 160300921, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (3709476 : ℚ) / 23961025, (268324 : ℚ) / 1046529, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(1 : ℚ) / 607, (7 : ℚ) / 549, (11 : ℚ) / 647, (5 : ℚ) / 204, (14 : ℚ) / 367, (9 : ℚ) / 163, (12 : ℚ) / 163, (16 : ℚ) / 163, (39 : ℚ) / 112], (3824 : ℚ) / 31, ⟨246, 18, (22 : ℚ) / 31⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 123.3548`). -/
theorem cells_10_B_baseLcm_i0_ok :
            cells_10_B_baseLcm_i0.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def prevCells_10_B_baseLcm_i0_s6 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (910116 : ℚ) / 6235009, (268324 : ℚ) / 1046529, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (8 : ℚ) / 627, (9 : ℚ) / 529, (5 : ℚ) / 204, (14 : ℚ) / 367, (18 : ℚ) / 347, (22 : ℚ) / 293, (87 : ℚ) / 869, (39 : ℚ) / 112], (6546 : ℚ) / 53, ⟨247, 18, (1 : ℚ) / 53⟩⟩
]

theorem prevCells_10_B_baseLcm_i0_s6_ok :
    prevCells_10_B_baseLcm_i0_s6.all (checkCellRow 10 ((6546 : ℚ) / 53)) = true := by
  decide +kernel

def lam_10_B_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (22231512428442 : ℚ))]

theorem lam_10_B_baseLcm_i0_s6_ok :
    prevCells_10_B_baseLcm_i0_s6.all (checkCellLambdaRow lam_10_B_baseLcm_i0_s6) = true := by
  decide +kernel

def dmaxW_10_B_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 8, 129, 2, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨244, 18, (14 : ℚ) / 37⟩⟩,
  ⟨1, 9, 129, 1, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨229, 18, (39 : ℚ) / 43⟩⟩
]

theorem dmaxW_10_B_baseLcm_i0_s6_ok :
    dmaxW_10_B_baseLcm_i0_s6.all (checkDmaxWitnessCellRowQ 128 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_B_baseLcm lam_10_B_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_10_B_baseLcm_i0_s6 : ℚ := (6546 : ℚ) / 53

def pdW_10_B_baseLcm_i0_s6 : List PddWitness := [
  ⟨6, 2, 195, (26 : ℚ), ⟨238, 18, (5 : ℚ) / 16⟩, 124, 1, 49, 100⟩,
  ⟨6, 3, 195, (42 : ℚ), ⟨233, 18, (59 : ℚ) / 105⟩, 124, 1, 49, 100⟩,
  ⟨6, 4, 195, (56 : ℚ), ⟨228, 18, (53 : ℚ) / 62⟩, 124, 1, 49, 100⟩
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
  ⟨0, 9, 1, (800 : ℚ) / 3497, [(16 : ℚ) / 9801, (972196 : ℚ) / 101304225, (417316 : ℚ) / 17564481, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (14884 : ℚ) / 88209, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (5 : ℚ) / 628, (8 : ℚ) / 565, (8 : ℚ) / 365, (14 : ℚ) / 479, (8 : ℚ) / 199, (23 : ℚ) / 429, (30 : ℚ) / 233, (29 : ℚ) / 78], (12287 : ℚ) / 100, ⟨245, 18, (37 : ℚ) / 50⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/2, 5/1]` (`B ≤ 122.87`). -/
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
(`D = 27720`, `B_scen = 123.3548`, `B_target = 123.3551`,
`28` primes in `[13..139]`). -/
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
    124 1 64 100 modulus_10_B_baseLcm_p_gt_11 primes_10_B_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_B_baseLcm
    StagedCellsLow.allokCells_ok_10 tables_10_B_baseLcm_cover tables_10_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `B/baseLcm/B113`
(`D = 27720`, `B_scen = 123.3548`, `B_target = 123.3551`,
`22` primes in `[113..241]`). -/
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
    124 1 64 100 modulus_10_B_baseLcm_B113 primes_10_B_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_B_baseLcm
    StagedCellsLow.allokCells_ok_10 tables_10_B_baseLcm_cover tables_10_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_10_B_baseLcm

/-! ### `n = 11` (`k = 12`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 177.3947`, `B_target = 177.3959`, `7` intervals) -/

section Track_11_P_baseLcm

def B_scen_11_P_baseLcm : ℚ := (6741 : ℚ) / 38
def B_target_11_P_baseLcm : ℚ := (1773959 : ℚ) / 10000
theorem B_scen_le_target_11_P_baseLcm : B_scen_11_P_baseLcm ≤ B_target_11_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_12` (`38` primes, `[17..199]`). -/
def primes_11_P_baseLcm_p_gt_12 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 191, 197, 199
]
def NQ_11_P_baseLcm_p_gt_12 : ℕ := 7435309413039904830566907406594315880483982081434010740729258503658682119
def modulus_11_P_baseLcm_p_gt_12 : ℕ := 206106776929466161903314673310794436207015983297350777733015045721418668338680

theorem primes_11_P_baseLcm_p_gt_12_prod_eq : (primes_11_P_baseLcm_p_gt_12.prod : ℕ) = NQ_11_P_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_P_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 178 1 60 100 modulus_11_P_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_p_gt_12 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 178 1 60 100 modulus_11_P_baseLcm_p_gt_12
    primes_11_P_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B47` (`35` primes, `[47..239]`). -/
def primes_11_P_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 227, 239
]
def NQ_11_P_baseLcm_B47 : ℕ := 6824912013425436490481141790516550112799918866357338968906281085005100341
def modulus_11_P_baseLcm_B47 : ℕ := 189186561012153099516137250433118769126813750975425436218082111676341381452520

theorem primes_11_P_baseLcm_B47_prod_eq : (primes_11_P_baseLcm_B47.prod : ℕ) = NQ_11_P_baseLcm_B47 := by decide +kernel

theorem primes_11_P_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 178 1 60 100 modulus_11_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B47 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 178 1 60 100 modulus_11_P_baseLcm_B47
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
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 178 1 60 100 modulus_11_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B137 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 178 1 60 100 modulus_11_P_baseLcm_B137
    primes_11_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_P_baseLcm_i0 : List CellRow := [
  ⟨0, 10, 1, (242 : ℚ) / 265, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (373321 : ℚ) / 30802500, (546121 : ℚ) / 22867524, (717409 : ℚ) / 17089956, (55225 : ℚ) / 799236, (261121 : ℚ) / 2377764, (1203409 : ℚ) / 6937956, (5329 : ℚ) / 19044, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 775, (6 : ℚ) / 841, (17 : ℚ) / 1446, (7 : ℚ) / 387, (8 : ℚ) / 295, (16 : ℚ) / 393, (18 : ℚ) / 283, (37 : ℚ) / 348, (46 : ℚ) / 111], (26539 : ℚ) / 150, ⟨353, 18, (64 : ℚ) / 75⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/4]` (`B ≤ 176.9267`). -/
theorem cells_11_P_baseLcm_i0_ok :
            cells_11_P_baseLcm_i0.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i1 : List CellRow := [
  ⟨0, 10, 1, (12100 : ℚ) / 13291, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (368449 : ℚ) / 31069476, (60025 : ℚ) / 2566404, (78961 : ℚ) / 1920996, (169 : ℚ) / 2500, (259081 : ℚ) / 2414916, (1194649 : ℚ) / 7064964, (9409 : ℚ) / 34596, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 291, (4 : ℚ) / 347, (11 : ℚ) / 621, (4 : ℚ) / 151, (5 : ℚ) / 126, (11 : ℚ) / 178, (18 : ℚ) / 175, (49 : ℚ) / 116], (6741 : ℚ) / 38, ⟨354, 18, (15 : ℚ) / 19⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[3/4, 7/8]` (`B ≤ 177.3947`). -/
theorem cells_11_P_baseLcm_i1_ok :
            cells_11_P_baseLcm_i1.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def prevCells_11_P_baseLcm_i1_s4 : List CellRow := [
  ⟨0, 10, 1, (12100 : ℚ) / 13291, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (368449 : ℚ) / 31069476, (60025 : ℚ) / 2566404, (78961 : ℚ) / 1920996, (169 : ℚ) / 2500, (259081 : ℚ) / 2414916, (1194649 : ℚ) / 7064964, (9409 : ℚ) / 34596, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 775, (2 : ℚ) / 291, (4 : ℚ) / 347, (11 : ℚ) / 621, (4 : ℚ) / 151, (5 : ℚ) / 126, (11 : ℚ) / 178, (18 : ℚ) / 175, (49 : ℚ) / 116], (5691 : ℚ) / 32, ⟨355, 18, (11 : ℚ) / 16⟩⟩
]

theorem prevCells_11_P_baseLcm_i1_s4_ok :
    prevCells_11_P_baseLcm_i1_s4.all (checkCellRow 11 ((5691 : ℚ) / 32)) = true := by
  decide +kernel

def lam_11_P_baseLcm_i1_s4 : List (ℕ × ℚ) := [(0, (58698447614948632 : ℚ))]

theorem lam_11_P_baseLcm_i1_s4_ok :
    prevCells_11_P_baseLcm_i1_s4.all (checkCellLambdaRow lam_11_P_baseLcm_i1_s4) = true := by
  decide +kernel

def dmaxW_11_P_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 9, 141, 2, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨350, 18, (77 : ℚ) / 86⟩⟩,
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨334, 18, (42 : ℚ) / 47⟩⟩
]

theorem dmaxW_11_P_baseLcm_i1_s4_ok :
    dmaxW_11_P_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_P_baseLcm lam_11_P_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_11_P_baseLcm_i1_s4 : ℚ := (5691 : ℚ) / 32

def cells_11_P_baseLcm_i2 : List CellRow := [
  ⟨0, 10, 1, (24200 : ℚ) / 31807, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257, (13 : ℚ) / 215, (30 : ℚ) / 299, (104 : ℚ) / 243], (22849 : ℚ) / 129, ⟨354, 18, (32 : ℚ) / 129⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 177.124`). -/
theorem cells_11_P_baseLcm_i2_ok :
            cells_11_P_baseLcm_i2.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i3 : List CellRow := [
  ⟨0, 10, 1, (24200 : ℚ) / 37381, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436, (1338649 : ℚ) / 5171076, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771, (11 : ℚ) / 435, (15 : ℚ) / 398, (7 : ℚ) / 120, (31 : ℚ) / 316, (27 : ℚ) / 62], (14893 : ℚ) / 84, ⟨354, 18, (25 : ℚ) / 42⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 19/16]` (`B ≤ 177.2976`). -/
theorem cells_11_P_baseLcm_i3_ok :
            cells_11_P_baseLcm_i3.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i4 : List CellRow := [
  ⟨0, 10, 1, (24200 : ℚ) / 46287, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284, (1371241 : ℚ) / 4796100, (25 : ℚ) / 36], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314, (19 : ℚ) / 139, (29 : ℚ) / 71], (15247 : ℚ) / 86, ⟨354, 18, (25 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 15/8]` (`B ≤ 177.2907`). -/
theorem cells_11_P_baseLcm_i4_ok :
            cells_11_P_baseLcm_i4.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i5 : List CellRow := [
  ⟨0, 10, 1, (12100 : ℚ) / 42599, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (49 : ℚ) / 900, (60025 : ℚ) / 695556, (279841 : ℚ) / 2056356, (21025 : ℚ) / 79524, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (11 : ℚ) / 530, (5 : ℚ) / 157, (11 : ℚ) / 221, (39 : ℚ) / 304, (43 : ℚ) / 100], (12769 : ℚ) / 72, ⟨354, 18, (25 : ℚ) / 36⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 53/16]` (`B ≤ 177.3472`). -/
theorem cells_11_P_baseLcm_i5_ok :
            cells_11_P_baseLcm_i5.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def cells_11_P_baseLcm_i6 : List CellRow := [
  ⟨0, 10, 1, (4840 : ℚ) / 41489, [(1 : ℚ) / 900, (182329 : ℚ) / 44275716, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 998, (3 : ℚ) / 437, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 269, (24 : ℚ) / 191, (4 : ℚ) / 9], (18519 : ℚ) / 106, ⟨349, 18, (22 : ℚ) / 53⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[53/16, 11/2]` (`B ≤ 174.7075`). -/
theorem cells_11_P_baseLcm_i6_ok :
            cells_11_P_baseLcm_i6.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def tables_11_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (3 : ℚ) / 4, cells_11_P_baseLcm_i0⟩,
  ⟨(3 : ℚ) / 4, (7 : ℚ) / 8, cells_11_P_baseLcm_i1⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_11_P_baseLcm_i2⟩,
  ⟨(1 : ℚ), (19 : ℚ) / 16, cells_11_P_baseLcm_i3⟩,
  ⟨(19 : ℚ) / 16, (15 : ℚ) / 8, cells_11_P_baseLcm_i4⟩,
  ⟨(15 : ℚ) / 8, (53 : ℚ) / 16, cells_11_P_baseLcm_i5⟩,
  ⟨(53 : ℚ) / 16, (11 : ℚ) / 2, cells_11_P_baseLcm_i6⟩
]

theorem tables_11_P_baseLcm_cover :
    checkWCover 11 (tables_11_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_P_baseLcm_all_ok :
    ∀ t ∈ tables_11_P_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
  intro t ht
  simp only [tables_11_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_11_P_baseLcm_i0_ok
  · exact cells_11_P_baseLcm_i1_ok
  · exact cells_11_P_baseLcm_i2_ok
  · exact cells_11_P_baseLcm_i3_ok
  · exact cells_11_P_baseLcm_i4_ok
  · exact cells_11_P_baseLcm_i5_ok
  · exact cells_11_P_baseLcm_i6_ok

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 177.3947`, `B_target = 177.3959`,
`38` primes in `[17..199]`). -/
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
    178 1 60 100 modulus_11_P_baseLcm_p_gt_12 primes_11_P_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 27720`, `B_scen = 177.3947`, `B_target = 177.3959`,
`35` primes in `[47..239]`). -/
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
    178 1 60 100 modulus_11_P_baseLcm_B47 primes_11_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 27720`, `B_scen = 177.3947`, `B_target = 177.3959`,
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
    178 1 60 100 modulus_11_P_baseLcm_B137 primes_11_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_P_baseLcm

/-! ### `n = 11` (`k = 12`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2725`, `3` intervals) -/

section Track_11_B_baseLcm

def B_scen_11_B_baseLcm : ℚ := (19797 : ℚ) / 122
def B_target_11_B_baseLcm : ℚ := (64909 : ℚ) / 400
theorem B_scen_le_target_11_B_baseLcm : B_scen_11_B_baseLcm ≤ B_target_11_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_12` (`35` primes, `[17..191]`). -/
def primes_11_B_baseLcm_p_gt_12 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167,
  173, 179, 191
]
def NQ_11_B_baseLcm_p_gt_12 : ℕ := 1208036596224340823807177665721071307665746703941319117935901256689
def modulus_11_B_baseLcm_p_gt_12 : ℕ := 33486774447338727635934964893788096648494498633253365949183182835419080

theorem primes_11_B_baseLcm_p_gt_12_prod_eq : (primes_11_B_baseLcm_p_gt_12.prod : ℕ) = NQ_11_B_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_B_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 163 4 18 100 modulus_11_B_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_p_gt_12 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 163 4 18 100 modulus_11_B_baseLcm_p_gt_12
    primes_11_B_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`32` primes, `[47..227]`). -/
def primes_11_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 197, 199, 211, 227
]
def NQ_11_B_baseLcm_B47 : ℕ := 1079993843310959869835903982406641851986228257838655063385977224259
def modulus_11_B_baseLcm_B47 : ℕ := 29937429336579807591851258392312112137058247307287518357059288656459480

theorem primes_11_B_baseLcm_B47_prod_eq : (primes_11_B_baseLcm_B47.prod : ℕ) = NQ_11_B_baseLcm_B47 := by decide +kernel

theorem primes_11_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 163 64 291 25600 modulus_11_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B47 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 163 64 291 25600 modulus_11_B_baseLcm_B47
    primes_11_B_baseLcm_B47_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B137` (`29` primes, `[137..311]`). -/
def primes_11_B_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 281, 283, 311
]
def NQ_11_B_baseLcm_B137 : ℕ := 14891787485142720630594564041838464553785610608357460064900972032817
def modulus_11_B_baseLcm_B137 : ℕ := 412800349088156215880081315239762237430937126063668792999054944749687240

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
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259, (19 : ℚ) / 246, (38 : ℚ) / 369], (8641 : ℚ) / 57, ⟨303, 18, (11 : ℚ) / 57⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302, (19 : ℚ) / 246, (38 : ℚ) / 369], (8804 : ℚ) / 59, ⟨298, 18, (26 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217, (17 : ℚ) / 302, (19 : ℚ) / 246, (38 : ℚ) / 369], (26049 : ℚ) / 176, ⟨296, 18, (1 : ℚ) / 88⟩⟩,
  ⟨3, 7, 27, (261360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302], (21993 : ℚ) / 142, ⟨309, 18, (54 : ℚ) / 71⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302], (4573 : ℚ) / 29, ⟨315, 18, (11 : ℚ) / 29⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 113], (14527 : ℚ) / 92, ⟨315, 18, (37 : ℚ) / 46⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (11 : ℚ) / 137, (44 : ℚ) / 411], (10107 : ℚ) / 65, ⟨310, 18, (64 : ℚ) / 65⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 258, (17 : ℚ) / 253, (21 : ℚ) / 223], (10324 : ℚ) / 67, ⟨308, 18, (12 : ℚ) / 67⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259, (21 : ℚ) / 223], (18839 : ℚ) / 124, ⟨303, 18, (53 : ℚ) / 62⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302, (21 : ℚ) / 223], (20339 : ℚ) / 136, ⟨299, 18, (7 : ℚ) / 68⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217, (17 : ℚ) / 302, (21 : ℚ) / 223], (37243 : ℚ) / 250, ⟨297, 18, (118 : ℚ) / 125⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (7318 : ℚ) / 49, ⟨298, 18, (34 : ℚ) / 49⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (7731 : ℚ) / 49, ⟨315, 18, (27 : ℚ) / 49⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (15 : ℚ) / 161], (11435 : ℚ) / 74, ⟨309, 18, (2 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 258, (17 : ℚ) / 253], (14957 : ℚ) / 97, ⟨308, 18, (38 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259], (5336 : ℚ) / 35, ⟨304, 18, (32 : ℚ) / 35⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302], (6210 : ℚ) / 41, ⟨302, 18, (38 : ℚ) / 41⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217, (17 : ℚ) / 302], (25392 : ℚ) / 169, ⟨300, 18, (84 : ℚ) / 169⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491], (19199 : ℚ) / 128, ⟨299, 18, (63 : ℚ) / 64⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491], (10629 : ℚ) / 70, ⟨303, 18, (24 : ℚ) / 35⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (16 : ℚ) / 261], (10835 : ℚ) / 72, ⟨300, 18, (35 : ℚ) / 36⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (16 : ℚ) / 481, (11 : ℚ) / 248], (68729 : ℚ) / 452, ⟨304, 18, (25 : ℚ) / 226⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288], (17171 : ℚ) / 114, ⟨301, 18, (14 : ℚ) / 57⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217], (7321 : ℚ) / 49, ⟨298, 18, (40 : ℚ) / 49⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551], (4398 : ℚ) / 31, ⟨283, 18, (23 : ℚ) / 31⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551], (14300 : ℚ) / 97, ⟨294, 18, (82 : ℚ) / 97⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (17 : ℚ) / 417], (12093 : ℚ) / 82, ⟨294, 18, (39 : ℚ) / 41⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (8 : ℚ) / 807, (14 : ℚ) / 635, (56 : ℚ) / 1905], (18987 : ℚ) / 130, ⟨292, 18, (7 : ℚ) / 65⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603], (33495 : ℚ) / 226, ⟨296, 18, (47 : ℚ) / 113⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614], (25917 : ℚ) / 184, ⟨281, 18, (65 : ℚ) / 92⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614], (34421 : ℚ) / 242, ⟨284, 18, (57 : ℚ) / 121⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (8 : ℚ) / 807, (46 : ℚ) / 1703], (22961 : ℚ) / 158, ⟨290, 18, (51 : ℚ) / 79⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 799, (6 : ℚ) / 379, (8 : ℚ) / 379], (18151 : ℚ) / 125, ⟨290, 18, (52 : ℚ) / 125⟩⟩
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
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737, (23 : ℚ) / 273, (51 : ℚ) / 454], (8608 : ℚ) / 57, ⟨302, 18, (2 : ℚ) / 57⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215, (23 : ℚ) / 273, (51 : ℚ) / 454], (16647 : ℚ) / 112, ⟨297, 18, (15 : ℚ) / 56⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337, (11 : ℚ) / 215, (23 : ℚ) / 273, (51 : ℚ) / 454], (26305 : ℚ) / 178, ⟨295, 18, (50 : ℚ) / 89⟩⟩,
  ⟨3, 7, 27, (326700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (18363 : ℚ) / 116, ⟨316, 18, (35 : ℚ) / 58⟩⟩,
  ⟨3, 7, 45, (544500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (62189 : ℚ) / 386, ⟨322, 18, (43 : ℚ) / 193⟩⟩,
  ⟨3, 7, 125, (1512500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (7 : ℚ) / 51], (22905 : ℚ) / 142, ⟨322, 18, (43 : ℚ) / 71⟩⟩,
  ⟨3, 7, 125, (1512500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (15 : ℚ) / 206, (10 : ℚ) / 103], (5399 : ℚ) / 34, ⟨317, 18, (10 : ℚ) / 17⟩⟩,
  ⟨3, 7, 147, (1778700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (7 : ℚ) / 155, (28 : ℚ) / 465, (13 : ℚ) / 151], (20453 : ℚ) / 130, ⟨314, 18, (43 : ℚ) / 65⟩⟩,
  ⟨3, 7, 147, (1778700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737, (13 : ℚ) / 151], (8055 : ℚ) / 52, ⟨309, 18, (21 : ℚ) / 26⟩⟩,
  ⟨3, 7, 147, (1778700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215, (13 : ℚ) / 151], (22573 : ℚ) / 148, ⟨305, 18, (3 : ℚ) / 74⟩⟩,
  ⟨3, 7, 165, (1996500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964, (143641 : ℚ) / 636804], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337, (11 : ℚ) / 215, (13 : ℚ) / 151], (11575 : ℚ) / 76, ⟨304, 18, (23 : ℚ) / 38⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337], (12513 : ℚ) / 82, ⟨305, 18, (8 : ℚ) / 41⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337], (30917 : ℚ) / 192, ⟨322, 18, (5 : ℚ) / 96⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (15 : ℚ) / 179], (10723 : ℚ) / 68, ⟨315, 18, (13 : ℚ) / 34⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (7 : ℚ) / 155, (28 : ℚ) / 465], (19505 : ℚ) / 124, ⟨314, 18, (37 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737], (17393 : ℚ) / 112, ⟨310, 18, (33 : ℚ) / 56⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215], (14195 : ℚ) / 92, ⟨308, 18, (27 : ℚ) / 46⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337, (11 : ℚ) / 215], (12889 : ℚ) / 84, ⟨306, 18, (37 : ℚ) / 42⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139], (11443 : ℚ) / 75, ⟨305, 18, (11 : ℚ) / 75⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139], (14207 : ℚ) / 92, ⟨308, 18, (39 : ℚ) / 46⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (9 : ℚ) / 166], (28469 : ℚ) / 186, ⟨306, 18, (11 : ℚ) / 93⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (7 : ℚ) / 240, (7 : ℚ) / 180], (25943 : ℚ) / 168, ⟨308, 18, (71 : ℚ) / 84⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389], (18963 : ℚ) / 124, ⟨305, 18, (53 : ℚ) / 62⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638, (11 : ℚ) / 337], (10189 : ℚ) / 67, ⟨304, 18, (10 : ℚ) / 67⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058], (11789 : ℚ) / 82, ⟨287, 18, (22 : ℚ) / 41⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058], (3733 : ℚ) / 25, ⟨298, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (17 : ℚ) / 480], (13127 : ℚ) / 88, ⟨298, 18, (15 : ℚ) / 44⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (4 : ℚ) / 411, (7 : ℚ) / 366, (14 : ℚ) / 549], (4727 : ℚ) / 32, ⟨295, 18, (7 : ℚ) / 16⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (8 : ℚ) / 605, (7 : ℚ) / 397, (15 : ℚ) / 638], (18325 : ℚ) / 122, ⟨300, 18, (25 : ℚ) / 61⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (4395 : ℚ) / 31, ⟨283, 18, (17 : ℚ) / 31⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (16463 : ℚ) / 115, ⟨286, 18, (36 : ℚ) / 115⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (4 : ℚ) / 411, (8 : ℚ) / 347], (8924 : ℚ) / 61, ⟨292, 18, (36 : ℚ) / 61⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 356, (5 : ℚ) / 267], (5861 : ℚ) / 40, ⟨293, 18, (1 : ℚ) / 20⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 23/8]` (`B ≤ 162.2705`). -/
theorem cells_11_B_baseLcm_i1_ok :
            cells_11_B_baseLcm_i1.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def prevCells_11_B_baseLcm_i1_s5 : List CellRow := [
  ⟨2, 8, 9, (27225 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (7 : ℚ) / 223, (9 : ℚ) / 215, (22 : ℚ) / 235], (20955 : ℚ) / 128, ⟨327, 18, (27 : ℚ) / 64⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (7 : ℚ) / 223, (9 : ℚ) / 215, (29 : ℚ) / 140], (17026 : ℚ) / 105, ⟨324, 18, (32 : ℚ) / 105⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1288225 : ℚ) / 5788836, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337, (19 : ℚ) / 179, (31 : ℚ) / 219], (9217 : ℚ) / 58, ⟨317, 18, (24 : ℚ) / 29⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (3 : ℚ) / 44, (1 : ℚ) / 11, (4 : ℚ) / 33], (12682 : ℚ) / 81, ⟨313, 18, (11 : ℚ) / 81⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (18 : ℚ) / 443, (11 : ℚ) / 203, (15 : ℚ) / 169, (20 : ℚ) / 169], (2010 : ℚ) / 13, ⟨309, 18, (3 : ℚ) / 13⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (6 : ℚ) / 227, (8 : ℚ) / 227, (25 : ℚ) / 532, (15 : ℚ) / 169, (20 : ℚ) / 169], (13119 : ℚ) / 86, ⟨305, 18, (4 : ℚ) / 43⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (7 : ℚ) / 709, (1 : ℚ) / 55, (4 : ℚ) / 165, (14 : ℚ) / 433, (31 : ℚ) / 719, (15 : ℚ) / 169, (20 : ℚ) / 169], (35880 : ℚ) / 239, ⟨300, 18, (60 : ℚ) / 239⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (2 : ℚ) / 151, (5 : ℚ) / 283, (20 : ℚ) / 849, (43 : ℚ) / 1369, (49 : ℚ) / 1170, (15 : ℚ) / 169, (20 : ℚ) / 169], (17599 : ℚ) / 118, ⟨298, 18, (17 : ℚ) / 59⟩⟩,
  ⟨3, 7, 27, (326700 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (7 : ℚ) / 223, (9 : ℚ) / 215], (10253 : ℚ) / 64, ⟨320, 18, (13 : ℚ) / 32⟩⟩,
  ⟨3, 7, 45, (544500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (7 : ℚ) / 223, (9 : ℚ) / 215], (13041 : ℚ) / 80, ⟨326, 18, (1 : ℚ) / 40⟩⟩,
  ⟨3, 7, 125, (1512500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337, (20 : ℚ) / 149], (19765 : ℚ) / 122, ⟨324, 18, (1 : ℚ) / 61⟩⟩,
  ⟨3, 7, 125, (1512500 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (49 : ℚ) / 685, (130 : ℚ) / 1363], (26489 : ℚ) / 166, ⟨319, 18, (12 : ℚ) / 83⟩⟩,
  ⟨3, 7, 147, (1778700 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (18 : ℚ) / 443, (11 : ℚ) / 203, (22 : ℚ) / 235], (9041 : ℚ) / 57, ⟨317, 18, (13 : ℚ) / 57⟩⟩,
  ⟨3, 7, 147, (1778700 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (6 : ℚ) / 227, (8 : ℚ) / 227, (25 : ℚ) / 532, (22 : ℚ) / 235], (1722 : ℚ) / 11, ⟨313, 18, (1 : ℚ) / 11⟩⟩,
  ⟨3, 7, 147, (1778700 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (7 : ℚ) / 709, (1 : ℚ) / 55, (4 : ℚ) / 165, (14 : ℚ) / 433, (31 : ℚ) / 719, (22 : ℚ) / 235], (40997 : ℚ) / 266, ⟨308, 18, (33 : ℚ) / 133⟩⟩,
  ⟨3, 7, 165, (1996500 : ℚ) / 3937, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084, (1288225 : ℚ) / 5788836], [(1 : ℚ) / 900, (2 : ℚ) / 151, (5 : ℚ) / 283, (20 : ℚ) / 849, (43 : ℚ) / 1369, (49 : ℚ) / 1170, (22 : ℚ) / 235], (40905 : ℚ) / 266, ⟨307, 18, (74 : ℚ) / 133⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337], (26347 : ℚ) / 172, ⟨306, 18, (31 : ℚ) / 86⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337], (3717 : ℚ) / 23, ⟨323, 18, (5 : ℚ) / 23⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (23 : ℚ) / 314], (11449 : ℚ) / 72, ⟨318, 18, (1 : ℚ) / 36⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (18 : ℚ) / 443, (11 : ℚ) / 203], (7475 : ℚ) / 47, ⟨318, 18, (4 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (6 : ℚ) / 227, (8 : ℚ) / 227, (25 : ℚ) / 532], (10703 : ℚ) / 68, ⟨314, 18, (27 : ℚ) / 34⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (7 : ℚ) / 709, (1 : ℚ) / 55, (4 : ℚ) / 165, (14 : ℚ) / 433, (31 : ℚ) / 719], (10476 : ℚ) / 67, ⟨312, 18, (48 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (1100401 : ℚ) / 8538084], [(1 : ℚ) / 900, (2 : ℚ) / 151, (5 : ℚ) / 283, (20 : ℚ) / 849, (43 : ℚ) / 1369, (49 : ℚ) / 1170], (10721 : ℚ) / 69, ⟨310, 18, (52 : ℚ) / 69⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139], (28487 : ℚ) / 186, ⟨306, 18, (29 : ℚ) / 93⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139], (23251 : ℚ) / 150, ⟨310, 18, (1 : ℚ) / 75⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (9 : ℚ) / 166], (18437 : ℚ) / 120, ⟨307, 18, (17 : ℚ) / 60⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (7 : ℚ) / 240, (7 : ℚ) / 180], (25419 : ℚ) / 164, ⟨309, 18, (81 : ℚ) / 82⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 709, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389], (22565 : ℚ) / 147, ⟨307, 18, (1 : ℚ) / 147⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 528, (7 : ℚ) / 396, (7 : ℚ) / 297, (11 : ℚ) / 337], (2443 : ℚ) / 16, ⟨305, 18, (3 : ℚ) / 8⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545], (13569 : ℚ) / 94, ⟨288, 18, (33 : ℚ) / 47⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545], (10793 : ℚ) / 72, ⟨299, 18, (29 : ℚ) / 36⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (17 : ℚ) / 480], (17969 : ℚ) / 120, ⟨299, 18, (29 : ℚ) / 60⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 709, (7 : ℚ) / 366, (14 : ℚ) / 549], (16609 : ℚ) / 112, ⟨296, 18, (33 : ℚ) / 56⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 528, (7 : ℚ) / 396, (7 : ℚ) / 297], (35593 : ℚ) / 236, ⟨301, 18, (75 : ℚ) / 118⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (7829 : ℚ) / 55, ⟨284, 18, (38 : ℚ) / 55⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (25871 : ℚ) / 180, ⟨287, 18, (41 : ℚ) / 90⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 709, (8 : ℚ) / 347], (4553 : ℚ) / 31, ⟨293, 18, (23 : ℚ) / 31⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (8 : ℚ) / 567, (13 : ℚ) / 691], (4561 : ℚ) / 31, ⟨294, 18, (8 : ℚ) / 31⟩⟩
]

theorem prevCells_11_B_baseLcm_i1_s5_ok :
    prevCells_11_B_baseLcm_i1_s5.all (checkCellRow 11 ((20955 : ℚ) / 128)) = true := by
  decide +kernel

def lam_11_B_baseLcm_i1_s5 : List (ℕ × ℚ) := [(2, (2504899202473196 : ℚ)), (3, (1172506009668305 : ℚ)), (4, (655566908296327 : ℚ)), (5, (149788284684918 : ℚ)), (6, (52384169738058 : ℚ)), (7, (19820655729061 : ℚ))]

theorem lam_11_B_baseLcm_i1_s5_ok_p1 :
    (prevCells_11_B_baseLcm_i1_s5.take 19).all (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) = true := by
  decide +kernel

theorem lam_11_B_baseLcm_i1_s5_ok_p2 :
    (prevCells_11_B_baseLcm_i1_s5.drop 19).all (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) = true := by
  decide +kernel

theorem lam_11_B_baseLcm_i1_s5_ok :
    prevCells_11_B_baseLcm_i1_s5.all (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) = true :=
  StagedCells.list_all_of_split 19 prevCells_11_B_baseLcm_i1_s5 (checkCellLambdaRow lam_11_B_baseLcm_i1_s5) lam_11_B_baseLcm_i1_s5_ok_p1 lam_11_B_baseLcm_i1_s5_ok_p2

def dmaxW_11_B_baseLcm_i1_s5 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨308, 18, (33 : ℚ) / 64⟩⟩
]

theorem dmaxW_11_B_baseLcm_i1_s5_ok :
    dmaxW_11_B_baseLcm_i1_s5.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_B_baseLcm lam_11_B_baseLcm_i1_s5) = true := by
  decide +kernel

def B_prior_11_B_baseLcm_i1_s5 : ℚ := (20955 : ℚ) / 128

def pdW_11_B_baseLcm_i1_s5 : List PddWitness := [
  ⟨1, 9, 141, (5 : ℚ) / 3, ⟨325, 18, (47 : ℚ) / 78⟩, 164, 1, 28, 100⟩,
  ⟨7, 2, 166, (52 : ℚ), ⟨320, 18, (13 : ℚ) / 53⟩, 164, 1, 28, 100⟩,
  ⟨7, 3, 166, (110 : ℚ), ⟨313, 18, (21 : ℚ) / 22⟩, 164, 1, 28, 100⟩,
  ⟨7, 4, 166, (201 : ℚ), ⟨309, 18, (13 : ℚ) / 87⟩, 164, 1, 28, 100⟩,
  ⟨8, 2, 113, (60 : ℚ), ⟨319, 18, (27 : ℚ) / 29⟩, 164, 1, 28, 100⟩,
  ⟨8, 3, 113, (136 : ℚ), ⟨313, 18, (35 : ℚ) / 39⟩, 164, 1, 28, 100⟩
]

theorem pdW_11_B_baseLcm_i1_s5_ok :
    pdW_11_B_baseLcm_i1_s5.all (checkPddWitnessRowQ 128 11 B_prior_11_B_baseLcm_i1_s5 StagedCellsLow.sharpM_11 lam_11_B_baseLcm_i1_s5 NQ_11_B_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_B_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 9, (435600 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234, (7 : ℚ) / 87], (12739 : ℚ) / 80, ⟨318, 18, (19 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234, (37 : ℚ) / 180], (21023 : ℚ) / 134, ⟨313, 18, (52 : ℚ) / 67⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (21 : ℚ) / 194, (14 : ℚ) / 97], (16967 : ℚ) / 110, ⟨308, 18, (27 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (6 : ℚ) / 89, (8 : ℚ) / 89, (122 : ℚ) / 975], (23039 : ℚ) / 152, ⟨303, 18, (11 : ℚ) / 76⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (8 : ℚ) / 193, (11 : ℚ) / 199, (7 : ℚ) / 87, (122 : ℚ) / 975], (7014 : ℚ) / 47, ⟨298, 18, (22 : ℚ) / 47⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923, (7 : ℚ) / 87, (122 : ℚ) / 975], (22339 : ℚ) / 152, ⟨293, 18, (71 : ℚ) / 76⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (5 : ℚ) / 516, (8 : ℚ) / 453, (11 : ℚ) / 467, (25 : ℚ) / 796, (11 : ℚ) / 234, (7 : ℚ) / 87, (122 : ℚ) / 975], (11591 : ℚ) / 80, ⟨289, 18, (31 : ℚ) / 40⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 234, (7 : ℚ) / 87, (122 : ℚ) / 975], (19021 : ℚ) / 132, ⟨288, 18, (13 : ℚ) / 66⟩⟩,
  ⟨3, 7, 27, (19800 : ℚ) / 619, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (19559 : ℚ) / 126, ⟨310, 18, (29 : ℚ) / 63⟩⟩,
  ⟨3, 7, 45, (33000 : ℚ) / 619, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (19913 : ℚ) / 126, ⟨316, 18, (5 : ℚ) / 63⟩⟩,
  ⟨3, 7, 125, (275000 : ℚ) / 1857, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (13 : ℚ) / 102], (8225 : ℚ) / 52, ⟨316, 18, (9 : ℚ) / 26⟩⟩,
  ⟨3, 7, 125, (275000 : ℚ) / 1857, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (6 : ℚ) / 89, (8 : ℚ) / 89], (4824 : ℚ) / 31, ⟨311, 18, (7 : ℚ) / 31⟩⟩,
  ⟨3, 7, 147, (107800 : ℚ) / 619, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (8 : ℚ) / 193, (11 : ℚ) / 199, (7 : ℚ) / 87], (45479 : ℚ) / 295, ⟨308, 18, (98 : ℚ) / 295⟩⟩,
  ⟨3, 7, 147, (107800 : ℚ) / 619, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923, (7 : ℚ) / 87], (34633 : ℚ) / 228, ⟨303, 18, (91 : ℚ) / 114⟩⟩,
  ⟨3, 7, 147, (107800 : ℚ) / 619, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (5 : ℚ) / 516, (8 : ℚ) / 453, (11 : ℚ) / 467, (25 : ℚ) / 796, (11 : ℚ) / 234, (7 : ℚ) / 87], (9139 : ℚ) / 61, ⟨299, 18, (39 : ℚ) / 61⟩⟩,
  ⟨3, 7, 165, (121000 : ℚ) / 619, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 234, (7 : ℚ) / 87], (62261 : ℚ) / 416, ⟨299, 18, (69 : ℚ) / 208⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 10217, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (29611 : ℚ) / 196, ⟨302, 18, (15 : ℚ) / 98⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 10217, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (14834 : ℚ) / 93, ⟨319, 18, (1 : ℚ) / 93⟩⟩,
  ⟨4, 6, 875, (21175000 : ℚ) / 10217, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (62 : ℚ) / 807], (17958 : ℚ) / 115, ⟨312, 18, (36 : ℚ) / 115⟩⟩,
  ⟨4, 6, 1225, (29645000 : ℚ) / 10217, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (8 : ℚ) / 193, (11 : ℚ) / 199], (38633 : ℚ) / 248, ⟨311, 18, (69 : ℚ) / 124⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 10217, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923], (9390 : ℚ) / 61, ⟨307, 18, (53 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 10217, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (5 : ℚ) / 516, (8 : ℚ) / 453, (11 : ℚ) / 467, (25 : ℚ) / 796, (11 : ℚ) / 234], (9041 : ℚ) / 59, ⟨306, 18, (28 : ℚ) / 59⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 10217, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 234], (23477 : ℚ) / 154, ⟨304, 18, (69 : ℚ) / 77⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 511, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (24151 : ℚ) / 158, ⟨305, 18, (56 : ℚ) / 79⟩⟩,
  ⟨5, 5, 4375, (1512500 : ℚ) / 73, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (9437 : ℚ) / 61, ⟨309, 18, (25 : ℚ) / 61⟩⟩,
  ⟨5, 5, 8575, (2964500 : ℚ) / 73, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (9 : ℚ) / 181], (20551 : ℚ) / 134, ⟨306, 18, (49 : ℚ) / 67⟩⟩,
  ⟨5, 5, 16807, (5810420 : ℚ) / 73, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (11 : ℚ) / 406, (22 : ℚ) / 609], (6040 : ℚ) / 39, ⟨309, 18, (29 : ℚ) / 39⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 511, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (5 : ℚ) / 516, (8 : ℚ) / 453, (11 : ℚ) / 467, (25 : ℚ) / 796], (14294 : ℚ) / 93, ⟨307, 18, (37 : ℚ) / 93⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 511, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764], (15291 : ℚ) / 100, ⟨305, 18, (41 : ℚ) / 50⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71], (8961 : ℚ) / 62, ⟨289, 18, (2 : ℚ) / 31⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71], (14258 : ℚ) / 95, ⟨300, 18, (16 : ℚ) / 95⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275, (28 : ℚ) / 839], (15307 : ℚ) / 102, ⟨300, 18, (7 : ℚ) / 51⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (5 : ℚ) / 516, (7 : ℚ) / 382, (12 : ℚ) / 491], (2233 : ℚ) / 15, ⟨297, 18, (11 : ℚ) / 15⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (8 : ℚ) / 627, (9 : ℚ) / 529, (12 : ℚ) / 529], (13479 : ℚ) / 89, ⟨302, 18, (80 : ℚ) / 89⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (7829 : ℚ) / 55, ⟨284, 18, (38 : ℚ) / 55⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (25871 : ℚ) / 180, ⟨287, 18, (41 : ℚ) / 90⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (87025 : ℚ) / 8054244, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (5 : ℚ) / 516, (7 : ℚ) / 306], (8821 : ℚ) / 60, ⟨294, 18, (1 : ℚ) / 30⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (11 : ℚ) / 788, (11 : ℚ) / 591], (11338 : ℚ) / 77, ⟨294, 18, (38 : ℚ) / 77⟩⟩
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
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2725`,
`35` primes in `[17..191]`). -/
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
    163 4 18 100 modulus_11_B_baseLcm_p_gt_12 primes_11_B_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2725`,
`32` primes in `[47..227]`). -/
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
    163 64 291 25600 modulus_11_B_baseLcm_B47 primes_11_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.2725`,
`29` primes in `[137..311]`). -/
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

/-! ### `n = 12` (`k = 13`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 222.899`, `B_target = 222.9016`, `8` intervals) -/

section Track_12_P_baseLcm

def B_scen_12_P_baseLcm : ℚ := (46363 : ℚ) / 208
def B_target_12_P_baseLcm : ℚ := (278627 : ℚ) / 1250
theorem B_scen_le_target_12_P_baseLcm : B_scen_12_P_baseLcm ≤ B_target_12_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_13` (`46` primes, `[17..257]`). -/
def primes_12_P_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 241, 257
]
def NQ_12_P_baseLcm_p_gt_13 : ℕ := 41113534239632318277221771812047597524998107098072866383193984305532966932800537993599615471
def modulus_12_P_baseLcm_p_gt_13 : ℕ := 14815673198593902214379637690189472244108317873861538129847784184341859963904001871373557431129560

theorem primes_12_P_baseLcm_p_gt_13_prod_eq : (primes_12_P_baseLcm_p_gt_13.prod : ℕ) = NQ_12_P_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_P_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 223 1 9 100 modulus_12_P_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_p_gt_13 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 223 1 9 100 modulus_12_P_baseLcm_p_gt_13
    primes_12_P_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B157` (`38` primes, `[157..389]`). -/
def primes_12_P_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353, 359, 373, 389
]
def NQ_12_P_baseLcm_B157 : ℕ := 21344107274502003107674058808106841689706170066037790280020409093752116009975703315953530933
def modulus_12_P_baseLcm_B157 : ℕ := 7691562497439541839881423832089381471302515444997378105308154621024512525354844446937014407015880

theorem primes_12_P_baseLcm_B157_prod_eq : (primes_12_P_baseLcm_B157.prod : ℕ) = NQ_12_P_baseLcm_B157 := by decide +kernel

theorem primes_12_P_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 223 1 9 100 modulus_12_P_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B157 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 223 1 9 100 modulus_12_P_baseLcm_B157
    primes_12_P_baseLcm_B157_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B167` (`38` primes, `[167..401]`). -/
def primes_12_P_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 389, 401
]
def NQ_12_P_baseLcm_B167 : ℕ := 122744255217327821943146739580815895078308308784673654102604960536916011755699047708136973421
def modulus_12_P_baseLcm_B167 : ℕ := 44232119810116253915432359075342815950419182153644997992414723579083053996283708832104239741991560

theorem primes_12_P_baseLcm_B167_prod_eq : (primes_12_P_baseLcm_B167.prod : ℕ) = NQ_12_P_baseLcm_B167 := by decide +kernel

theorem primes_12_P_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 223 1 9 100 modulus_12_P_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B167 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 223 1 9 100 modulus_12_P_baseLcm_B167
    primes_12_P_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_P_baseLcm_i0 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (25 : ℚ) / 2704, (2402500 : ℚ) / 133564249, (3161284 : ℚ) / 101505625, (1444 : ℚ) / 28561, (1153476 : ℚ) / 14707225, (81 : ℚ) / 676, (93636 : ℚ) / 511225, (6687396 : ℚ) / 23261329, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 747, (5 : ℚ) / 572, (22 : ℚ) / 1673, (15 : ℚ) / 773, (9 : ℚ) / 323, (6 : ℚ) / 145, (19 : ℚ) / 300, (17 : ℚ) / 163, (206 : ℚ) / 481], (46363 : ℚ) / 208, ⟨445, 18, (83 : ℚ) / 104⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 222.899`). -/
theorem cells_12_P_baseLcm_i0_ok :
            cells_12_P_baseLcm_i0.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def prevCells_12_P_baseLcm_i0_s6 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (25 : ℚ) / 2704, (2402500 : ℚ) / 133564249, (3161284 : ℚ) / 101505625, (1444 : ℚ) / 28561, (1153476 : ℚ) / 14707225, (81 : ℚ) / 676, (5476 : ℚ) / 38025, (400 : ℚ) / 1521, (121 : ℚ) / 169], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (4 : ℚ) / 747, (5 : ℚ) / 572, (11 : ℚ) / 842, (5 : ℚ) / 287, (20 : ℚ) / 861, (7 : ℚ) / 226, (14 : ℚ) / 339, (22 : ℚ) / 185, (24 : ℚ) / 53], (3195 : ℚ) / 14, ⟨456, 18, (3 : ℚ) / 7⟩⟩
]

theorem prevCells_12_P_baseLcm_i0_s6_ok :
    prevCells_12_P_baseLcm_i0_s6.all (checkCellRow 12 ((3195 : ℚ) / 14)) = true := by
  decide +kernel

def lam_12_P_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (21756010238122704333 : ℚ))]

theorem lam_12_P_baseLcm_i0_s6_ok :
    prevCells_12_P_baseLcm_i0_s6.all (checkCellLambdaRow lam_12_P_baseLcm_i0_s6) = true := by
  decide +kernel

def dmaxW_12_P_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨431, 18, (40 : ℚ) / 49⟩⟩
]

theorem dmaxW_12_P_baseLcm_i0_s6_ok :
    dmaxW_12_P_baseLcm_i0_s6.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_P_baseLcm lam_12_P_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_12_P_baseLcm_i0_s6 : ℚ := (3195 : ℚ) / 14

def pdW_12_P_baseLcm_i0_s6 : List PddWitness := [
  ⟨1, 10, 154, (5 : ℚ) / 2, ⟨453, 18, (67 : ℚ) / 80⟩, 229, 1, 78, 100⟩,
  ⟨9, 2, 72, (4723 : ℚ), ⟨447, 18, (30 : ℚ) / 47⟩, 229, 1, 78, 100⟩,
  ⟨9, 3, 72, (7543 : ℚ), ⟨442, 18, (43 : ℚ) / 68⟩, 229, 1, 78, 100⟩,
  ⟨10, 2, 13, (4218 : ℚ), ⟨447, 18, (106 : ℚ) / 153⟩, 229, 1, 78, 100⟩
]

theorem pdW_12_P_baseLcm_i0_s6_ok :
    pdW_12_P_baseLcm_i0_s6.all (checkPddWitnessRowQ 128 12 B_prior_12_P_baseLcm_i0_s6 StagedCellsLow.sharpM_12 lam_12_P_baseLcm_i0_s6 NQ_12_P_baseLcm_p_gt_13 facsBase_12) = true := by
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
  ⟨0, 11, 1, (5760 : ℚ) / 24589, [(306916 : ℚ) / 325116961, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3572100 : ℚ) / 87366409, (4268356 : ℚ) / 67289209, (4955076 : ℚ) / 51308569, (352836 : ℚ) / 2393209, (39204 : ℚ) / 142129, (121 : ℚ) / 169], [(2 : ℚ) / 2119, (2 : ℚ) / 679, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (5 : ℚ) / 329, (11 : ℚ) / 488, (11 : ℚ) / 332, (3 : ℚ) / 59, (19 : ℚ) / 148, (11 : ℚ) / 25], (9361 : ℚ) / 42, ⟨445, 18, (16 : ℚ) / 21⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[2/1, 13/4]` (`B ≤ 222.881`). -/
theorem cells_12_P_baseLcm_i6_ok :
            cells_12_P_baseLcm_i6.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def cells_12_P_baseLcm_i7 : List CellRow := [
  ⟨0, 11, 1, (960 : ℚ) / 9691, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (400 : ℚ) / 1521, (121 : ℚ) / 169], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 113, (24 : ℚ) / 53], (23723 : ℚ) / 108, ⟨439, 18, (17 : ℚ) / 54⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/4, 6/1]` (`B ≤ 219.6574`). -/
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
  ⟨(2 : ℚ), (13 : ℚ) / 4, cells_12_P_baseLcm_i6⟩,
  ⟨(13 : ℚ) / 4, (6 : ℚ), cells_12_P_baseLcm_i7⟩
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
(`D = 360360`, `B_scen = 222.899`, `B_target = 222.9016`,
`46` primes in `[17..257]`). -/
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
    223 1 9 100 modulus_12_P_baseLcm_p_gt_13 primes_12_P_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B157`
(`D = 360360`, `B_scen = 222.899`, `B_target = 222.9016`,
`38` primes in `[157..389]`). -/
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
    223 1 9 100 modulus_12_P_baseLcm_B157 primes_12_P_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B167`
(`D = 360360`, `B_scen = 222.899`, `B_target = 222.9016`,
`38` primes in `[167..401]`). -/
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
    223 1 9 100 modulus_12_P_baseLcm_B167 primes_12_P_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_P_baseLcm

/-! ### `n = 12` (`k = 13`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2492`, `3` intervals) -/

section Track_12_B_baseLcm

def B_scen_12_B_baseLcm : ℚ := (25447 : ℚ) / 124
def B_target_12_B_baseLcm : ℚ := (513123 : ℚ) / 2500
theorem B_scen_le_target_12_B_baseLcm : B_scen_12_B_baseLcm ≤ B_target_12_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_13` (`43` primes, `[17..233]`). -/
def primes_12_B_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 229, 233
]
def NQ_12_B_baseLcm_p_gt_13 : ℕ := 2924211552440227794152760440465161987109262232290525308059154346443189639607543375829
def modulus_12_B_baseLcm_p_gt_13 : ℕ := 1053768875037360487900888752326025773674693738028213700012196860284267818528974330913738440

theorem primes_12_B_baseLcm_p_gt_13_prod_eq : (primes_12_B_baseLcm_p_gt_13.prod : ℕ) = NQ_12_B_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_B_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 206 1 75 100 modulus_12_B_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_p_gt_13 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 206 1 75 100 modulus_12_B_baseLcm_p_gt_13
    primes_12_B_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B157` (`35` primes, `[157..359]`). -/
def primes_12_B_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 359
]
def NQ_12_B_baseLcm_B157 : ℕ := 416720491318916715452188344768850473393507921486727815432103124951658616143407968813
def modulus_12_B_baseLcm_B157 : ℕ := 150169396251684827580350591920902956592084514586957235569112682107579698913438495641452680

theorem primes_12_B_baseLcm_B157_prod_eq : (primes_12_B_baseLcm_B157.prod : ℕ) = NQ_12_B_baseLcm_B157 := by decide +kernel

theorem primes_12_B_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 206 4 187 1000 modulus_12_B_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B157 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 206 4 187 1000 modulus_12_B_baseLcm_B157
    primes_12_B_baseLcm_B157_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B167` (`35` primes, `[167..389]`). -/
def primes_12_B_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  359, 373, 389
]
def NQ_12_B_baseLcm_B167 : ℕ := 2362740538818368124026656725447457978897964865927855333349688059126677747120474621971
def modulus_12_B_baseLcm_B167 : ℕ := 851437180568587137174246017582245957275670619085761947925893588986889592952334234773469560

theorem primes_12_B_baseLcm_B167_prod_eq : (primes_12_B_baseLcm_B167.prod : ℕ) = NQ_12_B_baseLcm_B167 := by decide +kernel

theorem primes_12_B_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 206 1 75 100 modulus_12_B_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B167 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 206 1 75 100 modulus_12_B_baseLcm_B167
    primes_12_B_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_B_baseLcm_i0 : List CellRow := [
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141, (5 : ℚ) / 54], (33719 : ℚ) / 165, ⟨408, 18, (118 : ℚ) / 165⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141, (11 : ℚ) / 60], (22429 : ℚ) / 112, ⟨400, 18, (29 : ℚ) / 56⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (25 : ℚ) / 243, (38 : ℚ) / 277], (41273 : ℚ) / 208, ⟨396, 18, (89 : ℚ) / 104⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (19 : ℚ) / 282, (23 : ℚ) / 256, (23 : ℚ) / 192], (5697 : ℚ) / 29, ⟨392, 18, (26 : ℚ) / 29⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (7 : ℚ) / 150, (14 : ℚ) / 225, (56 : ℚ) / 675, (25 : ℚ) / 226], (23890 : ℚ) / 123, ⟨388, 18, (56 : ℚ) / 123⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (7 : ℚ) / 211, (28 : ℚ) / 633, (21 : ℚ) / 356, (7 : ℚ) / 89, (28 : ℚ) / 267], (28365 : ℚ) / 148, ⟨383, 18, (23 : ℚ) / 74⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141, (11 : ℚ) / 140, (11 : ℚ) / 105], (21221 : ℚ) / 112, ⟨378, 18, (53 : ℚ) / 56⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141, (11 : ℚ) / 140, (11 : ℚ) / 105], (26177 : ℚ) / 140, ⟨373, 18, (67 : ℚ) / 70⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (8 : ℚ) / 141, (11 : ℚ) / 140, (11 : ℚ) / 105], (22297 : ℚ) / 120, ⟨371, 18, (37 : ℚ) / 60⟩⟩,
  ⟨3, 8, 27, (155520 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (8123 : ℚ) / 41, ⟨396, 18, (10 : ℚ) / 41⟩⟩,
  ⟨3, 8, 45, (259200 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (39835 : ℚ) / 198, ⟨402, 18, (37 : ℚ) / 99⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (23 : ℚ) / 154], (53977 : ℚ) / 272, ⟨396, 18, (121 : ℚ) / 136⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (17 : ℚ) / 213, (28 : ℚ) / 263], (14689 : ℚ) / 75, ⟨391, 18, (53 : ℚ) / 75⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147, (5 : ℚ) / 54], (9673 : ℚ) / 50, ⟨386, 18, (23 : ℚ) / 25⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271, (5 : ℚ) / 54], (24929 : ℚ) / 130, ⟨383, 18, (34 : ℚ) / 65⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141, (5 : ℚ) / 54], (17821 : ℚ) / 94, ⟨379, 18, (8 : ℚ) / 47⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141, (5 : ℚ) / 54], (33893 : ℚ) / 180, ⟨376, 18, (53 : ℚ) / 90⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (8 : ℚ) / 141, (5 : ℚ) / 54], (52769 : ℚ) / 282, ⟨374, 18, (35 : ℚ) / 141⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379], (23433 : ℚ) / 122, ⟨384, 18, (9 : ℚ) / 61⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379], (10703 : ℚ) / 54, ⟨396, 18, (11 : ℚ) / 27⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (34 : ℚ) / 363], (16829 : ℚ) / 86, ⟨391, 18, (16 : ℚ) / 43⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147], (16891 : ℚ) / 86, ⟨392, 18, (35 : ℚ) / 43⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271], (29137 : ℚ) / 150, ⟨388, 18, (37 : ℚ) / 75⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141], (24585 : ℚ) / 128, ⟨384, 18, (9 : ℚ) / 64⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141], (20095 : ℚ) / 106, ⟨379, 18, (8 : ℚ) / 53⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (8 : ℚ) / 141], (20007 : ℚ) / 106, ⟨377, 18, (26 : ℚ) / 53⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (7516 : ℚ) / 39, ⟨385, 18, (17 : ℚ) / 39⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (3700 : ℚ) / 19, ⟨389, 18, (9 : ℚ) / 19⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (21 : ℚ) / 337], (33467 : ℚ) / 174, ⟨384, 18, (59 : ℚ) / 87⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (4 : ℚ) / 117, (15 : ℚ) / 329], (3710 : ℚ) / 19, ⟨390, 18, (10 : ℚ) / 19⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126], (14683 : ℚ) / 76, ⟨386, 18, (15 : ℚ) / 38⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379], (16019 : ℚ) / 84, ⟨381, 18, (17 : ℚ) / 42⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379], (11751 : ℚ) / 62, ⟨379, 18, (2 : ℚ) / 31⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573], (15825 : ℚ) / 86, ⟨368, 18, (1 : ℚ) / 43⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573], (8506 : ℚ) / 45, ⟨378, 18, (2 : ℚ) / 45⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (20 : ℚ) / 467], (42611 : ℚ) / 224, ⟨380, 18, (51 : ℚ) / 112⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 298, (12 : ℚ) / 383], (14293 : ℚ) / 76, ⟨376, 18, (5 : ℚ) / 38⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221], (32531 : ℚ) / 174, ⟨373, 18, (80 : ℚ) / 87⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233], (32699 : ℚ) / 176, ⟨371, 18, (51 : ℚ) / 88⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584], (19951 : ℚ) / 112, ⟨356, 18, (15 : ℚ) / 56⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584], (9421 : ℚ) / 51, ⟨369, 18, (23 : ℚ) / 51⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (29 : ℚ) / 985], (14829 : ℚ) / 82, ⟨361, 18, (28 : ℚ) / 41⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (5 : ℚ) / 312, (5 : ℚ) / 234], (9239 : ℚ) / 51, ⟨362, 18, (16 : ℚ) / 51⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 274, (2 : ℚ) / 137, (8 : ℚ) / 411], (29219 : ℚ) / 158, ⟨369, 18, (68 : ℚ) / 79⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797], (14761 : ℚ) / 86, ⟨343, 18, (12 : ℚ) / 43⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797], (14029 : ℚ) / 77, ⟨364, 18, (30 : ℚ) / 77⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (7 : ℚ) / 351], (23643 : ℚ) / 133, ⟨355, 18, (71 : ℚ) / 133⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 254, (2 : ℚ) / 127], (11469 : ℚ) / 62, ⟨369, 18, (30 : ℚ) / 31⟩⟩
]

theorem cells_12_B_baseLcm_i0_ok_p1 :
    (cells_12_B_baseLcm_i0.take 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i0_ok_p2 :
    (cells_12_B_baseLcm_i0.drop 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i0_ok :
    cells_12_B_baseLcm_i0.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 24 cells_12_B_baseLcm_i0 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i0_ok_p1 cells_12_B_baseLcm_i0_ok_p2

def cells_12_B_baseLcm_i1 : List CellRow := [
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (25447 : ℚ) / 124, ⟨410, 18, (27 : ℚ) / 62⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212, (24 : ℚ) / 121], (33237 : ℚ) / 166, ⟨400, 18, (37 : ℚ) / 83⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (28 : ℚ) / 261, (106 : ℚ) / 741], (17013 : ℚ) / 86, ⟨395, 18, (28 : ℚ) / 43⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (19 : ℚ) / 275, (41 : ℚ) / 445, (107 : ℚ) / 871], (13870 : ℚ) / 71, ⟨390, 18, (50 : ℚ) / 71⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210, (21 : ℚ) / 247, (28 : ℚ) / 247], (18883 : ℚ) / 98, ⟨385, 18, (18 : ℚ) / 49⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354, (21 : ℚ) / 247, (28 : ℚ) / 247], (57911 : ℚ) / 304, ⟨380, 18, (151 : ℚ) / 152⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212, (21 : ℚ) / 247, (28 : ℚ) / 247], (5830 : ℚ) / 31, ⟨376, 18, (4 : ℚ) / 31⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212, (21 : ℚ) / 247, (28 : ℚ) / 247], (9463 : ℚ) / 51, ⟨371, 18, (5 : ℚ) / 51⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625, (108900 : ℚ) / 312481], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212, (21 : ℚ) / 247, (28 : ℚ) / 247], (19028 : ℚ) / 103, ⟨369, 18, (49 : ℚ) / 103⟩⟩,
  ⟨3, 8, 27, (1555200 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212], (10841 : ℚ) / 54, ⟨401, 18, (14 : ℚ) / 27⟩⟩,
  ⟨3, 8, 45, (2592000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212], (22013 : ℚ) / 108, ⟨407, 18, (35 : ℚ) / 54⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (21 : ℚ) / 152], (15277 : ℚ) / 76, ⟨402, 18, (1 : ℚ) / 38⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (7 : ℚ) / 95, (28 : ℚ) / 285], (10117 : ℚ) / 51, ⟨396, 18, (38 : ℚ) / 51⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210, (22 : ℚ) / 255], (14497 : ℚ) / 74, ⟨391, 18, (30 : ℚ) / 37⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354, (22 : ℚ) / 255], (11845 : ℚ) / 61, ⟨388, 18, (22 : ℚ) / 61⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212, (22 : ℚ) / 255], (47937 : ℚ) / 250, ⟨383, 18, (62 : ℚ) / 125⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (23995 : ℚ) / 126, ⟨380, 18, (55 : ℚ) / 63⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (72437 : ℚ) / 382, ⟨379, 18, (48 : ℚ) / 191⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (17611 : ℚ) / 90, ⟨391, 18, (16 : ℚ) / 45⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (5247 : ℚ) / 26, ⟨403, 18, (8 : ℚ) / 13⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (25 : ℚ) / 292], (96853 : ℚ) / 486, ⟨398, 18, (139 : ℚ) / 243⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210], (20393 : ℚ) / 102, ⟨399, 18, (44 : ℚ) / 51⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354], (17797 : ℚ) / 90, ⟨395, 18, (22 : ℚ) / 45⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212], (27539 : ℚ) / 141, ⟨390, 18, (88 : ℚ) / 141⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212], (11375 : ℚ) / 59, ⟨385, 18, (35 : ℚ) / 59⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212], (8270 : ℚ) / 43, ⟨384, 18, (28 : ℚ) / 43⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (20361 : ℚ) / 104, ⟨391, 18, (29 : ℚ) / 52⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (16615 : ℚ) / 84, ⟨395, 18, (25 : ℚ) / 42⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (7 : ℚ) / 124], (22267 : ℚ) / 114, ⟨390, 18, (37 : ℚ) / 57⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (13 : ℚ) / 420, (13 : ℚ) / 315], (17445 : ℚ) / 88, ⟨396, 18, (21 : ℚ) / 44⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28], (14105 : ℚ) / 72, ⟨391, 18, (29 : ℚ) / 36⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326], (27461 : ℚ) / 142, ⟨386, 18, (55 : ℚ) / 71⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326], (11362 : ℚ) / 59, ⟨385, 18, (9 : ℚ) / 59⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571], (8761 : ℚ) / 47, ⟨372, 18, (38 : ℚ) / 47⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571], (7848 : ℚ) / 41, ⟨382, 18, (34 : ℚ) / 41⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (1 : ℚ) / 26], (25623 : ℚ) / 133, ⟨385, 18, (41 : ℚ) / 133⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 430, (6 : ℚ) / 215], (7991 : ℚ) / 42, ⟨380, 18, (11 : ℚ) / 21⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911], (11157 : ℚ) / 59, ⟨378, 18, (12 : ℚ) / 59⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388], (27867 : ℚ) / 148, ⟨376, 18, (43 : ℚ) / 74⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927], (10615 : ℚ) / 59, ⟨359, 18, (49 : ℚ) / 59⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927], (13242 : ℚ) / 71, ⟨373, 18, (1 : ℚ) / 71⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (15 : ℚ) / 574], (20425 : ℚ) / 112, ⟨364, 18, (41 : ℚ) / 56⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (7 : ℚ) / 493, (28 : ℚ) / 1479], (8767 : ℚ) / 48, ⟨365, 18, (7 : ℚ) / 24⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (1 : ℚ) / 101, (4 : ℚ) / 303, (16 : ℚ) / 909], (10831 : ℚ) / 58, ⟨373, 18, (14 : ℚ) / 29⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (13451 : ℚ) / 78, ⟨344, 18, (35 : ℚ) / 39⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (46849 : ℚ) / 256, ⟨366, 18, (1 : ℚ) / 128⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 288], (13219 : ℚ) / 74, ⟨357, 18, (10 : ℚ) / 37⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (7 : ℚ) / 655, (6 : ℚ) / 421], (15267 : ℚ) / 82, ⟨372, 18, (15 : ℚ) / 41⟩⟩
]

theorem cells_12_B_baseLcm_i1_ok_p1 :
    (cells_12_B_baseLcm_i1.take 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i1_ok_p2 :
    (cells_12_B_baseLcm_i1.drop 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i1_ok :
    cells_12_B_baseLcm_i1.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 24 cells_12_B_baseLcm_i1 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i1_ok_p1 cells_12_B_baseLcm_i1_ok_p2

def prevCells_12_B_baseLcm_i1_s4 : List CellRow := [
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49, (2 : ℚ) / 23], (13498 : ℚ) / 65, ⟨415, 18, (21 : ℚ) / 65⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49, (17 : ℚ) / 86], (12975 : ℚ) / 64, ⟨405, 18, (15 : ℚ) / 32⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (23 : ℚ) / 228, (23 : ℚ) / 171], (18908 : ℚ) / 95, ⟨398, 18, (6 : ℚ) / 95⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 168, (11 : ℚ) / 126, (22 : ℚ) / 189], (16727 : ℚ) / 85, ⟨393, 18, (49 : ℚ) / 85⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (9 : ℚ) / 223, (12 : ℚ) / 223, (36 : ℚ) / 425, (27 : ℚ) / 239], (1559 : ℚ) / 8, ⟨389, 18, (3 : ℚ) / 4⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (5 : ℚ) / 187, (20 : ℚ) / 561, (27 : ℚ) / 568, (36 : ℚ) / 425, (27 : ℚ) / 239], (5023 : ℚ) / 26, ⟨386, 18, (5 : ℚ) / 13⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 431, (32 : ℚ) / 1293, (23 : ℚ) / 697, (11 : ℚ) / 250, (36 : ℚ) / 425, (27 : ℚ) / 239], (8021 : ℚ) / 42, ⟨381, 18, (20 : ℚ) / 21⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (4 : ℚ) / 303, (16 : ℚ) / 909, (23 : ℚ) / 980, (22 : ℚ) / 703, (29 : ℚ) / 695, (36 : ℚ) / 425, (27 : ℚ) / 239], (20527 : ℚ) / 109, ⟨376, 18, (70 : ℚ) / 109⟩⟩,
  ⟨2, 9, 9, (129600 : ℚ) / 11161, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489, (1726596 : ℚ) / 5175625], [(1 : ℚ) / 1107, (3 : ℚ) / 308, (1 : ℚ) / 77, (4 : ℚ) / 231, (16 : ℚ) / 693, (31 : ℚ) / 1007, (91 : ℚ) / 2217, (36 : ℚ) / 425, (27 : ℚ) / 239], (12179 : ℚ) / 65, ⟨374, 18, (48 : ℚ) / 65⟩⟩,
  ⟨3, 8, 27, (1555200 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49], (206909 : ℚ) / 1018, ⟨406, 18, (255 : ℚ) / 509⟩⟩,
  ⟨3, 8, 45, (2592000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (3 : ℚ) / 98, (2 : ℚ) / 49], (18981 : ℚ) / 92, ⟨412, 18, (29 : ℚ) / 46⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (42 : ℚ) / 337], (26677 : ℚ) / 132, ⟨404, 18, (13 : ℚ) / 66⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 162, (22 : ℚ) / 243], (7793 : ℚ) / 39, ⟨399, 18, (25 : ℚ) / 39⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (9 : ℚ) / 223, (12 : ℚ) / 223, (2 : ℚ) / 23], (29305 : ℚ) / 148, ⟨396, 18, (1 : ℚ) / 74⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (5 : ℚ) / 187, (20 : ℚ) / 561, (27 : ℚ) / 568, (2 : ℚ) / 23], (2755 : ℚ) / 14, ⟨393, 18, (4 : ℚ) / 7⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 431, (32 : ℚ) / 1293, (23 : ℚ) / 697, (11 : ℚ) / 250, (2 : ℚ) / 23], (16733 : ℚ) / 86, ⟨389, 18, (6 : ℚ) / 43⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (4 : ℚ) / 303, (16 : ℚ) / 909, (23 : ℚ) / 980, (22 : ℚ) / 703, (29 : ℚ) / 695, (2 : ℚ) / 23], (11394 : ℚ) / 59, ⟨386, 18, (14 : ℚ) / 59⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225, (6300100 : ℚ) / 28270489], [(1 : ℚ) / 1107, (3 : ℚ) / 308, (1 : ℚ) / 77, (4 : ℚ) / 231, (16 : ℚ) / 693, (31 : ℚ) / 1007, (91 : ℚ) / 2217, (2 : ℚ) / 23], (1153 : ℚ) / 6, ⟨384, 18, (1 : ℚ) / 3⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (13534 : ℚ) / 69, ⟨392, 18, (20 : ℚ) / 69⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (18407 : ℚ) / 91, ⟨404, 18, (50 : ℚ) / 91⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057, (1 : ℚ) / 14], (5021 : ℚ) / 25, ⟨401, 18, (17 : ℚ) / 25⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (9 : ℚ) / 223, (12 : ℚ) / 223], (27887 : ℚ) / 138, ⟨404, 18, (11 : ℚ) / 69⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (5 : ℚ) / 187, (20 : ℚ) / 561, (27 : ℚ) / 568], (13627 : ℚ) / 68, ⟨400, 18, (27 : ℚ) / 34⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 431, (32 : ℚ) / 1293, (23 : ℚ) / 697, (11 : ℚ) / 250], (18629 : ℚ) / 94, ⟨396, 18, (17 : ℚ) / 47⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (4 : ℚ) / 303, (16 : ℚ) / 909, (23 : ℚ) / 980, (22 : ℚ) / 703, (29 : ℚ) / 695], (22681 : ℚ) / 116, ⟨391, 18, (3 : ℚ) / 58⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (1378276 : ℚ) / 10144225], [(1 : ℚ) / 1107, (3 : ℚ) / 308, (1 : ℚ) / 77, (4 : ℚ) / 231, (16 : ℚ) / 693, (31 : ℚ) / 1007, (91 : ℚ) / 2217], (24949 : ℚ) / 128, ⟨389, 18, (53 : ℚ) / 64⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057], (11971 : ℚ) / 61, ⟨392, 18, (30 : ℚ) / 61⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (24 : ℚ) / 1057], (6741 : ℚ) / 34, ⟨396, 18, (9 : ℚ) / 17⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571, (7 : ℚ) / 124], (4699 : ℚ) / 24, ⟨391, 18, (7 : ℚ) / 12⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (13 : ℚ) / 420, (13 : ℚ) / 315], (3378 : ℚ) / 17, ⟨397, 18, (7 : ℚ) / 17⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28], (18065 : ℚ) / 92, ⟨392, 18, (33 : ℚ) / 46⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326], (21129 : ℚ) / 109, ⟨387, 18, (75 : ℚ) / 109⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1107, (10 : ℚ) / 1021, (7 : ℚ) / 536, (7 : ℚ) / 402, (14 : ℚ) / 603, (11 : ℚ) / 326], (18149 : ℚ) / 94, ⟨386, 18, (7 : ℚ) / 47⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571], (13081 : ℚ) / 70, ⟨373, 18, (26 : ℚ) / 35⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (9 : ℚ) / 571], (21107 : ℚ) / 110, ⟨383, 18, (42 : ℚ) / 55⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462, (1 : ℚ) / 26], (6373 : ℚ) / 33, ⟨386, 18, (8 : ℚ) / 33⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (9 : ℚ) / 430, (6 : ℚ) / 215], (23649 : ℚ) / 124, ⟨381, 18, (27 : ℚ) / 62⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911], (8151 : ℚ) / 43, ⟨379, 18, (5 : ℚ) / 43⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1107, (10 : ℚ) / 1021, (7 : ℚ) / 536, (7 : ℚ) / 402, (14 : ℚ) / 603], (13404 : ℚ) / 71, ⟨377, 18, (41 : ℚ) / 71⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462], (6133 : ℚ) / 34, ⟨360, 18, (13 : ℚ) / 17⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (3 : ℚ) / 493, (4 : ℚ) / 493, (5 : ℚ) / 462], (21689 : ℚ) / 116, ⟨373, 18, (55 : ℚ) / 58⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (15 : ℚ) / 574], (21573 : ℚ) / 118, ⟨365, 18, (38 : ℚ) / 59⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (7 : ℚ) / 493, (28 : ℚ) / 1479], (30395 : ℚ) / 166, ⟨366, 18, (17 : ℚ) / 83⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1107, (5 : ℚ) / 504, (5 : ℚ) / 378, (10 : ℚ) / 567], (15727 : ℚ) / 84, ⟨374, 18, (19 : ℚ) / 42⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (23515 : ℚ) / 136, ⟨345, 18, (55 : ℚ) / 68⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (22749 : ℚ) / 124, ⟨366, 18, (57 : ℚ) / 62⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (5 : ℚ) / 288], (17551 : ℚ) / 98, ⟨358, 18, (9 : ℚ) / 49⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1107, (4 : ℚ) / 373, (13 : ℚ) / 909], (13813 : ℚ) / 74, ⟨373, 18, (12 : ℚ) / 37⟩⟩
]

theorem prevCells_12_B_baseLcm_i1_s4_ok_p1 :
    (prevCells_12_B_baseLcm_i1_s4.take 24).all (checkCellRow 12 ((13498 : ℚ) / 65)) = true := by
  decide +kernel

theorem prevCells_12_B_baseLcm_i1_s4_ok_p2 :
    (prevCells_12_B_baseLcm_i1_s4.drop 24).all (checkCellRow 12 ((13498 : ℚ) / 65)) = true := by
  decide +kernel

theorem prevCells_12_B_baseLcm_i1_s4_ok :
    prevCells_12_B_baseLcm_i1_s4.all (checkCellRow 12 ((13498 : ℚ) / 65)) = true :=
  StagedCells.list_all_of_split 24 prevCells_12_B_baseLcm_i1_s4 (checkCellRow 12 ((13498 : ℚ) / 65)) prevCells_12_B_baseLcm_i1_s4_ok_p1 prevCells_12_B_baseLcm_i1_s4_ok_p2

def lam_12_B_baseLcm_i1_s4 : List (ℕ × ℚ) := [(2, (479513439863749872 : ℚ)), (3, (208484104288586901 : ℚ)), (4, (64334763922304466 : ℚ)), (5, (27258096471525916 : ℚ)), (6, (8147760265026182 : ℚ)), (7, (2287760585202607 : ℚ)), (8, (1547242811164332 : ℚ))]

theorem lam_12_B_baseLcm_i1_s4_ok_p1_p1 :
    ((prevCells_12_B_baseLcm_i1_s4.take 24).take 12).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p1_p2 :
    ((prevCells_12_B_baseLcm_i1_s4.take 24).drop 12).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p1 :
    (prevCells_12_B_baseLcm_i1_s4.take 24).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 12 (prevCells_12_B_baseLcm_i1_s4.take 24) (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) lam_12_B_baseLcm_i1_s4_ok_p1_p1 lam_12_B_baseLcm_i1_s4_ok_p1_p2

theorem lam_12_B_baseLcm_i1_s4_ok_p2_p1 :
    ((prevCells_12_B_baseLcm_i1_s4.drop 24).take 12).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p2_p2 :
    ((prevCells_12_B_baseLcm_i1_s4.drop 24).drop 12).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i1_s4_ok_p2 :
    (prevCells_12_B_baseLcm_i1_s4.drop 24).all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 12 (prevCells_12_B_baseLcm_i1_s4.drop 24) (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) lam_12_B_baseLcm_i1_s4_ok_p2_p1 lam_12_B_baseLcm_i1_s4_ok_p2_p2

theorem lam_12_B_baseLcm_i1_s4_ok :
    prevCells_12_B_baseLcm_i1_s4.all (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 24 prevCells_12_B_baseLcm_i1_s4 (checkCellLambdaRow lam_12_B_baseLcm_i1_s4) lam_12_B_baseLcm_i1_s4_ok_p1 lam_12_B_baseLcm_i1_s4_ok_p2

def dmaxW_12_B_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨395, 18, (2 : ℚ) / 41⟩⟩
]

theorem dmaxW_12_B_baseLcm_i1_s4_ok :
    dmaxW_12_B_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_B_baseLcm lam_12_B_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_12_B_baseLcm_i1_s4 : ℚ := (13498 : ℚ) / 65

def pdW_12_B_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 10, 154, (3 : ℚ) / 2, ⟨411, 18, (70 : ℚ) / 187⟩, 208, 1, 33, 100⟩,
  ⟨8, 2, 167, (98 : ℚ), ⟨406, 18, (36 : ℚ) / 79⟩, 208, 1, 33, 100⟩,
  ⟨8, 3, 167, (380 : ℚ), ⟨401, 18, (53 : ℚ) / 93⟩, 208, 1, 33, 100⟩,
  ⟨8, 4, 167, (805 : ℚ), ⟨396, 18, (66 : ℚ) / 71⟩, 208, 1, 33, 100⟩,
  ⟨9, 2, 112, (111 : ℚ), ⟨406, 18, (71 : ℚ) / 160⟩, 208, 1, 33, 100⟩,
  ⟨9, 3, 112, (431 : ℚ), ⟨401, 18, (23 : ℚ) / 41⟩, 208, 1, 33, 100⟩,
  ⟨10, 2, 40, (117 : ℚ), ⟨406, 18, (8 : ℚ) / 19⟩, 208, 1, 33, 100⟩
]

theorem pdW_12_B_baseLcm_i1_s4_ok :
    pdW_12_B_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 12 B_prior_12_B_baseLcm_i1_s4 StagedCellsLow.sharpM_12 lam_12_B_baseLcm_i1_s4 NQ_12_B_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_B_baseLcm_i2 : List CellRow := [
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (13975 : ℚ) / 69, ⟨405, 18, (5 : ℚ) / 69⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589, (40 : ℚ) / 191], (29131 : ℚ) / 148, ⟨393, 18, (49 : ℚ) / 74⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (12 : ℚ) / 109, (16 : ℚ) / 109], (28313 : ℚ) / 146, ⟨387, 18, (62 : ℚ) / 73⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (14 : ℚ) / 205, (49 : ℚ) / 538, (23 : ℚ) / 179], (7453 : ℚ) / 39, ⟨382, 18, (8 : ℚ) / 39⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283, (14 : ℚ) / 173, (23 : ℚ) / 179], (23007 : ℚ) / 122, ⟨377, 18, (10 : ℚ) / 61⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102, (14 : ℚ) / 173, (23 : ℚ) / 179], (27587 : ℚ) / 148, ⟨372, 18, (59 : ℚ) / 74⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589, (14 : ℚ) / 173, (23 : ℚ) / 179], (71833 : ℚ) / 390, ⟨368, 18, (73 : ℚ) / 195⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173, (23 : ℚ) / 179], (28023 : ℚ) / 154, ⟨363, 18, (72 : ℚ) / 77⟩⟩,
  ⟨2, 9, 9, (25920 : ℚ) / 5983, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173, (23 : ℚ) / 179], (37731 : ℚ) / 208, ⟨362, 18, (83 : ℚ) / 104⟩⟩,
  ⟨3, 8, 27, (777600 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589], (104253 : ℚ) / 526, ⟨396, 18, (105 : ℚ) / 263⟩⟩,
  ⟨3, 8, 45, (1296000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589], (6843 : ℚ) / 34, ⟨402, 18, (9 : ℚ) / 17⟩⟩,
  ⟨3, 8, 75, (2160000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (14 : ℚ) / 109], (22217 : ℚ) / 112, ⟨396, 18, (41 : ℚ) / 56⟩⟩,
  ⟨3, 8, 75, (2160000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (14 : ℚ) / 205, (49 : ℚ) / 538], (19567 : ℚ) / 100, ⟨391, 18, (17 : ℚ) / 50⟩⟩,
  ⟨3, 8, 75, (2160000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283, (14 : ℚ) / 173], (16804 : ℚ) / 87, ⟨386, 18, (26 : ℚ) / 87⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102, (14 : ℚ) / 173], (42497 : ℚ) / 222, ⟨382, 18, (95 : ℚ) / 111⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589, (14 : ℚ) / 173], (11353 : ℚ) / 60, ⟨378, 18, (13 : ℚ) / 30⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (40275 : ℚ) / 214, ⟨376, 18, (43 : ℚ) / 107⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (12759 : ℚ) / 68, ⟨375, 18, (9 : ℚ) / 34⟩⟩,
  ⟨4, 7, 135, (2592000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356], (21311 : ℚ) / 110, ⟨387, 18, (26 : ℚ) / 55⟩⟩,
  ⟨4, 7, 375, (7200000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356], (28381 : ℚ) / 142, ⟨399, 18, (52 : ℚ) / 71⟩⟩,
  ⟨4, 7, 625, (12000000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (4 : ℚ) / 51], (7499 : ℚ) / 38, ⟨394, 18, (13 : ℚ) / 19⟩⟩,
  ⟨4, 7, 1029, (19756800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283], (12074 : ℚ) / 61, ⟨395, 18, (53 : ℚ) / 61⟩⟩,
  ⟨4, 7, 1029, (19756800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102], (71645 : ℚ) / 366, ⟨391, 18, (92 : ℚ) / 183⟩⟩,
  ⟨4, 7, 1029, (19756800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589], (12193 : ℚ) / 63, ⟨387, 18, (5 : ℚ) / 63⟩⟩,
  ⟨4, 7, 1029, (19756800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589], (4783 : ℚ) / 25, ⟨382, 18, (16 : ℚ) / 25⟩⟩,
  ⟨4, 7, 1089, (1900800 : ℚ) / 907, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589], (22931 : ℚ) / 120, ⟨382, 18, (11 : ℚ) / 60⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (18413 : ℚ) / 94, ⟨391, 18, (36 : ℚ) / 47⟩⟩,
  ⟨5, 6, 4375, (252000000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (10093 : ℚ) / 51, ⟨395, 18, (41 : ℚ) / 51⟩⟩,
  ⟨5, 6, 7203, (414892800 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (13 : ℚ) / 253], (8792 : ℚ) / 45, ⟨390, 18, (34 : ℚ) / 45⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (13 : ℚ) / 461, (27 : ℚ) / 718], (11105 : ℚ) / 56, ⟨396, 18, (17 : ℚ) / 28⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335], (20795 : ℚ) / 106, ⟨392, 18, (19 : ℚ) / 53⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356], (14353 : ℚ) / 74, ⟨387, 18, (34 : ℚ) / 37⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356], (21273 : ℚ) / 110, ⟨386, 18, (43 : ℚ) / 55⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (7691 : ℚ) / 41, ⟨375, 18, (7 : ℚ) / 41⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (9052 : ℚ) / 47, ⟨385, 18, (9 : ℚ) / 47⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (20 : ℚ) / 573], (14153 : ℚ) / 73, ⟨387, 18, (55 : ℚ) / 73⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (6 : ℚ) / 311, (7 : ℚ) / 272], (41789 : ℚ) / 218, ⟨383, 18, (42 : ℚ) / 109⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489], (7061 : ℚ) / 37, ⟨381, 18, (25 : ℚ) / 37⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733], (21881 : ℚ) / 115, ⟨380, 18, (62 : ℚ) / 115⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (1625 : ℚ) / 9, ⟨361, 18, (1 : ℚ) / 9⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (17779 : ℚ) / 95, ⟨374, 18, (28 : ℚ) / 95⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (13 : ℚ) / 530], (17221 : ℚ) / 94, ⟨366, 18, (19 : ℚ) / 47⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (24 : ℚ) / 1777, (17 : ℚ) / 944], (29025 : ℚ) / 158, ⟨367, 18, (32 : ℚ) / 79⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (11 : ℚ) / 1154, (22 : ℚ) / 1731, (88 : ℚ) / 5193], (10337 : ℚ) / 55, ⟨375, 18, (49 : ℚ) / 55⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (23515 : ℚ) / 136, ⟨345, 18, (55 : ℚ) / 68⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (22749 : ℚ) / 124, ⟨366, 18, (57 : ℚ) / 62⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (7 : ℚ) / 409], (11109 : ℚ) / 62, ⟨358, 18, (11 : ℚ) / 31⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (5 : ℚ) / 471, (8 : ℚ) / 565], (28391 : ℚ) / 152, ⟨373, 18, (43 : ℚ) / 76⟩⟩
]

theorem cells_12_B_baseLcm_i2_ok_p1 :
    (cells_12_B_baseLcm_i2.take 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i2_ok_p2 :
    (cells_12_B_baseLcm_i2.drop 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i2_ok :
    cells_12_B_baseLcm_i2.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 24 cells_12_B_baseLcm_i2 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i2_ok_p1 cells_12_B_baseLcm_i2_ok_p2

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
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2492`,
`43` primes in `[17..233]`). -/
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
    206 1 75 100 modulus_12_B_baseLcm_p_gt_13 primes_12_B_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B157`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2492`,
`35` primes in `[157..359]`). -/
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
    206 4 187 1000 modulus_12_B_baseLcm_B157 primes_12_B_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B167`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.2492`,
`35` primes in `[167..389]`). -/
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
    206 1 75 100 modulus_12_B_baseLcm_B167 primes_12_B_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_B_baseLcm

/-! ### `n = 13` (`k = 14`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5307`, `4` intervals) -/

section Track_13_P_baseLcm

def B_scen_13_P_baseLcm : ℚ := (11804 : ℚ) / 43
def B_target_13_P_baseLcm : ℚ := (2745307 : ℚ) / 10000
theorem B_scen_le_target_13_P_baseLcm : B_scen_13_P_baseLcm ≤ B_target_13_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_14` (`55` primes, `[17..307]`). -/
def primes_13_P_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 283, 293, 307
]
def NQ_13_P_baseLcm_p_gt_14 : ℕ := 473599422849428398027928902163782712034644636156941595587277934773897834005071930541625011261291651497233387275397
def modulus_13_P_baseLcm_p_gt_14 : ℕ := 170666288018020017513344459183740738108804541085515473385831476575121823462067720889979989058119059533543023438562062920

theorem primes_13_P_baseLcm_p_gt_14_prod_eq : (primes_13_P_baseLcm_p_gt_14.prod : ℕ) = NQ_13_P_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_P_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 275 16 293 10000 modulus_13_P_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_p_gt_14 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 275 16 293 10000 modulus_13_P_baseLcm_p_gt_14
    primes_13_P_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B191` (`46` primes, `[191..461]`). -/
def primes_13_P_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 457, 461
]
def NQ_13_P_baseLcm_B191 : ℕ := 4168746156668220706044204517813956986024864226341434768654900347209238521560037909041242364188810431172128600076497
def modulus_13_P_baseLcm_B191 : ℕ := 1502249365016960013630089540039437539483920072604399433232479889120321193629375260902102098359079726977188262323566458920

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
  ⟨3, 9, 71, (47996 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (76771 : ℚ) / 290, ⟨529, 18, (66 : ℚ) / 145⟩⟩,
  ⟨3, 9, 71, (47996 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529, (9 : ℚ) / 238, (18 : ℚ) / 317], (45159 : ℚ) / 172, ⟨525, 18, (9 : ℚ) / 86⟩⟩,
  ⟨3, 9, 77, (52052 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (19020 : ℚ) / 73, ⟨521, 18, (7 : ℚ) / 73⟩⟩,
  ⟨3, 9, 77, (52052 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (20 : ℚ) / 541, (18 : ℚ) / 317], (14164 : ℚ) / 55, ⟨515, 18, (3 : ℚ) / 55⟩⟩,
  ⟨3, 9, 80, (54080 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541, (18 : ℚ) / 317], (4836 : ℚ) / 19, ⟨509, 18, (1 : ℚ) / 19⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (22778 : ℚ) / 87, ⟨523, 18, (55 : ℚ) / 87⟩⟩,
  ⟨4, 8, 253, (1710280 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (39353 : ℚ) / 148, ⟨531, 18, (59 : ℚ) / 74⟩⟩,
  ⟨4, 8, 381, (858520 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (38371 : ℚ) / 146, ⟨525, 18, (46 : ℚ) / 73⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (14 : ℚ) / 353, (11 : ℚ) / 208], (28327 : ℚ) / 109, ⟨519, 18, (83 : ℚ) / 109⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458, (4 : ℚ) / 83], (6221 : ℚ) / 24, ⟨518, 18, (5 : ℚ) / 12⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557, (4 : ℚ) / 83], (11129 : ℚ) / 43, ⟨517, 18, (27 : ℚ) / 43⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (4 : ℚ) / 83], (36077 : ℚ) / 140, ⟨515, 18, (27 : ℚ) / 70⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (25797 : ℚ) / 101, ⟨510, 18, (84 : ℚ) / 101⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (29291 : ℚ) / 116, ⟨505, 18, (1 : ℚ) / 58⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (22348 : ℚ) / 87, ⟨513, 18, (65 : ℚ) / 87⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (30063 : ℚ) / 116, ⟨518, 18, (19 : ℚ) / 58⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (11 : ℚ) / 248], (18175 : ℚ) / 71, ⟨511, 18, (69 : ℚ) / 71⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458], (13601 : ℚ) / 53, ⟨513, 18, (13 : ℚ) / 53⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557], (34177 : ℚ) / 134, ⟨510, 18, (7 : ℚ) / 67⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981], (7364 : ℚ) / 29, ⟨507, 18, (25 : ℚ) / 29⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192], (16442 : ℚ) / 65, ⟨505, 18, (59 : ℚ) / 65⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (48211 : ℚ) / 192, ⟨502, 18, (19 : ℚ) / 96⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (12099 : ℚ) / 49, ⟨493, 18, (41 : ℚ) / 49⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (17261 : ℚ) / 69, ⟨500, 18, (22 : ℚ) / 69⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (32 : ℚ) / 1023], (26075 : ℚ) / 104, ⟨501, 18, (23 : ℚ) / 52⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (5 : ℚ) / 289, (20 : ℚ) / 867], (51693 : ℚ) / 208, ⟨497, 18, (5 : ℚ) / 104⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (15151 : ℚ) / 61, ⟨496, 18, (46 : ℚ) / 61⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362], (13345 : ℚ) / 54, ⟨494, 18, (7 : ℚ) / 27⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437], (29387 : ℚ) / 120, ⟨489, 18, (47 : ℚ) / 60⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (13947 : ℚ) / 59, ⟨472, 18, (46 : ℚ) / 59⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (21497 : ℚ) / 88, ⟨488, 18, (25 : ℚ) / 44⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (3 : ℚ) / 136], (33871 : ℚ) / 142, ⟨477, 18, (4 : ℚ) / 71⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (1 : ℚ) / 83, (4 : ℚ) / 249], (25187 : ℚ) / 105, ⟨479, 18, (79 : ℚ) / 105⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 129, (4 : ℚ) / 387, (9 : ℚ) / 653], (28551 : ℚ) / 118, ⟨483, 18, (54 : ℚ) / 59⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540], (21007 : ℚ) / 88, ⟨477, 18, (19 : ℚ) / 44⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827], (37441 : ℚ) / 164, ⟨456, 18, (49 : ℚ) / 82⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827], (10575 : ℚ) / 46, ⟨459, 18, (18 : ℚ) / 23⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (18 : ℚ) / 1189], (117247 : ℚ) / 512, ⟨457, 18, (255 : ℚ) / 256⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 617, (11 : ℚ) / 1018], (27641 : ℚ) / 119, ⟨464, 18, (66 : ℚ) / 119⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980], (49054 : ℚ) / 213, ⟨460, 18, (128 : ℚ) / 213⟩⟩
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
  ⟨3, 9, 71, (47996 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (8 : ℚ) / 451, (11 : ℚ) / 465, (27 : ℚ) / 856, (9 : ℚ) / 214], (4078 : ℚ) / 15, ⟨543, 18, (11 : ℚ) / 15⟩⟩,
  ⟨3, 9, 71, (47996 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (15 : ℚ) / 481, (20 : ℚ) / 481], (30329 : ℚ) / 112, ⟨541, 18, (33 : ℚ) / 56⟩⟩,
  ⟨3, 9, 77, (52052 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (16 : ℚ) / 1809, (9 : ℚ) / 763, (7 : ℚ) / 445, (28 : ℚ) / 1335, (15 : ℚ) / 481, (20 : ℚ) / 481], (34553 : ℚ) / 128, ⟨539, 18, (57 : ℚ) / 64⟩⟩,
  ⟨3, 9, 77, (52052 : ℚ) / 239, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 789, (3 : ℚ) / 355, (4 : ℚ) / 355, (9 : ℚ) / 599, (12 : ℚ) / 599, (15 : ℚ) / 481, (20 : ℚ) / 481], (49801 : ℚ) / 186, ⟨535, 18, (46 : ℚ) / 93⟩⟩,
  ⟨3, 9, 80, (54080 : ℚ) / 239, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (2025 : ℚ) / 17689, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 655, (4 : ℚ) / 655, (5 : ℚ) / 614, (10 : ℚ) / 921, (14 : ℚ) / 967, (5 : ℚ) / 259, (15 : ℚ) / 481, (20 : ℚ) / 481], (30197 : ℚ) / 114, ⟨529, 18, (44 : ℚ) / 57⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383], (21451 : ℚ) / 80, ⟨536, 18, (11 : ℚ) / 40⟩⟩,
  ⟨4, 8, 253, (1710280 : ℚ) / 1869, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (6 : ℚ) / 1009, (8 : ℚ) / 1009, (7 : ℚ) / 662, (13 : ℚ) / 922, (26 : ℚ) / 1383], (45733 : ℚ) / 168, ⟨544, 18, (37 : ℚ) / 84⟩⟩,
  ⟨4, 8, 381, (858520 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (2025 : ℚ) / 17689], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (17 : ℚ) / 278], (5527 : ℚ) / 21, ⟨526, 18, (8 : ℚ) / 21⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (5 : ℚ) / 171, (24 : ℚ) / 379], (14087 : ℚ) / 54, ⟨521, 18, (20 : ℚ) / 27⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 387, (13 : ℚ) / 539, (24 : ℚ) / 379], (26159 : ℚ) / 100, ⟨523, 18, (9 : ℚ) / 50⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (24 : ℚ) / 379], (10228 : ℚ) / 39, ⟨524, 18, (20 : ℚ) / 39⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (16 : ℚ) / 1809, (9 : ℚ) / 763, (7 : ℚ) / 445, (28 : ℚ) / 1335, (24 : ℚ) / 379], (35657 : ℚ) / 136, ⟨524, 18, (25 : ℚ) / 68⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 789, (3 : ℚ) / 355, (4 : ℚ) / 355, (9 : ℚ) / 599, (12 : ℚ) / 599, (24 : ℚ) / 379], (9647 : ℚ) / 37, ⟨521, 18, (17 : ℚ) / 37⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 655, (4 : ℚ) / 655, (5 : ℚ) / 614, (10 : ℚ) / 921, (14 : ℚ) / 967, (5 : ℚ) / 259, (24 : ℚ) / 379], (34051 : ℚ) / 132, ⟨515, 18, (61 : ℚ) / 66⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (43699 : ℚ) / 170, ⟨514, 18, (9 : ℚ) / 85⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (26453 : ℚ) / 102, ⟨518, 18, (35 : ℚ) / 51⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (5 : ℚ) / 171], (47115 : ℚ) / 182, ⟨517, 18, (68 : ℚ) / 91⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 387, (13 : ℚ) / 539], (22427 : ℚ) / 86, ⟨521, 18, (24 : ℚ) / 43⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631], (39561 : ℚ) / 152, ⟨520, 18, (41 : ℚ) / 76⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (16 : ℚ) / 1809, (9 : ℚ) / 763, (7 : ℚ) / 445, (28 : ℚ) / 1335], (18474 : ℚ) / 71, ⟨520, 18, (28 : ℚ) / 71⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 789, (3 : ℚ) / 355, (4 : ℚ) / 355, (9 : ℚ) / 599, (12 : ℚ) / 599], (12222 : ℚ) / 47, ⟨520, 18, (4 : ℚ) / 47⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (328329 : ℚ) / 5112121], [(2 : ℚ) / 2673, (3 : ℚ) / 655, (4 : ℚ) / 655, (5 : ℚ) / 614, (10 : ℚ) / 921, (14 : ℚ) / 967, (5 : ℚ) / 259], (14208 : ℚ) / 55, ⟨516, 18, (36 : ℚ) / 55⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (22733 : ℚ) / 92, ⟨494, 18, (9 : ℚ) / 46⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (15521 : ℚ) / 62, ⟨500, 18, (21 : ℚ) / 31⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (32 : ℚ) / 1023], (93335 : ℚ) / 372, ⟨501, 18, (149 : ℚ) / 186⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (5 : ℚ) / 289, (20 : ℚ) / 867], (15917 : ℚ) / 64, ⟨497, 18, (13 : ℚ) / 32⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (35295 : ℚ) / 142, ⟨497, 18, (8 : ℚ) / 71⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362], (44021 : ℚ) / 178, ⟨494, 18, (55 : ℚ) / 89⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2673, (3 : ℚ) / 580, (1 : ℚ) / 145, (4 : ℚ) / 435, (7 : ℚ) / 540, (8 : ℚ) / 437], (19365 : ℚ) / 79, ⟨490, 18, (20 : ℚ) / 79⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (15377 : ℚ) / 65, ⟨473, 18, (9 : ℚ) / 65⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (33247 : ℚ) / 136, ⟨488, 18, (63 : ℚ) / 68⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827, (3 : ℚ) / 136], (9787 : ℚ) / 41, ⟨477, 18, (17 : ℚ) / 41⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (1 : ℚ) / 83, (4 : ℚ) / 249], (82579 : ℚ) / 344, ⟨480, 18, (19 : ℚ) / 172⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (1 : ℚ) / 129, (4 : ℚ) / 387, (9 : ℚ) / 653], (40679 : ℚ) / 168, ⟨484, 18, (23 : ℚ) / 84⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2673, (3 : ℚ) / 580, (1 : ℚ) / 145, (4 : ℚ) / 435, (7 : ℚ) / 540], (14576 : ℚ) / 61, ⟨477, 18, (55 : ℚ) / 61⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827], (5255 : ℚ) / 23, ⟨456, 18, (22 : ℚ) / 23⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (5 : ℚ) / 827], (16335 : ℚ) / 71, ⟨460, 18, (10 : ℚ) / 71⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 1063, (18 : ℚ) / 1189], (14209 : ℚ) / 62, ⟨458, 18, (11 : ℚ) / 31⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 617, (11 : ℚ) / 1018], (48351 : ℚ) / 208, ⟨464, 18, (95 : ℚ) / 104⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2673, (3 : ℚ) / 580, (1 : ℚ) / 145, (4 : ℚ) / 435], (26281 : ℚ) / 114, ⟨461, 18, (4 : ℚ) / 57⟩⟩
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

def lam_13_P_baseLcm_i0_s13 : List (ℕ × ℚ) := [(3, (1020495581051068997267 : ℚ)), (4, (288314217762055227592 : ℚ)), (5, (38370379075358880036 : ℚ)), (6, (6425908832018467460 : ℚ)), (7, (1809053512826313420 : ℚ)), (8, (213858320742891908 : ℚ))]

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
  ⟨10, 2, 54, (7636 : ℚ), ⟨548, 18, (55 : ℚ) / 81⟩, 279, 1, 16, 100⟩,
  ⟨10, 3, 54, (23227 : ℚ), ⟨543, 18, (98 : ℚ) / 113⟩, 279, 1, 16, 100⟩,
  ⟨11, 2, 19, (2976 : ℚ), ⟨549, 18, (1 : ℚ) / 26⟩, 279, 1, 16, 100⟩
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
  ⟨3, 9, 71, (4799600 : ℚ) / 35703, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681, (19 : ℚ) / 352], (35453 : ℚ) / 134, ⟨529, 18, (10 : ℚ) / 67⟩⟩,
  ⟨3, 9, 71, (4799600 : ℚ) / 35703, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (5 : ℚ) / 331, (11 : ℚ) / 546, (22 : ℚ) / 819, (25 : ℚ) / 698, (19 : ℚ) / 352], (41451 : ℚ) / 158, ⟨524, 18, (55 : ℚ) / 79⟩⟩,
  ⟨3, 9, 77, (5205200 : ℚ) / 35703, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197, (19 : ℚ) / 352], (21863 : ℚ) / 84, ⟨520, 18, (23 : ℚ) / 42⟩⟩,
  ⟨3, 9, 77, (5205200 : ℚ) / 35703, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (7 : ℚ) / 197, (19 : ℚ) / 352], (365725035 : ℚ) / 1420288, ⟨514, 20, (711019 : ℚ) / 710144⟩⟩,
  ⟨3, 9, 80, (5408000 : ℚ) / 35703, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197, (19 : ℚ) / 352], (18089 : ℚ) / 71, ⟨509, 18, (39 : ℚ) / 71⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (27921 : ℚ) / 106, ⟨526, 18, (43 : ℚ) / 53⟩⟩,
  ⟨4, 8, 253, (17102800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (11502 : ℚ) / 43, ⟨534, 18, (42 : ℚ) / 43⟩⟩,
  ⟨4, 8, 381, (25755600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (13 : ℚ) / 217], (20087 : ℚ) / 76, ⟨528, 18, (23 : ℚ) / 38⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (7 : ℚ) / 173, (28 : ℚ) / 519], (31767 : ℚ) / 122, ⟨520, 18, (47 : ℚ) / 61⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812, (17 : ℚ) / 322], (49885 : ℚ) / 192, ⟨519, 18, (61 : ℚ) / 96⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593, (17 : ℚ) / 322], (32427 : ℚ) / 125, ⟨518, 18, (104 : ℚ) / 125⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (17 : ℚ) / 322], (11617 : ℚ) / 45, ⟨516, 18, (14 : ℚ) / 45⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (17 : ℚ) / 322], (2049 : ℚ) / 8, ⟨512, 18, (1 : ℚ) / 4⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (17 : ℚ) / 322], (40559 : ℚ) / 160, ⟨506, 18, (79 : ℚ) / 80⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (34669 : ℚ) / 134, ⟨517, 18, (30 : ℚ) / 67⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (18532 : ℚ) / 71, ⟨522, 18, (2 : ℚ) / 71⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (26 : ℚ) / 625], (16503 : ℚ) / 64, ⟨515, 18, (23 : ℚ) / 32⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812], (44465 : ℚ) / 172, ⟨517, 18, (3 : ℚ) / 86⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593], (29805 : ℚ) / 116, ⟨513, 18, (51 : ℚ) / 58⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369], (13551 : ℚ) / 53, ⟨511, 18, (19 : ℚ) / 53⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108], (14787 : ℚ) / 58, ⟨509, 18, (26 : ℚ) / 29⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (11655 : ℚ) / 46, ⟨506, 18, (17 : ℚ) / 23⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (102579 : ℚ) / 413, ⟨496, 18, (310 : ℚ) / 413⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (28181 : ℚ) / 112, ⟨503, 18, (13 : ℚ) / 56⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (10 : ℚ) / 339], (16897 : ℚ) / 67, ⟨504, 18, (26 : ℚ) / 67⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 491, (32 : ℚ) / 1473], (41995 : ℚ) / 168, ⟨499, 18, (79 : ℚ) / 84⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 850, (6 : ℚ) / 425, (8 : ℚ) / 425], (19226 : ℚ) / 77, ⟨499, 18, (29 : ℚ) / 77⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405], (67147 : ℚ) / 270, ⟨497, 18, (52 : ℚ) / 135⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683], (21959 : ℚ) / 89, ⟨493, 18, (41 : ℚ) / 89⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (6412 : ℚ) / 27, ⟨474, 18, (26 : ℚ) / 27⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (42450 : ℚ) / 173, ⟨490, 18, (130 : ℚ) / 173⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 385], (52229 : ℚ) / 218, ⟨479, 18, (18 : ℚ) / 109⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 355, (16 : ℚ) / 1065], (24803 : ℚ) / 103, ⟨481, 18, (63 : ℚ) / 103⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 137, (4 : ℚ) / 411, (16 : ℚ) / 1233], (9239 : ℚ) / 38, ⟨486, 18, (5 : ℚ) / 19⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408], (7445 : ℚ) / 31, ⟨480, 18, (10 : ℚ) / 31⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (19691 : ℚ) / 86, ⟨457, 18, (40 : ℚ) / 43⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (14064 : ℚ) / 61, ⟨461, 18, (7 : ℚ) / 61⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 499], (15380 : ℚ) / 67, ⟨459, 18, (7 : ℚ) / 67⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 657, (11 : ℚ) / 1084], (19813 : ℚ) / 85, ⟨466, 18, (16 : ℚ) / 85⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921], (21287 : ℚ) / 92, ⟨462, 18, (35 : ℚ) / 46⟩⟩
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
  ⟨3, 9, 71, (191984 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (28295 : ℚ) / 106, ⟨533, 18, (46 : ℚ) / 53⟩⟩,
  ⟨3, 9, 71, (191984 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318], (11386 : ℚ) / 43, ⟨529, 18, (25 : ℚ) / 43⟩⟩,
  ⟨3, 9, 77, (208208 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 958, (6 : ℚ) / 479, (8 : ℚ) / 479, (21 : ℚ) / 943, (28 : ℚ) / 943, (31 : ℚ) / 783], (19711 : ℚ) / 75, ⟨525, 18, (47 : ℚ) / 75⟩⟩,
  ⟨3, 9, 77, (208208 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (8 : ℚ) / 361, (6 : ℚ) / 203, (8 : ℚ) / 203], (17452 : ℚ) / 67, ⟨520, 18, (64 : ℚ) / 67⟩⟩,
  ⟨3, 9, 80, (216320 : ℚ) / 2507, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (95481 : ℚ) / 946729, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (8 : ℚ) / 361, (6 : ℚ) / 203, (8 : ℚ) / 203], (15728 : ℚ) / 61, ⟨515, 18, (41 : ℚ) / 61⟩⟩,
  ⟨4, 8, 135, (1140750 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901], (21113 : ℚ) / 80, ⟨527, 18, (33 : ℚ) / 40⟩⟩,
  ⟨4, 8, 253, (2137850 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (20 : ℚ) / 901], (54135 : ℚ) / 202, ⟨535, 18, (100 : ℚ) / 101⟩⟩,
  ⟨4, 8, 381, (3219450 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (95481 : ℚ) / 946729], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (21 : ℚ) / 382], (34419 : ℚ) / 130, ⟨529, 18, (34 : ℚ) / 65⟩⟩,
  ⟨4, 8, 441, (3726450 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (13 : ℚ) / 349, (11 : ℚ) / 185], (17374 : ℚ) / 67, ⟨518, 18, (42 : ℚ) / 67⟩⟩,
  ⟨4, 8, 567, (4791150 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (12 : ℚ) / 583, (16 : ℚ) / 583, (11 : ℚ) / 185], (64163 : ℚ) / 248, ⟨517, 18, (55 : ℚ) / 124⟩⟩,
  ⟨4, 8, 729, (6160050 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (7 : ℚ) / 516, (7 : ℚ) / 387, (11 : ℚ) / 456, (11 : ℚ) / 185], (67701 : ℚ) / 262, ⟨516, 18, (105 : ℚ) / 131⟩⟩,
  ⟨4, 8, 891, (7528950 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (6 : ℚ) / 635, (8 : ℚ) / 635, (17 : ℚ) / 1012, (17 : ℚ) / 759, (11 : ℚ) / 185], (125695 : ℚ) / 488, ⟨515, 18, (35 : ℚ) / 244⟩⟩,
  ⟨4, 8, 999, (8441550 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (20 : ℚ) / 901, (11 : ℚ) / 185], (4353 : ℚ) / 17, ⟨512, 18, (2 : ℚ) / 17⟩⟩,
  ⟨4, 8, 1053, (8897850 : ℚ) / 3923, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (20 : ℚ) / 901, (11 : ℚ) / 185], (11408 : ℚ) / 45, ⟨507, 18, (1 : ℚ) / 45⟩⟩,
  ⟨5, 7, 1875, (25350000 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (98779 : ℚ) / 380, ⟨519, 18, (169 : ℚ) / 190⟩⟩,
  ⟨5, 7, 2667, (5151120 : ℚ) / 509, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (34615 : ℚ) / 132, ⟨524, 18, (31 : ℚ) / 66⟩⟩,
  ⟨5, 7, 3963, (53579760 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (13 : ℚ) / 349], (48677 : ℚ) / 188, ⟨517, 18, (79 : ℚ) / 94⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (12 : ℚ) / 583, (16 : ℚ) / 583], (35813 : ℚ) / 138, ⟨519, 18, (2 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (7 : ℚ) / 516, (7 : ℚ) / 387, (11 : ℚ) / 456], (14965 : ℚ) / 58, ⟨516, 18, (1 : ℚ) / 29⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (6 : ℚ) / 635, (8 : ℚ) / 635, (17 : ℚ) / 1012, (17 : ℚ) / 759], (39607 : ℚ) / 154, ⟨514, 18, (29 : ℚ) / 77⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (20 : ℚ) / 901], (51909 : ℚ) / 202, ⟨513, 18, (96 : ℚ) / 101⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 3563, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (335241 : ℚ) / 4923961], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (20 : ℚ) / 901], (37811 : ℚ) / 148, ⟨510, 18, (71 : ℚ) / 74⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (6752 : ℚ) / 27, ⟨500, 18, (4 : ℚ) / 27⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (18492 : ℚ) / 73, ⟨506, 18, (46 : ℚ) / 73⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 426], (12442 : ℚ) / 49, ⟨507, 18, (41 : ℚ) / 49⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 139, (8 : ℚ) / 417], (1511 : ℚ) / 6, ⟨503, 18, (2 : ℚ) / 3⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (52415 : ℚ) / 208, ⟨503, 18, (103 : ℚ) / 104⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023], (20369 : ℚ) / 81, ⟨502, 18, (76 : ℚ) / 81⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (20716 : ℚ) / 83, ⟨499, 18, (15 : ℚ) / 83⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (11202 : ℚ) / 47, ⟨476, 18, (32 : ℚ) / 47⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (15759 : ℚ) / 64, ⟨492, 18, (15 : ℚ) / 32⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (36 : ℚ) / 1943], (9623 : ℚ) / 40, ⟨481, 18, (3 : ℚ) / 20⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 292, (1 : ℚ) / 73], (6539 : ℚ) / 27, ⟨484, 18, (10 : ℚ) / 27⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 742, (7 : ℚ) / 779, (11 : ℚ) / 918], (38689 : ℚ) / 158, ⟨489, 18, (58 : ℚ) / 79⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (99763 : ℚ) / 412, ⟨484, 18, (59 : ℚ) / 206⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (42175 : ℚ) / 184, ⟨458, 18, (39 : ℚ) / 92⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (10617 : ℚ) / 46, ⟨461, 18, (14 : ℚ) / 23⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 530], (16799 : ℚ) / 73, ⟨460, 18, (18 : ℚ) / 73⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 551, (16 : ℚ) / 1653], (14501 : ℚ) / 62, ⟨467, 18, (24 : ℚ) / 31⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (11854 : ℚ) / 51, ⟨464, 18, (44 : ℚ) / 51⟩⟩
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
  ⟨3, 9, 27, (121680 : ℚ) / 14393, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (2 : ℚ) / 189, (7 : ℚ) / 496, (7 : ℚ) / 372, (7 : ℚ) / 279], (17012 : ℚ) / 63, ⟨540, 18, (4 : ℚ) / 63⟩⟩,
  ⟨3, 9, 45, (202800 : ℚ) / 14393, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (2 : ℚ) / 189, (7 : ℚ) / 496, (7 : ℚ) / 372, (7 : ℚ) / 279], (19408 : ℚ) / 71, ⟨546, 18, (50 : ℚ) / 71⟩⟩,
  ⟨3, 9, 45, (202800 : ℚ) / 14393, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531, (8 : ℚ) / 109], (36491 : ℚ) / 137, ⟨532, 18, (98 : ℚ) / 137⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 14393, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (7 : ℚ) / 465, (5 : ℚ) / 128, (5 : ℚ) / 96], (25489 : ℚ) / 96, ⟨531, 18, (1 : ℚ) / 48⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 14393, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (14 : ℚ) / 565, (15 : ℚ) / 454, (16 : ℚ) / 331], (39049 : ℚ) / 148, ⟨527, 18, (51 : ℚ) / 74⟩⟩,
  ⟨3, 9, 71, (959920 : ℚ) / 43179, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (12 : ℚ) / 719, (16 : ℚ) / 719, (37 : ℚ) / 1247, (16 : ℚ) / 331], (35265 : ℚ) / 134, ⟨526, 18, (23 : ℚ) / 67⟩⟩,
  ⟨3, 9, 71, (959920 : ℚ) / 43179, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833, (8 : ℚ) / 679, (20 : ℚ) / 1273, (80 : ℚ) / 3819, (193 : ℚ) / 6910, (16 : ℚ) / 331], (10463 : ℚ) / 40, ⟨523, 18, (3 : ℚ) / 20⟩⟩,
  ⟨3, 9, 77, (1041040 : ℚ) / 43179, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (9 : ℚ) / 1781, (7 : ℚ) / 825, (13 : ℚ) / 1149, (7 : ℚ) / 464, (7 : ℚ) / 348, (7 : ℚ) / 261, (16 : ℚ) / 331], (3382 : ℚ) / 13, ⟨520, 18, (4 : ℚ) / 13⟩⟩,
  ⟨3, 9, 77, (1041040 : ℚ) / 43179, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (2 : ℚ) / 319, (8 : ℚ) / 957, (7 : ℚ) / 628, (7 : ℚ) / 471, (28 : ℚ) / 1413, (46 : ℚ) / 1741, (16 : ℚ) / 331], (31627 : ℚ) / 122, ⟨518, 18, (29 : ℚ) / 61⟩⟩,
  ⟨3, 9, 80, (1081600 : ℚ) / 43179, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29929 : ℚ) / 337561, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1108, (5 : ℚ) / 831, (8 : ℚ) / 997, (11 : ℚ) / 1028, (11 : ℚ) / 771, (37 : ℚ) / 1945, (148 : ℚ) / 5835, (16 : ℚ) / 331], (6791 : ℚ) / 27, ⟨503, 18, (1 : ℚ) / 27⟩⟩,
  ⟨4, 8, 135, (608400 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531], (15139 : ℚ) / 58, ⟨522, 18, (1 : ℚ) / 29⟩⟩,
  ⟨4, 8, 253, (3420560 : ℚ) / 21621, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531], (2651 : ℚ) / 10, ⟨530, 18, (1 : ℚ) / 5⟩⟩,
  ⟨4, 8, 381, (1717040 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (29929 : ℚ) / 337561], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (7 : ℚ) / 465, (8 : ℚ) / 187], (8381 : ℚ) / 32, ⟨523, 18, (13 : ℚ) / 16⟩⟩,
  ⟨4, 8, 441, (1987440 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (2 : ℚ) / 61, (14 : ℚ) / 219], (34195 : ℚ) / 134, ⟨510, 18, (25 : ℚ) / 67⟩⟩,
  ⟨4, 8, 567, (2555280 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 375, (17 : ℚ) / 683, (14 : ℚ) / 219], (49477 : ℚ) / 194, ⟨510, 18, (7 : ℚ) / 97⟩⟩,
  ⟨4, 8, 729, (3285360 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (14 : ℚ) / 219], (16066 : ℚ) / 63, ⟨510, 18, (2 : ℚ) / 63⟩⟩,
  ⟨4, 8, 891, (4015440 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (9 : ℚ) / 1781, (5 : ℚ) / 571, (11 : ℚ) / 942, (22 : ℚ) / 1413, (47 : ℚ) / 2264, (14 : ℚ) / 219], (35617 : ℚ) / 140, ⟨508, 18, (57 : ℚ) / 70⟩⟩,
  ⟨4, 8, 999, (4502160 : ℚ) / 7207, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (5 : ℚ) / 329, (20 : ℚ) / 987, (14 : ℚ) / 219], (4322 : ℚ) / 17, ⟨508, 18, (8 : ℚ) / 17⟩⟩,
  ⟨4, 8, 1053, (4745520 : ℚ) / 7207, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837, (14 : ℚ) / 219], (29131 : ℚ) / 118, ⟨493, 18, (44 : ℚ) / 59⟩⟩,
  ⟨5, 7, 1875, (8450000 : ℚ) / 3609, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (7 : ℚ) / 465], (15889 : ℚ) / 62, ⟨512, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 7, 2667, (12019280 : ℚ) / 3609, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (7 : ℚ) / 465], (16031 : ℚ) / 62, ⟨517, 18, (4 : ℚ) / 31⟩⟩,
  ⟨5, 7, 3963, (17859920 : ℚ) / 3609, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650, (2 : ℚ) / 61], (41997 : ℚ) / 164, ⟨512, 18, (13 : ℚ) / 82⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 10827, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 375, (17 : ℚ) / 683], (8999 : ℚ) / 35, ⟨514, 18, (8 : ℚ) / 35⟩⟩,
  ⟨5, 7, 6561, (3285360 : ℚ) / 401, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631], (28151 : ℚ) / 110, ⟨511, 18, (46 : ℚ) / 55⟩⟩,
  ⟨5, 7, 8019, (4015440 : ℚ) / 401, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (9 : ℚ) / 1781, (5 : ℚ) / 571, (11 : ℚ) / 942, (22 : ℚ) / 1413, (47 : ℚ) / 2264], (10723 : ℚ) / 42, ⟨510, 18, (13 : ℚ) / 21⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 10827, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (5 : ℚ) / 329, (20 : ℚ) / 987], (51031 : ℚ) / 199, ⟨512, 18, (174 : ℚ) / 199⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 10827, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837], (25513 : ℚ) / 102, ⟨500, 18, (13 : ℚ) / 51⟩⟩,
  ⟨6, 6, 16952, (286488800 : ℚ) / 6777, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650], (21807 : ℚ) / 88, ⟨495, 18, (27 : ℚ) / 44⟩⟩,
  ⟨6, 6, 27910, (471679000 : ℚ) / 6777, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (7 : ℚ) / 650], (5272 : ℚ) / 21, ⟨502, 18, (2 : ℚ) / 21⟩⟩,
  ⟨6, 6, 73429, (1240950100 : ℚ) / 6777, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393, (11 : ℚ) / 426], (26675 : ℚ) / 106, ⟨503, 18, (16 : ℚ) / 53⟩⟩,
  ⟨6, 6, 73429, (1240950100 : ℚ) / 6777, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833, (2 : ℚ) / 139, (8 : ℚ) / 417], (32935 : ℚ) / 132, ⟨499, 18, (1 : ℚ) / 66⟩⟩,
  ⟨6, 6, 101500, (1715350000 : ℚ) / 6777, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (9 : ℚ) / 1781, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (16969 : ℚ) / 68, ⟨499, 18, (3 : ℚ) / 34⟩⟩,
  ⟨6, 6, 131769, (247432900 : ℚ) / 753, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (14 : ℚ) / 2059, (7 : ℚ) / 772, (7 : ℚ) / 579, (28 : ℚ) / 1737], (20517 : ℚ) / 82, ⟨500, 18, (17 : ℚ) / 41⟩⟩,
  ⟨6, 6, 153954, (96363800 : ℚ) / 251, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (3169 : ℚ) / 13, ⟨487, 18, (7 : ℚ) / 13⟩⟩,
  ⟨7, 5, 196186, (6631086800 : ℚ) / 6787, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393], (17430 : ℚ) / 73, ⟨477, 18, (39 : ℚ) / 73⟩⟩,
  ⟨7, 5, 660861, (22337101800 : ℚ) / 6787, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1126, (7 : ℚ) / 1182, (11 : ℚ) / 1393], (15293 : ℚ) / 62, ⟨493, 18, (10 : ℚ) / 31⟩⟩,
  ⟨7, 5, 660861, (22337101800 : ℚ) / 6787, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833, (36 : ℚ) / 1943], (38069 : ℚ) / 158, ⟨481, 18, (70 : ℚ) / 79⟩⟩,
  ⟨7, 5, 1180090, (39887042000 : ℚ) / 6787, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (9 : ℚ) / 1781, (3 : ℚ) / 292, (1 : ℚ) / 73], (53819 : ℚ) / 222, ⟨484, 18, (95 : ℚ) / 111⟩⟩,
  ⟨7, 5, 2464727, (83307772600 : ℚ) / 6787, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (3 : ℚ) / 425, (4 : ℚ) / 425, (3 : ℚ) / 239], (17725 : ℚ) / 72, ⟨492, 18, (13 : ℚ) / 36⟩⟩,
  ⟨7, 5, 2464727, (83307772600 : ℚ) / 6787, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (15058 : ℚ) / 63, ⟨478, 18, (2 : ℚ) / 63⟩⟩,
  ⟨8, 4, 4655428, (314706932800 : ℚ) / 6797, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833], (13700 : ℚ) / 59, ⟨464, 18, (24 : ℚ) / 59⟩⟩,
  ⟨8, 4, 5947748, (402067764800 : ℚ) / 6797, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 1111, (5 : ℚ) / 833], (11456 : ℚ) / 49, ⟨467, 18, (29 : ℚ) / 49⟩⟩,
  ⟨8, 4, 12980984, (877514518400 : ℚ) / 6797, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (9 : ℚ) / 1781, (7 : ℚ) / 530], (22367 : ℚ) / 96, ⟨465, 18, (47 : ℚ) / 48⟩⟩,
  ⟨8, 4, 33046166, (2233920821600 : ℚ) / 6797, [(81 : ℚ) / 108241, (167281 : ℚ) / 93721761, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 965, (5 : ℚ) / 639, (6 : ℚ) / 575], (19258 : ℚ) / 81, ⟨475, 18, (41 : ℚ) / 81⟩⟩,
  ⟨8, 4, 39054560, (2640088256000 : ℚ) / 6797, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (12756 : ℚ) / 55, ⟨463, 18, (47 : ℚ) / 55⟩⟩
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
(`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5307`,
`55` primes in `[17..307]`). -/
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
    275 16 293 10000 modulus_13_P_baseLcm_p_gt_14 primes_13_P_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `P/baseLcm/B191`
(`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5307`,
`46` primes in `[191..461]`). -/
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

/-! ### `n = 13` (`k = 14`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 250.2005`, `B_target = 250.2156`, `5` intervals) -/

section Track_13_B_baseLcm

def B_scen_13_B_baseLcm : ℚ := (96077 : ℚ) / 384
def B_target_13_B_baseLcm : ℚ := (625539 : ℚ) / 2500
theorem B_scen_le_target_13_B_baseLcm : B_scen_13_B_baseLcm ≤ B_target_13_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_14` (`51` primes, `[17..277]`). -/
def primes_13_B_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 277
]
def NQ_13_B_baseLcm_p_gt_14 : ℕ := 40067921536498322035021608075248756511908413108892036697470101334271147724934153049573947506885124285087
def modulus_13_B_baseLcm_p_gt_14 : ℕ := 14438876204892535328540386685996641896631315747920334344300325716817950794157271392944467723581123387373951320

theorem primes_13_B_baseLcm_p_gt_14_prod_eq : (primes_13_B_baseLcm_p_gt_14.prod : ℕ) = NQ_13_B_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_B_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 251 1 78 100 modulus_13_B_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_p_gt_14 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 251 1 78 100 modulus_13_B_baseLcm_p_gt_14
    primes_13_B_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B191` (`42` primes, `[191..443]`). -/
def primes_13_B_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 431, 433, 443
]
def NQ_13_B_baseLcm_B191 : ℕ := 107063567197736419010537877486520307663443600495256241381005879116137747729935921032893012865446864021919
def modulus_13_B_baseLcm_B191 : ℕ := 38581427075376295954637429531042458069598535874470539144059278598291398771959708503413326116192431918938730840

theorem primes_13_B_baseLcm_B191_prod_eq : (primes_13_B_baseLcm_B191.prod : ℕ) = NQ_13_B_baseLcm_B191 := by decide +kernel

theorem primes_13_B_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 251 1 78 100 modulus_13_B_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_B191 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 251 1 78 100 modulus_13_B_baseLcm_B191
    primes_13_B_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_B_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (43929 : ℚ) / 178, ⟨493, 18, (52 : ℚ) / 89⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (20009 : ℚ) / 80, ⟨500, 18, (9 : ℚ) / 40⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289, (30 : ℚ) / 199], (32667 : ℚ) / 134, ⟨487, 18, (38 : ℚ) / 67⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (14 : ℚ) / 173, (56 : ℚ) / 519], (29189 : ℚ) / 120, ⟨486, 18, (29 : ℚ) / 60⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159, (53 : ℚ) / 565], (10350 : ℚ) / 43, ⟨481, 18, (17 : ℚ) / 43⟩⟩,
  ⟨3, 9, 71, (47996 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480, (53 : ℚ) / 565], (22017 : ℚ) / 92, ⟨478, 18, (29 : ℚ) / 46⟩⟩,
  ⟨3, 9, 71, (47996 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281, (53 : ℚ) / 565], (23001 : ℚ) / 97, ⟨474, 18, (24 : ℚ) / 97⟩⟩,
  ⟨3, 9, 77, (52052 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511, (16 : ℚ) / 281, (53 : ℚ) / 565], (12715 : ℚ) / 54, ⟨470, 18, (25 : ℚ) / 27⟩⟩,
  ⟨3, 9, 77, (52052 : ℚ) / 239, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281, (53 : ℚ) / 565], (34003 : ℚ) / 146, ⟨465, 18, (58 : ℚ) / 73⟩⟩,
  ⟨3, 9, 80, (54080 : ℚ) / 239, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281, (53 : ℚ) / 565], (10671 : ℚ) / 46, ⟨463, 18, (22 : ℚ) / 23⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289], (13933 : ℚ) / 58, ⟨480, 18, (13 : ℚ) / 29⟩⟩,
  ⟨4, 8, 253, (1710280 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289], (21499 : ℚ) / 88, ⟨488, 18, (27 : ℚ) / 44⟩⟩,
  ⟨4, 8, 381, (858520 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (19 : ℚ) / 200], (10605 : ℚ) / 44, ⟨482, 18, (1 : ℚ) / 22⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159], (21321 : ℚ) / 89, ⟨479, 18, (11 : ℚ) / 89⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480], (26533 : ℚ) / 111, ⟨478, 18, (8 : ℚ) / 111⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281], (43403 : ℚ) / 182, ⟨476, 18, (87 : ℚ) / 91⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511, (16 : ℚ) / 281], (16394 : ℚ) / 69, ⟨475, 18, (13 : ℚ) / 69⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281], (18626 : ℚ) / 79, ⟨471, 18, (43 : ℚ) / 79⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (31013 : ℚ) / 132, ⟨469, 18, (59 : ℚ) / 66⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (42557 : ℚ) / 179, ⟨475, 18, (89 : ℚ) / 179⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (30725 : ℚ) / 128, ⟨480, 18, (5 : ℚ) / 64⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 265], (15863 : ℚ) / 67, ⟨473, 18, (35 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 141, (20 : ℚ) / 423], (14954 : ℚ) / 63, ⟨474, 18, (46 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627], (76871 : ℚ) / 326, ⟨471, 18, (98 : ℚ) / 163⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511], (2819 : ℚ) / 12, ⟨469, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289], (24377 : ℚ) / 104, ⟨468, 18, (41 : ℚ) / 52⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289], (32847 : ℚ) / 140, ⟨469, 18, (17 : ℚ) / 70⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269], (14956 : ℚ) / 65, ⟨460, 18, (12 : ℚ) / 65⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269], (700 : ℚ) / 3, ⟨466, 18, (2 : ℚ) / 3⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (13 : ℚ) / 291], (8889 : ℚ) / 38, ⟨467, 18, (16 : ℚ) / 19⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (11 : ℚ) / 444, (11 : ℚ) / 333], (36155 : ℚ) / 156, ⟨463, 18, (41 : ℚ) / 78⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (7 : ℚ) / 429, (18 : ℚ) / 827, (24 : ℚ) / 827], (22027 : ℚ) / 95, ⟨463, 18, (69 : ℚ) / 95⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821], (6238 : ℚ) / 27, ⟨462, 18, (2 : ℚ) / 27⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652], (9697 : ℚ) / 42, ⟨461, 18, (16 : ℚ) / 21⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913], (7101 : ℚ) / 32, ⟨443, 18, (13 : ℚ) / 16⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913], (93299 : ℚ) / 406, ⟨459, 18, (122 : ℚ) / 203⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (2 : ℚ) / 63], (16357 : ℚ) / 73, ⟨448, 18, (10 : ℚ) / 73⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (9 : ℚ) / 512, (3 : ℚ) / 128], (13087 : ℚ) / 58, ⟨451, 18, (8 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (7 : ℚ) / 610, (14 : ℚ) / 915, (56 : ℚ) / 2745], (12087 : ℚ) / 53, ⟨456, 18, (6 : ℚ) / 53⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283], (54481 : ℚ) / 240, ⟨454, 18, (1 : ℚ) / 120⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537], (15783 : ℚ) / 73, ⟨432, 18, (30 : ℚ) / 73⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537], (20473 : ℚ) / 94, ⟨435, 18, (28 : ℚ) / 47⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (5 : ℚ) / 223], (3691 : ℚ) / 17, ⟨434, 18, (4 : ℚ) / 17⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (8 : ℚ) / 653, (14 : ℚ) / 857], (24713 : ℚ) / 112, ⟨441, 18, (17 : ℚ) / 56⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (7 : ℚ) / 830, (10 : ℚ) / 889, (40 : ℚ) / 2667], (30461 : ℚ) / 138, ⟨441, 18, (32 : ℚ) / 69⟩⟩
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
  ⟨3, 9, 71, (4799600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (29 : ℚ) / 885, (17 : ℚ) / 389, (25 : ℚ) / 429, (31 : ℚ) / 340], (39205 : ℚ) / 164, ⟨478, 18, (9 : ℚ) / 82⟩⟩,
  ⟨3, 9, 71, (4799600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351, (10 : ℚ) / 181, (31 : ℚ) / 340], (40510 : ℚ) / 171, ⟨473, 18, (137 : ℚ) / 171⟩⟩,
  ⟨3, 9, 77, (5205200 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (19 : ℚ) / 1217, (26 : ℚ) / 1249, (35 : ℚ) / 1261, (47 : ℚ) / 1270, (10 : ℚ) / 181, (31 : ℚ) / 340], (34825 : ℚ) / 148, ⟨470, 18, (45 : ℚ) / 74⟩⟩,
  ⟨3, 9, 77, (5205200 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192, (10 : ℚ) / 181, (31 : ℚ) / 340], (20933 : ℚ) / 90, ⟨465, 18, (8 : ℚ) / 45⟩⟩,
  ⟨3, 9, 80, (5408000 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671, (7 : ℚ) / 192, (10 : ℚ) / 181, (31 : ℚ) / 340], (14142 : ℚ) / 61, ⟨463, 18, (41 : ℚ) / 61⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192], (22235 : ℚ) / 92, ⟨483, 18, (17 : ℚ) / 46⟩⟩,
  ⟨4, 8, 253, (17102800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (7 : ℚ) / 192], (34899 : ℚ) / 142, ⟨491, 18, (38 : ℚ) / 71⟩⟩,
  ⟨4, 8, 381, (25755600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (21 : ℚ) / 229], (7273 : ℚ) / 30, ⟨484, 18, (13 : ℚ) / 15⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (15 : ℚ) / 299, (20 : ℚ) / 299], (40487 : ℚ) / 168, ⟨481, 18, (83 : ℚ) / 84⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (29 : ℚ) / 885, (17 : ℚ) / 389, (25 : ℚ) / 429], (98571 : ℚ) / 410, ⟨480, 18, (171 : ℚ) / 205⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351, (10 : ℚ) / 181], (48459 : ℚ) / 202, ⟨479, 18, (80 : ℚ) / 101⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (19 : ℚ) / 1217, (26 : ℚ) / 1249, (35 : ℚ) / 1261, (47 : ℚ) / 1270, (10 : ℚ) / 181], (59291 : ℚ) / 248, ⟨478, 18, (19 : ℚ) / 124⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192, (10 : ℚ) / 181], (47421 : ℚ) / 200, ⟨474, 18, (21 : ℚ) / 100⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671, (7 : ℚ) / 192, (10 : ℚ) / 181], (17497 : ℚ) / 74, ⟨472, 18, (33 : ℚ) / 37⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (18171 : ℚ) / 76, ⟨478, 18, (7 : ℚ) / 38⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (29690 : ℚ) / 123, ⟨482, 18, (94 : ℚ) / 123⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (11 : ℚ) / 178], (13337 : ℚ) / 56, ⟨476, 18, (9 : ℚ) / 28⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (14 : ℚ) / 411, (56 : ℚ) / 1233], (20053 : ℚ) / 84, ⟨477, 18, (19 : ℚ) / 42⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351], (21821 : ℚ) / 92, ⟨474, 18, (17 : ℚ) / 46⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (19 : ℚ) / 1217, (26 : ℚ) / 1249, (35 : ℚ) / 1261, (47 : ℚ) / 1270], (31673 : ℚ) / 134, ⟨472, 18, (49 : ℚ) / 67⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192], (14613 : ℚ) / 62, ⟨471, 18, (12 : ℚ) / 31⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671, (7 : ℚ) / 192], (5430 : ℚ) / 23, ⟨472, 18, (4 : ℚ) / 23⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113], (46481 : ℚ) / 201, ⟨462, 18, (100 : ℚ) / 201⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113], (11490 : ℚ) / 49, ⟨468, 18, (48 : ℚ) / 49⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (17 : ℚ) / 395], (125491 : ℚ) / 534, ⟨470, 18, (1 : ℚ) / 267⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (7 : ℚ) / 293, (13 : ℚ) / 408], (31669 : ℚ) / 136, ⟨465, 18, (49 : ℚ) / 68⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (71299 : ℚ) / 306, ⟨466, 18, (1 : ℚ) / 153⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589], (12299 : ℚ) / 53, ⟨464, 18, (6 : ℚ) / 53⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160, (17 : ℚ) / 671], (3481 : ℚ) / 15, ⟨464, 18, (2 : ℚ) / 15⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393], (20047 : ℚ) / 90, ⟨445, 18, (22 : ℚ) / 45⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393], (19143 : ℚ) / 83, ⟨461, 18, (23 : ℚ) / 83⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (8 : ℚ) / 263], (24747 : ℚ) / 110, ⟨449, 18, (52 : ℚ) / 55⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (5 : ℚ) / 296, (5 : ℚ) / 222], (32177 : ℚ) / 142, ⟨453, 18, (14 : ℚ) / 71⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (13 : ℚ) / 1182, (21 : ℚ) / 1432, (7 : ℚ) / 358], (37543 : ℚ) / 164, ⟨457, 18, (69 : ℚ) / 82⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (7 : ℚ) / 885, (11 : ℚ) / 1043, (9 : ℚ) / 640, (3 : ℚ) / 160], (72961 : ℚ) / 320, ⟨456, 18, (1 : ℚ) / 160⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442], (32308 : ℚ) / 149, ⟨433, 18, (99 : ℚ) / 149⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442], (15945 : ℚ) / 73, ⟨436, 18, (62 : ℚ) / 73⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (1 : ℚ) / 197, (4 : ℚ) / 591, (20 : ℚ) / 921], (29181 : ℚ) / 134, ⟨435, 18, (36 : ℚ) / 67⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (6 : ℚ) / 509, (8 : ℚ) / 509], (22119 : ℚ) / 100, ⟨442, 18, (19 : ℚ) / 50⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (2 : ℚ) / 245, (7 : ℚ) / 643, (9 : ℚ) / 620], (27007 : ℚ) / 122, ⟨442, 18, (45 : ℚ) / 61⟩⟩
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
  ⟨3, 9, 71, (2399800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357, (27 : ℚ) / 307], (8853 : ℚ) / 37, ⟨478, 18, (20 : ℚ) / 37⟩⟩,
  ⟨3, 9, 71, (2399800 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169, (27 : ℚ) / 307], (8537 : ℚ) / 36, ⟨474, 18, (5 : ℚ) / 18⟩⟩,
  ⟨3, 9, 77, (2602600 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169, (27 : ℚ) / 307], (28697 : ℚ) / 122, ⟨470, 18, (27 : ℚ) / 61⟩⟩,
  ⟨3, 9, 77, (2602600 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (28371 : ℚ) / 122, ⟨465, 18, (6 : ℚ) / 61⟩⟩,
  ⟨3, 9, 80, (2704000 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (18557 : ℚ) / 80, ⟨463, 18, (37 : ℚ) / 40⟩⟩,
  ⟨4, 8, 135, (1014000 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (13081 : ℚ) / 54, ⟨484, 18, (13 : ℚ) / 27⟩⟩,
  ⟨4, 8, 253, (17102800 : ℚ) / 24129, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (8375 : ℚ) / 34, ⟨492, 18, (11 : ℚ) / 17⟩⟩,
  ⟨4, 8, 381, (8585200 : ℚ) / 8043, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (19 : ℚ) / 215], (16037 : ℚ) / 66, ⟨485, 18, (32 : ℚ) / 33⟩⟩,
  ⟨4, 8, 441, (473200 : ℚ) / 383, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (4 : ℚ) / 83, (16 : ℚ) / 249], (20045 : ℚ) / 83, ⟨483, 18, (1 : ℚ) / 83⟩⟩,
  ⟨4, 8, 567, (608400 : ℚ) / 383, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357], (7469 : ℚ) / 31, ⟨481, 18, (27 : ℚ) / 31⟩⟩,
  ⟨4, 8, 729, (5475600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169], (48328 : ℚ) / 201, ⟨480, 18, (176 : ℚ) / 201⟩⟩,
  ⟨4, 8, 891, (6692400 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169], (33023 : ℚ) / 138, ⟨478, 18, (41 : ℚ) / 69⟩⟩,
  ⟨4, 8, 999, (7503600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169], (37979 : ℚ) / 160, ⟨474, 18, (59 : ℚ) / 80⟩⟩,
  ⟨4, 8, 1053, (7909200 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (40032 : ℚ) / 169, ⟨473, 18, (127 : ℚ) / 169⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (46253 : ℚ) / 192, ⟨481, 18, (77 : ℚ) / 96⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (16537 : ℚ) / 68, ⟨486, 18, (13 : ℚ) / 34⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293, (9 : ℚ) / 152], (29271 : ℚ) / 122, ⟨479, 18, (52 : ℚ) / 61⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (17 : ℚ) / 520, (17 : ℚ) / 390], (11304 : ℚ) / 47, ⟨481, 18, (1 : ℚ) / 47⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209], (16490 : ℚ) / 69, ⟨477, 18, (67 : ℚ) / 69⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537], (13795 : ℚ) / 58, ⟨475, 18, (20 : ℚ) / 29⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769], (20875 : ℚ) / 88, ⟨474, 18, (19 : ℚ) / 44⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705, (27 : ℚ) / 769], (11651 : ℚ) / 49, ⟨475, 18, (27 : ℚ) / 49⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293], (34445 : ℚ) / 148, ⟨465, 18, (35 : ℚ) / 74⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (5 : ℚ) / 293], (21002 : ℚ) / 89, ⟨471, 18, (85 : ℚ) / 89⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572, (7 : ℚ) / 170], (14902 : ℚ) / 63, ⟨473, 18, (5 : ℚ) / 63⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (13 : ℚ) / 568, (13 : ℚ) / 426], (18519 : ℚ) / 79, ⟨468, 18, (66 : ℚ) / 79⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75], (18741 : ℚ) / 80, ⟨468, 18, (21 : ℚ) / 40⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692], (88667 : ℚ) / 380, ⟨466, 18, (127 : ℚ) / 190⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891, (17 : ℚ) / 705], (22417 : ℚ) / 96, ⟨467, 18, (1 : ℚ) / 48⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572], (43455 : ℚ) / 194, ⟨447, 18, (96 : ℚ) / 97⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 572], (85799 : ℚ) / 370, ⟨463, 18, (144 : ℚ) / 185⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (8 : ℚ) / 273], (30765 : ℚ) / 136, ⟨452, 18, (29 : ℚ) / 68⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (7 : ℚ) / 435, (28 : ℚ) / 1305], (35041 : ℚ) / 154, ⟨455, 18, (6 : ℚ) / 77⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (2 : ℚ) / 191, (8 : ℚ) / 573, (7 : ℚ) / 376], (17011 : ℚ) / 74, ⟨459, 18, (28 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(1 : ℚ) / 1283, (1 : ℚ) / 132, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891], (58427 : ℚ) / 255, ⟨458, 18, (64 : ℚ) / 255⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467], (11545 : ℚ) / 53, ⟨435, 18, (35 : ℚ) / 53⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467], (15579 : ℚ) / 71, ⟨438, 18, (60 : ℚ) / 71⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (6 : ℚ) / 293], (27089 : ℚ) / 124, ⟨436, 18, (57 : ℚ) / 62⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 449, (3 : ℚ) / 202], (58589 : ℚ) / 264, ⟨443, 18, (113 : ℚ) / 132⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(1 : ℚ) / 1283, (7 : ℚ) / 898, (5 : ℚ) / 481, (20 : ℚ) / 1443], (33785 : ℚ) / 152, ⟨444, 18, (41 : ℚ) / 76⟩⟩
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
  ⟨3, 9, 71, (2399800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357, (27 : ℚ) / 307], (5747 : ℚ) / 24, ⟨478, 18, (11 : ℚ) / 12⟩⟩,
  ⟨3, 9, 71, (2399800 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169, (27 : ℚ) / 307], (38447 : ℚ) / 162, ⟨474, 18, (53 : ℚ) / 81⟩⟩,
  ⟨3, 9, 77, (2602600 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169, (27 : ℚ) / 307], (50377 : ℚ) / 214, ⟨470, 18, (87 : ℚ) / 107⟩⟩,
  ⟨3, 9, 77, (2602600 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (20015 : ℚ) / 86, ⟨465, 18, (20 : ℚ) / 43⟩⟩,
  ⟨3, 9, 80, (2704000 : ℚ) / 22193, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169, (27 : ℚ) / 307], (38073 : ℚ) / 164, ⟨464, 18, (25 : ℚ) / 82⟩⟩,
  ⟨4, 8, 135, (1014000 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (68365 : ℚ) / 282, ⟨484, 18, (121 : ℚ) / 141⟩⟩,
  ⟨4, 8, 253, (17102800 : ℚ) / 24129, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (27 : ℚ) / 769], (10600 : ℚ) / 43, ⟨493, 18, (1 : ℚ) / 43⟩⟩,
  ⟨4, 8, 381, (8585200 : ℚ) / 8043, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705, (19 : ℚ) / 215], (12645 : ℚ) / 52, ⟨486, 18, (9 : ℚ) / 26⟩⟩,
  ⟨4, 8, 441, (473200 : ℚ) / 383, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (4 : ℚ) / 83, (16 : ℚ) / 249], (32387 : ℚ) / 134, ⟨483, 18, (26 : ℚ) / 67⟩⟩,
  ⟨4, 8, 567, (608400 : ℚ) / 383, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (15 : ℚ) / 476, (5 : ℚ) / 119, (20 : ℚ) / 357], (19531 : ℚ) / 81, ⟨482, 18, (20 : ℚ) / 81⟩⟩,
  ⟨4, 8, 729, (5475600 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209, (9 : ℚ) / 169], (31522 : ℚ) / 131, ⟨481, 18, (33 : ℚ) / 131⟩⟩,
  ⟨4, 8, 891, (6692400 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537, (9 : ℚ) / 169], (13411 : ℚ) / 56, ⟨478, 18, (27 : ℚ) / 28⟩⟩,
  ⟨4, 8, 999, (7503600 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769, (9 : ℚ) / 169], (36583 : ℚ) / 154, ⟨475, 18, (8 : ℚ) / 77⟩⟩,
  ⟨4, 8, 1053, (7909200 : ℚ) / 2681, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369, (729 : ℚ) / 4489], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705, (27 : ℚ) / 769, (9 : ℚ) / 169], (14461 : ℚ) / 61, ⟨474, 18, (8 : ℚ) / 61⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (35199 : ℚ) / 146, ⟨482, 18, (13 : ℚ) / 73⟩⟩,
  ⟨5, 7, 2667, (3004820 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (17 : ℚ) / 705], (7058 : ℚ) / 29, ⟨486, 18, (22 : ℚ) / 29⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293, (9 : ℚ) / 152], (23051 : ℚ) / 96, ⟨480, 18, (11 : ℚ) / 48⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (17 : ℚ) / 520, (17 : ℚ) / 390], (19978 : ℚ) / 83, ⟨481, 18, (33 : ℚ) / 83⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (9 : ℚ) / 418, (6 : ℚ) / 209, (8 : ℚ) / 209], (34441 : ℚ) / 144, ⟨478, 18, (25 : ℚ) / 72⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (19 : ℚ) / 537], (23803 : ℚ) / 100, ⟨476, 18, (3 : ℚ) / 50⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692, (27 : ℚ) / 769], (56501 : ℚ) / 238, ⟨474, 18, (95 : ℚ) / 119⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761, (1565001 : ℚ) / 14341369], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705, (27 : ℚ) / 769], (34267 : ℚ) / 144, ⟨475, 18, (67 : ℚ) / 72⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293], (34007 : ℚ) / 146, ⟨465, 18, (62 : ℚ) / 73⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (5 : ℚ) / 293], (32827 : ℚ) / 139, ⟨472, 18, (46 : ℚ) / 139⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572, (7 : ℚ) / 170], (37403 : ℚ) / 158, ⟨473, 18, (36 : ℚ) / 79⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (13 : ℚ) / 568, (13 : ℚ) / 426], (24399 : ℚ) / 104, ⟨469, 18, (11 : ℚ) / 52⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75], (40325 : ℚ) / 172, ⟨468, 18, (77 : ℚ) / 86⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (17 : ℚ) / 692], (6772 : ℚ) / 29, ⟨467, 18, (1 : ℚ) / 29⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449, (1380625 : ℚ) / 18653761], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391, (17 : ℚ) / 705], (169199 : ℚ) / 724, ⟨467, 18, (145 : ℚ) / 362⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572], (15917 : ℚ) / 71, ⟨448, 18, (26 : ℚ) / 71⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 572], (45023 : ℚ) / 194, ⟨464, 18, (15 : ℚ) / 97⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (8 : ℚ) / 273], (29885 : ℚ) / 132, ⟨452, 18, (53 : ℚ) / 66⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (7 : ℚ) / 435, (28 : ℚ) / 1305], (6604 : ℚ) / 29, ⟨455, 18, (13 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (2 : ℚ) / 191, (8 : ℚ) / 573, (7 : ℚ) / 376], (14954 : ℚ) / 65, ⟨460, 18, (8 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225, (1194649 : ℚ) / 23941449], [(2 : ℚ) / 2651, (9 : ℚ) / 1187, (12 : ℚ) / 1187, (16 : ℚ) / 1187, (25 : ℚ) / 1391], (21097 : ℚ) / 92, ⟨458, 18, (29 : ℚ) / 46⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583], (35755 : ℚ) / 164, ⟨436, 18, (3 : ℚ) / 82⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (201601 : ℚ) / 9790641], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583], (24816 : ℚ) / 113, ⟨439, 18, (25 : ℚ) / 113⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (3 : ℚ) / 604, (1 : ℚ) / 151, (6 : ℚ) / 293], (16617 : ℚ) / 76, ⟨437, 18, (11 : ℚ) / 38⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 449, (3 : ℚ) / 202], (69743 : ℚ) / 314, ⟨444, 18, (35 : ℚ) / 157⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (1 : ℚ) / 81, (201601 : ℚ) / 9790641, (251001 : ℚ) / 7645225], [(2 : ℚ) / 2651, (5 : ℚ) / 641, (7 : ℚ) / 673, (10 : ℚ) / 721], (7119 : ℚ) / 32, ⟨444, 18, (15 : ℚ) / 16⟩⟩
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

def lam_13_B_baseLcm_i2_s4 : List (ℕ × ℚ) := [(3, (23814029694552846696 : ℚ)), (4, (7130117766534757650 : ℚ)), (5, (2638983178453622145 : ℚ)), (6, (726096410387728746 : ℚ)), (7, (269082787378981830 : ℚ)), (8, (46003597547493503 : ℚ))]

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
  ⟨3, 9, 27, (114075 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (27633 : ℚ) / 112, ⟨493, 18, (25 : ℚ) / 56⟩⟩,
  ⟨3, 9, 45, (190125 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (5751 : ℚ) / 23, ⟨500, 18, (2 : ℚ) / 23⟩⟩,
  ⟨3, 9, 45, (190125 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271, (3 : ℚ) / 22], (21931 : ℚ) / 90, ⟨487, 18, (16 : ℚ) / 45⟩⟩,
  ⟨3, 9, 63, (266175 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (17 : ℚ) / 234, (25 : ℚ) / 258], (92825 : ℚ) / 382, ⟨485, 18, (190 : ℚ) / 191⟩⟩,
  ⟨3, 9, 63, (266175 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (21 : ℚ) / 457, (19 : ℚ) / 310, (4 : ℚ) / 47], (6731 : ℚ) / 28, ⟨480, 18, (11 : ℚ) / 14⟩⟩,
  ⟨3, 9, 71, (299975 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (11 : ℚ) / 367, (44 : ℚ) / 1101, (17 : ℚ) / 319, (4 : ℚ) / 47], (17201 : ℚ) / 72, ⟨477, 18, (29 : ℚ) / 36⟩⟩,
  ⟨3, 9, 71, (299975 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199, (19 : ℚ) / 371, (4 : ℚ) / 47], (25071 : ℚ) / 106, ⟨473, 18, (2 : ℚ) / 53⟩⟩,
  ⟨3, 9, 77, (325325 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (30491 : ℚ) / 130, ⟨469, 18, (6 : ℚ) / 65⟩⟩,
  ⟨3, 9, 77, (325325 : ℚ) / 4493, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (17645 : ℚ) / 76, ⟨464, 18, (13 : ℚ) / 38⟩⟩,
  ⟨3, 9, 80, (338000 : ℚ) / 4493, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (19941 : ℚ) / 86, ⟨463, 18, (32 : ℚ) / 43⟩⟩,
  ⟨4, 8, 135, (4563000 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271], (2666 : ℚ) / 11, ⟨484, 18, (8 : ℚ) / 11⟩⟩,
  ⟨4, 8, 253, (8551400 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271], (13801 : ℚ) / 56, ⟨492, 18, (25 : ℚ) / 28⟩⟩,
  ⟨4, 8, 381, (12877800 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (13 : ℚ) / 154], (27707 : ℚ) / 114, ⟨486, 18, (5 : ℚ) / 57⟩⟩,
  ⟨4, 8, 441, (14905800 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (21 : ℚ) / 457, (19 : ℚ) / 310], (5555 : ℚ) / 23, ⟨483, 18, (1 : ℚ) / 23⟩⟩,
  ⟨4, 8, 567, (19164600 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (11 : ℚ) / 367, (44 : ℚ) / 1101, (17 : ℚ) / 319], (45287 : ℚ) / 188, ⟨481, 18, (73 : ℚ) / 94⟩⟩,
  ⟨4, 8, 729, (24640200 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199, (19 : ℚ) / 371], (6964 : ℚ) / 29, ⟨480, 18, (8 : ℚ) / 29⟩⟩,
  ⟨4, 8, 891, (30115800 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271, (19 : ℚ) / 371], (12425 : ℚ) / 52, ⟨477, 18, (23 : ℚ) / 26⟩⟩,
  ⟨4, 8, 999, (33766200 : ℚ) / 17999, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271, (19 : ℚ) / 371], (17561 : ℚ) / 74, ⟨474, 18, (23 : ℚ) / 37⟩⟩,
  ⟨4, 8, 1053, (35591400 : ℚ) / 17999, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (24659 : ℚ) / 104, ⟨474, 18, (11 : ℚ) / 52⟩⟩,
  ⟨5, 7, 1875, (63375000 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570], (21281 : ℚ) / 88, ⟨483, 18, (29 : ℚ) / 44⟩⟩,
  ⟨5, 7, 2667, (90144600 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570], (6103 : ℚ) / 25, ⟨488, 18, (6 : ℚ) / 25⟩⟩,
  ⟨5, 7, 3963, (133949400 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (7 : ℚ) / 125], (18305 : ℚ) / 76, ⟨481, 18, (27 : ℚ) / 38⟩⟩,
  ⟨5, 7, 6115, (206687000 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (5 : ℚ) / 162, (10 : ℚ) / 243], (14967 : ℚ) / 62, ⟨482, 18, (25 : ℚ) / 31⟩⟩,
  ⟨5, 7, 6561, (221761800 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199], (55587 : ℚ) / 232, ⟨479, 18, (23 : ℚ) / 116⟩⟩,
  ⟨5, 7, 8019, (271042200 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271], (13589 : ℚ) / 57, ⟨476, 18, (46 : ℚ) / 57⟩⟩,
  ⟨5, 7, 10981, (371157800 : ℚ) / 9013, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271], (39758 : ℚ) / 167, ⟨476, 18, (24 : ℚ) / 167⟩⟩,
  ⟨5, 7, 13609, (459984200 : ℚ) / 9013, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570, (9 : ℚ) / 271], (8840 : ℚ) / 37, ⟨477, 18, (31 : ℚ) / 37⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938], (16901 : ℚ) / 72, ⟨469, 18, (17 : ℚ) / 36⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938], (30937 : ℚ) / 130, ⟨475, 18, (62 : ℚ) / 65⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (9 : ℚ) / 232], (53425 : ℚ) / 224, ⟨477, 18, (1 : ℚ) / 112⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (14 : ℚ) / 657, (51 : ℚ) / 1795], (11570 : ℚ) / 49, ⟨472, 18, (12 : ℚ) / 49⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161], (7786 : ℚ) / 33, ⟨471, 18, (29 : ℚ) / 33⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347], (5411 : ℚ) / 23, ⟨470, 18, (12 : ℚ) / 23⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570], (9429 : ℚ) / 40, ⟨471, 18, (9 : ℚ) / 20⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987], (40603 : ℚ) / 180, ⟨451, 18, (13 : ℚ) / 90⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987], (34553 : ℚ) / 148, ⟨466, 18, (69 : ℚ) / 74⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (6 : ℚ) / 223], (17976 : ℚ) / 79, ⟨455, 18, (7 : ℚ) / 79⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (3 : ℚ) / 202, (2 : ℚ) / 101], (7553 : ℚ) / 33, ⟨457, 18, (25 : ℚ) / 33⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807], (16667 : ℚ) / 72, ⟨462, 18, (35 : ℚ) / 36⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651], (31413 : ℚ) / 136, ⟨461, 18, (65 : ℚ) / 68⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (34977 : ℚ) / 160, ⟨437, 18, (17 : ℚ) / 80⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (29947 : ℚ) / 136, ⟨440, 18, (27 : ℚ) / 68⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (7 : ℚ) / 375], (20181 : ℚ) / 92, ⟨438, 18, (33 : ℚ) / 46⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (4 : ℚ) / 387, (16 : ℚ) / 1161], (17181 : ℚ) / 77, ⟨446, 18, (20 : ℚ) / 77⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (7 : ℚ) / 953, (10 : ℚ) / 1021, (7 : ℚ) / 536], (18343 : ℚ) / 82, ⟨447, 18, (16 : ℚ) / 41⟩⟩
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
  ⟨3, 9, 27, (45630 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353, (7 : ℚ) / 145], (31197 : ℚ) / 128, ⟨487, 18, (29 : ℚ) / 64⟩⟩,
  ⟨3, 9, 45, (76050 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353, (7 : ℚ) / 145], (20999 : ℚ) / 85, ⟨494, 18, (8 : ℚ) / 85⟩⟩,
  ⟨3, 9, 45, (76050 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353, (19 : ℚ) / 147], (19011 : ℚ) / 79, ⟨481, 18, (23 : ℚ) / 79⟩⟩,
  ⟨3, 9, 63, (106470 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 160, (11 : ℚ) / 120], (40307 : ℚ) / 168, ⟨479, 18, (71 : ℚ) / 84⟩⟩,
  ⟨3, 9, 63, (106470 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (11 : ℚ) / 255, (13 : ℚ) / 226, (17 : ℚ) / 210], (6881 : ℚ) / 29, ⟨474, 18, (16 : ℚ) / 29⟩⟩,
  ⟨3, 9, 71, (119990 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (13 : ℚ) / 462, (17 : ℚ) / 453, (58 : ℚ) / 1159, (17 : ℚ) / 210], (22165 : ℚ) / 94, ⟨471, 18, (28 : ℚ) / 47⟩⟩,
  ⟨3, 9, 71, (119990 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207, (7 : ℚ) / 145, (17 : ℚ) / 210], (8643 : ℚ) / 37, ⟨467, 18, (7 : ℚ) / 37⟩⟩,
  ⟨3, 9, 77, (130130 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986, (7 : ℚ) / 145, (17 : ℚ) / 210], (29677 : ℚ) / 128, ⟨463, 18, (45 : ℚ) / 64⟩⟩,
  ⟨3, 9, 77, (130130 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312, (11 : ℚ) / 353, (7 : ℚ) / 145, (17 : ℚ) / 210], (39641 : ℚ) / 172, ⟨460, 18, (81 : ℚ) / 86⟩⟩,
  ⟨3, 9, 80, (135200 : ℚ) / 3749, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353, (7 : ℚ) / 145, (17 : ℚ) / 210], (42217 : ℚ) / 184, ⟨458, 18, (81 : ℚ) / 92⟩⟩,
  ⟨4, 8, 135, (2281500 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (14339 : ℚ) / 60, ⟨477, 18, (29 : ℚ) / 30⟩⟩,
  ⟨4, 8, 253, (4275700 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (25765 : ℚ) / 106, ⟨486, 18, (7 : ℚ) / 53⟩⟩,
  ⟨4, 8, 381, (6438900 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (17 : ℚ) / 214], (10784 : ℚ) / 45, ⟨479, 18, (13 : ℚ) / 45⟩⟩,
  ⟨4, 8, 441, (7452900 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (11 : ℚ) / 255, (13 : ℚ) / 226], (32855 : ℚ) / 138, ⟨476, 18, (11 : ℚ) / 69⟩⟩,
  ⟨4, 8, 567, (9582300 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (13 : ℚ) / 462, (17 : ℚ) / 453, (58 : ℚ) / 1159], (5699 : ℚ) / 24, ⟨474, 18, (11 : ℚ) / 12⟩⟩,
  ⟨4, 8, 729, (12320100 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207, (7 : ℚ) / 145], (70119 : ℚ) / 296, ⟨473, 18, (115 : ℚ) / 148⟩⟩,
  ⟨4, 8, 891, (15057900 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986, (7 : ℚ) / 145], (27367 : ℚ) / 116, ⟨471, 18, (49 : ℚ) / 58⟩⟩,
  ⟨4, 8, 999, (16883100 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312, (11 : ℚ) / 353, (7 : ℚ) / 145], (86585 : ℚ) / 368, ⟨470, 18, (105 : ℚ) / 184⟩⟩,
  ⟨4, 8, 1053, (17795700 : ℚ) / 18773, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353, (7 : ℚ) / 145], (15467 : ℚ) / 66, ⟨468, 18, (23 : ℚ) / 33⟩⟩,
  ⟨5, 7, 1875, (21125000 : ℚ) / 6267, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (26898 : ℚ) / 113, ⟨476, 18, (8 : ℚ) / 113⟩⟩,
  ⟨5, 7, 2667, (30048200 : ℚ) / 6267, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (31723 : ℚ) / 132, ⟨480, 18, (43 : ℚ) / 66⟩⟩,
  ⟨5, 7, 3963, (44649800 : ℚ) / 6267, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (11 : ℚ) / 210], (29391 : ℚ) / 124, ⟨474, 18, (3 : ℚ) / 62⟩⟩,
  ⟨5, 7, 6115, (206687000 : ℚ) / 18801, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 173, (19 : ℚ) / 493], (28987 : ℚ) / 122, ⟨475, 18, (12 : ℚ) / 61⟩⟩,
  ⟨5, 7, 6561, (24640200 : ℚ) / 2089, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207], (20765 : ℚ) / 88, ⟨471, 18, (41 : ℚ) / 44⟩⟩,
  ⟨5, 7, 8019, (30115800 : ℚ) / 2089, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986], (235 : ℚ), ⟨469, 18, (1 : ℚ)⟩⟩,
  ⟨5, 7, 10981, (371157800 : ℚ) / 18801, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312, (11 : ℚ) / 353], (18853 : ℚ) / 80, ⟨471, 18, (13 : ℚ) / 40⟩⟩,
  ⟨5, 7, 13609, (459984200 : ℚ) / 18801, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353], (75449 : ℚ) / 320, ⟨471, 18, (89 : ℚ) / 160⟩⟩,
  ⟨6, 6, 16952, (1145955200 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (15994 : ℚ) / 69, ⟨463, 18, (41 : ℚ) / 69⟩⟩,
  ⟨6, 6, 27910, (1886716000 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (18568 : ℚ) / 79, ⟨470, 18, (6 : ℚ) / 79⟩⟩,
  ⟨6, 6, 73429, (4963800400 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 193], (23561 : ℚ) / 100, ⟨471, 18, (11 : ℚ) / 50⟩⟩,
  ⟨6, 6, 73429, (4963800400 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (5 : ℚ) / 248, (5 : ℚ) / 186], (13770 : ℚ) / 59, ⟨466, 18, (46 : ℚ) / 59⟩⟩,
  ⟨6, 6, 101500, (6861400000 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (29877 : ℚ) / 128, ⟨466, 18, (53 : ℚ) / 64⟩⟩,
  ⟨6, 6, 131769, (8907584400 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312], (24779 : ℚ) / 106, ⟨467, 18, (28 : ℚ) / 53⟩⟩,
  ⟨6, 6, 153954, (10407290400 : ℚ) / 18829, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667], (32923 : ℚ) / 141, ⟨466, 18, (140 : ℚ) / 141⟩⟩,
  ⟨7, 5, 196186, (3315543400 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (10347 : ℚ) / 46, ⟨449, 18, (20 : ℚ) / 23⟩⟩,
  ⟨7, 5, 660861, (11168550900 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (17695 : ℚ) / 76, ⟨465, 18, (25 : ℚ) / 38⟩⟩,
  ⟨7, 5, 660861, (11168550900 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (11 : ℚ) / 426], (12715 : ℚ) / 56, ⟨454, 18, (3 : ℚ) / 28⟩⟩,
  ⟨7, 5, 1180090, (19943521000 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (2 : ℚ) / 139, (8 : ℚ) / 417], (14169 : ℚ) / 62, ⟨457, 18, (2 : ℚ) / 31⟩⟩,
  ⟨7, 5, 2464727, (41653886300 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (9 : ℚ) / 922, (6 : ℚ) / 461, (8 : ℚ) / 461], (17169 : ℚ) / 74, ⟨464, 18, (1 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2464727, (41653886300 : ℚ) / 2357, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 431, (4 : ℚ) / 431, (5 : ℚ) / 404, (5 : ℚ) / 303], (111723 : ℚ) / 484, ⟨461, 18, (161 : ℚ) / 242⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (34977 : ℚ) / 160, ⟨437, 18, (17 : ℚ) / 80⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (29947 : ℚ) / 136, ⟨440, 18, (27 : ℚ) / 68⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (36 : ℚ) / 1943], (18869 : ℚ) / 86, ⟨438, 18, (35 : ℚ) / 43⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (12 : ℚ) / 1117, (5 : ℚ) / 349], (13883 : ℚ) / 62, ⟨447, 18, (26 : ℚ) / 31⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846], (31777 : ℚ) / 142, ⟨447, 18, (40 : ℚ) / 71⟩⟩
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
(`D = 360360`, `B_scen = 250.2005`, `B_target = 250.2156`,
`51` primes in `[17..277]`). -/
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
    251 1 78 100 modulus_13_B_baseLcm_p_gt_14 primes_13_B_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `B/baseLcm/B191`
(`D = 360360`, `B_scen = 250.2005`, `B_target = 250.2156`,
`42` primes in `[191..443]`). -/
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
    251 1 78 100 modulus_13_B_baseLcm_B191 primes_13_B_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_B_baseLcm

/-! ### `n = 14` (`k = 15`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 332.9675`, `B_target = 333.0436`, `4` intervals) -/

section Track_14_P_baseLcm

def B_scen_14_P_baseLcm : ℚ := (51277 : ℚ) / 154
def B_target_14_P_baseLcm : ℚ := (832609 : ℚ) / 2500
theorem B_scen_le_target_14_P_baseLcm : B_scen_14_P_baseLcm ≤ B_target_14_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_15` (`65` primes, `[17..389]`). -/
def primes_14_P_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 353, 359, 373,
  389
]
def NQ_14_P_baseLcm_p_gt_15 : ℕ := 12358985697019969169298484184380926739032305000419290206593997754547692685677973684216539820007089198486630914319653324047763844013327193781
def modulus_14_P_baseLcm_p_gt_15 : ℕ := 4453684085778116089848401760683510759677681429951095418848213030828806536210914596844272289537754663566642316284230271853852178828642587550921160

theorem primes_14_P_baseLcm_p_gt_15_prod_eq : (primes_14_P_baseLcm_p_gt_15.prod : ℕ) = NQ_14_P_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_P_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 32 298 10000 modulus_14_P_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_p_gt_15 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 32 298 10000 modulus_14_P_baseLcm_p_gt_15
    primes_14_P_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B211` (`55` primes, `[211..569]`). -/
def primes_14_P_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 547, 569
]
def NQ_14_P_baseLcm_B211 : ℕ := 347544939527740397988757259528644151902747100184066244568407805041916928913266780033664643691618622240346890232775252966578051331862769046947
def modulus_14_P_baseLcm_B211 : ℕ := 125241294408216529819228566043742206579673945022330111892671436624905184503184816852931391000711686710531405364282890159036066577950067453757820920

theorem primes_14_P_baseLcm_B211_prod_eq : (primes_14_P_baseLcm_B211.prod : ℕ) = NQ_14_P_baseLcm_B211 := by decide +kernel

theorem primes_14_P_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 95 100 modulus_14_P_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_B211 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 95 100 modulus_14_P_baseLcm_B211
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
  ⟨4, 9, 225, (1764000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (41317 : ℚ) / 128, ⟨645, 18, (37 : ℚ) / 64⟩⟩,
  ⟨4, 9, 381, (2987040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (41637 : ℚ) / 130, ⟨640, 18, (37 : ℚ) / 65⟩⟩,
  ⟨4, 9, 381, (2987040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (17 : ℚ) / 424, (17 : ℚ) / 318], (27195 : ℚ) / 86, ⟨632, 18, (19 : ℚ) / 43⟩⟩,
  ⟨4, 9, 463, (3629920 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387, (3 : ℚ) / 62], (28055 : ℚ) / 89, ⟨630, 18, (40 : ℚ) / 89⟩⟩,
  ⟨4, 9, 463, (3629920 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269, (3 : ℚ) / 62], (84593 : ℚ) / 270, ⟨626, 18, (83 : ℚ) / 135⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 62], (29611 : ℚ) / 95, ⟨623, 18, (37 : ℚ) / 95⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 62], (12670 : ℚ) / 41, ⟨618, 18, (2 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (8905 : ℚ) / 29, ⟨614, 18, (4 : ℚ) / 29⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (23981 : ℚ) / 79, ⟨607, 18, (9 : ℚ) / 79⟩⟩,
  ⟨5, 8, 1280, (2508800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (29569 : ℚ) / 95, ⟨622, 18, (48 : ℚ) / 95⟩⟩,
  ⟨5, 8, 2667, (5227320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (7277 : ℚ) / 23, ⟨632, 18, (18 : ℚ) / 23⟩⟩,
  ⟨5, 8, 2831, (5548760 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (32309 : ℚ) / 104, ⟨621, 18, (17 : ℚ) / 52⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387], (34387 : ℚ) / 110, ⟨625, 18, (12 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269], (53267 : ℚ) / 171, ⟨623, 18, (1 : ℚ) / 171⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541], (13924 : ℚ) / 45, ⟨618, 18, (38 : ℚ) / 45⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478], (40798 : ℚ) / 133, ⟨613, 18, (67 : ℚ) / 133⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379], (62705 : ℚ) / 206, ⟨608, 18, (81 : ℚ) / 103⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (29903 : ℚ) / 99, ⟨604, 18, (10 : ℚ) / 99⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220], (26085 : ℚ) / 86, ⟨606, 18, (27 : ℚ) / 43⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220], (23181 : ℚ) / 76, ⟨610, 18, (1 : ℚ) / 38⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (7 : ℚ) / 216], (16199 : ℚ) / 53, ⟨611, 18, (15 : ℚ) / 53⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (14 : ℚ) / 771, (7 : ℚ) / 289], (42139 : ℚ) / 138, ⟨610, 18, (49 : ℚ) / 69⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (19112 : ℚ) / 63, ⟨606, 18, (46 : ℚ) / 63⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617], (18377 : ℚ) / 61, ⟨602, 18, (32 : ℚ) / 61⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586], (20893 : ℚ) / 70, ⟨596, 18, (33 : ℚ) / 35⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (52753 : ℚ) / 178, ⟨592, 18, (65 : ℚ) / 89⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301], (28531 : ℚ) / 98, ⟨582, 18, (13 : ℚ) / 49⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301], (11065 : ℚ) / 37, ⟨598, 18, (4 : ℚ) / 37⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (11 : ℚ) / 466], (4421 : ℚ) / 15, ⟨589, 18, (7 : ℚ) / 15⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (7 : ℚ) / 533, (10 : ℚ) / 571], (43535 : ℚ) / 148, ⟨588, 18, (23 : ℚ) / 74⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 582, (7 : ℚ) / 611, (11 : ℚ) / 720], (6766 : ℚ) / 23, ⟨588, 18, (8 : ℚ) / 23⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209], (27973 : ℚ) / 96, ⟨582, 18, (37 : ℚ) / 48⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220], (21051 : ℚ) / 73, ⟨576, 18, (54 : ℚ) / 73⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142], (40915 : ℚ) / 144, ⟨568, 18, (19 : ℚ) / 72⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142], (35445 : ℚ) / 124, ⟨571, 18, (43 : ℚ) / 62⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (9 : ℚ) / 529], (26015 : ℚ) / 92, ⟨565, 18, (25 : ℚ) / 46⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 538, (10 : ℚ) / 807], (29347 : ℚ) / 102, ⟨575, 18, (22 : ℚ) / 51⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 665, (16 : ℚ) / 1995, (33 : ℚ) / 3086], (110579 : ℚ) / 388, ⟨569, 18, (193 : ℚ) / 194⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301], (28299 : ℚ) / 100, ⟨565, 18, (49 : ℚ) / 50⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283], (31153 : ℚ) / 116, ⟨537, 18, (7 : ℚ) / 58⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283], (13583 : ℚ) / 50, ⟨543, 18, (8 : ℚ) / 25⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 256], (1645 : ℚ) / 6, ⟨548, 18, (1 : ℚ) / 3⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1107, (5 : ℚ) / 593], (16090 : ℚ) / 59, ⟨545, 18, (25 : ℚ) / 59⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781], (13284 : ℚ) / 49, ⟨542, 18, (10 : ℚ) / 49⟩⟩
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
  ⟨4, 9, 225, (280000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (30491 : ℚ) / 94, ⟨648, 18, (35 : ℚ) / 47⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (13 : ℚ) / 216], (20597 : ℚ) / 64, ⟨643, 18, (21 : ℚ) / 32⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (11 : ℚ) / 268, (11 : ℚ) / 201], (34833 : ℚ) / 110, ⟨633, 18, (18 : ℚ) / 55⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379, (14 : ℚ) / 263], (7262 : ℚ) / 23, ⟨631, 18, (11 : ℚ) / 23⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355, (14 : ℚ) / 263], (43933 : ℚ) / 140, ⟨627, 18, (43 : ℚ) / 70⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (14 : ℚ) / 263], (49937 : ℚ) / 160, ⟨624, 18, (17 : ℚ) / 80⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129, (14 : ℚ) / 263], (28157 : ℚ) / 91, ⟨618, 18, (76 : ℚ) / 91⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (63405 : ℚ) / 206, ⟨615, 18, (60 : ℚ) / 103⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (3959 : ℚ) / 13, ⟨609, 18, (1 : ℚ) / 13⟩⟩,
  ⟨5, 8, 1280, (2508800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (10972 : ℚ) / 35, ⟨626, 18, (34 : ℚ) / 35⟩⟩,
  ⟨5, 8, 2667, (5227320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (97499 : ℚ) / 306, ⟨637, 18, (38 : ℚ) / 153⟩⟩,
  ⟨5, 8, 2831, (5548760 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (2 : ℚ) / 47], (23159 : ℚ) / 74, ⟨625, 18, (34 : ℚ) / 37⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379], (122496 : ℚ) / 389, ⟨629, 18, (311 : ℚ) / 389⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355], (26985 : ℚ) / 86, ⟨627, 18, (24 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033], (18385 : ℚ) / 59, ⟨623, 18, (13 : ℚ) / 59⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129], (15755 : ℚ) / 51, ⟨617, 18, (43 : ℚ) / 51⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607], (11355 : ℚ) / 37, ⟨613, 18, (29 : ℚ) / 37⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (14326 : ℚ) / 47, ⟨609, 18, (29 : ℚ) / 47⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (9461 : ℚ) / 31, ⟨610, 18, (12 : ℚ) / 31⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (28541 : ℚ) / 93, ⟨613, 18, (73 : ℚ) / 93⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (7 : ℚ) / 228], (35053 : ℚ) / 114, ⟨614, 18, (55 : ℚ) / 57⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (4 : ℚ) / 233, (16 : ℚ) / 699], (1843 : ℚ) / 6, ⟨614, 18, (1 : ℚ) / 3⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 618, (14 : ℚ) / 927, (32 : ℚ) / 1589], (53083 : ℚ) / 174, ⟨610, 18, (13 : ℚ) / 87⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (28 : ℚ) / 1503], (13027 : ℚ) / 43, ⟨605, 18, (39 : ℚ) / 43⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681], (12922 : ℚ) / 43, ⟨601, 18, (1 : ℚ) / 43⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (48981 : ℚ) / 164, ⟨597, 18, (27 : ℚ) / 82⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (12289 : ℚ) / 42, ⟨585, 18, (4 : ℚ) / 21⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (18031 : ℚ) / 60, ⟨601, 18, (1 : ℚ) / 30⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (24 : ℚ) / 1081], (20733 : ℚ) / 70, ⟨592, 18, (13 : ℚ) / 35⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 569, (18 : ℚ) / 1097], (4433 : ℚ) / 15, ⟨591, 18, (1 : ℚ) / 15⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188], (25417 : ℚ) / 86, ⟨591, 18, (4 : ℚ) / 43⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665], (36634 : ℚ) / 125, ⟨586, 18, (18 : ℚ) / 125⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641, (6 : ℚ) / 467], (48773 : ℚ) / 168, ⟨580, 18, (53 : ℚ) / 84⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (20246 : ℚ) / 71, ⟨570, 18, (22 : ℚ) / 71⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (41883 : ℚ) / 146, ⟨573, 18, (54 : ℚ) / 73⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (16 : ℚ) / 1009], (19861 : ℚ) / 70, ⟨567, 18, (16 : ℚ) / 35⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 807, (11 : ℚ) / 951], (47921 : ℚ) / 166, ⟨577, 18, (30 : ℚ) / 83⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 530, (2 : ℚ) / 265, (3 : ℚ) / 298], (13741 : ℚ) / 48, ⟨572, 18, (13 : ℚ) / 24⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611, (6 : ℚ) / 641], (22477 : ℚ) / 79, ⟨569, 18, (3 : ℚ) / 79⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (21791 : ℚ) / 81, ⟨538, 18, (4 : ℚ) / 81⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (39458 : ℚ) / 145, ⟨544, 18, (36 : ℚ) / 145⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (11 : ℚ) / 1011], (14009 : ℚ) / 51, ⟨549, 18, (19 : ℚ) / 51⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 503, (4 : ℚ) / 503], (22156 : ℚ) / 81, ⟨547, 18, (5 : ℚ) / 81⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(2 : ℚ) / 3155, (5 : ℚ) / 1302, (7 : ℚ) / 1367, (11 : ℚ) / 1611], (32663 : ℚ) / 120, ⟨544, 18, (23 : ℚ) / 60⟩⟩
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

def prevCells_14_P_baseLcm_i1_s10 : List CellRow := [
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (11 : ℚ) / 310], (20463 : ℚ) / 62, ⟨660, 18, (3 : ℚ) / 31⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (11 : ℚ) / 310], (44372 : ℚ) / 133, ⟨667, 18, (33 : ℚ) / 133⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (29 : ℚ) / 326], (63475 : ℚ) / 194, ⟨654, 18, (37 : ℚ) / 97⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 308, (5 : ℚ) / 77], (44801 : ℚ) / 138, ⟨649, 18, (20 : ℚ) / 69⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (15 : ℚ) / 469, (9 : ℚ) / 211, (12 : ℚ) / 211], (62549 : ℚ) / 194, ⟨644, 18, (81 : ℚ) / 97⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 407, (12 : ℚ) / 407, (16 : ℚ) / 407, (7 : ℚ) / 131], (9926 : ℚ) / 31, ⟨640, 18, (12 : ℚ) / 31⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (11 : ℚ) / 711, (21 : ℚ) / 1018, (14 : ℚ) / 509, (56 : ℚ) / 1527, (7 : ℚ) / 131], (11771 : ℚ) / 37, ⟨636, 18, (10 : ℚ) / 37⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (11 : ℚ) / 310, (7 : ℚ) / 131], (52109 : ℚ) / 165, ⟨631, 18, (103 : ℚ) / 165⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (20573 : ℚ) / 64, ⟨642, 18, (29 : ℚ) / 32⟩⟩,
  ⟨4, 9, 225, (280000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (22427 : ℚ) / 69, ⟨650, 18, (4 : ℚ) / 69⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (13 : ℚ) / 216], (10642 : ℚ) / 33, ⟨644, 18, (32 : ℚ) / 33⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (11 : ℚ) / 268, (11 : ℚ) / 201], (24751 : ℚ) / 78, ⟨634, 18, (25 : ℚ) / 39⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379, (14 : ℚ) / 263], (28792 : ℚ) / 91, ⟨632, 18, (72 : ℚ) / 91⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355, (14 : ℚ) / 263], (21698 : ℚ) / 69, ⟨628, 18, (64 : ℚ) / 69⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (14 : ℚ) / 263], (48791 : ℚ) / 156, ⟨625, 18, (41 : ℚ) / 78⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129, (14 : ℚ) / 263], (8372 : ℚ) / 27, ⟨620, 18, (4 : ℚ) / 27⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (29611 : ℚ) / 96, ⟨616, 18, (43 : ℚ) / 48⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (14 : ℚ) / 263], (24431 : ℚ) / 80, ⟨610, 18, (31 : ℚ) / 40⟩⟩,
  ⟨5, 8, 1280, (2508800 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (68483 : ℚ) / 218, ⟨628, 18, (31 : ℚ) / 109⟩⟩,
  ⟨5, 8, 2667, (5227320 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (28416 : ℚ) / 89, ⟨638, 18, (50 : ℚ) / 89⟩⟩,
  ⟨5, 8, 2831, (5548760 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467, (2 : ℚ) / 47], (35125 : ℚ) / 112, ⟨627, 18, (13 : ℚ) / 56⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379], (33449 : ℚ) / 106, ⟨631, 18, (6 : ℚ) / 53⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355], (44021 : ℚ) / 140, ⟨628, 18, (61 : ℚ) / 70⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033], (54959 : ℚ) / 176, ⟨624, 18, (47 : ℚ) / 88⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129], (19813 : ℚ) / 64, ⟨619, 18, (5 : ℚ) / 32⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681, (15 : ℚ) / 607], (25219 : ℚ) / 82, ⟨615, 18, (4 : ℚ) / 41⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (22313 : ℚ) / 73, ⟨611, 18, (23 : ℚ) / 73⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (57194 : ℚ) / 187, ⟨611, 18, (131 : ℚ) / 187⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (6 : ℚ) / 467], (37521 : ℚ) / 122, ⟨615, 18, (6 : ℚ) / 61⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641, (7 : ℚ) / 228], (24343 : ℚ) / 79, ⟨616, 18, (22 : ℚ) / 79⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (4 : ℚ) / 233, (16 : ℚ) / 699], (5233 : ℚ) / 17, ⟨615, 18, (11 : ℚ) / 17⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 618, (14 : ℚ) / 927, (32 : ℚ) / 1589], (33019 : ℚ) / 108, ⟨611, 18, (25 : ℚ) / 54⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (28 : ℚ) / 1503], (30361 : ℚ) / 100, ⟨607, 18, (11 : ℚ) / 50⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665, (30 : ℚ) / 1681], (55415 : ℚ) / 184, ⟨602, 18, (31 : ℚ) / 92⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (11082 : ℚ) / 37, ⟨599, 18, (1 : ℚ) / 37⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (36070 : ℚ) / 123, ⟨586, 18, (62 : ℚ) / 123⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (6 : ℚ) / 641], (22588 : ℚ) / 75, ⟨602, 18, (26 : ℚ) / 75⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769, (24 : ℚ) / 1081], (54619 : ℚ) / 184, ⟨593, 18, (63 : ℚ) / 92⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 569, (18 : ℚ) / 1097], (29619 : ℚ) / 100, ⟨592, 18, (19 : ℚ) / 50⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188], (18957 : ℚ) / 64, ⟨592, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 897, (11 : ℚ) / 1480, (11 : ℚ) / 1110, (22 : ℚ) / 1665], (20561 : ℚ) / 70, ⟨587, 18, (16 : ℚ) / 35⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641, (6 : ℚ) / 467], (21255 : ℚ) / 73, ⟨582, 18, (24 : ℚ) / 73⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (19721 : ℚ) / 69, ⟨571, 18, (43 : ℚ) / 69⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 769], (54055 : ℚ) / 188, ⟨575, 18, (5 : ℚ) / 94⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (16 : ℚ) / 1009], (27301 : ℚ) / 96, ⟨568, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (7 : ℚ) / 807, (11 : ℚ) / 951], (23147 : ℚ) / 80, ⟨578, 18, (27 : ℚ) / 40⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 530, (2 : ℚ) / 265, (3 : ℚ) / 298], (35579 : ℚ) / 124, ⟨573, 18, (53 : ℚ) / 62⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583, (6 : ℚ) / 641], (30249 : ℚ) / 106, ⟨570, 18, (39 : ℚ) / 53⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457], (24541 : ℚ) / 91, ⟨539, 18, (33 : ℚ) / 91⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457], (19913 : ℚ) / 73, ⟨545, 18, (41 : ℚ) / 73⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (11 : ℚ) / 1011], (9637 : ℚ) / 35, ⟨550, 18, (24 : ℚ) / 35⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 503, (4 : ℚ) / 503], (4387 : ℚ) / 16, ⟨548, 18, (3 : ℚ) / 8⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1807, (7 : ℚ) / 1814, (3 : ℚ) / 583, (4 : ℚ) / 583], (20205 : ℚ) / 74, ⟨546, 18, (3 : ℚ) / 37⟩⟩
]

theorem prevCells_14_P_baseLcm_i1_s10_ok_p1 :
    (prevCells_14_P_baseLcm_i1_s10.take 26).all (checkCellRow 14 ((44372 : ℚ) / 133)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i1_s10_ok_p2 :
    (prevCells_14_P_baseLcm_i1_s10.drop 26).all (checkCellRow 14 ((44372 : ℚ) / 133)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i1_s10_ok :
    prevCells_14_P_baseLcm_i1_s10.all (checkCellRow 14 ((44372 : ℚ) / 133)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i1_s10 (checkCellRow 14 ((44372 : ℚ) / 133)) prevCells_14_P_baseLcm_i1_s10_ok_p1 prevCells_14_P_baseLcm_i1_s10_ok_p2

def lam_14_P_baseLcm_i1_s10 : List (ℕ × ℚ) := [(3, (256241486610181776862890 : ℚ)), (4, (45462199237290315249868 : ℚ)), (5, (13316604653031660710752 : ℚ)), (6, (2094891249303480438256 : ℚ)), (7, (592209941059095937856 : ℚ)), (8, (82557090670834920996 : ℚ)), (9, (8374178350623355922 : ℚ))]

theorem lam_14_P_baseLcm_i1_s10_ok_p1_p1 :
    ((prevCells_14_P_baseLcm_i1_s10.take 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s10_ok_p1_p2 :
    ((prevCells_14_P_baseLcm_i1_s10.take 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s10_ok_p1 :
    (prevCells_14_P_baseLcm_i1_s10.take 26).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i1_s10.take 26) (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) lam_14_P_baseLcm_i1_s10_ok_p1_p1 lam_14_P_baseLcm_i1_s10_ok_p1_p2

theorem lam_14_P_baseLcm_i1_s10_ok_p2_p1 :
    ((prevCells_14_P_baseLcm_i1_s10.drop 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s10_ok_p2_p2 :
    ((prevCells_14_P_baseLcm_i1_s10.drop 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i1_s10_ok_p2 :
    (prevCells_14_P_baseLcm_i1_s10.drop 26).all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i1_s10.drop 26) (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) lam_14_P_baseLcm_i1_s10_ok_p2_p1 lam_14_P_baseLcm_i1_s10_ok_p2_p2

theorem lam_14_P_baseLcm_i1_s10_ok :
    prevCells_14_P_baseLcm_i1_s10.all (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i1_s10 (checkCellLambdaRow lam_14_P_baseLcm_i1_s10) lam_14_P_baseLcm_i1_s10_ok_p1 lam_14_P_baseLcm_i1_s10_ok_p2

def dmaxW_14_P_baseLcm_i1_s10 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨662, 18, (9 : ℚ) / 67⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨636, 18, (49 : ℚ) / 76⟩⟩
]

theorem dmaxW_14_P_baseLcm_i1_s10_ok :
    dmaxW_14_P_baseLcm_i1_s10.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_P_baseLcm lam_14_P_baseLcm_i1_s10) = true := by
  decide +kernel

def B_prior_14_P_baseLcm_i1_s10 : ℚ := (44372 : ℚ) / 133

def pdW_14_P_baseLcm_i1_s10 : List PddWitness := [
  ⟨1, 11, 177, (3 : ℚ) / 2, ⟨662, 18, (29 : ℚ) / 49⟩, 334, 1, 37, 100⟩
]

theorem pdW_14_P_baseLcm_i1_s10_ok :
    pdW_14_P_baseLcm_i1_s10.all (checkPddWitnessRowQ 128 14 B_prior_14_P_baseLcm_i1_s10 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i1_s10 NQ_14_P_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_P_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 27, (1058400 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391, (15 : ℚ) / 452], (93517 : ℚ) / 284, ⟨658, 18, (81 : ℚ) / 142⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391, (15 : ℚ) / 452], (11983 : ℚ) / 36, ⟨665, 18, (13 : ℚ) / 18⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391, (1 : ℚ) / 12], (36885 : ℚ) / 113, ⟨652, 18, (94 : ℚ) / 113⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (16 : ℚ) / 351, (42 : ℚ) / 691], (75779 : ℚ) / 234, ⟨647, 18, (80 : ℚ) / 117⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (13 : ℚ) / 436, (7 : ℚ) / 176, (7 : ℚ) / 132], (22184 : ℚ) / 69, ⟨643, 18, (1 : ℚ) / 69⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (10 : ℚ) / 491, (11 : ℚ) / 405, (18 : ℚ) / 497, (17 : ℚ) / 339], (13082 : ℚ) / 41, ⟨638, 18, (6 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (8 : ℚ) / 563, (9 : ℚ) / 475, (12 : ℚ) / 475, (16 : ℚ) / 475, (17 : ℚ) / 339], (13309 : ℚ) / 42, ⟨633, 18, (16 : ℚ) / 21⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (1865956 : ℚ) / 17264025, (2067844 : ℚ) / 13068225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 698, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 452, (17 : ℚ) / 339], (97887 : ℚ) / 311, ⟨629, 18, (155 : ℚ) / 311⟩⟩,
  ⟨4, 9, 135, (10584000 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391], (18329 : ℚ) / 57, ⟨643, 18, (7 : ℚ) / 57⟩⟩,
  ⟨4, 9, 225, (17640000 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (9 : ℚ) / 391], (16582 : ℚ) / 51, ⟨650, 18, (14 : ℚ) / 51⟩⟩,
  ⟨4, 9, 381, (29870400 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (1865956 : ℚ) / 17264025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123, (19 : ℚ) / 338], (56773 : ℚ) / 176, ⟨645, 18, (13 : ℚ) / 88⟩⟩,
  ⟨4, 9, 381, (29870400 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (11 : ℚ) / 280, (24 : ℚ) / 403], (60039 : ℚ) / 190, ⟨631, 18, (94 : ℚ) / 95⟩⟩,
  ⟨4, 9, 463, (36299200 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 323, (28 : ℚ) / 969, (24 : ℚ) / 403], (37163 : ℚ) / 118, ⟨629, 18, (52 : ℚ) / 59⟩⟩,
  ⟨4, 9, 463, (36299200 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (9 : ℚ) / 628, (3 : ℚ) / 157, (4 : ℚ) / 157, (24 : ℚ) / 403], (31919 : ℚ) / 102, ⟨625, 18, (44 : ℚ) / 51⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 698, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (24 : ℚ) / 403], (39229 : ℚ) / 126, ⟨622, 18, (43 : ℚ) / 63⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (14 : ℚ) / 1959, (37 : ℚ) / 3883, (55 : ℚ) / 4329, (63 : ℚ) / 3719, (9 : ℚ) / 391, (24 : ℚ) / 403], (28441 : ℚ) / 92, ⟨618, 18, (13 : ℚ) / 46⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661, (2 : ℚ) / 123, (9 : ℚ) / 391, (24 : ℚ) / 403], (17863 : ℚ) / 58, ⟨615, 18, (28 : ℚ) / 29⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 47711, [(13924 : ℚ) / 23765625, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225, (121 : ℚ) / 900], [(1 : ℚ) / 1707, (2 : ℚ) / 551, (5 : ℚ) / 1033, (10 : ℚ) / 1549, (23 : ℚ) / 2672, (23 : ℚ) / 2004, (2 : ℚ) / 123, (9 : ℚ) / 391, (24 : ℚ) / 403], (43311 : ℚ) / 142, ⟨610, 18, (1 : ℚ) / 71⟩⟩,
  ⟨5, 8, 1280, (100352000 : ℚ) / 24489, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123], (12623 : ℚ) / 40, ⟨631, 18, (3 : ℚ) / 20⟩⟩,
  ⟨5, 8, 2667, (69697600 : ℚ) / 8163, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (2 : ℚ) / 123], (57087 : ℚ) / 178, ⟨641, 18, (38 : ℚ) / 89⟩⟩,
  ⟨5, 8, 2831, (221950400 : ℚ) / 24489, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (11 : ℚ) / 280], (50393 : ℚ) / 160, ⟨629, 18, (73 : ℚ) / 80⟩⟩,
  ⟨5, 8, 5137, (402740800 : ℚ) / 24489, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 323, (28 : ℚ) / 969], (32621 : ℚ) / 103, ⟨633, 18, (43 : ℚ) / 103⟩⟩,
  ⟨5, 8, 5768, (452211200 : ℚ) / 24489, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (9 : ℚ) / 628, (3 : ℚ) / 157, (4 : ℚ) / 157], (15460 : ℚ) / 49, ⟨631, 18, (1 : ℚ) / 49⟩⟩,
  ⟨5, 8, 5768, (452211200 : ℚ) / 24489, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 698, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673], (13165 : ℚ) / 42, ⟨626, 18, (19 : ℚ) / 21⟩⟩,
  ⟨5, 8, 5768, (452211200 : ℚ) / 24489, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (14 : ℚ) / 1959, (37 : ℚ) / 3883, (55 : ℚ) / 4329, (63 : ℚ) / 3719, (9 : ℚ) / 391], (30814 : ℚ) / 99, ⟨622, 18, (50 : ℚ) / 99⟩⟩,
  ⟨5, 8, 6435, (56056000 : ℚ) / 2721, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661, (2 : ℚ) / 123, (9 : ℚ) / 391], (13007 : ℚ) / 42, ⟨619, 18, (8 : ℚ) / 21⟩⟩,
  ⟨5, 8, 7605, (66248000 : ℚ) / 2721, [(13924 : ℚ) / 23765625, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225, (6666724 : ℚ) / 89019225], [(1 : ℚ) / 1707, (2 : ℚ) / 551, (5 : ℚ) / 1033, (10 : ℚ) / 1549, (23 : ℚ) / 2672, (23 : ℚ) / 2004, (2 : ℚ) / 123, (9 : ℚ) / 391], (34483 : ℚ) / 112, ⟨615, 18, (43 : ℚ) / 56⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (38169 : ℚ) / 124, ⟨615, 18, (39 : ℚ) / 62⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (11452 : ℚ) / 37, ⟨619, 18, (1 : ℚ) / 37⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (10 : ℚ) / 363], (46493 : ℚ) / 150, ⟨619, 18, (68 : ℚ) / 75⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (1 : ℚ) / 65, (4 : ℚ) / 195], (28795 : ℚ) / 93, ⟨619, 18, (23 : ℚ) / 93⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (13 : ℚ) / 1273, (25 : ℚ) / 1836, (25 : ℚ) / 1377], (47385 : ℚ) / 154, ⟨615, 18, (30 : ℚ) / 77⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (14 : ℚ) / 1959, (37 : ℚ) / 3883, (55 : ℚ) / 4329, (63 : ℚ) / 3719], (31211 : ℚ) / 102, ⟨611, 18, (50 : ℚ) / 51⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661, (2 : ℚ) / 123], (83295 : ℚ) / 274, ⟨607, 18, (136 : ℚ) / 137⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(13924 : ℚ) / 23765625, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (5866084 : ℚ) / 113103225], [(1 : ℚ) / 1707, (2 : ℚ) / 551, (5 : ℚ) / 1033, (10 : ℚ) / 1549, (23 : ℚ) / 2672, (23 : ℚ) / 2004, (2 : ℚ) / 123], (20565 : ℚ) / 68, ⟨604, 18, (29 : ℚ) / 34⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (64159 : ℚ) / 218, ⟨588, 18, (67 : ℚ) / 109⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (35663 : ℚ) / 118, ⟨604, 18, (27 : ℚ) / 59⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (10 : ℚ) / 509], (16388 : ℚ) / 55, ⟨595, 18, (51 : ℚ) / 55⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 363, (16 : ℚ) / 1089], (6843 : ℚ) / 23, ⟨595, 18, (1 : ℚ) / 23⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (26219 : ℚ) / 88, ⟨595, 18, (39 : ℚ) / 44⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661], (46753 : ℚ) / 158, ⟨591, 18, (64 : ℚ) / 79⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(13924 : ℚ) / 23765625, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1707, (2 : ℚ) / 551, (5 : ℚ) / 1033, (10 : ℚ) / 1549, (23 : ℚ) / 2672, (23 : ℚ) / 2004], (43427 : ℚ) / 148, ⟨586, 18, (63 : ℚ) / 74⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (3719 : ℚ) / 13, ⟨572, 18, (2 : ℚ) / 13⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (42881 : ℚ) / 149, ⟨575, 18, (87 : ℚ) / 149⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (25350 : ℚ) / 89, ⟨569, 18, (59 : ℚ) / 89⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (17697 : ℚ) / 61, ⟨580, 18, (14 : ℚ) / 61⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (26497 : ℚ) / 92, ⟨576, 18, (1 : ℚ) / 46⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(13924 : ℚ) / 23765625, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1707, (4 : ℚ) / 1093, (8 : ℚ) / 1639, (17 : ℚ) / 2612, (17 : ℚ) / 1959], (41845 : ℚ) / 146, ⟨573, 18, (16 : ℚ) / 73⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923], (8623 : ℚ) / 32, ⟨538, 18, (15 : ℚ) / 16⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (4 : ℚ) / 923], (25894 : ℚ) / 95, ⟨545, 18, (13 : ℚ) / 95⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (6 : ℚ) / 1975, (8 : ℚ) / 769], (43234 : ℚ) / 157, ⟨550, 18, (118 : ℚ) / 157⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(13924 : ℚ) / 23765625, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1707, (3 : ℚ) / 1564, (5 : ℚ) / 868, (5 : ℚ) / 651], (41159 : ℚ) / 150, ⟨548, 18, (59 : ℚ) / 75⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(13924 : ℚ) / 23765625, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1707, (3 : ℚ) / 803, (3 : ℚ) / 602, (2 : ℚ) / 301], (40451 : ℚ) / 148, ⟨546, 18, (47 : ℚ) / 74⟩⟩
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
  ⟨3, 10, 27, (423360 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (196 : ℚ) / 2025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 895, (4 : ℚ) / 895, (5 : ℚ) / 839, (13 : ℚ) / 1636, (13 : ℚ) / 1227, (14 : ℚ) / 991, (34 : ℚ) / 1805, (2 : ℚ) / 67], (42979 : ℚ) / 131, ⟨656, 18, (22 : ℚ) / 131⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (196 : ℚ) / 2025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 895, (4 : ℚ) / 895, (5 : ℚ) / 839, (13 : ℚ) / 1636, (13 : ℚ) / 1227, (14 : ℚ) / 991, (34 : ℚ) / 1805, (2 : ℚ) / 67], (15588 : ℚ) / 47, ⟨663, 18, (15 : ℚ) / 47⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 895, (4 : ℚ) / 895, (5 : ℚ) / 839, (13 : ℚ) / 1636, (13 : ℚ) / 1227, (14 : ℚ) / 991, (34 : ℚ) / 1805, (17 : ℚ) / 227], (27969 : ℚ) / 86, ⟨650, 18, (19 : ℚ) / 43⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (196 : ℚ) / 2025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (19 : ℚ) / 489, (43 : ℚ) / 830], (90371 : ℚ) / 282, ⟨640, 18, (131 : ℚ) / 141⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025, (196 : ℚ) / 2025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (10 : ℚ) / 387, (40 : ℚ) / 1161, (30 : ℚ) / 653], (37595 : ℚ) / 118, ⟨637, 18, (12 : ℚ) / 59⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (196 : ℚ) / 2025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (4 : ℚ) / 227, (9 : ℚ) / 383, (11 : ℚ) / 351, (5 : ℚ) / 111], (65925 : ℚ) / 208, ⟨633, 18, (93 : ℚ) / 104⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (196 : ℚ) / 2025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (3 : ℚ) / 242, (2 : ℚ) / 121, (8 : ℚ) / 363, (2 : ℚ) / 67, (5 : ℚ) / 111], (61193 : ℚ) / 194, ⟨630, 18, (83 : ℚ) / 97⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 66611, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (196 : ℚ) / 2025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637, (3 : ℚ) / 341, (4 : ℚ) / 341, (11 : ℚ) / 703, (29 : ℚ) / 1390, (2 : ℚ) / 67, (5 : ℚ) / 111], (40181 : ℚ) / 128, ⟨627, 18, (53 : ℚ) / 64⟩⟩,
  ⟨4, 9, 135, (39200 : ℚ) / 617, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 895, (4 : ℚ) / 895, (5 : ℚ) / 839, (13 : ℚ) / 1636, (13 : ℚ) / 1227, (14 : ℚ) / 991, (34 : ℚ) / 1805], (24291 : ℚ) / 76, ⟨639, 18, (9 : ℚ) / 38⟩⟩,
  ⟨4, 9, 225, (196000 : ℚ) / 1851, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 895, (4 : ℚ) / 895, (5 : ℚ) / 839, (13 : ℚ) / 1636, (13 : ℚ) / 1227, (14 : ℚ) / 991, (34 : ℚ) / 1805], (78213 : ℚ) / 242, ⟨646, 18, (47 : ℚ) / 121⟩⟩,
  ⟨4, 9, 381, (995680 : ℚ) / 5553, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (196 : ℚ) / 2025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (13 : ℚ) / 285], (36937 : ℚ) / 116, ⟨636, 18, (49 : ℚ) / 58⟩⟩,
  ⟨4, 9, 381, (995680 : ℚ) / 5553, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (13 : ℚ) / 415, (11 : ℚ) / 163], (24863 : ℚ) / 80, ⟨621, 18, (23 : ℚ) / 40⟩⟩,
  ⟨4, 9, 463, (3629920 : ℚ) / 16659, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (9 : ℚ) / 493, (12 : ℚ) / 493, (11 : ℚ) / 163], (6211 : ℚ) / 20, ⟨621, 18, (1 : ℚ) / 10⟩⟩,
  ⟨4, 9, 463, (3629920 : ℚ) / 16659, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (3 : ℚ) / 242, (2 : ℚ) / 121, (8 : ℚ) / 363, (11 : ℚ) / 163], (11749 : ℚ) / 38, ⟨618, 18, (7 : ℚ) / 19⟩⟩,
  ⟨4, 9, 495, (431200 : ℚ) / 1851, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637, (3 : ℚ) / 341, (4 : ℚ) / 341, (11 : ℚ) / 703, (29 : ℚ) / 1390, (11 : ℚ) / 163], (28965 : ℚ) / 94, ⟨616, 18, (13 : ℚ) / 47⟩⟩,
  ⟨4, 9, 495, (431200 : ℚ) / 1851, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 256, (7 : ℚ) / 1100, (6 : ℚ) / 707, (8 : ℚ) / 707, (11 : ℚ) / 729, (27 : ℚ) / 1342, (11 : ℚ) / 163], (28183 : ℚ) / 92, ⟨612, 18, (31 : ℚ) / 46⟩⟩,
  ⟨4, 9, 585, (509600 : ℚ) / 1851, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (4 : ℚ) / 849, (6 : ℚ) / 955, (8 : ℚ) / 955, (32 : ℚ) / 2865, (27 : ℚ) / 1813, (36 : ℚ) / 1813, (11 : ℚ) / 163], (90155 : ℚ) / 294, ⟨613, 18, (44 : ℚ) / 147⟩⟩,
  ⟨4, 9, 585, (509600 : ℚ) / 1851, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 587, (8 : ℚ) / 1761, (11 : ℚ) / 1816, (5 : ℚ) / 619, (13 : ℚ) / 1207, (19 : ℚ) / 1323, (9 : ℚ) / 470, (11 : ℚ) / 163], (5703 : ℚ) / 19, ⟨600, 18, (6 : ℚ) / 19⟩⟩,
  ⟨5, 8, 1280, (100352000 : ℚ) / 83327, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (41559 : ℚ) / 134, ⟨620, 18, (19 : ℚ) / 67⟩⟩,
  ⟨5, 8, 2667, (209092800 : ℚ) / 83327, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (25853 : ℚ) / 82, ⟨630, 18, (23 : ℚ) / 41⟩⟩,
  ⟨5, 8, 2831, (221950400 : ℚ) / 83327, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709, (13 : ℚ) / 415], (36675 : ℚ) / 118, ⟨621, 18, (36 : ℚ) / 59⟩⟩,
  ⟨5, 8, 5137, (402740800 : ℚ) / 83327, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (9 : ℚ) / 493, (12 : ℚ) / 493], (33531 : ℚ) / 107, ⟨626, 18, (80 : ℚ) / 107⟩⟩,
  ⟨5, 8, 5768, (4390400 : ℚ) / 809, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (3 : ℚ) / 242, (2 : ℚ) / 121, (8 : ℚ) / 363], (29405 : ℚ) / 94, ⟨625, 18, (30 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5768, (4390400 : ℚ) / 809, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637, (3 : ℚ) / 341, (4 : ℚ) / 341, (11 : ℚ) / 703, (29 : ℚ) / 1390], (47941 : ℚ) / 154, ⟨622, 18, (47 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5768, (4390400 : ℚ) / 809, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 256, (7 : ℚ) / 1100, (6 : ℚ) / 707, (8 : ℚ) / 707, (11 : ℚ) / 729, (27 : ℚ) / 1342], (76757 : ℚ) / 248, ⟨619, 18, (1 : ℚ) / 124⟩⟩,
  ⟨5, 8, 6435, (504504000 : ℚ) / 83327, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (4 : ℚ) / 849, (6 : ℚ) / 955, (8 : ℚ) / 955, (32 : ℚ) / 2865, (27 : ℚ) / 1813, (36 : ℚ) / 1813], (32179 : ℚ) / 104, ⟨618, 18, (43 : ℚ) / 52⟩⟩,
  ⟨5, 8, 7605, (596232000 : ℚ) / 83327, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (2 : ℚ) / 587, (8 : ℚ) / 1761, (11 : ℚ) / 1816, (5 : ℚ) / 619, (13 : ℚ) / 1207, (19 : ℚ) / 1323, (9 : ℚ) / 470], (3345 : ℚ) / 11, ⟨608, 18, (2 : ℚ) / 11⟩⟩,
  ⟨6, 7, 16952, (1329036800 : ℚ) / 41679, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709], (10030 : ℚ) / 33, ⟨607, 18, (29 : ℚ) / 33⟩⟩,
  ⟨6, 7, 21609, (188238400 : ℚ) / 4631, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (8 : ℚ) / 709], (39733 : ℚ) / 130, ⟨611, 18, (18 : ℚ) / 65⟩⟩,
  ⟨6, 7, 56178, (489372800 : ℚ) / 4631, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598, (17 : ℚ) / 633], (11944 : ℚ) / 39, ⟨612, 18, (20 : ℚ) / 39⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 41679, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (4 : ℚ) / 265, (16 : ℚ) / 795], (19891 : ℚ) / 65, ⟨612, 18, (2 : ℚ) / 65⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 41679, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (40749 : ℚ) / 134, ⟨608, 18, (13 : ℚ) / 67⟩⟩,
  ⟨6, 7, 77105, (6045032000 : ℚ) / 41679, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 256, (9 : ℚ) / 1279, (7 : ℚ) / 746, (10 : ℚ) / 799, (40 : ℚ) / 2397], (30839 : ℚ) / 102, ⟨604, 18, (35 : ℚ) / 51⟩⟩,
  ⟨6, 7, 80877, (2113585600 : ℚ) / 13893, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 584, (1 : ℚ) / 146, (2 : ℚ) / 219, (8 : ℚ) / 657, (17 : ℚ) / 1047], (52465 : ℚ) / 174, ⟨603, 18, (4 : ℚ) / 87⟩⟩,
  ⟨6, 7, 98865, (861224000 : ℚ) / 4631, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578], (18969 : ℚ) / 64, ⟨592, 18, (25 : ℚ) / 32⟩⟩,
  ⟨7, 6, 166825, (13079080000 : ℚ) / 20847, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598], (42837 : ℚ) / 146, ⟨586, 18, (59 : ℚ) / 73⟩⟩,
  ⟨7, 6, 517270, (40553968000 : ℚ) / 20847, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 598], (37967 : ℚ) / 126, ⟨602, 18, (41 : ℚ) / 63⟩⟩,
  ⟨7, 6, 660861, (17270500800 : ℚ) / 6949, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808, (10 : ℚ) / 509], (24656 : ℚ) / 83, ⟨594, 18, (10 : ℚ) / 83⟩⟩,
  ⟨7, 6, 841901, (66005038400 : ℚ) / 20847, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637, (4 : ℚ) / 363, (16 : ℚ) / 1089], (39737 : ℚ) / 134, ⟨593, 18, (6 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1180090, (92519056000 : ℚ) / 20847, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 256, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (35621 : ℚ) / 120, ⟨593, 18, (41 : ℚ) / 60⟩⟩,
  ⟨7, 6, 1197248, (93864243200 : ℚ) / 20847, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (7 : ℚ) / 1336, (7 : ℚ) / 1002, (14 : ℚ) / 1503, (29 : ℚ) / 2335], (31359 : ℚ) / 106, ⟨591, 18, (36 : ℚ) / 53⟩⟩,
  ⟨7, 6, 1285245, (33587736000 : ℚ) / 6949, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219], (34807 : ℚ) / 120, ⟨580, 18, (7 : ℚ) / 60⟩⟩,
  ⟨8, 5, 4655428, (364985555200 : ℚ) / 10427, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808], (73745 : ℚ) / 256, ⟨576, 18, (17 : ℚ) / 128⟩⟩,
  ⟨8, 5, 5947748, (466303443200 : ℚ) / 10427, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 862, (2 : ℚ) / 431, (5 : ℚ) / 808], (9273 : ℚ) / 32, ⟨579, 18, (9 : ℚ) / 16⟩⟩,
  ⟨8, 5, 9260904, (726054873600 : ℚ) / 10427, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637, (7 : ℚ) / 485], (57923 : ℚ) / 202, ⟨573, 18, (50 : ℚ) / 101⟩⟩,
  ⟨8, 5, 27163265, (2129599976000 : ℚ) / 10427, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 256, (3 : ℚ) / 373, (4 : ℚ) / 373], (9341 : ℚ) / 32, ⟨583, 18, (13 : ℚ) / 16⟩⟩,
  ⟨8, 5, 27163265, (2129599976000 : ℚ) / 10427, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (3 : ℚ) / 544, (1 : ℚ) / 136, (1 : ℚ) / 102], (34599 : ℚ) / 119, ⟨581, 18, (59 : ℚ) / 119⟩⟩,
  ⟨8, 5, 33046166, (2590819414400 : ℚ) / 10427, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381], (30329 : ℚ) / 106, ⟨572, 18, (13 : ℚ) / 53⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637], (86025 : ℚ) / 316, ⟨544, 18, (73 : ℚ) / 158⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (5 : ℚ) / 1416, (3 : ℚ) / 637], (30837 : ℚ) / 112, ⟨550, 18, (37 : ℚ) / 56⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 256, (8 : ℚ) / 769], (21129 : ℚ) / 76, ⟨556, 18, (1 : ℚ) / 38⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (88804 : ℚ) / 54243225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 923, (1 : ℚ) / 163, (4 : ℚ) / 489], (33349 : ℚ) / 120, ⟨555, 18, (49 : ℚ) / 60⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 267, (4 : ℚ) / 801, (11 : ℚ) / 1652], (33935 : ℚ) / 124, ⟨547, 18, (21 : ℚ) / 62⟩⟩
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
(`D = 360360`, `B_scen = 332.9675`, `B_target = 333.0436`,
`65` primes in `[17..389]`). -/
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
    334 32 298 10000 modulus_14_P_baseLcm_p_gt_15 primes_14_P_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/B211`
(`D = 360360`, `B_scen = 332.9675`, `B_target = 333.0436`,
`55` primes in `[211..569]`). -/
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
    334 1 95 100 modulus_14_P_baseLcm_B211 primes_14_P_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_P_baseLcm

/-! ### `n = 14` (`k = 15`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 306.0069`, `B_target = 306.0263`, `4` intervals) -/

section Track_14_B_baseLcm

def B_scen_14_B_baseLcm : ℚ := (44065 : ℚ) / 144
def B_target_14_B_baseLcm : ℚ := (3060263 : ℚ) / 10000
theorem B_scen_le_target_14_B_baseLcm : B_scen_14_B_baseLcm ≤ B_target_14_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_15` (`61` primes, `[17..359]`). -/
def primes_14_B_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 337, 359
]
def NQ_14_B_baseLcm_p_gt_15 : ℕ := 246062942310256272516785361572798118869648263604087342584522736334010347333251977868470748962896852721529572479680282026525268881
def modulus_14_B_baseLcm_p_gt_15 : ℕ := 88671241890923950364148772896373530115866448272368914773758613265323968765010682744682119096269509846730396738777586431078645893957160

theorem primes_14_B_baseLcm_p_gt_15_prod_eq : (primes_14_B_baseLcm_p_gt_15.prod : ℕ) = NQ_14_B_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_B_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 307 1 97 100 modulus_14_B_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_p_gt_15 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 307 1 97 100 modulus_14_B_baseLcm_p_gt_15
    primes_14_B_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B211` (`51` primes, `[211..523]`). -/
def primes_14_B_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  503, 509, 523
]
def NQ_14_B_baseLcm_B211 : ℕ := 4295098298566800703463897143156673151791668903354520506484715520453896080020546530276032410712065128945407060062354787638011710651
def modulus_14_B_baseLcm_B211 : ℕ := 1547781622871532301500249974507938736979645806012835009716832084950765991396204147650271039524199789866766888164070171273233900050194360

theorem primes_14_B_baseLcm_B211_prod_eq : (primes_14_B_baseLcm_B211.prod : ℕ) = NQ_14_B_baseLcm_B211 := by decide +kernel

theorem primes_14_B_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 307 1 97 100 modulus_14_B_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_B211 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 307 1 97 100 modulus_14_B_baseLcm_B211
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
  ⟨4, 9, 225, (1764000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 80], (35241 : ℚ) / 118, ⟨597, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 9, 381, (2987040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (4 : ℚ) / 43], (14799 : ℚ) / 50, ⟨591, 18, (24 : ℚ) / 25⟩⟩,
  ⟨4, 9, 381, (2987040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (11 : ℚ) / 215, (26 : ℚ) / 381], (22307 : ℚ) / 76, ⟨587, 18, (1 : ℚ) / 38⟩⟩,
  ⟨4, 9, 463, (3629920 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (4 : ℚ) / 119, (16 : ℚ) / 357, (15 : ℚ) / 251], (8487 : ℚ) / 29, ⟨585, 18, (9 : ℚ) / 29⟩⟩,
  ⟨4, 9, 463, (3629920 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (10 : ℚ) / 427, (40 : ℚ) / 1281, (54 : ℚ) / 1297, (72 : ℚ) / 1297], (40368 : ℚ) / 139, ⟨580, 18, (116 : ℚ) / 139⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (1 : ℚ) / 61, (4 : ℚ) / 183, (10 : ℚ) / 343, (29 : ℚ) / 746, (54 : ℚ) / 973], (28307 : ℚ) / 98, ⟨577, 18, (34 : ℚ) / 49⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 80, (54 : ℚ) / 973], (36103 : ℚ) / 126, ⟨573, 18, (4 : ℚ) / 63⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 80, (54 : ℚ) / 973], (9971 : ℚ) / 35, ⟨569, 18, (27 : ℚ) / 35⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672, (10 : ℚ) / 379, (3 : ℚ) / 80, (54 : ℚ) / 973], (14199 : ℚ) / 50, ⟨567, 18, (24 : ℚ) / 25⟩⟩,
  ⟨5, 8, 1280, (2508800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (7529 : ℚ) / 26, ⟨579, 18, (2 : ℚ) / 13⟩⟩,
  ⟨5, 8, 2667, (5227320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (34187 : ℚ) / 116, ⟨589, 18, (25 : ℚ) / 58⟩⟩,
  ⟨5, 8, 2831, (5548760 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (24849 : ℚ) / 86, ⟨577, 18, (38 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (9 : ℚ) / 254, (6 : ℚ) / 127], (22390 : ℚ) / 77, ⟨581, 18, (43 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (10 : ℚ) / 427, (40 : ℚ) / 1281, (54 : ℚ) / 1297], (15637 : ℚ) / 54, ⟨579, 18, (4 : ℚ) / 27⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (1 : ℚ) / 61, (4 : ℚ) / 183, (10 : ℚ) / 343, (29 : ℚ) / 746], (20990 : ℚ) / 73, ⟨575, 18, (5 : ℚ) / 73⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 80], (20821 : ℚ) / 73, ⟨570, 18, (32 : ℚ) / 73⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 80], (31715 : ℚ) / 112, ⟨566, 18, (19 : ℚ) / 56⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672, (10 : ℚ) / 379, (3 : ℚ) / 80], (8503 : ℚ) / 30, ⟨566, 18, (13 : ℚ) / 15⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (13065 : ℚ) / 46, ⟨568, 18, (1 : ℚ) / 23⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (19429 : ℚ) / 68, ⟨571, 18, (15 : ℚ) / 34⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (5439 : ℚ) / 19, ⟨572, 18, (10 : ℚ) / 19⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387], (22873 : ℚ) / 80, ⟨571, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269], (57935 : ℚ) / 204, ⟨567, 18, (101 : ℚ) / 102⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541], (28219 : ℚ) / 100, ⟨564, 18, (19 : ℚ) / 50⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478], (50907 : ℚ) / 182, ⟨559, 18, (38 : ℚ) / 91⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672, (10 : ℚ) / 379], (18774 : ℚ) / 67, ⟨560, 18, (28 : ℚ) / 67⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220], (38919 : ℚ) / 142, ⟨548, 18, (11 : ℚ) / 71⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220], (208115 : ℚ) / 738, ⟨563, 18, (368 : ℚ) / 369⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (7 : ℚ) / 216], (29709 : ℚ) / 107, ⟨555, 18, (33 : ℚ) / 107⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (14 : ℚ) / 771, (7 : ℚ) / 289], (69297 : ℚ) / 250, ⟨554, 18, (47 : ℚ) / 125⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (28027 : ℚ) / 101, ⟨554, 18, (100 : ℚ) / 101⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617], (42901 : ℚ) / 156, ⟨550, 18, (1 : ℚ) / 78⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (5 : ℚ) / 817, (11 : ℚ) / 1348, (10 : ℚ) / 919, (13 : ℚ) / 896, (13 : ℚ) / 672], (17025 : ℚ) / 62, ⟨549, 18, (6 : ℚ) / 31⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301], (12925 : ℚ) / 48, ⟨538, 18, (13 : ℚ) / 24⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301], (18969 : ℚ) / 70, ⟨541, 18, (34 : ℚ) / 35⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (11 : ℚ) / 466], (5361 : ℚ) / 20, ⟨536, 18, (1 : ℚ) / 10⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (7 : ℚ) / 533, (10 : ℚ) / 571], (19127 : ℚ) / 70, ⟨546, 18, (17 : ℚ) / 35⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 582, (7 : ℚ) / 611, (11 : ℚ) / 720], (26263 : ℚ) / 97, ⟨541, 18, (49 : ℚ) / 97⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(2 : ℚ) / 3155, (8 : ℚ) / 1289, (5 : ℚ) / 604, (5 : ℚ) / 453, (18 : ℚ) / 1223], (4069 : ℚ) / 15, ⟨542, 18, (8 : ℚ) / 15⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781], (33297 : ℚ) / 130, ⟨512, 18, (17 : ℚ) / 65⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781], (39403 : ℚ) / 152, ⟨518, 18, (35 : ℚ) / 76⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (2 : ℚ) / 487, (5 : ℚ) / 913, (9 : ℚ) / 529], (17811 : ℚ) / 68, ⟨523, 18, (29 : ℚ) / 34⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 538, (10 : ℚ) / 807], (40127 : ℚ) / 154, ⟨521, 18, (10 : ℚ) / 77⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(2 : ℚ) / 3155, (5 : ℚ) / 773, (11 : ℚ) / 1275, (14 : ℚ) / 1217], (12017 : ℚ) / 46, ⟨522, 18, (11 : ℚ) / 23⟩⟩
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
  ⟨4, 9, 225, (280000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (14716 : ℚ) / 49, ⟨600, 18, (32 : ℚ) / 49⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (9 : ℚ) / 101], (12794 : ℚ) / 43, ⟨595, 18, (3 : ℚ) / 43⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (11 : ℚ) / 225, (44 : ℚ) / 675], (14456 : ℚ) / 49, ⟨590, 18, (2 : ℚ) / 49⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (9 : ℚ) / 280, (3 : ℚ) / 70, (2 : ℚ) / 35], (37067 : ℚ) / 126, ⟨588, 18, (23 : ℚ) / 63⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76, (12 : ℚ) / 223], (25695 : ℚ) / 88, ⟨583, 18, (43 : ℚ) / 44⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190, (12 : ℚ) / 223], (44725 : ℚ) / 154, ⟨580, 18, (65 : ℚ) / 77⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488, (19 : ℚ) / 538, (12 : ℚ) / 223], (42619 : ℚ) / 148, ⟨575, 18, (69 : ℚ) / 74⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348, (19 : ℚ) / 1011, (76 : ℚ) / 3033, (19 : ℚ) / 538, (12 : ℚ) / 223], (38933 : ℚ) / 136, ⟨572, 18, (37 : ℚ) / 68⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881, (19 : ℚ) / 538, (12 : ℚ) / 223], (37123 : ℚ) / 130, ⟨571, 18, (8 : ℚ) / 65⟩⟩,
  ⟨5, 8, 1280, (2508800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (43207 : ℚ) / 148, ⟨583, 18, (65 : ℚ) / 74⟩⟩,
  ⟨5, 8, 2667, (5227320 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (22875 : ℚ) / 77, ⟨594, 18, (12 : ℚ) / 77⟩⟩,
  ⟨5, 8, 2831, (5548760 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (12 : ℚ) / 199], (10779 : ℚ) / 37, ⟨582, 18, (24 : ℚ) / 37⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (5 : ℚ) / 149, (20 : ℚ) / 447], (11143 : ℚ) / 38, ⟨586, 18, (9 : ℚ) / 19⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76], (16062 : ℚ) / 55, ⟨584, 18, (4 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190], (143261 : ℚ) / 494, ⟨580, 18, (1 : ℚ) / 247⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488, (19 : ℚ) / 538], (37381 : ℚ) / 130, ⟨575, 18, (6 : ℚ) / 65⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348, (19 : ℚ) / 1011, (76 : ℚ) / 3033, (19 : ℚ) / 538], (22265 : ℚ) / 78, ⟨570, 18, (35 : ℚ) / 39⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881, (19 : ℚ) / 538], (15439 : ℚ) / 54, ⟨571, 18, (22 : ℚ) / 27⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (192763 : ℚ) / 674, ⟨571, 18, (336 : ℚ) / 337⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (12371 : ℚ) / 43, ⟨575, 18, (17 : ℚ) / 43⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (4 : ℚ) / 93], (62273 : ℚ) / 216, ⟨576, 18, (65 : ℚ) / 108⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (13 : ℚ) / 542, (15 : ℚ) / 469], (34553 : ℚ) / 120, ⟨575, 18, (53 : ℚ) / 60⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 440, (7 : ℚ) / 330, (14 : ℚ) / 495], (27457 : ℚ) / 96, ⟨572, 18, (1 : ℚ) / 48⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488], (8807 : ℚ) / 31, ⟨568, 18, (6 : ℚ) / 31⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348, (19 : ℚ) / 1011, (76 : ℚ) / 3033], (33225 : ℚ) / 118, ⟨563, 18, (8 : ℚ) / 59⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881], (44033 : ℚ) / 156, ⟨564, 18, (41 : ℚ) / 78⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (35299 : ℚ) / 128, ⟨551, 18, (35 : ℚ) / 64⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (16738 : ℚ) / 59, ⟨567, 18, (23 : ℚ) / 59⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (15 : ℚ) / 484], (33517 : ℚ) / 120, ⟨558, 18, (37 : ℚ) / 60⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 404, (7 : ℚ) / 303], (27881 : ℚ) / 100, ⟨557, 18, (31 : ℚ) / 50⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 262, (2 : ℚ) / 131, (8 : ℚ) / 393], (91513 : ℚ) / 328, ⟨558, 18, (1 : ℚ) / 164⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (1 : ℚ) / 126, (2 : ℚ) / 189, (7 : ℚ) / 496, (7 : ℚ) / 372], (22394 : ℚ) / 81, ⟨552, 18, (76 : ℚ) / 81⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433], (13537 : ℚ) / 49, ⟨552, 18, (26 : ℚ) / 49⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (21649 : ℚ) / 80, ⟨541, 18, (9 : ℚ) / 40⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (14978 : ℚ) / 55, ⟨544, 18, (36 : ℚ) / 55⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (8 : ℚ) / 357], (35019 : ℚ) / 130, ⟨538, 18, (49 : ℚ) / 65⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 241, (4 : ℚ) / 241], (16469 : ℚ) / 60, ⟨548, 18, (29 : ℚ) / 30⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (1 : ℚ) / 123, (4 : ℚ) / 369, (11 : ℚ) / 761], (7343 : ℚ) / 27, ⟨543, 18, (25 : ℚ) / 27⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (9 : ℚ) / 1522, (5 : ℚ) / 634, (10 : ℚ) / 951, (16 : ℚ) / 1141], (24541 : ℚ) / 90, ⟨545, 18, (16 : ℚ) / 45⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (8227 : ℚ) / 32, ⟨514, 18, (3 : ℚ) / 16⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (22897 : ℚ) / 88, ⟨520, 18, (17 : ℚ) / 44⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 311], (74113 : ℚ) / 282, ⟨525, 18, (88 : ℚ) / 141⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (10 : ℚ) / 1141, (7 : ℚ) / 599], (16209 : ℚ) / 62, ⟨522, 18, (27 : ℚ) / 31⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (11 : ℚ) / 1783, (9 : ℚ) / 1094, (6 : ℚ) / 547], (6295 : ℚ) / 24, ⟨524, 18, (7 : ℚ) / 12⟩⟩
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
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (4 : ℚ) / 1047, (7 : ℚ) / 1374, (5 : ℚ) / 736, (5 : ℚ) / 552, (5 : ℚ) / 414, (10 : ℚ) / 621, (40 : ℚ) / 1863, (29 : ℚ) / 1013, (106 : ℚ) / 2777], (22883 : ℚ) / 74, ⟨618, 18, (17 : ℚ) / 37⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (4 : ℚ) / 1047, (7 : ℚ) / 1374, (5 : ℚ) / 736, (5 : ℚ) / 552, (5 : ℚ) / 414, (10 : ℚ) / 621, (40 : ℚ) / 1863, (29 : ℚ) / 1013, (106 : ℚ) / 2777], (11261 : ℚ) / 36, ⟨625, 18, (11 : ℚ) / 18⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538, (16 : ℚ) / 171], (15711 : ℚ) / 52, ⟨604, 18, (7 : ℚ) / 26⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (10 : ℚ) / 181, (40 : ℚ) / 543], (21348 : ℚ) / 71, ⟨601, 18, (25 : ℚ) / 71⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (33 : ℚ) / 908, (11 : ℚ) / 227, (23 : ℚ) / 333], (36529 : ℚ) / 122, ⟨598, 18, (51 : ℚ) / 61⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (27 : ℚ) / 1079, (36 : ℚ) / 1079, (48 : ℚ) / 1079, (23 : ℚ) / 333], (26849 : ℚ) / 90, ⟨596, 18, (29 : ℚ) / 45⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 1175, (27 : ℚ) / 1133, (36 : ℚ) / 1133, (48 : ℚ) / 1133, (23 : ℚ) / 333], (128347 : ℚ) / 432, ⟨594, 18, (43 : ℚ) / 216⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (25 : ℚ) / 1924, (25 : ℚ) / 1443, (100 : ℚ) / 4329, (169 : ℚ) / 5487, (174 : ℚ) / 4237, (23 : ℚ) / 333], (21293 : ℚ) / 72, ⟨591, 18, (17 : ℚ) / 36⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (167961 : ℚ) / 566, ⟨593, 18, (142 : ℚ) / 283⟩⟩,
  ⟨4, 9, 225, (280000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (19 : ℚ) / 538], (14716 : ℚ) / 49, ⟨600, 18, (32 : ℚ) / 49⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881, (7 : ℚ) / 117], (29732 : ℚ) / 99, ⟨600, 18, (64 : ℚ) / 99⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (33 : ℚ) / 908, (11 : ℚ) / 227], (19147 : ℚ) / 64, ⟨598, 18, (11 : ℚ) / 32⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (27 : ℚ) / 1079, (36 : ℚ) / 1079, (48 : ℚ) / 1079], (17667 : ℚ) / 59, ⟨598, 18, (52 : ℚ) / 59⟩⟩,
  ⟨4, 9, 463, (5185600 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 1175, (27 : ℚ) / 1133, (36 : ℚ) / 1133, (48 : ℚ) / 1133], (23261 : ℚ) / 78, ⟨596, 18, (17 : ℚ) / 39⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (25 : ℚ) / 1924, (25 : ℚ) / 1443, (100 : ℚ) / 4329, (169 : ℚ) / 5487, (174 : ℚ) / 4237], (26759 : ℚ) / 90, ⟨594, 18, (29 : ℚ) / 45⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (13 : ℚ) / 1366, (5 : ℚ) / 394, (10 : ℚ) / 591, (16 : ℚ) / 709, (30 : ℚ) / 997, (40 : ℚ) / 997], (59099 : ℚ) / 200, ⟨590, 18, (99 : ℚ) / 100⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (3 : ℚ) / 677, (5 : ℚ) / 712, (5 : ℚ) / 534, (10 : ℚ) / 801, (14 : ℚ) / 841, (19 : ℚ) / 856, (14 : ℚ) / 473, (56 : ℚ) / 1419], (24161 : ℚ) / 82, ⟨589, 18, (12 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 191, (4 : ℚ) / 573, (7 : ℚ) / 752, (7 : ℚ) / 564, (7 : ℚ) / 423, (19 : ℚ) / 861, (70 : ℚ) / 2379, (139 : ℚ) / 3543], (12632 : ℚ) / 43, ⟨587, 18, (23 : ℚ) / 43⟩⟩,
  ⟨5, 8, 1280, (2508800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (43207 : ℚ) / 148, ⟨583, 18, (65 : ℚ) / 74⟩⟩,
  ⟨5, 8, 2667, (5227320 : ℚ) / 517, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (22 : ℚ) / 881], (22875 : ℚ) / 77, ⟨594, 18, (12 : ℚ) / 77⟩⟩,
  ⟨5, 8, 2831, (5548760 : ℚ) / 517, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610, (12 : ℚ) / 199], (10779 : ℚ) / 37, ⟨582, 18, (24 : ℚ) / 37⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (5 : ℚ) / 149, (20 : ℚ) / 447], (11143 : ℚ) / 38, ⟨586, 18, (9 : ℚ) / 19⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (21 : ℚ) / 946, (9 : ℚ) / 304, (3 : ℚ) / 76], (16062 : ℚ) / 55, ⟨584, 18, (4 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (7 : ℚ) / 190], (143261 : ℚ) / 494, ⟨580, 18, (1 : ℚ) / 247⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488, (19 : ℚ) / 538], (37381 : ℚ) / 130, ⟨575, 18, (6 : ℚ) / 65⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (3 : ℚ) / 677, (8 : ℚ) / 1003, (32 : ℚ) / 3009, (23 : ℚ) / 1622, (9 : ℚ) / 476, (3 : ℚ) / 119, (19 : ℚ) / 538], (14012 : ℚ) / 49, ⟨571, 18, (45 : ℚ) / 49⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881, (19 : ℚ) / 538], (15439 : ℚ) / 54, ⟨571, 18, (22 : ℚ) / 27⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (192763 : ℚ) / 674, ⟨571, 18, (336 : ℚ) / 337⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (11 : ℚ) / 610], (12371 : ℚ) / 43, ⟨575, 18, (17 : ℚ) / 43⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540, (4 : ℚ) / 93], (62273 : ℚ) / 216, ⟨576, 18, (65 : ℚ) / 108⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (13 : ℚ) / 542, (15 : ℚ) / 469], (34553 : ℚ) / 120, ⟨575, 18, (53 : ℚ) / 60⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 440, (7 : ℚ) / 330, (14 : ℚ) / 495], (27457 : ℚ) / 96, ⟨572, 18, (1 : ℚ) / 48⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1439, (31 : ℚ) / 2091, (124 : ℚ) / 6273, (171 : ℚ) / 6488], (8807 : ℚ) / 31, ⟨568, 18, (6 : ℚ) / 31⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (3 : ℚ) / 677, (8 : ℚ) / 1003, (32 : ℚ) / 3009, (23 : ℚ) / 1622, (9 : ℚ) / 476, (3 : ℚ) / 119], (18053 : ℚ) / 64, ⟨564, 18, (5 : ℚ) / 32⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025, (68644 : ℚ) / 837225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (22 : ℚ) / 881], (44033 : ℚ) / 156, ⟨564, 18, (41 : ℚ) / 78⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (35299 : ℚ) / 128, ⟨551, 18, (35 : ℚ) / 64⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (7 : ℚ) / 540], (16738 : ℚ) / 59, ⟨567, 18, (23 : ℚ) / 59⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165, (15 : ℚ) / 484], (33517 : ℚ) / 120, ⟨558, 18, (37 : ℚ) / 60⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (7 : ℚ) / 404, (7 : ℚ) / 303], (27881 : ℚ) / 100, ⟨557, 18, (31 : ℚ) / 50⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 262, (2 : ℚ) / 131, (8 : ℚ) / 393], (91513 : ℚ) / 328, ⟨558, 18, (1 : ℚ) / 164⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (3 : ℚ) / 677, (5 : ℚ) / 624, (5 : ℚ) / 468, (5 : ℚ) / 351, (14 : ℚ) / 737], (34339 : ℚ) / 124, ⟨553, 18, (53 : ℚ) / 62⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433], (13537 : ℚ) / 49, ⟨552, 18, (26 : ℚ) / 49⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (21649 : ℚ) / 80, ⟨541, 18, (9 : ℚ) / 40⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (11 : ℚ) / 1165], (14978 : ℚ) / 55, ⟨544, 18, (36 : ℚ) / 55⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726, (8 : ℚ) / 357], (35019 : ℚ) / 130, ⟨538, 18, (49 : ℚ) / 65⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (3 : ℚ) / 241, (4 : ℚ) / 241], (16469 : ℚ) / 60, ⟨548, 18, (29 : ℚ) / 30⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (3 : ℚ) / 677, (4 : ℚ) / 485, (13 : ℚ) / 1182, (26 : ℚ) / 1773], (37589 : ℚ) / 138, ⟨544, 18, (53 : ℚ) / 69⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225, (145924 : ℚ) / 3744225], [(1 : ℚ) / 1590, (9 : ℚ) / 1522, (5 : ℚ) / 634, (10 : ℚ) / 951, (16 : ℚ) / 1141], (24541 : ℚ) / 90, ⟨545, 18, (16 : ℚ) / 45⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (8227 : ℚ) / 32, ⟨514, 18, (3 : ℚ) / 16⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025], [(1 : ℚ) / 1590, (7 : ℚ) / 1807, (5 : ℚ) / 968, (5 : ℚ) / 726], (22897 : ℚ) / 88, ⟨520, 18, (17 : ℚ) / 44⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (2696164 : ℚ) / 271755225, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 311], (74113 : ℚ) / 282, ⟨525, 18, (88 : ℚ) / 141⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(1444 : ℚ) / 2295225, (111556 : ℚ) / 22043025, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (3 : ℚ) / 677, (7 : ℚ) / 780, (7 : ℚ) / 585], (47129 : ℚ) / 180, ⟨523, 18, (59 : ℚ) / 90⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3556996 : ℚ) / 214769025, (4418404 : ℚ) / 169911225], [(1 : ℚ) / 1590, (11 : ℚ) / 1783, (9 : ℚ) / 1094, (6 : ℚ) / 547], (6295 : ℚ) / 24, ⟨524, 18, (7 : ℚ) / 12⟩⟩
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

def lam_14_B_baseLcm_i1_s3 : List (ℕ × ℚ) := [(3, (13092366886987380621881 : ℚ)), (4, (1333704868432994058690 : ℚ)), (5, (558305054094218157258 : ℚ)), (6, (123125327082493891024 : ℚ)), (7, (48761320441868618841 : ℚ)), (8, (9889600817309259634 : ℚ)), (9, (1398005854013143024 : ℚ))]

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
  ⟨10, 2, 172, (1357 : ℚ), ⟨617, 18, (55 : ℚ) / 59⟩, 313, 1, 19, 100⟩,
  ⟨10, 3, 172, (5864 : ℚ), ⟨611, 18, (52 : ℚ) / 63⟩, 313, 1, 19, 100⟩,
  ⟨10, 4, 172, (15298 : ℚ), ⟨607, 18, (8 : ℚ) / 41⟩, 313, 1, 19, 100⟩,
  ⟨11, 2, 114, (1278 : ℚ), ⟨618, 18, (2 : ℚ) / 43⟩, 313, 1, 19, 100⟩,
  ⟨11, 3, 114, (5369 : ℚ), ⟨611, 18, (43 : ℚ) / 52⟩, 313, 1, 19, 100⟩,
  ⟨12, 2, 38, (1249 : ℚ), ⟨618, 18, (7 : ℚ) / 73⟩, 313, 1, 19, 100⟩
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
  ⟨4, 9, 225, (17640000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (7 : ℚ) / 207], (45799 : ℚ) / 152, ⟨602, 18, (47 : ℚ) / 76⟩⟩,
  ⟨4, 9, 381, (29870400 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85, (22 : ℚ) / 257], (56117 : ℚ) / 188, ⟨596, 18, (93 : ℚ) / 94⟩⟩,
  ⟨4, 9, 381, (29870400 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (8 : ℚ) / 171, (32 : ℚ) / 513], (79301 : ℚ) / 268, ⟨591, 18, (107 : ℚ) / 134⟩⟩,
  ⟨4, 9, 463, (36299200 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (11 : ℚ) / 359, (17 : ℚ) / 416, (17 : ℚ) / 312], (23302 : ℚ) / 79, ⟨589, 18, (73 : ℚ) / 79⟩⟩,
  ⟨4, 9, 463, (36299200 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (7 : ℚ) / 333, (3 : ℚ) / 107, (4 : ℚ) / 107, (10 : ℚ) / 193], (43333 : ℚ) / 148, ⟨585, 18, (43 : ℚ) / 74⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 683, (9 : ℚ) / 461, (12 : ℚ) / 461, (16 : ℚ) / 461, (10 : ℚ) / 193], (13379 : ℚ) / 46, ⟨581, 18, (16 : ℚ) / 23⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (24 : ℚ) / 977, (7 : ℚ) / 207, (10 : ℚ) / 193], (13548 : ℚ) / 47, ⟨576, 18, (24 : ℚ) / 47⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (2 : ℚ) / 85, (7 : ℚ) / 207, (10 : ℚ) / 193], (60821 : ℚ) / 212, ⟨573, 18, (83 : ℚ) / 106⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 43243, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025, (925444 : ℚ) / 5688225], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923, (2 : ℚ) / 85, (7 : ℚ) / 207, (10 : ℚ) / 193], (19479 : ℚ) / 68, ⟨572, 18, (31 : ℚ) / 34⟩⟩,
  ⟨5, 8, 1280, (20070400 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85], (31729 : ℚ) / 108, ⟨587, 18, (31 : ℚ) / 54⟩⟩,
  ⟨5, 8, 2667, (41818560 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (2 : ℚ) / 85], (44241 : ℚ) / 148, ⟨597, 18, (63 : ℚ) / 74⟩⟩,
  ⟨5, 8, 2831, (44390080 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416, (9 : ℚ) / 157], (29311 : ℚ) / 100, ⟨586, 18, (11 : ℚ) / 50⟩⟩,
  ⟨5, 8, 5137, (7322560 : ℚ) / 443, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (13 : ℚ) / 409, (27 : ℚ) / 637], (15337 : ℚ) / 52, ⟨589, 18, (23 : ℚ) / 26⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (7 : ℚ) / 333, (3 : ℚ) / 107, (4 : ℚ) / 107], (9106 : ℚ) / 31, ⟨587, 18, (15 : ℚ) / 31⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 683, (9 : ℚ) / 461, (12 : ℚ) / 461, (16 : ℚ) / 461], (50109 : ℚ) / 172, ⟨582, 18, (57 : ℚ) / 86⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (24 : ℚ) / 977, (7 : ℚ) / 207], (6641 : ℚ) / 23, ⟨577, 18, (11 : ℚ) / 23⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (2 : ℚ) / 85, (7 : ℚ) / 207], (30419 : ℚ) / 106, ⟨573, 18, (50 : ℚ) / 53⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025, (835396 : ℚ) / 7535025], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923, (2 : ℚ) / 85, (7 : ℚ) / 207], (51787 : ℚ) / 180, ⟨575, 18, (37 : ℚ) / 90⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416], (12986 : ℚ) / 45, ⟨577, 18, (7 : ℚ) / 45⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (7 : ℚ) / 416], (18868 : ℚ) / 65, ⟨580, 18, (36 : ℚ) / 65⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163, (9 : ℚ) / 223], (49443 : ℚ) / 170, ⟨581, 18, (58 : ℚ) / 85⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (3 : ℚ) / 133, (4 : ℚ) / 133], (47063 : ℚ) / 162, ⟨581, 18, (2 : ℚ) / 81⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (7 : ℚ) / 471, (28 : ℚ) / 1413, (112 : ℚ) / 4239], (46697 : ℚ) / 162, ⟨576, 18, (41 : ℚ) / 81⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (2 : ℚ) / 193, (8 : ℚ) / 579, (18 : ℚ) / 977, (24 : ℚ) / 977], (32047 : ℚ) / 112, ⟨572, 18, (15 : ℚ) / 56⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (2 : ℚ) / 85], (21863 : ℚ) / 77, ⟨567, 18, (67 : ℚ) / 77⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025, (6728836 : ℚ) / 87329025], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923, (2 : ℚ) / 85], (21083 : ℚ) / 74, ⟨569, 18, (30 : ℚ) / 37⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163], (25286 : ℚ) / 91, ⟨555, 18, (67 : ℚ) / 91⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (2 : ℚ) / 163], (5430 : ℚ) / 19, ⟨571, 18, (11 : ℚ) / 19⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299, (8 : ℚ) / 275], (3659 : ℚ) / 13, ⟨562, 18, (12 : ℚ) / 13⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (7 : ℚ) / 435, (5 : ℚ) / 233], (28627 : ℚ) / 102, ⟨561, 18, (16 : ℚ) / 51⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (4 : ℚ) / 377, (3 : ℚ) / 212, (1 : ℚ) / 53], (51081 : ℚ) / 182, ⟨561, 18, (30 : ℚ) / 91⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 811, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57], (23945 : ℚ) / 86, ⟨556, 18, (37 : ℚ) / 43⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025, (164836 : ℚ) / 3080025], [(1 : ℚ) / 1590, (3 : ℚ) / 547, (4 : ℚ) / 547, (9 : ℚ) / 923, (12 : ℚ) / 923, (16 : ℚ) / 923], (15874 : ℚ) / 57, ⟨556, 18, (56 : ℚ) / 57⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299], (8442 : ℚ) / 31, ⟨544, 18, (20 : ℚ) / 31⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (2 : ℚ) / 545, (8 : ℚ) / 1635, (11 : ℚ) / 1686, (20 : ℚ) / 2299], (21923 : ℚ) / 80, ⟨548, 18, (3 : ℚ) / 40⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (4 : ℚ) / 193], (29781 : ℚ) / 110, ⟨541, 18, (26 : ℚ) / 55⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (13 : ℚ) / 1132, (7 : ℚ) / 457], (11027 : ℚ) / 40, ⟨551, 18, (7 : ℚ) / 20⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (14 : ℚ) / 1849, (19 : ℚ) / 1882, (7 : ℚ) / 520], (25705 : ℚ) / 94, ⟨546, 18, (43 : ℚ) / 47⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (320356 : ℚ) / 8732025], [(1 : ℚ) / 1590, (4 : ℚ) / 719, (16 : ℚ) / 2157, (64 : ℚ) / 6471, (125 : ℚ) / 9479], (7683 : ℚ) / 28, ⟨548, 18, (11 : ℚ) / 14⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (19343 : ℚ) / 75, ⟨515, 18, (61 : ℚ) / 75⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (41761 : ℚ) / 160, ⟨522, 18, (1 : ℚ) / 80⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 344], (55089 : ℚ) / 209, ⟨527, 18, (35 : ℚ) / 209⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (3 : ℚ) / 371, (4 : ℚ) / 371], (66691 : ℚ) / 254, ⟨525, 18, (16 : ℚ) / 127⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(1 : ℚ) / 1590, (6 : ℚ) / 1037, (8 : ℚ) / 1037, (14 : ℚ) / 1361], (30055 : ℚ) / 114, ⟨527, 18, (16 : ℚ) / 57⟩⟩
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
  ⟨3, 10, 27, (60480 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349, (8 : ℚ) / 167], (43739 : ℚ) / 146, ⟨599, 18, (12 : ℚ) / 73⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349, (8 : ℚ) / 167], (59419 : ℚ) / 196, ⟨606, 18, (31 : ℚ) / 98⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (362404 : ℚ) / 1550025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349, (29 : ℚ) / 224], (43245 : ℚ) / 146, ⟨592, 18, (29 : ℚ) / 73⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (101124 : ℚ) / 664225, (362404 : ℚ) / 1550025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (67 : ℚ) / 971, (153 : ℚ) / 1663], (47483 : ℚ) / 162, ⟨586, 18, (17 : ℚ) / 81⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225, (362404 : ℚ) / 1550025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (11 : ℚ) / 254, (19 : ℚ) / 329, (15 : ℚ) / 184], (51099 : ℚ) / 176, ⟨580, 18, (59 : ℚ) / 88⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225, (362404 : ℚ) / 1550025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (4 : ℚ) / 141, (16 : ℚ) / 423, (23 : ℚ) / 456, (15 : ℚ) / 184], (27939 : ℚ) / 97, ⟨576, 18, (6 : ℚ) / 97⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225, (362404 : ℚ) / 1550025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (5 : ℚ) / 257, (11 : ℚ) / 424, (11 : ℚ) / 318, (8 : ℚ) / 167, (15 : ℚ) / 184], (20001 : ℚ) / 70, ⟨571, 18, (16 : ℚ) / 35⟩⟩,
  ⟨3, 10, 45, (100800 : ℚ) / 5609, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225, (362404 : ℚ) / 1550025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (8 : ℚ) / 587, (32 : ℚ) / 1761, (11 : ℚ) / 454, (17 : ℚ) / 526, (8 : ℚ) / 167, (15 : ℚ) / 184], (13328 : ℚ) / 47, ⟨567, 18, (7 : ℚ) / 47⟩⟩,
  ⟨4, 9, 135, (5292000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349], (57119 : ℚ) / 194, ⟨588, 18, (83 : ℚ) / 97⟩⟩,
  ⟨4, 9, 225, (8820000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349], (78077 : ℚ) / 262, ⟨596, 18, (1 : ℚ) / 131⟩⟩,
  ⟨4, 9, 381, (14935200 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (17 : ℚ) / 214], (38969 : ℚ) / 132, ⟨590, 18, (29 : ℚ) / 66⟩⟩,
  ⟨4, 9, 381, (14935200 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (11 : ℚ) / 254, (19 : ℚ) / 329], (16385 : ℚ) / 56, ⟨585, 18, (5 : ℚ) / 28⟩⟩,
  ⟨4, 9, 463, (18149600 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (4 : ℚ) / 141, (16 : ℚ) / 423, (23 : ℚ) / 456], (74079 : ℚ) / 254, ⟨583, 18, (38 : ℚ) / 127⟩⟩,
  ⟨4, 9, 463, (18149600 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (5 : ℚ) / 257, (11 : ℚ) / 424, (11 : ℚ) / 318, (8 : ℚ) / 167], (20833 : ℚ) / 72, ⟨578, 18, (25 : ℚ) / 36⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (8 : ℚ) / 587, (32 : ℚ) / 1761, (11 : ℚ) / 454, (17 : ℚ) / 526, (8 : ℚ) / 167], (50053 : ℚ) / 174, ⟨575, 18, (28 : ℚ) / 87⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (11 : ℚ) / 349, (8 : ℚ) / 167], (6564 : ℚ) / 23, ⟨570, 18, (18 : ℚ) / 23⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (5 : ℚ) / 712, (5 : ℚ) / 534, (10 : ℚ) / 801, (14 : ℚ) / 841, (19 : ℚ) / 856, (11 : ℚ) / 349, (8 : ℚ) / 167], (11675 : ℚ) / 41, ⟨569, 18, (21 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 49097, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (101124 : ℚ) / 664225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (11 : ℚ) / 349, (8 : ℚ) / 167], (21304 : ℚ) / 75, ⟨568, 18, (8 : ℚ) / 75⟩⟩,
  ⟨5, 8, 1280, (20070400 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185], (18031 : ℚ) / 62, ⟨581, 18, (20 : ℚ) / 31⟩⟩,
  ⟨5, 8, 2667, (41818560 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185], (53273 : ℚ) / 180, ⟨591, 18, (83 : ℚ) / 90⟩⟩,
  ⟨5, 8, 2831, (2336320 : ℚ) / 517, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (11 : ℚ) / 207], (24077 : ℚ) / 83, ⟨580, 18, (14 : ℚ) / 83⟩⟩,
  ⟨5, 8, 5137, (7322560 : ℚ) / 893, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (21 : ℚ) / 713, (28 : ℚ) / 713], (55463 : ℚ) / 190, ⟨583, 18, (78 : ℚ) / 95⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (5 : ℚ) / 257, (11 : ℚ) / 424, (11 : ℚ) / 318], (3487 : ℚ) / 12, ⟨581, 18, (1 : ℚ) / 6⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (8 : ℚ) / 587, (32 : ℚ) / 1761, (11 : ℚ) / 454, (17 : ℚ) / 526], (61147 : ℚ) / 212, ⟨576, 18, (91 : ℚ) / 106⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (11 : ℚ) / 349], (26899 : ℚ) / 94, ⟨572, 18, (15 : ℚ) / 47⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 893, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (5 : ℚ) / 712, (5 : ℚ) / 534, (10 : ℚ) / 801, (14 : ℚ) / 841, (19 : ℚ) / 856, (11 : ℚ) / 349], (35355 : ℚ) / 124, ⟨570, 18, (15 : ℚ) / 62⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 9823, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (11 : ℚ) / 349], (32557 : ℚ) / 114, ⟨571, 18, (10 : ℚ) / 57⟩⟩,
  ⟨6, 7, 16952, (1329036800 : ℚ) / 24567, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578], (31561 : ℚ) / 110, ⟨573, 18, (46 : ℚ) / 55⟩⟩,
  ⟨6, 7, 21609, (564715200 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578], (36943 : ℚ) / 128, ⟨577, 18, (15 : ℚ) / 64⟩⟩,
  ⟨6, 7, 56178, (1468118400 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 242], (5495 : ℚ) / 19, ⟨578, 18, (8 : ℚ) / 19⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 24567, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (7 : ℚ) / 337, (10 : ℚ) / 361], (47359 : ℚ) / 164, ⟨577, 18, (45 : ℚ) / 82⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 24567, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (37279 : ℚ) / 130, ⟨573, 18, (34 : ℚ) / 65⟩⟩,
  ⟨6, 7, 77105, (6045032000 : ℚ) / 24567, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (41319 : ℚ) / 145, ⟨569, 18, (133 : ℚ) / 145⟩⟩,
  ⟨6, 7, 80877, (2113585600 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (5 : ℚ) / 712, (5 : ℚ) / 534, (10 : ℚ) / 801, (14 : ℚ) / 841, (19 : ℚ) / 856], (48193 : ℚ) / 170, ⟨566, 18, (83 : ℚ) / 85⟩⟩,
  ⟨6, 7, 98865, (2583672000 : ℚ) / 8189, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729], (13357 : ℚ) / 47, ⟨568, 18, (18 : ℚ) / 47⟩⟩,
  ⟨7, 6, 166825, (1868440000 : ℚ) / 1761, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677], (33991 : ℚ) / 122, ⟨557, 18, (14 : ℚ) / 61⟩⟩,
  ⟨7, 6, 517270, (5793424000 : ℚ) / 1761, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677], (19771 : ℚ) / 69, ⟨573, 18, (5 : ℚ) / 69⟩⟩,
  ⟨7, 6, 660861, (2467214400 : ℚ) / 587, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (17 : ℚ) / 633], (38927 : ℚ) / 138, ⟨564, 18, (11 : ℚ) / 69⟩⟩,
  ⟨7, 6, 841901, (9429291200 : ℚ) / 1761, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (4 : ℚ) / 265, (16 : ℚ) / 795], (19986 : ℚ) / 71, ⟨562, 18, (70 : ℚ) / 71⟩⟩,
  ⟨7, 6, 1180090, (13217008000 : ℚ) / 1761, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (18878 : ℚ) / 67, ⟨563, 18, (35 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1197248, (13409177600 : ℚ) / 1761, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (3 : ℚ) / 178], (26337 : ℚ) / 94, ⟨560, 18, (17 : ℚ) / 47⟩⟩,
  ⟨7, 6, 1285245, (4798248000 : ℚ) / 587, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (5 : ℚ) / 954, (10 : ℚ) / 1431, (13 : ℚ) / 1395, (23 : ℚ) / 1851, (53 : ℚ) / 3199], (17081 : ℚ) / 61, ⟨560, 18, (2 : ℚ) / 61⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039], (14167 : ℚ) / 52, ⟨544, 18, (23 : ℚ) / 26⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039], (19191 : ℚ) / 70, ⟨548, 18, (11 : ℚ) / 35⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 509], (61271 : ℚ) / 226, ⟨542, 18, (25 : ℚ) / 113⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (4 : ℚ) / 363, (16 : ℚ) / 1089], (11879 : ℚ) / 43, ⟨552, 18, (22 : ℚ) / 43⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (4 : ℚ) / 539, (16 : ℚ) / 1617, (14 : ℚ) / 1061], (14552 : ℚ) / 53, ⟨549, 18, (7 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (5 : ℚ) / 927, (20 : ℚ) / 2781, (7 : ℚ) / 730, (5 : ℚ) / 391], (35233 : ℚ) / 128, ⟨550, 18, (33 : ℚ) / 64⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (19343 : ℚ) / 75, ⟨515, 18, (61 : ℚ) / 75⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (41761 : ℚ) / 160, ⟨522, 18, (1 : ℚ) / 80⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (7 : ℚ) / 485], (33745 : ℚ) / 128, ⟨527, 18, (17 : ℚ) / 64⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(1444 : ℚ) / 2295225, (198916 : ℚ) / 39125025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (2 : ℚ) / 449, (8 : ℚ) / 971, (32 : ℚ) / 2913], (22617 : ℚ) / 86, ⟨525, 18, (42 : ℚ) / 43⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (5 : ℚ) / 868, (5 : ℚ) / 651, (11 : ℚ) / 1074], (22681 : ℚ) / 86, ⟨527, 18, (20 : ℚ) / 43⟩⟩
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
(`D = 360360`, `B_scen = 306.0069`, `B_target = 306.0263`,
`61` primes in `[17..359]`). -/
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
    307 1 97 100 modulus_14_B_baseLcm_p_gt_15 primes_14_B_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `B/baseLcm/B211`
(`D = 360360`, `B_scen = 306.0069`, `B_target = 306.0263`,
`51` primes in `[211..523]`). -/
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
    307 1 97 100 modulus_14_B_baseLcm_B211 primes_14_B_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_B_baseLcm

end LonelyRunner.StagedCellsWLow
