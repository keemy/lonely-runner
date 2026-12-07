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

/-! ### `n = 6` (`k = 7`) Track `P` / `baseLcm` (`D = 420`, `B_scen = 29.6731`, `B_target = 31.3576`, `1` intervals) -/

section Track_6_P_baseLcm

def B_scen_6_P_baseLcm : ℚ := (1543 : ℚ) / 52
def B_target_6_P_baseLcm : ℚ := (39197 : ℚ) / 1250
theorem B_scen_le_target_6_P_baseLcm : B_scen_6_P_baseLcm ≤ B_target_6_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_7` (`8` primes, `[11..41]`). -/
def primes_6_P_baseLcm_p_gt_7 : List ℕ := [
  11, 17, 19, 23, 29, 31, 37, 41
]
def NQ_6_P_baseLcm_p_gt_7 : ℕ := 111446982977
def modulus_6_P_baseLcm_p_gt_7 : ℕ := 46807732850340

theorem primes_6_P_baseLcm_p_gt_7_prod_eq : (primes_6_P_baseLcm_p_gt_7.prod : ℕ) = NQ_6_P_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_P_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 32 4 16 100 modulus_6_P_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_p_gt_7 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 32 4 16 100 modulus_6_P_baseLcm_p_gt_7
    primes_6_P_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B43` (`7` primes, `[43..71]`). -/
def primes_6_P_baseLcm_B43 : List ℕ := [
  43, 47, 53, 59, 61, 67, 71
]
def NQ_6_P_baseLcm_B43 : ℕ := 1833822011059
def modulus_6_P_baseLcm_B43 : ℕ := 770205244644780

theorem primes_6_P_baseLcm_B43_prod_eq : (primes_6_P_baseLcm_B43.prod : ℕ) = NQ_6_P_baseLcm_B43 := by decide +kernel

theorem primes_6_P_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 32 1 64 100 modulus_6_P_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_B43 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 32 1 64 100 modulus_6_P_baseLcm_B43
    primes_6_P_baseLcm_B43_primeCert_ok).2.2.2

def cells_6_P_baseLcm_i0 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (171396 : ℚ) / 2845969, (13924 : ℚ) / 137641, (1249924 : ℚ) / 5564881, (25 : ℚ) / 49], [(4 : ℚ) / 617, (17 : ℚ) / 419, (31 : ℚ) / 573, (29 : ℚ) / 235, (157 : ℚ) / 550], (1543 : ℚ) / 52, ⟨59, 18, (9 : ℚ) / 26⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/1]` (`B ≤ 29.6731`). -/
theorem cells_6_P_baseLcm_i0_ok :
            cells_6_P_baseLcm_i0.all (checkCellRow 6 B_scen_6_P_baseLcm) = true := by
          decide +kernel

def prevCells_6_P_baseLcm_i0_s17 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(155236 : ℚ) / 23941449, (580644 : ℚ) / 12996025, (3844 : ℚ) / 53361, (1156 : ℚ) / 5929, (25 : ℚ) / 49], [(4 : ℚ) / 617, (5 : ℚ) / 178, (10 : ℚ) / 267, (22 : ℚ) / 179, (29 : ℚ) / 92], (5371 : ℚ) / 170, ⟨63, 18, (16 : ℚ) / 85⟩⟩
]

theorem prevCells_6_P_baseLcm_i0_s17_ok :
    prevCells_6_P_baseLcm_i0_s17.all (checkCellRow 6 ((5371 : ℚ) / 170)) = true := by
  decide +kernel

def lam_6_P_baseLcm_i0_s17 : List (ℕ × ℚ) := [(0, (3784484 : ℚ))]

theorem lam_6_P_baseLcm_i0_s17_ok :
    prevCells_6_P_baseLcm_i0_s17.all (checkCellLambdaRow lam_6_P_baseLcm_i0_s17) = true := by
  decide +kernel

def B_prior_6_P_baseLcm_i0_s17 : ℚ := (5371 : ℚ) / 170

def pdW_6_P_baseLcm_i0_s17 : List PddWitness := [
  ⟨2, 3, 158, (11 : ℚ) / 7, ⟨63, 18, (1 : ℚ) / 15⟩, 32, 1, 40, 100⟩,
  ⟨2, 4, 158, (2 : ℚ), ⟨61, 18, (28 : ℚ) / 53⟩, 32, 1, 40, 100⟩,
  ⟨3, 2, 88, (5 : ℚ) / 2, ⟨63, 18, (8 : ℚ) / 67⟩, 32, 1, 40, 100⟩,
  ⟨3, 3, 88, (2 : ℚ), ⟨57, 18, (2 : ℚ) / 25⟩, 32, 1, 40, 100⟩,
  ⟨4, 2, 47, (3 : ℚ), ⟨62, 18, (31 : ℚ) / 58⟩, 32, 1, 40, 100⟩
]

theorem pdW_6_P_baseLcm_i0_s17_ok :
    pdW_6_P_baseLcm_i0_s17.all (checkPddWitnessRowQ 128 6 B_prior_6_P_baseLcm_i0_s17 StagedCellsLow.sharpM_6 lam_6_P_baseLcm_i0_s17 NQ_6_P_baseLcm_p_gt_7 facsBase_6) = true := by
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
(`D = 420`, `B_scen = 29.6731`, `B_target = 31.3576`,
`8` primes in `[11..41]`). -/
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
    32 4 16 100 modulus_6_P_baseLcm_p_gt_7 primes_6_P_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `P/baseLcm/B43`
(`D = 420`, `B_scen = 29.6731`, `B_target = 31.3576`,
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
    32 1 64 100 modulus_6_P_baseLcm_B43 primes_6_P_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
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

/-! ### `n = 7` (`k = 8`) Track `P` / `baseLcm` (`D = 840`, `B_scen = 47.1231`, `B_target = 49.4539`, `1` intervals) -/

section Track_7_P_baseLcm

def B_scen_7_P_baseLcm : ℚ := (3063 : ℚ) / 65
def B_target_7_P_baseLcm : ℚ := (494539 : ℚ) / 10000
theorem B_scen_le_target_7_P_baseLcm : B_scen_7_P_baseLcm ≤ B_target_7_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_8` (`13` primes, `[11..59]`). -/
def primes_7_P_baseLcm_p_gt_8 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59
]
def NQ_7_P_baseLcm_p_gt_8 : ℕ := 9156001667401012567
def modulus_7_P_baseLcm_p_gt_8 : ℕ := 7691041400616850556280

theorem primes_7_P_baseLcm_p_gt_8_prod_eq : (primes_7_P_baseLcm_p_gt_8.prod : ℕ) = NQ_7_P_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_P_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 50 1 54 100 modulus_7_P_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_p_gt_8 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 50 1 54 100 modulus_7_P_baseLcm_p_gt_8
    primes_7_P_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B47` (`10` primes, `[53..97]`). -/
def primes_7_P_baseLcm_B47 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97
]
def NQ_7_P_baseLcm_B47 : ℕ := 3749562977351496827
def modulus_7_P_baseLcm_B47 : ℕ := 3149632900975257334680

theorem primes_7_P_baseLcm_B47_prod_eq : (primes_7_P_baseLcm_B47.prod : ℕ) = NQ_7_P_baseLcm_B47 := by decide +kernel

theorem primes_7_P_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 50 4 136 1000 modulus_7_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B47 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 50 4 136 1000 modulus_7_P_baseLcm_B47
    primes_7_P_baseLcm_B47_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B59` (`10` primes, `[59..101]`). -/
def primes_7_P_baseLcm_B59 : List ℕ := [
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101
]
def NQ_7_P_baseLcm_B59 : ℕ := 7145393598349078859
def modulus_7_P_baseLcm_B59 : ℕ := 6002130622613226241560

theorem primes_7_P_baseLcm_B59_prod_eq : (primes_7_P_baseLcm_B59.prod : ℕ) = NQ_7_P_baseLcm_B59 := by decide +kernel

theorem primes_7_P_baseLcm_B59_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59 50 1 54 100 modulus_7_P_baseLcm_B59 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B59 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B59.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59 50 1 54 100 modulus_7_P_baseLcm_B59
    primes_7_P_baseLcm_B59_primeCert_ok).2.2.2

def cells_7_P_baseLcm_i0 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(38025 : ℚ) / 10995856, (2809 : ℚ) / 90000, (74529 : ℚ) / 913936, (91809 : ℚ) / 698896, (117649 : ℚ) / 456976, (9 : ℚ) / 16], [(4 : ℚ) / 1157, (20 : ℚ) / 721, (10 : ℚ) / 233, (19 : ℚ) / 332, (15 : ℚ) / 119, (43 : ℚ) / 141], (3063 : ℚ) / 65, ⟨94, 18, (16 : ℚ) / 65⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/2]` (`B ≤ 47.1231`). -/
theorem cells_7_P_baseLcm_i0_ok :
            cells_7_P_baseLcm_i0.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
          decide +kernel

def prevCells_7_P_baseLcm_i0_s19 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(38025 : ℚ) / 10995856, (2809 : ℚ) / 90000, (289 : ℚ) / 3600, (310249 : ℚ) / 3489424, (436921 : ℚ) / 2108304, (9 : ℚ) / 16], [(4 : ℚ) / 1157, (8 : ℚ) / 385, (11 : ℚ) / 397, (15 : ℚ) / 406, (11 : ℚ) / 93, (38 : ℚ) / 107], (3155 : ℚ) / 62, ⟨101, 18, (24 : ℚ) / 31⟩⟩
]

theorem prevCells_7_P_baseLcm_i0_s19_ok :
    prevCells_7_P_baseLcm_i0_s19.all (checkCellRow 7 ((3155 : ℚ) / 62)) = true := by
  decide +kernel

def lam_7_P_baseLcm_i0_s19 : List (ℕ × ℚ) := [(0, (323718226 : ℚ))]

theorem lam_7_P_baseLcm_i0_s19_ok :
    prevCells_7_P_baseLcm_i0_s19.all (checkCellLambdaRow lam_7_P_baseLcm_i0_s19) = true := by
  decide +kernel

def B_prior_7_P_baseLcm_i0_s19 : ℚ := (3155 : ℚ) / 62

def pdW_7_P_baseLcm_i0_s19 : List PddWitness := [
  ⟨3, 3, 162, (3 : ℚ), ⟨97, 18, (78 : ℚ) / 125⟩, 51, 1, 11, 100⟩,
  ⟨3, 4, 162, (3 : ℚ), ⟨92, 18, (256 : ℚ) / 257⟩, 51, 1, 11, 100⟩,
  ⟨4, 2, 94, (4 : ℚ), ⟨98, 18, (248 : ℚ) / 331⟩, 51, 1, 11, 100⟩,
  ⟨4, 3, 94, (5 : ℚ), ⟨94, 18, (9 : ℚ) / 41⟩, 51, 1, 11, 100⟩,
  ⟨5, 2, 46, (5 : ℚ), ⟨98, 18, (43 : ℚ) / 62⟩, 51, 1, 11, 100⟩
]

theorem pdW_7_P_baseLcm_i0_s19_ok :
    pdW_7_P_baseLcm_i0_s19.all (checkPddWitnessRowQ 128 7 B_prior_7_P_baseLcm_i0_s19 StagedCellsLow.sharpM_7 lam_7_P_baseLcm_i0_s19 NQ_7_P_baseLcm_p_gt_8 facsBase_7) = true := by
  decide +kernel

def tables_7_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 2, cells_7_P_baseLcm_i0⟩
]

theorem tables_7_P_baseLcm_cover :
    checkWCover 7 (tables_7_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_7_P_baseLcm_all_ok :
    ∀ t ∈ tables_7_P_baseLcm, t.rows.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
  intro t ht
  simp only [tables_7_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_7_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_8`
(`D = 840`, `B_scen = 47.1231`, `B_target = 49.4539`,
`13` primes in `[11..59]`). -/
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
    50 1 54 100 modulus_7_P_baseLcm_p_gt_8 primes_7_P_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 840`, `B_scen = 47.1231`, `B_target = 49.4539`,
`10` primes in `[53..97]`). -/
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
    50 4 136 1000 modulus_7_P_baseLcm_B47 primes_7_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B59`
(`D = 840`, `B_scen = 47.1231`, `B_target = 49.4539`,
`10` primes in `[59..101]`). -/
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
    50 1 54 100 modulus_7_P_baseLcm_B59 primes_7_P_baseLcm_B59_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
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

/-! ### `n = 8` (`k = 9`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 71.2447`, `B_target = 72.8694`, `1` intervals) -/

section Track_8_P_baseLcm

def B_scen_8_P_baseLcm : ℚ := (6697 : ℚ) / 94
def B_target_8_P_baseLcm : ℚ := (364347 : ℚ) / 5000
theorem B_scen_le_target_8_P_baseLcm : B_scen_8_P_baseLcm ≤ B_target_8_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_9` (`18` primes, `[11..83]`). -/
def primes_8_P_baseLcm_p_gt_9 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73,
  79, 83
]
def NQ_8_P_baseLcm_p_gt_9 : ℕ := 17911771676007770043972100469
def modulus_8_P_baseLcm_p_gt_9 : ℕ := 45137664623539580510809693181880

theorem primes_8_P_baseLcm_p_gt_9_prod_eq : (primes_8_P_baseLcm_p_gt_9.prod : ℕ) = NQ_8_P_baseLcm_p_gt_9 := by decide +kernel

theorem primes_8_P_baseLcm_p_gt_9_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 73 1 13 100 modulus_8_P_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_p_gt_9 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 73 1 13 100 modulus_8_P_baseLcm_p_gt_9
    primes_8_P_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B53` (`15` primes, `[53..113]`). -/
def primes_8_P_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113
]
def NQ_8_P_baseLcm_B53 : ℕ := 51407675872168960728167564239
def modulus_8_P_baseLcm_B53 : ℕ := 129547343197865781034982261882280

theorem primes_8_P_baseLcm_B53_prod_eq : (primes_8_P_baseLcm_B53.prod : ℕ) = NQ_8_P_baseLcm_B53 := by decide +kernel

theorem primes_8_P_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 73 1 13 100 modulus_8_P_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B53 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 73 1 13 100 modulus_8_P_baseLcm_B53
    primes_8_P_baseLcm_B53_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B73` (`14` primes, `[73..139]`). -/
def primes_8_P_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139
]
def NQ_8_P_baseLcm_B73 : ℕ := 17949298760452846880673960431
def modulus_8_P_baseLcm_B73 : ℕ := 45232232876341174139298380286120

theorem primes_8_P_baseLcm_B73_prod_eq : (primes_8_P_baseLcm_B73.prod : ℕ) = NQ_8_P_baseLcm_B73 := by decide +kernel

theorem primes_8_P_baseLcm_B73_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 73 1 13 100 modulus_8_P_baseLcm_B73 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B73 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B73.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 73 1 13 100 modulus_8_P_baseLcm_B73
    primes_8_P_baseLcm_B73_primeCert_ok).2.2.2

def cells_8_P_baseLcm_i0 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(676 : ℚ) / 281961, (792100 : ℚ) / 40487769, (84100 : ℚ) / 1656369, (196 : ℚ) / 2025, (31684 : ℚ) / 245025, (2553604 : ℚ) / 10093329, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (11 : ℚ) / 641, (13 : ℚ) / 487, (52 : ℚ) / 1461, (111 : ℚ) / 2339, (23 : ℚ) / 186, (19 : ℚ) / 54], (6697 : ℚ) / 94, ⟨142, 18, (23 : ℚ) / 47⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 4/1]` (`B ≤ 71.2447`). -/
theorem cells_8_P_baseLcm_i0_ok :
            cells_8_P_baseLcm_i0.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def prevCells_8_P_baseLcm_i0_s9 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(676 : ℚ) / 281961, (174724 : ℚ) / 10909809, (1214404 : ℚ) / 29257281, (196 : ℚ) / 2025, (1844164 : ℚ) / 18122049, (2402500 : ℚ) / 11512449, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (9 : ℚ) / 661, (18 : ℚ) / 863, (24 : ℚ) / 863, (32 : ℚ) / 863, (14 : ℚ) / 131, (21 : ℚ) / 53], (7223 : ℚ) / 96, ⟨150, 18, (23 : ℚ) / 48⟩⟩
]

theorem prevCells_8_P_baseLcm_i0_s9_ok :
    prevCells_8_P_baseLcm_i0_s9.all (checkCellRow 8 ((7223 : ℚ) / 96)) = true := by
  decide +kernel

def lam_8_P_baseLcm_i0_s9 : List (ℕ × ℚ) := [(0, (33647576737 : ℚ))]

theorem lam_8_P_baseLcm_i0_s9_ok :
    prevCells_8_P_baseLcm_i0_s9.all (checkCellLambdaRow lam_8_P_baseLcm_i0_s9) = true := by
  decide +kernel

def dmaxW_8_P_baseLcm_i0_s9 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 6, 189, 2, (792100 : ℚ) / 40487769, (1 : ℚ), ⟨134, 18, (41 : ℚ) / 71⟩⟩,
  ⟨3, 5, 196, 12, (84100 : ℚ) / 1656369, (1 : ℚ), ⟨145, 18, (2 : ℚ) / 5⟩⟩
]

theorem dmaxW_8_P_baseLcm_i0_s9_ok :
    dmaxW_8_P_baseLcm_i0_s9.all (checkDmaxWitnessCellRowQ 128 8 (GcdShiftGen.dmaxTable 8) StagedCellsLow.sharpM_8 B_target_8_P_baseLcm lam_8_P_baseLcm_i0_s9) = true := by
  decide +kernel

def B_prior_8_P_baseLcm_i0_s9 : ℚ := (7223 : ℚ) / 96

def pdW_8_P_baseLcm_i0_s9 : List PddWitness := [
  ⟨2, 4, 189, (116 : ℚ) / 23, ⟨150, 18, (42 : ℚ) / 89⟩, 76, 64, 118, 10000⟩,
  ⟨2, 5, 189, (4 : ℚ), ⟨145, 18, (19 : ℚ) / 22⟩, 76, 1, 76, 100⟩,
  ⟨3, 3, 196, (34 : ℚ) / 3, ⟨150, 18, (7 : ℚ) / 15⟩, 76, 16, 475, 10000⟩,
  ⟨3, 4, 196, (7 : ℚ), ⟨143, 18, (67 : ℚ) / 74⟩, 76, 1, 76, 100⟩,
  ⟨5, 2, 72, (64 : ℚ), ⟨150, 18, (27 : ℚ) / 62⟩, 76, 64, 118, 10000⟩,
  ⟨5, 3, 72, (22 : ℚ), ⟨140, 18, (21 : ℚ) / 44⟩, 76, 1, 76, 100⟩,
  ⟨6, 2, 31, (64 : ℚ), ⟨150, 18, (14 : ℚ) / 37⟩, 76, 64, 118, 10000⟩
]

theorem pdW_8_P_baseLcm_i0_s9_ok :
    pdW_8_P_baseLcm_i0_s9.all (checkPddWitnessRowQ 128 8 B_prior_8_P_baseLcm_i0_s9 StagedCellsLow.sharpM_8 lam_8_P_baseLcm_i0_s9 NQ_8_P_baseLcm_p_gt_9 facsBase_8) = true := by
  decide +kernel

def tables_8_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (4 : ℚ), cells_8_P_baseLcm_i0⟩
]

theorem tables_8_P_baseLcm_cover :
    checkWCover 8 (tables_8_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_8_P_baseLcm_all_ok :
    ∀ t ∈ tables_8_P_baseLcm, t.rows.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
  intro t ht
  simp only [tables_8_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_8_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_9`
(`D = 2520`, `B_scen = 71.2447`, `B_target = 72.8694`,
`18` primes in `[11..83]`). -/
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
    73 1 13 100 modulus_8_P_baseLcm_p_gt_9 primes_8_P_baseLcm_p_gt_9_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B53`
(`D = 2520`, `B_scen = 71.2447`, `B_target = 72.8694`,
`15` primes in `[53..113]`). -/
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
    73 1 13 100 modulus_8_P_baseLcm_B53 primes_8_P_baseLcm_B53_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B73`
(`D = 2520`, `B_scen = 71.2447`, `B_target = 72.8694`,
`14` primes in `[73..139]`). -/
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
    73 1 13 100 modulus_8_P_baseLcm_B73 primes_8_P_baseLcm_B73_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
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

/-! ### `n = 9` (`k = 10`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 97.7444`, `B_target = 99.3186`, `1` intervals) -/

section Track_9_P_baseLcm

def B_scen_9_P_baseLcm : ℚ := (8797 : ℚ) / 90
def B_target_9_P_baseLcm : ℚ := (496593 : ℚ) / 5000
theorem B_scen_le_target_9_P_baseLcm : B_scen_9_P_baseLcm ≤ B_target_9_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_10` (`24` primes, `[11..107]`). -/
def primes_9_P_baseLcm_p_gt_10 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107
]
def NQ_9_P_baseLcm_p_gt_10 : ℕ := 12220838655214282926093322930190817373307
def modulus_9_P_baseLcm_p_gt_10 : ℕ := 30796513411139992973755173784080859780733640

theorem primes_9_P_baseLcm_p_gt_10_prod_eq : (primes_9_P_baseLcm_p_gt_10.prod : ℕ) = NQ_9_P_baseLcm_p_gt_10 := by decide +kernel

theorem primes_9_P_baseLcm_p_gt_10_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 100 1 68 100 modulus_9_P_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_p_gt_10 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 100 1 68 100 modulus_9_P_baseLcm_p_gt_10
    primes_9_P_baseLcm_p_gt_10_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B97` (`19` primes, `[97..191]`). -/
def primes_9_P_baseLcm_B97 : List ℕ := [
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191
]
def NQ_9_P_baseLcm_B97 : ℕ := 43371800931725378909937298575312403402669
def modulus_9_P_baseLcm_B97 : ℕ := 109296938347947954853041992409787256574725880

theorem primes_9_P_baseLcm_B97_prod_eq : (primes_9_P_baseLcm_B97.prod : ℕ) = NQ_9_P_baseLcm_B97 := by decide +kernel

theorem primes_9_P_baseLcm_B97_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 100 1 68 100 modulus_9_P_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B97 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 100 1 68 100 modulus_9_P_baseLcm_B97
    primes_9_P_baseLcm_B97_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B137` (`18` primes, `[137..229]`). -/
def primes_9_P_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229
]
def NQ_9_P_baseLcm_B137 : ℕ := 36277609091334088218031215711646367191213
def modulus_9_P_baseLcm_B137 : ℕ := 91419574910161902309438663593348845321856760

theorem primes_9_P_baseLcm_B137_prod_eq : (primes_9_P_baseLcm_B137.prod : ℕ) = NQ_9_P_baseLcm_B137 := by decide +kernel

theorem primes_9_P_baseLcm_B137_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 100 1 68 100 modulus_9_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B137 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 100 1 68 100 modulus_9_P_baseLcm_B137
    primes_9_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_P_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(9 : ℚ) / 4225, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (703921 : ℚ) / 4862025, (844561 : ℚ) / 3258025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (5 : ℚ) / 338, (10 : ℚ) / 507, (40 : ℚ) / 1521, (27 : ℚ) / 770, (18 : ℚ) / 385, (23 : ℚ) / 201, (51 : ℚ) / 134], (8797 : ℚ) / 90, ⟨195, 18, (22 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 9/2]` (`B ≤ 97.7444`). -/
theorem cells_9_P_baseLcm_i0_ok :
            cells_9_P_baseLcm_i0.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def prevCells_9_P_baseLcm_i0_s10 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(9 : ℚ) / 4225, (259081 : ℚ) / 14861025, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (39601 : ℚ) / 366025, (644809 : ℚ) / 5688225, (49 : ℚ) / 225, (16 : ℚ) / 25], [(2 : ℚ) / 939, (7 : ℚ) / 607, (28 : ℚ) / 1821, (13 : ℚ) / 634, (7 : ℚ) / 256, (7 : ℚ) / 192, (19 : ℚ) / 182, (19 : ℚ) / 45], (11052 : ℚ) / 107, ⟨206, 18, (62 : ℚ) / 107⟩⟩
]

theorem prevCells_9_P_baseLcm_i0_s10_ok :
    prevCells_9_P_baseLcm_i0_s10.all (checkCellRow 9 ((11052 : ℚ) / 107)) = true := by
  decide +kernel

def lam_9_P_baseLcm_i0_s10 : List (ℕ × ℚ) := [(0, (2938636587865 : ℚ))]

theorem lam_9_P_baseLcm_i0_s10_ok :
    prevCells_9_P_baseLcm_i0_s10.all (checkCellLambdaRow lam_9_P_baseLcm_i0_s10) = true := by
  decide +kernel

def dmaxW_9_P_baseLcm_i0_s10 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 7, 270, 2, (69169 : ℚ) / 3553225, (1 : ℚ), ⟨188, 18, (14 : ℚ) / 27⟩⟩
]

theorem dmaxW_9_P_baseLcm_i0_s10_ok :
    dmaxW_9_P_baseLcm_i0_s10.all (checkDmaxWitnessCellRowQ 128 9 (GcdShiftGen.dmaxTable 9) StagedCellsLow.sharpM_9 B_target_9_P_baseLcm lam_9_P_baseLcm_i0_s10) = true := by
  decide +kernel

def B_prior_9_P_baseLcm_i0_s10 : ℚ := (11052 : ℚ) / 107

def pdW_9_P_baseLcm_i0_s10 : List PddWitness := [
  ⟨2, 5, 270, (5 : ℚ), ⟨205, 18, (86 : ℚ) / 115⟩, 104, 1, 71, 100⟩,
  ⟨2, 6, 270, (4 : ℚ), ⟨200, 18, (49 : ℚ) / 51⟩, 104, 1, 71, 100⟩,
  ⟨6, 2, 71, (159 : ℚ), ⟨203, 18, (43 : ℚ) / 56⟩, 104, 4, 17, 100⟩,
  ⟨6, 3, 71, (71 : ℚ), ⟨194, 18, (4 : ℚ) / 17⟩, 104, 1, 71, 100⟩,
  ⟨7, 2, 23, (160 : ℚ), ⟨203, 18, (8 : ℚ) / 11⟩, 104, 4, 17, 100⟩
]

theorem pdW_9_P_baseLcm_i0_s10_ok :
    pdW_9_P_baseLcm_i0_s10.all (checkPddWitnessRowQ 128 9 B_prior_9_P_baseLcm_i0_s10 StagedCellsLow.sharpM_9 lam_9_P_baseLcm_i0_s10 NQ_9_P_baseLcm_p_gt_10 facsBase_9) = true := by
  decide +kernel

def tables_9_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (9 : ℚ) / 2, cells_9_P_baseLcm_i0⟩
]

theorem tables_9_P_baseLcm_cover :
    checkWCover 9 (tables_9_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_9_P_baseLcm_all_ok :
    ∀ t ∈ tables_9_P_baseLcm, t.rows.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
  intro t ht
  simp only [tables_9_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_9_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_10`
(`D = 2520`, `B_scen = 97.7444`, `B_target = 99.3186`,
`24` primes in `[11..107]`). -/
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
    100 1 68 100 modulus_9_P_baseLcm_p_gt_10 primes_9_P_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B97`
(`D = 2520`, `B_scen = 97.7444`, `B_target = 99.3186`,
`19` primes in `[97..191]`). -/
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
    100 1 68 100 modulus_9_P_baseLcm_B97 primes_9_P_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 2520`, `B_scen = 97.7444`, `B_target = 99.3186`,
`18` primes in `[137..229]`). -/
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
    100 1 68 100 modulus_9_P_baseLcm_B137 primes_9_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_P_baseLcm

/-! ### `n = 9` (`k = 10`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 92.4639`, `B_target = 92.4768`, `3` intervals) -/

section Track_9_B_baseLcm

def B_scen_9_B_baseLcm : ℚ := (8969 : ℚ) / 97
def B_target_9_B_baseLcm : ℚ := (57798 : ℚ) / 625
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
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 93 4 13 100 modulus_9_B_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_p_gt_10 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 93 4 13 100 modulus_9_B_baseLcm_p_gt_10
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
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 93 1 52 100 modulus_9_B_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B97 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 93 1 52 100 modulus_9_B_baseLcm_B97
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
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 93 1 52 100 modulus_9_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B137 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 93 1 52 100 modulus_9_B_baseLcm_B137
    primes_9_B_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_B_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(3721 : ℚ) / 1677025, (284089 : ℚ) / 13950225, (16641 : ℚ) / 403225, (1369 : ℚ) / 18225, (10609 : ℚ) / 81225, (811801 : ℚ) / 3591025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (9 : ℚ) / 538, (6 : ℚ) / 269, (9 : ℚ) / 266, (36 : ℚ) / 649, (29 : ℚ) / 392, (22 : ℚ) / 223, (34 : ℚ) / 101], (8317 : ℚ) / 90, ⟨184, 18, (37 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 19/16]` (`B ≤ 92.4111`). -/
theorem cells_9_B_baseLcm_i0_ok :
            cells_9_B_baseLcm_i0.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def cells_9_B_baseLcm_i1 : List CellRow := [
  ⟨0, 8, 1, (1080 : ℚ) / 1583, [(3721 : ℚ) / 1677025, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (159201 : ℚ) / 1452025, (192721 : ℚ) / 1010025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(4 : ℚ) / 1803, (3 : ℚ) / 202, (2 : ℚ) / 101, (11 : ℚ) / 393, (20 : ℚ) / 447, (28 : ℚ) / 345, (28 : ℚ) / 249, (34 : ℚ) / 101], (8969 : ℚ) / 97, ⟨184, 18, (90 : ℚ) / 97⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 59/16]` (`B ≤ 92.4639`). -/
theorem cells_9_B_baseLcm_i1_ok :
            cells_9_B_baseLcm_i1.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def prevCells_9_B_baseLcm_i1_s5 : List CellRow := [
  ⟨0, 8, 1, (1080 : ℚ) / 1583, [(58081 : ℚ) / 26988025, (69169 : ℚ) / 3553225, (393129 : ℚ) / 10660225, (514089 : ℚ) / 7924225, (159201 : ℚ) / 1452025, (192721 : ℚ) / 1010025, (881721 : ℚ) / 2907025, (16 : ℚ) / 25], [(3 : ℚ) / 1394, (5 : ℚ) / 336, (5 : ℚ) / 252, (11 : ℚ) / 393, (20 : ℚ) / 447, (28 : ℚ) / 345, (28 : ℚ) / 249, (34 : ℚ) / 101], (33515 : ℚ) / 362, ⟨185, 18, (30 : ℚ) / 181⟩⟩
]

theorem prevCells_9_B_baseLcm_i1_s5_ok :
    prevCells_9_B_baseLcm_i1_s5.all (checkCellRow 9 ((33515 : ℚ) / 362)) = true := by
  decide +kernel

def lam_9_B_baseLcm_i1_s5 : List (ℕ × ℚ) := [(0, (409037906965 : ℚ))]

theorem lam_9_B_baseLcm_i1_s5_ok :
    prevCells_9_B_baseLcm_i1_s5.all (checkCellLambdaRow lam_9_B_baseLcm_i1_s5) = true := by
  decide +kernel

def dmaxW_9_B_baseLcm_i1_s5 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 8, 116, 1, (3721 : ℚ) / 1677025, (1 : ℚ), ⟨175, 18, (9 : ℚ) / 61⟩⟩
]

theorem dmaxW_9_B_baseLcm_i1_s5_ok :
    dmaxW_9_B_baseLcm_i1_s5.all (checkDmaxWitnessCellRowQ 128 9 (GcdShiftGen.dmaxTable 9) StagedCellsLow.sharpM_9 B_target_9_B_baseLcm lam_9_B_baseLcm_i1_s5) = true := by
  decide +kernel

def B_prior_9_B_baseLcm_i1_s5 : ℚ := (33515 : ℚ) / 362

def pdW_9_B_baseLcm_i1_s5 : List PddWitness := [
  ⟨1, 7, 116, (8 : ℚ) / 5, ⟨184, 18, (47 : ℚ) / 50⟩, 93, 1, 41, 100⟩
]

theorem pdW_9_B_baseLcm_i1_s5_ok :
    pdW_9_B_baseLcm_i1_s5.all (checkPddWitnessRowQ 128 9 B_prior_9_B_baseLcm_i1_s5 StagedCellsLow.sharpM_9 lam_9_B_baseLcm_i1_s5 NQ_9_B_baseLcm_p_gt_10 facsBase_9) = true := by
  decide +kernel

def cells_9_B_baseLcm_i2 : List CellRow := [
  ⟨0, 8, 1, (3240 : ℚ) / 16823, [(9 : ℚ) / 4225, (49 : ℚ) / 4225, (361 : ℚ) / 11025, (441 : ℚ) / 9025, (39601 : ℚ) / 366025, (2809 : ℚ) / 18225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (3 : ℚ) / 317, (8 : ℚ) / 501, (25 : ℚ) / 1174, (6 : ℚ) / 133, (8 : ℚ) / 133, (27 : ℚ) / 218, (38 : ℚ) / 105], (10641 : ℚ) / 116, ⟨183, 18, (27 : ℚ) / 58⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[59/16, 9/2]` (`B ≤ 91.7328`). -/
theorem cells_9_B_baseLcm_i2_ok :
            cells_9_B_baseLcm_i2.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def tables_9_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (19 : ℚ) / 16, cells_9_B_baseLcm_i0⟩,
  ⟨(19 : ℚ) / 16, (59 : ℚ) / 16, cells_9_B_baseLcm_i1⟩,
  ⟨(59 : ℚ) / 16, (9 : ℚ) / 2, cells_9_B_baseLcm_i2⟩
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
(`D = 2520`, `B_scen = 92.4639`, `B_target = 92.4768`,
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
    93 4 13 100 modulus_9_B_baseLcm_p_gt_10 primes_9_B_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B97`
(`D = 2520`, `B_scen = 92.4639`, `B_target = 92.4768`,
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
    93 1 52 100 modulus_9_B_baseLcm_B97 primes_9_B_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 2520`, `B_scen = 92.4639`, `B_target = 92.4768`,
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
    93 1 52 100 modulus_9_B_baseLcm_B137 primes_9_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_B_baseLcm

/-! ### `n = 10` (`k = 11`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 129.306`, `B_target = 133.5248`, `1` intervals) -/

section Track_10_P_baseLcm

def B_scen_10_P_baseLcm : ℚ := (17327 : ℚ) / 134
def B_target_10_P_baseLcm : ℚ := (83453 : ℚ) / 625
theorem B_scen_le_target_10_P_baseLcm : B_scen_10_P_baseLcm ≤ B_target_10_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_11` (`30` primes, `[13..149]`). -/
def primes_10_P_baseLcm_p_gt_11 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149
]
def NQ_10_P_baseLcm_p_gt_11 : ℕ := 645966385687999705653192959573957172531421585855785511
def modulus_10_P_baseLcm_p_gt_11 : ℕ := 17906188211271351840706508839390092822571006359922374364920

theorem primes_10_P_baseLcm_p_gt_11_prod_eq : (primes_10_P_baseLcm_p_gt_11.prod : ℕ) = NQ_10_P_baseLcm_p_gt_11 := by decide +kernel

theorem primes_10_P_baseLcm_p_gt_11_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 134 1 47 100 modulus_10_P_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_p_gt_11 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 134 1 47 100 modulus_10_P_baseLcm_p_gt_11
    primes_10_P_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B113` (`24` primes, `[113..241]`). -/
def primes_10_P_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241
]
def NQ_10_P_baseLcm_B113 : ℕ := 915298986355324719483561286501020729796725920967802351
def modulus_10_P_baseLcm_B113 : ℕ := 25372087901769601224084318861808294629965242529227481169720

theorem primes_10_P_baseLcm_B113_prod_eq : (primes_10_P_baseLcm_B113.prod : ℕ) = NQ_10_P_baseLcm_B113 := by decide +kernel

theorem primes_10_P_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 134 1 47 100 modulus_10_P_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_B113 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 134 1 47 100 modulus_10_P_baseLcm_B113
    primes_10_P_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_P_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (1188100 : ℚ) / 90117049, (1779556 : ℚ) / 66438801, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (31684 : ℚ) / 184041, (4418404 : ℚ) / 15421329, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (4 : ℚ) / 373, (12 : ℚ) / 839, (16 : ℚ) / 839, (7 : ℚ) / 240, (1 : ℚ) / 24, (1 : ℚ) / 18, (47 : ℚ) / 411, (49 : ℚ) / 128], (17327 : ℚ) / 134, ⟨258, 18, (41 : ℚ) / 67⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/1]` (`B ≤ 129.306`). -/
theorem cells_10_P_baseLcm_i0_ok :
            cells_10_P_baseLcm_i0.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def prevCells_10_P_baseLcm_i0_s12 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (264196 : ℚ) / 24176889, (417316 : ℚ) / 17564481, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (52900 : ℚ) / 450241, (256 : ℚ) / 1089, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (5 : ℚ) / 598, (10 : ℚ) / 897, (11 : ℚ) / 740, (11 : ℚ) / 555, (25 : ℚ) / 946, (50 : ℚ) / 1419, (59 : ℚ) / 502, (33 : ℚ) / 76], (21369 : ℚ) / 154, ⟨277, 18, (40 : ℚ) / 77⟩⟩
]

theorem prevCells_10_P_baseLcm_i0_s12_ok :
    prevCells_10_P_baseLcm_i0_s12.all (checkCellRow 10 ((21369 : ℚ) / 154)) = true := by
  decide +kernel

def lam_10_P_baseLcm_i0_s12 : List (ℕ × ℚ) := [(0, (469463772487206 : ℚ))]

theorem lam_10_P_baseLcm_i0_s12_ok :
    prevCells_10_P_baseLcm_i0_s12.all (checkCellLambdaRow lam_10_P_baseLcm_i0_s12) = true := by
  decide +kernel

def dmaxW_10_P_baseLcm_i0_s12 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 8, 289, 2, (1188100 : ℚ) / 90117049, (1 : ℚ), ⟨251, 18, (9 : ℚ) / 34⟩⟩,
  ⟨3, 7, 283, 12, (1779556 : ℚ) / 66438801, (1 : ℚ), ⟨257, 18, (19 : ℚ) / 105⟩⟩
]

theorem dmaxW_10_P_baseLcm_i0_s12_ok :
    dmaxW_10_P_baseLcm_i0_s12.all (checkDmaxWitnessCellRowQ 128 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_P_baseLcm lam_10_P_baseLcm_i0_s12) = true := by
  decide +kernel

def B_prior_10_P_baseLcm_i0_s12 : ℚ := (21369 : ℚ) / 154

def pdW_10_P_baseLcm_i0_s12 : List PddWitness := [
  ⟨2, 5, 289, (13 : ℚ) / 2, ⟨276, 18, (32 : ℚ) / 35⟩, 139, 1, 24, 100⟩,
  ⟨2, 6, 289, (5 : ℚ), ⟨271, 18, (41 : ℚ) / 62⟩, 139, 1, 24, 100⟩,
  ⟨2, 7, 289, (4 : ℚ), ⟨265, 18, (35 : ℚ) / 47⟩, 139, 1, 24, 100⟩,
  ⟨3, 4, 283, (13 : ℚ), ⟨270, 18, (29 : ℚ) / 45⟩, 139, 1, 24, 100⟩,
  ⟨3, 5, 283, (10 : ℚ), ⟨264, 18, (9 : ℚ) / 95⟩, 139, 1, 24, 100⟩,
  ⟨3, 6, 283, (9 : ℚ), ⟨258, 18, (7 : ℚ) / 39⟩, 139, 1, 24, 100⟩,
  ⟨7, 2, 83, (666 : ℚ), ⟨275, 18, (34 : ℚ) / 91⟩, 139, 1, 24, 100⟩,
  ⟨7, 3, 83, (232 : ℚ), ⟨264, 18, (26 : ℚ) / 45⟩, 139, 1, 24, 100⟩,
  ⟨8, 2, 27, (667 : ℚ), ⟨275, 18, (24 : ℚ) / 65⟩, 139, 1, 24, 100⟩
]

theorem pdW_10_P_baseLcm_i0_s12_ok :
    pdW_10_P_baseLcm_i0_s12.all (checkPddWitnessRowQ 128 10 B_prior_10_P_baseLcm_i0_s12 StagedCellsLow.sharpM_10 lam_10_P_baseLcm_i0_s12 NQ_10_P_baseLcm_p_gt_11 facsBase_10) = true := by
  decide +kernel

def tables_10_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ), cells_10_P_baseLcm_i0⟩
]

theorem tables_10_P_baseLcm_cover :
    checkWCover 10 (tables_10_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_10_P_baseLcm_all_ok :
    ∀ t ∈ tables_10_P_baseLcm, t.rows.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
  intro t ht
  simp only [tables_10_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_10_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_11`
(`D = 27720`, `B_scen = 129.306`, `B_target = 133.5248`,
`30` primes in `[13..149]`). -/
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
    134 1 47 100 modulus_10_P_baseLcm_p_gt_11 primes_10_P_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `P/baseLcm/B113`
(`D = 27720`, `B_scen = 129.306`, `B_target = 133.5248`,
`24` primes in `[113..241]`). -/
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
    134 1 47 100 modulus_10_P_baseLcm_B113 primes_10_P_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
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
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (329476 : ℚ) / 21040569, (1932100 : ℚ) / 61512649, (158404 : ℚ) / 2832489, (195364 : ℚ) / 2076481, (1764 : ℚ) / 14641, (64516 : ℚ) / 290521, (1136356 : ℚ) / 3538161, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (6 : ℚ) / 487, (7 : ℚ) / 426, (11 : ℚ) / 502, (22 : ℚ) / 753, (88 : ℚ) / 2259, (19 : ℚ) / 221, (18 : ℚ) / 157, (39 : ℚ) / 112], (9563 : ℚ) / 76, ⟨251, 18, (25 : ℚ) / 38⟩⟩
]

theorem prevCells_10_B_baseLcm_i0_s6_ok :
    prevCells_10_B_baseLcm_i0_s6.all (checkCellRow 10 ((9563 : ℚ) / 76)) = true := by
  decide +kernel

def lam_10_B_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (35354902513142 : ℚ))]

theorem lam_10_B_baseLcm_i0_s6_ok :
    prevCells_10_B_baseLcm_i0_s6.all (checkCellLambdaRow lam_10_B_baseLcm_i0_s6) = true := by
  decide +kernel

def dmaxW_10_B_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 9, 129, 1, (264196 : ℚ) / 160300921, (1 : ℚ), ⟨234, 18, (41 : ℚ) / 75⟩⟩
]

theorem dmaxW_10_B_baseLcm_i0_s6_ok :
    dmaxW_10_B_baseLcm_i0_s6.all (checkDmaxWitnessCellRowQ 128 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_B_baseLcm lam_10_B_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_10_B_baseLcm_i0_s6 : ℚ := (9563 : ℚ) / 76

def pdW_10_B_baseLcm_i0_s6 : List PddWitness := [
  ⟨1, 8, 129, (2 : ℚ), ⟨249, 18, (2 : ℚ) / 45⟩, 126, 1, 17, 100⟩,
  ⟨6, 2, 195, (50 : ℚ), ⟨245, 18, (43 : ℚ) / 57⟩, 126, 1, 17, 100⟩,
  ⟨6, 3, 195, (46 : ℚ), ⟨238, 18, (39 : ℚ) / 43⟩, 126, 1, 17, 100⟩,
  ⟨6, 4, 195, (57 : ℚ), ⟨233, 18, (10 : ℚ) / 13⟩, 126, 1, 17, 100⟩,
  ⟨7, 2, 140, (56 : ℚ), ⟨245, 18, (7 : ℚ) / 38⟩, 126, 1, 17, 100⟩,
  ⟨7, 3, 140, (57 : ℚ), ⟨238, 18, (27 : ℚ) / 41⟩, 126, 1, 17, 100⟩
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
  ⟨0, 9, 1, (800 : ℚ) / 3497, [(16 : ℚ) / 9801, (272484 : ℚ) / 23746129, (1747684 : ℚ) / 67519089, (2316484 : ℚ) / 50651689, (715716 : ℚ) / 9554281, (52900 : ℚ) / 450241, (14884 : ℚ) / 88209, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (8 : ℚ) / 813, (5 : ℚ) / 347, (5 : ℚ) / 252, (7 : ℚ) / 240, (8 : ℚ) / 199, (23 : ℚ) / 429, (30 : ℚ) / 233, (29 : ℚ) / 78], (13201 : ℚ) / 108, ⟨244, 18, (25 : ℚ) / 54⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/2, 5/1]` (`B ≤ 122.2315`). -/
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

/-! ### `n = 11` (`k = 12`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 166.6074`, `B_target = 174.9392`, `1` intervals) -/

section Track_11_P_baseLcm

def B_scen_11_P_baseLcm : ℚ := (40319 : ℚ) / 242
def B_target_11_P_baseLcm : ℚ := (109337 : ℚ) / 625
theorem B_scen_le_target_11_P_baseLcm : B_scen_11_P_baseLcm ≤ B_target_11_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_12` (`38` primes, `[13..191]`). -/
def primes_11_P_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 181, 191
]
def NQ_11_P_baseLcm_p_gt_12 : ℕ := 446274087413792211471671380448343883549187813116706049866998578147307069
def modulus_11_P_baseLcm_p_gt_12 : ℕ := 12370717703110320101994730666028092451983486179595091702313200586243351952680

theorem primes_11_P_baseLcm_p_gt_12_prod_eq : (primes_11_P_baseLcm_p_gt_12.prod : ℕ) = NQ_11_P_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_P_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 175 1 6 100 modulus_11_P_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_p_gt_12 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 175 1 6 100 modulus_11_P_baseLcm_p_gt_12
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
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 175 1 6 100 modulus_11_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B47 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 175 1 6 100 modulus_11_P_baseLcm_B47
    primes_11_P_baseLcm_B47_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B137` (`31` primes, `[137..307]`). -/
def primes_11_P_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307
]
def NQ_11_P_baseLcm_B137 : ℕ := 1193087253289621167760782705933418160278092412776733902291062160401049469
def modulus_11_P_baseLcm_B137 : ℕ := 33072378661188298770328896608474351402908721682171063771508243086317091280680

theorem primes_11_P_baseLcm_B137_prod_eq : (primes_11_P_baseLcm_B137.prod : ℕ) = NQ_11_P_baseLcm_B137 := by decide +kernel

theorem primes_11_P_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 175 1 6 100 modulus_11_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B137 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 175 1 6 100 modulus_11_P_baseLcm_B137
    primes_11_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_P_baseLcm_i0 : List CellRow := [
  ⟨0, 10, 1, (242 : ℚ) / 265, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100, (1270129 : ℚ) / 6022116, (1423249 : ℚ) / 4235364, (25 : ℚ) / 36], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234, (7 : ℚ) / 87, (122 : ℚ) / 975, (43 : ℚ) / 120], (40319 : ℚ) / 242, ⟨333, 18, (26 : ℚ) / 121⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 11/2]` (`B ≤ 166.6074`). -/
theorem cells_11_P_baseLcm_i0_ok :
            cells_11_P_baseLcm_i0.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def prevCells_11_P_baseLcm_i0_s8 : List CellRow := [
  ⟨0, 10, 1, (242 : ℚ) / 265, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (124609 : ℚ) / 6200100, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (923521 : ℚ) / 11902500, (1087849 : ℚ) / 8749764, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4, (25 : ℚ) / 36], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 591, (8 : ℚ) / 709, (15 : ℚ) / 997, (20 : ℚ) / 997, (80 : ℚ) / 2991, (320 : ℚ) / 8973, (24 : ℚ) / 191, (4 : ℚ) / 9], (26383 : ℚ) / 146, ⟨361, 18, (30 : ℚ) / 73⟩⟩
]

theorem prevCells_11_P_baseLcm_i0_s8_ok :
    prevCells_11_P_baseLcm_i0_s8.all (checkCellRow 11 ((26383 : ℚ) / 146)) = true := by
  decide +kernel

def lam_11_P_baseLcm_i0_s8 : List (ℕ × ℚ) := [(0, (98458848284098973 : ℚ))]

theorem lam_11_P_baseLcm_i0_s8_ok :
    prevCells_11_P_baseLcm_i0_s8.all (checkCellLambdaRow lam_11_P_baseLcm_i0_s8) = true := by
  decide +kernel

def dmaxW_11_P_baseLcm_i0_s8 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 9, 337, 2, (351649 : ℚ) / 32012964, (1 : ℚ), ⟨329, 18, (4 : ℚ) / 17⟩⟩,
  ⟨3, 8, 323, 6, (499849 : ℚ) / 24740676, (1 : ℚ), ⟨320, 18, (39 : ℚ) / 61⟩⟩
]

theorem dmaxW_11_P_baseLcm_i0_s8_ok :
    dmaxW_11_P_baseLcm_i0_s8.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_P_baseLcm lam_11_P_baseLcm_i0_s8) = true := by
  decide +kernel

def B_prior_11_P_baseLcm_i0_s8 : ℚ := (26383 : ℚ) / 146

def pdW_11_P_baseLcm_i0_s8 : List PddWitness := [
  ⟨2, 6, 337, (6 : ℚ), ⟨357, 18, (29 : ℚ) / 231⟩, 181, 1, 29, 100⟩,
  ⟨2, 7, 337, (5 : ℚ), ⟨352, 18, (1 : ℚ) / 131⟩, 181, 1, 29, 100⟩,
  ⟨2, 8, 337, (4 : ℚ), ⟨345, 18, (37 : ℚ) / 102⟩, 181, 1, 29, 100⟩,
  ⟨3, 5, 323, (12 : ℚ), ⟨346, 18, (64 : ℚ) / 69⟩, 181, 1, 29, 100⟩,
  ⟨3, 6, 323, (11 : ℚ), ⟨340, 18, (43 : ℚ) / 44⟩, 181, 1, 29, 100⟩,
  ⟨3, 7, 323, (11 : ℚ), ⟨335, 18, (27 : ℚ) / 37⟩, 181, 1, 29, 100⟩,
  ⟨6, 3, 206, (261 : ℚ), ⟨348, 18, (71 : ℚ) / 84⟩, 181, 1, 29, 100⟩,
  ⟨6, 4, 206, (309 : ℚ), ⟨343, 18, (47 : ℚ) / 142⟩, 181, 1, 29, 100⟩,
  ⟨6, 5, 206, (377 : ℚ), ⟨338, 18, (20 : ℚ) / 37⟩, 181, 1, 29, 100⟩,
  ⟨7, 2, 155, (1571 : ℚ), ⟨359, 18, (15 : ℚ) / 31⟩, 181, 1, 29, 100⟩,
  ⟨7, 3, 155, (505 : ℚ), ⟨348, 18, (7 : ℚ) / 34⟩, 181, 1, 29, 100⟩,
  ⟨7, 4, 155, (649 : ℚ), ⟨343, 18, (5 : ℚ) / 37⟩, 181, 1, 29, 100⟩,
  ⟨8, 2, 103, (1646 : ℚ), ⟨358, 18, (9 : ℚ) / 14⟩, 181, 1, 29, 100⟩,
  ⟨8, 3, 103, (638 : ℚ), ⟨348, 18, (7 : ℚ) / 104⟩, 181, 1, 29, 100⟩,
  ⟨9, 2, 41, (1616 : ℚ), ⟨358, 18, (55 : ℚ) / 58⟩, 181, 1, 29, 100⟩
]

theorem pdW_11_P_baseLcm_i0_s8_ok :
    pdW_11_P_baseLcm_i0_s8.all (checkPddWitnessRowQ 128 11 B_prior_11_P_baseLcm_i0_s8 StagedCellsLow.sharpM_11 lam_11_P_baseLcm_i0_s8 NQ_11_P_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def tables_11_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (11 : ℚ) / 2, cells_11_P_baseLcm_i0⟩
]

theorem tables_11_P_baseLcm_cover :
    checkWCover 11 (tables_11_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_P_baseLcm_all_ok :
    ∀ t ∈ tables_11_P_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
  intro t ht
  simp only [tables_11_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_11_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 166.6074`, `B_target = 174.9392`,
`38` primes in `[13..191]`). -/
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
    175 1 6 100 modulus_11_P_baseLcm_p_gt_12 primes_11_P_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 27720`, `B_scen = 166.6074`, `B_target = 174.9392`,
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
    175 1 6 100 modulus_11_P_baseLcm_B47 primes_11_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 27720`, `B_scen = 166.6074`, `B_target = 174.9392`,
`31` primes in `[137..307]`). -/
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
    175 1 6 100 modulus_11_P_baseLcm_B137 primes_11_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_P_baseLcm

/-! ### `n = 11` (`k = 12`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 162.2705`, `B_target = 162.3318`, `3` intervals) -/

section Track_11_B_baseLcm

def B_scen_11_B_baseLcm : ℚ := (19797 : ℚ) / 122
def B_target_11_B_baseLcm : ℚ := (811659 : ℚ) / 5000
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
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 163 1 66 100 modulus_11_B_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_p_gt_12 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 163 1 66 100 modulus_11_B_baseLcm_p_gt_12
    primes_11_B_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`32` primes, `[47..211]`). -/
def primes_11_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211
]
def NQ_11_B_baseLcm_B47 : ℕ := 1154108928221520830874636753781433828087453476357429516670922029933
def modulus_11_B_baseLcm_B47 : ℕ := 31991899490300557431844930814821345714584210364627946202117958669742760

theorem primes_11_B_baseLcm_B47_prod_eq : (primes_11_B_baseLcm_B47.prod : ℕ) = NQ_11_B_baseLcm_B47 := by decide +kernel

theorem primes_11_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 163 32 208 10000 modulus_11_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B47 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 163 32 208 10000 modulus_11_B_baseLcm_B47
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
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137 163 1 66 100 modulus_11_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B137 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137 163 1 66 100 modulus_11_B_baseLcm_B137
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
  ⟨7, 2, 166, (34 : ℚ), ⟨320, 18, (8 : ℚ) / 43⟩, 165, 1, 57, 100⟩,
  ⟨7, 3, 166, (104 : ℚ), ⟨315, 18, (17 : ℚ) / 75⟩, 165, 1, 57, 100⟩,
  ⟨7, 4, 166, (196 : ℚ), ⟨310, 18, (31 : ℚ) / 59⟩, 165, 1, 57, 100⟩,
  ⟨8, 2, 113, (41 : ℚ), ⟨320, 18, (3 : ℚ) / 62⟩, 165, 1, 57, 100⟩,
  ⟨8, 3, 113, (129 : ℚ), ⟨315, 18, (7 : ℚ) / 37⟩, 165, 1, 57, 100⟩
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
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.3318`,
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
    163 1 66 100 modulus_11_B_baseLcm_p_gt_12 primes_11_B_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.3318`,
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
    163 32 208 10000 modulus_11_B_baseLcm_B47 primes_11_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 27720`, `B_scen = 162.2705`, `B_target = 162.3318`,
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
    163 1 66 100 modulus_11_B_baseLcm_B137 primes_11_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_B_baseLcm

/-! ### `n = 12` (`k = 13`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 210.7944`, `B_target = 222.374`, `1` intervals) -/

section Track_12_P_baseLcm

def B_scen_12_P_baseLcm : ℚ := (22555 : ℚ) / 107
def B_target_12_P_baseLcm : ℚ := (111187 : ℚ) / 500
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
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 223 1 62 100 modulus_12_P_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_p_gt_13 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 223 1 62 100 modulus_12_P_baseLcm_p_gt_13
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
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 223 1 62 100 modulus_12_P_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B157 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 223 1 62 100 modulus_12_P_baseLcm_B157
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
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 223 1 62 100 modulus_12_P_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B167 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 223 1 62 100 modulus_12_P_baseLcm_B167
    primes_12_P_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_P_baseLcm_i0 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649, (108900 : ℚ) / 312481, (121 : ℚ) / 169], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173, (23 : ℚ) / 179, (18 : ℚ) / 49], (22555 : ℚ) / 107, ⟨421, 18, (63 : ℚ) / 107⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 6/1]` (`B ≤ 210.7944`). -/
theorem cells_12_P_baseLcm_i0_ok :
            cells_12_P_baseLcm_i0.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def prevCells_12_P_baseLcm_i0_s8 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409, (21316 : ℚ) / 162409, (400 : ℚ) / 1521, (121 : ℚ) / 169], [(1 : ℚ) / 1107, (9 : ℚ) / 1862, (6 : ℚ) / 931, (8 : ℚ) / 931, (25 : ℚ) / 2182, (37 : ℚ) / 2422, (53 : ℚ) / 2602, (106 : ℚ) / 3903, (424 : ℚ) / 11709, (27 : ℚ) / 205, (24 : ℚ) / 53], (40065 : ℚ) / 176, ⟨455, 18, (25 : ℚ) / 88⟩⟩
]

theorem prevCells_12_P_baseLcm_i0_s8_ok :
    prevCells_12_P_baseLcm_i0_s8.all (checkCellRow 12 ((40065 : ℚ) / 176)) = true := by
  decide +kernel

def lam_12_P_baseLcm_i0_s8 : List (ℕ × ℚ) := [(0, (19777110853569689348 : ℚ))]

theorem lam_12_P_baseLcm_i0_s8_ok :
    prevCells_12_P_baseLcm_i0_s8.all (checkCellLambdaRow lam_12_P_baseLcm_i0_s8) = true := by
  decide +kernel

def dmaxW_12_P_baseLcm_i0_s8 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨430, 18, (43 : ℚ) / 64⟩⟩
]

theorem dmaxW_12_P_baseLcm_i0_s8_ok :
    dmaxW_12_P_baseLcm_i0_s8.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_P_baseLcm lam_12_P_baseLcm_i0_s8) = true := by
  decide +kernel

def B_prior_12_P_baseLcm_i0_s8 : ℚ := (40065 : ℚ) / 176

def pdW_12_P_baseLcm_i0_s8 : List PddWitness := [
  ⟨1, 10, 154, (5 : ℚ) / 2, ⟨452, 18, (67 : ℚ) / 92⟩, 228, 1, 35, 100⟩,
  ⟨8, 2, 154, (1800 : ℚ), ⟨446, 18, (39 : ℚ) / 47⟩, 228, 1, 35, 100⟩,
  ⟨8, 3, 154, (2743 : ℚ), ⟨441, 18, (29 : ℚ) / 56⟩, 228, 1, 35, 100⟩,
  ⟨8, 4, 154, (3838 : ℚ), ⟨436, 18, (46 : ℚ) / 53⟩, 228, 1, 35, 100⟩,
  ⟨9, 2, 101, (2033 : ℚ), ⟨446, 18, (36 : ℚ) / 49⟩, 228, 1, 35, 100⟩,
  ⟨9, 3, 101, (3169 : ℚ), ⟨441, 18, (24 : ℚ) / 47⟩, 228, 1, 35, 100⟩,
  ⟨10, 2, 40, (1633 : ℚ), ⟨446, 18, (109 : ℚ) / 119⟩, 228, 1, 35, 100⟩
]

theorem pdW_12_P_baseLcm_i0_s8_ok :
    pdW_12_P_baseLcm_i0_s8.all (checkPddWitnessRowQ 128 12 B_prior_12_P_baseLcm_i0_s8 StagedCellsLow.sharpM_12 lam_12_P_baseLcm_i0_s8 NQ_12_P_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def tables_12_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (6 : ℚ), cells_12_P_baseLcm_i0⟩
]

theorem tables_12_P_baseLcm_cover :
    checkWCover 12 (tables_12_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_P_baseLcm_all_ok :
    ∀ t ∈ tables_12_P_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
  intro t ht
  simp only [tables_12_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_12_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_13`
(`D = 360360`, `B_scen = 210.7944`, `B_target = 222.374`,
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
    223 1 62 100 modulus_12_P_baseLcm_p_gt_13 primes_12_P_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B157`
(`D = 360360`, `B_scen = 210.7944`, `B_target = 222.374`,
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
    223 1 62 100 modulus_12_P_baseLcm_B157 primes_12_P_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B167`
(`D = 360360`, `B_scen = 210.7944`, `B_target = 222.374`,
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
    223 1 62 100 modulus_12_P_baseLcm_B167 primes_12_P_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_P_baseLcm

/-! ### `n = 12` (`k = 13`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 205.2177`, `B_target = 205.3232`, `3` intervals) -/

section Track_12_B_baseLcm

def B_scen_12_B_baseLcm : ℚ := (25447 : ℚ) / 124
def B_target_12_B_baseLcm : ℚ := (128327 : ℚ) / 625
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
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 206 1 67 100 modulus_12_B_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_p_gt_13 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 206 1 67 100 modulus_12_B_baseLcm_p_gt_13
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
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 206 32 21 1000 modulus_12_B_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B157 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 206 32 21 1000 modulus_12_B_baseLcm_B157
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
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 206 1 67 100 modulus_12_B_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B167 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 206 1 67 100 modulus_12_B_baseLcm_B167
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
  ⟨8, 2, 167, (93 : ℚ), ⟨406, 18, (41 : ℚ) / 78⟩, 208, 1, 33, 100⟩,
  ⟨8, 3, 167, (365 : ℚ), ⟨401, 18, (43 : ℚ) / 75⟩, 208, 1, 33, 100⟩,
  ⟨8, 4, 167, (784 : ℚ), ⟨396, 18, (77 : ℚ) / 83⟩, 208, 1, 33, 100⟩,
  ⟨9, 2, 112, (104 : ℚ), ⟨406, 18, (19 : ℚ) / 41⟩, 208, 1, 33, 100⟩,
  ⟨9, 3, 112, (414 : ℚ), ⟨401, 18, (35 : ℚ) / 62⟩, 208, 1, 33, 100⟩,
  ⟨10, 2, 40, (110 : ℚ), ⟨406, 18, (69 : ℚ) / 152⟩, 208, 1, 33, 100⟩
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
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.3232`,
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
    206 1 67 100 modulus_12_B_baseLcm_p_gt_13 primes_12_B_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B157`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.3232`,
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
    206 32 21 1000 modulus_12_B_baseLcm_B157 primes_12_B_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B167`
(`D = 360360`, `B_scen = 205.2177`, `B_target = 205.3232`,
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
    206 1 67 100 modulus_12_B_baseLcm_B167 primes_12_B_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_B_baseLcm

/-! ### `n = 13` (`k = 14`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 260.4245`, `B_target = 274.5503`, `1` intervals) -/

section Track_13_P_baseLcm

def B_scen_13_P_baseLcm : ℚ := (27605 : ℚ) / 106
def B_target_13_P_baseLcm : ℚ := (2745503 : ℚ) / 10000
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
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 275 4 112 1000 modulus_13_P_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_p_gt_14 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 275 4 112 1000 modulus_13_P_baseLcm_p_gt_14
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
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191 275 1 44 100 modulus_13_P_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_B191 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191 275 1 44 100 modulus_13_P_baseLcm_B191
    primes_13_P_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_P_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (8 : ℚ) / 267, (32 : ℚ) / 801], (12341 : ℚ) / 48, ⟨514, 18, (5 : ℚ) / 24⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (8 : ℚ) / 267, (32 : ℚ) / 801], (27605 : ℚ) / 106, ⟨520, 18, (45 : ℚ) / 53⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353, (21 : ℚ) / 202], (21586 : ℚ) / 85, ⟨507, 18, (77 : ℚ) / 85⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (15 : ℚ) / 259, (19 : ℚ) / 246], (17783 : ℚ) / 70, ⟨508, 18, (3 : ℚ) / 35⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (10 : ℚ) / 263, (18 : ℚ) / 355, (19 : ℚ) / 281], (11591 : ℚ) / 46, ⟨503, 18, (22 : ℚ) / 23⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675, (3 : ℚ) / 46], (44789 : ℚ) / 178, ⟨503, 18, (22 : ℚ) / 89⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491, (3 : ℚ) / 46], (9733 : ℚ) / 39, ⟨499, 18, (5 : ℚ) / 39⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318, (3 : ℚ) / 46], (40049 : ℚ) / 162, ⟨494, 18, (35 : ℚ) / 81⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (8 : ℚ) / 267, (32 : ℚ) / 801, (3 : ℚ) / 46], (7098 : ℚ) / 29, ⟨489, 18, (15 : ℚ) / 29⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2651, (5 : ℚ) / 727, (20 : ℚ) / 2181, (9 : ℚ) / 736, (3 : ℚ) / 184, (1 : ℚ) / 46, (8 : ℚ) / 267, (32 : ℚ) / 801, (3 : ℚ) / 46], (72315 : ℚ) / 296, ⟨488, 18, (91 : ℚ) / 148⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (11159 : ℚ) / 45, ⟨495, 18, (43 : ℚ) / 45⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (30045 : ℚ) / 118, ⟨509, 18, (14 : ℚ) / 59⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330, (10 : ℚ) / 143], (7295 : ℚ) / 29, ⟨503, 18, (3 : ℚ) / 29⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (5 : ℚ) / 128, (5 : ℚ) / 96], (18379 : ℚ) / 74, ⟨496, 18, (27 : ℚ) / 37⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (199989 : ℚ) / 806, ⟨496, 18, (101 : ℚ) / 403⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (27990 : ℚ) / 113, ⟨495, 18, (45 : ℚ) / 113⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318], (22199 : ℚ) / 90, ⟨493, 18, (14 : ℚ) / 45⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (8 : ℚ) / 267, (32 : ℚ) / 801], (95255 : ℚ) / 388, ⟨491, 18, (1 : ℚ) / 194⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2651, (5 : ℚ) / 727, (20 : ℚ) / 2181, (9 : ℚ) / 736, (3 : ℚ) / 184, (1 : ℚ) / 46, (8 : ℚ) / 267, (32 : ℚ) / 801], (127313 : ℚ) / 520, ⟨489, 18, (173 : ℚ) / 260⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330], (22955 : ℚ) / 94, ⟨488, 18, (19 : ℚ) / 47⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (7 : ℚ) / 330], (44059 : ℚ) / 178, ⟨495, 18, (4 : ℚ) / 89⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465, (11 : ℚ) / 210], (142399 : ℚ) / 584, ⟨487, 18, (195 : ℚ) / 292⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (5 : ℚ) / 173, (19 : ℚ) / 493], (38029 : ℚ) / 156, ⟨487, 18, (43 : ℚ) / 78⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207], (24213 : ℚ) / 100, ⟨484, 18, (13 : ℚ) / 50⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986], (16158 : ℚ) / 67, ⟨482, 18, (22 : ℚ) / 67⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 353], (51213 : ℚ) / 212, ⟨483, 18, (15 : ℚ) / 106⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2651, (5 : ℚ) / 727, (20 : ℚ) / 2181, (9 : ℚ) / 736, (3 : ℚ) / 184, (1 : ℚ) / 46, (11 : ℚ) / 353], (17681 : ℚ) / 73, ⟨484, 18, (30 : ℚ) / 73⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465], (22265 : ℚ) / 94, ⟨473, 18, (34 : ℚ) / 47⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 465], (9801 : ℚ) / 41, ⟨478, 18, (4 : ℚ) / 41⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (7 : ℚ) / 193], (33029 : ℚ) / 138, ⟨478, 18, (47 : ℚ) / 69⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (5 : ℚ) / 248, (5 : ℚ) / 186], (34145 : ℚ) / 144, ⟨474, 18, (17 : ℚ) / 72⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (16579 : ℚ) / 70, ⟨473, 18, (24 : ℚ) / 35⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590], (5436 : ℚ) / 23, ⟨472, 18, (16 : ℚ) / 23⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2651, (5 : ℚ) / 727, (20 : ℚ) / 2181, (9 : ℚ) / 736, (3 : ℚ) / 184, (1 : ℚ) / 46], (40761 : ℚ) / 172, ⟨473, 18, (83 : ℚ) / 86⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001], (13121 : ℚ) / 58, ⟨452, 18, (13 : ℚ) / 29⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001], (17347 : ℚ) / 74, ⟨468, 18, (31 : ℚ) / 37⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959, (11 : ℚ) / 426], (28739 : ℚ) / 126, ⟨456, 18, (11 : ℚ) / 63⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (2 : ℚ) / 139, (8 : ℚ) / 417], (22357 : ℚ) / 96, ⟨465, 18, (37 : ℚ) / 48⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (36729 : ℚ) / 158, ⟨464, 18, (73 : ℚ) / 79⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2651, (3 : ℚ) / 431, (4 : ℚ) / 431, (16 : ℚ) / 1293, (23 : ℚ) / 1394], (24827 : ℚ) / 107, ⟨464, 18, (6 : ℚ) / 107⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959], (22817 : ℚ) / 104, ⟨438, 18, (41 : ℚ) / 52⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959], (25575 : ℚ) / 116, ⟨440, 18, (55 : ℚ) / 58⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (36 : ℚ) / 1943], (103473 : ℚ) / 464, ⟨446, 18, (1 : ℚ) / 232⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (3 : ℚ) / 292, (1 : ℚ) / 73], (22771 : ℚ) / 102, ⟨446, 18, (25 : ℚ) / 51⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (4 : ℚ) / 547, (16 : ℚ) / 1641, (38 : ℚ) / 2923], (13666 : ℚ) / 61, ⟨448, 18, (4 : ℚ) / 61⟩⟩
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
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 1139, (13 : ℚ) / 2221, (15 : ℚ) / 1922, (10 : ℚ) / 961, (27 : ℚ) / 1946, (18 : ℚ) / 973, (11 : ℚ) / 389], (29933 : ℚ) / 107, ⟨559, 18, (53 : ℚ) / 107⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 1139, (13 : ℚ) / 2221, (15 : ℚ) / 1922, (10 : ℚ) / 961, (27 : ℚ) / 1946, (18 : ℚ) / 973, (11 : ℚ) / 389], (12455 : ℚ) / 44, ⟨566, 18, (3 : ℚ) / 22⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 1139, (13 : ℚ) / 2221, (15 : ℚ) / 1922, (10 : ℚ) / 961, (27 : ℚ) / 1946, (18 : ℚ) / 973, (8 : ℚ) / 109], (27410 : ℚ) / 99, ⟨553, 18, (73 : ℚ) / 99⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389, (6 : ℚ) / 133], (14187 : ℚ) / 53, ⟨535, 18, (19 : ℚ) / 53⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389, (6 : ℚ) / 133], (14187 : ℚ) / 53, ⟨535, 18, (19 : ℚ) / 53⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389, (6 : ℚ) / 133], (74869 : ℚ) / 278, ⟨538, 18, (87 : ℚ) / 139⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389, (6 : ℚ) / 133], (74869 : ℚ) / 278, ⟨538, 18, (87 : ℚ) / 139⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389, (6 : ℚ) / 133], (74869 : ℚ) / 278, ⟨538, 18, (87 : ℚ) / 139⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389, (6 : ℚ) / 133], (74869 : ℚ) / 278, ⟨538, 18, (87 : ℚ) / 139⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837, (11 : ℚ) / 389, (6 : ℚ) / 133], (22829 : ℚ) / 86, ⟨530, 18, (39 : ℚ) / 43⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 1139, (13 : ℚ) / 2221, (15 : ℚ) / 1922, (10 : ℚ) / 961, (27 : ℚ) / 1946, (18 : ℚ) / 973], (12357 : ℚ) / 46, ⟨537, 18, (6 : ℚ) / 23⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 1139, (13 : ℚ) / 2221, (15 : ℚ) / 1922, (10 : ℚ) / 961, (27 : ℚ) / 1946, (18 : ℚ) / 973], (16241 : ℚ) / 59, ⟨550, 18, (32 : ℚ) / 59⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389], (12883 : ℚ) / 49, ⟨525, 18, (41 : ℚ) / 49⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389], (28011 : ℚ) / 107, ⟨523, 18, (61 : ℚ) / 107⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389], (11327 : ℚ) / 43, ⟨526, 18, (36 : ℚ) / 43⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389], (35517 : ℚ) / 134, ⟨530, 18, (7 : ℚ) / 67⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389], (57533 : ℚ) / 216, ⟨532, 18, (77 : ℚ) / 108⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652, (11 : ℚ) / 389], (15792 : ℚ) / 59, ⟨535, 18, (19 : ℚ) / 59⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(81 : ℚ) / 108241, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489, (7569 : ℚ) / 82369], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837, (11 : ℚ) / 389], (101743 : ℚ) / 386, ⟨527, 18, (32 : ℚ) / 193⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (24469 : ℚ) / 98, ⟨499, 18, (18 : ℚ) / 49⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (60721 : ℚ) / 240, ⟨506, 18, (1 : ℚ) / 120⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (17353 : ℚ) / 68, ⟨510, 18, (13 : ℚ) / 34⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (40151 : ℚ) / 156, ⟨514, 18, (59 : ℚ) / 78⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (26556 : ℚ) / 103, ⟨515, 18, (67 : ℚ) / 103⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (13993 : ℚ) / 54, ⟨518, 18, (7 : ℚ) / 27⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535, (13 : ℚ) / 652], (45019 : ℚ) / 172, ⟨523, 18, (41 : ℚ) / 86⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837], (22012 : ℚ) / 85, ⟨517, 18, (79 : ℚ) / 85⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (1 : ℚ) / 84, (1 : ℚ) / 63], (25509 : ℚ) / 106, ⟨481, 18, (16 : ℚ) / 53⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (1 : ℚ) / 84, (1 : ℚ) / 63], (34483 : ℚ) / 142, ⟨485, 18, (48 : ℚ) / 71⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (5 : ℚ) / 393, (2 : ℚ) / 61], (17790 : ℚ) / 73, ⟨487, 18, (29 : ℚ) / 73⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (7 : ℚ) / 359, (11 : ℚ) / 423], (27637 : ℚ) / 114, ⟨484, 18, (49 : ℚ) / 57⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (11 : ℚ) / 1484, (1 : ℚ) / 77, (4 : ℚ) / 231, (10 : ℚ) / 433], (24969 : ℚ) / 103, ⟨484, 18, (86 : ℚ) / 103⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 533, (12 : ℚ) / 959, (16 : ℚ) / 959, (21 : ℚ) / 944], (84177 : ℚ) / 346, ⟨486, 18, (99 : ℚ) / 173⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453, (28 : ℚ) / 1359], (20535 : ℚ) / 86, ⟨477, 18, (24 : ℚ) / 43⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (5 : ℚ) / 393], (6208 : ℚ) / 27, ⟨459, 18, (23 : ℚ) / 27⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (5 : ℚ) / 393], (13811 : ℚ) / 58, ⟨476, 18, (7 : ℚ) / 29⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143, (1 : ℚ) / 36], (13717 : ℚ) / 59, ⟨464, 18, (58 : ℚ) / 59⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (11 : ℚ) / 1484, (5 : ℚ) / 327, (20 : ℚ) / 981], (19685 : ℚ) / 83, ⟨474, 18, (28 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 477, (11 : ℚ) / 787, (38 : ℚ) / 2039], (12599 : ℚ) / 53, ⟨475, 18, (23 : ℚ) / 53⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 431, (4 : ℚ) / 431, (5 : ℚ) / 404, (5 : ℚ) / 303], (32027 : ℚ) / 138, ⟨464, 18, (11 : ℚ) / 69⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143], (33641 : ℚ) / 150, ⟨448, 18, (41 : ℚ) / 75⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (5 : ℚ) / 762, (10 : ℚ) / 1143], (33803 : ℚ) / 150, ⟨450, 18, (53 : ℚ) / 75⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (2809 : ℚ) / 275625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (11 : ℚ) / 1484, (2 : ℚ) / 97], (30469 : ℚ) / 134, ⟨454, 18, (51 : ℚ) / 67⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (4761 : ℚ) / 1713481, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 1478, (4 : ℚ) / 333, (7 : ℚ) / 437], (1142 : ℚ) / 5, ⟨456, 18, (4 : ℚ) / 5⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (2809 : ℚ) / 275625, (755161 : ℚ) / 41744521, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846], (10532 : ℚ) / 47, ⟨448, 18, (8 : ℚ) / 47⟩⟩
]

theorem prevCells_13_P_baseLcm_i0_s13_ok_p1 :
    (prevCells_13_P_baseLcm_i0_s13.take 22).all (checkCellRow 13 ((12455 : ℚ) / 44)) = true := by
  decide +kernel

theorem prevCells_13_P_baseLcm_i0_s13_ok_p2 :
    (prevCells_13_P_baseLcm_i0_s13.drop 22).all (checkCellRow 13 ((12455 : ℚ) / 44)) = true := by
  decide +kernel

theorem prevCells_13_P_baseLcm_i0_s13_ok :
    prevCells_13_P_baseLcm_i0_s13.all (checkCellRow 13 ((12455 : ℚ) / 44)) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_P_baseLcm_i0_s13 (checkCellRow 13 ((12455 : ℚ) / 44)) prevCells_13_P_baseLcm_i0_s13_ok_p1 prevCells_13_P_baseLcm_i0_s13_ok_p2

def lam_13_P_baseLcm_i0_s13 : List (ℕ × ℚ) := [(3, (1956389923261209898041 : ℚ)), (4, (461017334101827525246 : ℚ)), (5, (44471265120786999499 : ℚ)), (6, (2122034123745962742 : ℚ)), (7, (681833915170833931 : ℚ)), (8, (114573818557135551 : ℚ))]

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
  ⟨1, 12, 161, 1, (83521 : ℚ) / 110691441, (1 : ℚ), ⟨531, 18, (17 : ℚ) / 26⟩⟩,
  ⟨2, 11, 401, 2, (431649 : ℚ) / 63123025, (1 : ℚ), ⟨517, 18, (29 : ℚ) / 130⟩⟩,
  ⟨3, 10, 399, 6, (613089 : ℚ) / 49885969, (1 : ℚ), ⟨504, 18, (64 : ℚ) / 81⟩⟩,
  ⟨4, 9, 380, 48, (49729 : ℚ) / 2480625, (1 : ℚ), ⟨517, 18, (13 : ℚ) / 27⟩⟩
]

theorem dmaxW_13_P_baseLcm_i0_s13_ok :
    dmaxW_13_P_baseLcm_i0_s13.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_P_baseLcm lam_13_P_baseLcm_i0_s13) = true := by
  decide +kernel

def B_prior_13_P_baseLcm_i0_s13 : ℚ := (12455 : ℚ) / 44

def pdW_13_P_baseLcm_i0_s13 : List PddWitness := [
  ⟨1, 11, 161, (16 : ℚ) / 5, ⟨565, 18, (55 : ℚ) / 58⟩, 284, 1, 93, 100⟩,
  ⟨2, 7, 401, (7 : ℚ), ⟨564, 18, (35 : ℚ) / 41⟩, 284, 1, 93, 100⟩,
  ⟨2, 8, 401, (6 : ℚ), ⟨559, 18, (20 : ℚ) / 47⟩, 284, 1, 93, 100⟩,
  ⟨2, 9, 401, (5 : ℚ), ⟨552, 18, (71 : ℚ) / 95⟩, 284, 1, 93, 100⟩,
  ⟨2, 10, 401, (5 : ℚ), ⟨545, 18, (59 : ℚ) / 101⟩, 284, 1, 93, 100⟩,
  ⟨3, 6, 399, (14 : ℚ), ⟨549, 18, (17 : ℚ) / 54⟩, 284, 1, 93, 100⟩,
  ⟨3, 7, 399, (13 : ℚ), ⟨542, 18, (17 : ℚ) / 42⟩, 284, 1, 93, 100⟩,
  ⟨3, 8, 399, (13 : ℚ), ⟨536, 18, (13 : ℚ) / 54⟩, 284, 1, 93, 100⟩,
  ⟨3, 9, 399, (14 : ℚ), ⟨531, 18, (51 : ℚ) / 179⟩, 284, 1, 93, 100⟩,
  ⟨4, 5, 380, (46 : ℚ), ⟨546, 18, (62 : ℚ) / 67⟩, 284, 1, 93, 100⟩,
  ⟨4, 6, 380, (51 : ℚ), ⟨540, 18, (21 : ℚ) / 25⟩, 284, 1, 93, 100⟩,
  ⟨4, 7, 380, (58 : ℚ), ⟨535, 18, (16 : ℚ) / 45⟩, 284, 1, 93, 100⟩,
  ⟨4, 8, 380, (67 : ℚ), ⟨530, 18, (32 : ℚ) / 65⟩, 284, 1, 93, 100⟩,
  ⟨7, 3, 259, (1349 : ℚ), ⟨553, 18, (19 : ℚ) / 50⟩, 284, 1, 93, 100⟩,
  ⟨7, 4, 259, (2182 : ℚ), ⟨547, 18, (38 : ℚ) / 45⟩, 284, 1, 93, 100⟩,
  ⟨7, 5, 259, (3248 : ℚ), ⟨543, 18, (7 : ℚ) / 47⟩, 284, 1, 93, 100⟩,
  ⟨7, 6, 259, (4329 : ℚ), ⟨538, 18, (44 : ℚ) / 85⟩, 284, 1, 93, 100⟩,
  ⟨8, 3, 207, (3246 : ℚ), ⟨552, 18, (45 : ℚ) / 61⟩, 284, 1, 93, 100⟩,
  ⟨8, 4, 207, (5785 : ℚ), ⟨547, 18, (42 : ℚ) / 55⟩, 284, 1, 93, 100⟩,
  ⟨8, 5, 207, (8676 : ℚ), ⟨543, 18, (8 : ℚ) / 65⟩, 284, 1, 93, 100⟩,
  ⟨9, 3, 141, (7569 : ℚ), ⟨552, 18, (58 : ℚ) / 117⟩, 284, 1, 93, 100⟩,
  ⟨9, 4, 141, (13993 : ℚ), ⟨547, 18, (36 : ℚ) / 49⟩, 284, 1, 93, 100⟩,
  ⟨10, 2, 80, (29422 : ℚ), ⟨565, 18, (25 : ℚ) / 26⟩, 284, 256, 363, 100000⟩,
  ⟨10, 3, 80, (10399 : ℚ), ⟨552, 18, (43 : ℚ) / 96⟩, 284, 1, 93, 100⟩,
  ⟨11, 2, 12, (29447 : ℚ), ⟨565, 18, (41 : ℚ) / 44⟩, 284, 256, 363, 100000⟩
]

theorem pdW_13_P_baseLcm_i0_s13_ok_p1 :
    (pdW_13_P_baseLcm_i0_s13.take 12).all (checkPddWitnessRowQ 128 13 B_prior_13_P_baseLcm_i0_s13 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s13 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

theorem pdW_13_P_baseLcm_i0_s13_ok_p2 :
    (pdW_13_P_baseLcm_i0_s13.drop 12).all (checkPddWitnessRowQ 128 13 B_prior_13_P_baseLcm_i0_s13 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s13 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

theorem pdW_13_P_baseLcm_i0_s13_ok :
    pdW_13_P_baseLcm_i0_s13.all (checkPddWitnessRowQ 128 13 B_prior_13_P_baseLcm_i0_s13 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s13 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true :=
  StagedCells.list_all_of_split 12 pdW_13_P_baseLcm_i0_s13 (checkPddWitnessRowQ 128 13 B_prior_13_P_baseLcm_i0_s13 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s13 NQ_13_P_baseLcm_p_gt_14 facsBase_13) pdW_13_P_baseLcm_i0_s13_ok_p1 pdW_13_P_baseLcm_i0_s13_ok_p2

def tables_13_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (13 : ℚ) / 2, cells_13_P_baseLcm_i0⟩
]

theorem tables_13_P_baseLcm_cover :
    checkWCover 13 (tables_13_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_13_P_baseLcm_all_ok :
    ∀ t ∈ tables_13_P_baseLcm, t.rows.all (checkCellRow 13 B_scen_13_P_baseLcm) = true := by
  intro t ht
  simp only [tables_13_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_13_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_14`
(`D = 360360`, `B_scen = 260.4245`, `B_target = 274.5503`,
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
    275 4 112 1000 modulus_13_P_baseLcm_p_gt_14 primes_13_P_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `P/baseLcm/B191`
(`D = 360360`, `B_scen = 260.4245`, `B_target = 274.5503`,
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
    275 1 44 100 modulus_13_P_baseLcm_B191 primes_13_P_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_P_baseLcm

/-! ### `n = 13` (`k = 14`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 250.2879`, `B_target = 250.3038`, `5` intervals) -/

section Track_13_B_baseLcm

def B_scen_13_B_baseLcm : ℚ := (16519 : ℚ) / 66
def B_target_13_B_baseLcm : ℚ := (1251519 : ℚ) / 5000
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
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 251 1 69 100 modulus_13_B_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_p_gt_14 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 251 1 69 100 modulus_13_B_baseLcm_p_gt_14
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
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 251 1 69 100 modulus_13_B_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_B191 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 251 1 69 100 modulus_13_B_baseLcm_B191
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
  ⟨3, 9, 27, (1825200 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (17 : ℚ) / 469, (9 : ℚ) / 164], (4445 : ℚ) / 18, ⟨493, 18, (8 : ℚ) / 9⟩⟩,
  ⟨3, 9, 45, (3042000 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (17 : ℚ) / 469, (9 : ℚ) / 164], (50053 : ℚ) / 200, ⟨500, 18, (53 : ℚ) / 100⟩⟩,
  ⟨3, 9, 45, (3042000 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (17 : ℚ) / 469, (51 : ℚ) / 347], (15851 : ℚ) / 65, ⟨487, 18, (47 : ℚ) / 65⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (15 : ℚ) / 191, (20 : ℚ) / 191], (18242 : ℚ) / 75, ⟨486, 18, (34 : ℚ) / 75⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (15 : ℚ) / 301, (20 : ℚ) / 301, (27 : ℚ) / 293], (13239 : ℚ) / 55, ⟨481, 18, (23 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259, (27 : ℚ) / 293], (46105 : ℚ) / 192, ⟨480, 18, (25 : ℚ) / 96⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (9 : ℚ) / 403, (12 : ℚ) / 403, (16 : ℚ) / 403, (9 : ℚ) / 164, (27 : ℚ) / 293], (27133 : ℚ) / 114, ⟨476, 18, (1 : ℚ) / 57⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (5 : ℚ) / 322, (7 : ℚ) / 338, (14 : ℚ) / 507, (19 : ℚ) / 516, (9 : ℚ) / 164, (27 : ℚ) / 293], (34427 : ℚ) / 146, ⟨471, 18, (44 : ℚ) / 73⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (17 : ℚ) / 469, (9 : ℚ) / 164, (27 : ℚ) / 293], (40555 : ℚ) / 174, ⟨466, 18, (13 : ℚ) / 87⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643, (10 : ℚ) / 397, (17 : ℚ) / 469, (9 : ℚ) / 164, (27 : ℚ) / 293], (12533 : ℚ) / 54, ⟨464, 18, (5 : ℚ) / 27⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (17 : ℚ) / 469], (6533 : ℚ) / 27, ⟨483, 18, (25 : ℚ) / 27⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (17 : ℚ) / 469], (13176 : ℚ) / 53, ⟨497, 18, (11 : ℚ) / 53⟩⟩,
  ⟨4, 8, 525, (35490000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (36 : ℚ) / 395], (20563 : ℚ) / 84, ⟨489, 18, (25 : ℚ) / 42⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (15 : ℚ) / 301, (20 : ℚ) / 301], (16166 : ℚ) / 67, ⟨482, 18, (38 : ℚ) / 67⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259], (14683 : ℚ) / 61, ⟨481, 18, (25 : ℚ) / 61⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (9 : ℚ) / 403, (12 : ℚ) / 403, (16 : ℚ) / 403, (9 : ℚ) / 164], (14413 : ℚ) / 60, ⟨480, 18, (13 : ℚ) / 30⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (5 : ℚ) / 322, (7 : ℚ) / 338, (14 : ℚ) / 507, (19 : ℚ) / 516, (9 : ℚ) / 164], (12205 : ℚ) / 51, ⟨478, 18, (32 : ℚ) / 51⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (17 : ℚ) / 469, (9 : ℚ) / 164], (28547 : ℚ) / 120, ⟨475, 18, (47 : ℚ) / 60⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643, (10 : ℚ) / 397, (17 : ℚ) / 469, (9 : ℚ) / 164], (13018 : ℚ) / 55, ⟨473, 18, (21 : ℚ) / 55⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397], (78501 : ℚ) / 328, ⟨478, 18, (109 : ℚ) / 164⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397], (17471 : ℚ) / 72, ⟨485, 18, (11 : ℚ) / 36⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (18 : ℚ) / 293], (16016 : ℚ) / 67, ⟨478, 18, (6 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (19 : ℚ) / 561, (7 : ℚ) / 155], (34891 : ℚ) / 146, ⟨477, 18, (70 : ℚ) / 73⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (9 : ℚ) / 403, (12 : ℚ) / 403, (16 : ℚ) / 403], (37519 : ℚ) / 158, ⟨474, 18, (73 : ℚ) / 79⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (5 : ℚ) / 322, (7 : ℚ) / 338, (14 : ℚ) / 507, (19 : ℚ) / 516], (8043 : ℚ) / 34, ⟨473, 18, (2 : ℚ) / 17⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (17 : ℚ) / 469], (8039 : ℚ) / 34, ⟨472, 18, (15 : ℚ) / 17⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643, (10 : ℚ) / 397, (17 : ℚ) / 469], (26493 : ℚ) / 112, ⟨473, 18, (5 : ℚ) / 56⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284], (36365 : ℚ) / 156, ⟨466, 18, (17 : ℚ) / 78⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284], (23059 : ℚ) / 98, ⟨470, 18, (29 : ℚ) / 49⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (11 : ℚ) / 257], (4004 : ℚ) / 17, ⟨471, 18, (1 : ℚ) / 17⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (1 : ℚ) / 42, (2 : ℚ) / 63], (2801 : ℚ) / 12, ⟨466, 18, (5 : ℚ) / 6⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (11 : ℚ) / 702, (7 : ℚ) / 335, (9 : ℚ) / 323], (32179 : ℚ) / 138, ⟨466, 18, (25 : ℚ) / 69⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208], (49691 : ℚ) / 214, ⟨464, 18, (43 : ℚ) / 107⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643, (10 : ℚ) / 397], (40421 : ℚ) / 174, ⟨464, 18, (53 : ℚ) / 87⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627], (20561 : ℚ) / 92, ⟨446, 18, (45 : ℚ) / 46⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627], (31509 : ℚ) / 136, ⟨463, 18, (25 : ℚ) / 68⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (13 : ℚ) / 428], (30667 : ℚ) / 136, ⟨450, 18, (67 : ℚ) / 68⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (15 : ℚ) / 892, (5 : ℚ) / 223], (34093 : ℚ) / 148, ⟨460, 18, (53 : ℚ) / 74⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (7 : ℚ) / 640, (7 : ℚ) / 480, (7 : ℚ) / 360], (19050 : ℚ) / 83, ⟨459, 18, (3 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643], (26291 : ℚ) / 115, ⟨457, 18, (27 : ℚ) / 115⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112], (15032 : ℚ) / 69, ⟨435, 18, (49 : ℚ) / 69⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112], (23645 : ℚ) / 108, ⟨437, 18, (47 : ℚ) / 54⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (4 : ℚ) / 185], (48065 : ℚ) / 217, ⟨442, 18, (216 : ℚ) / 217⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (7 : ℚ) / 597, (27 : ℚ) / 1727], (20585 : ℚ) / 93, ⟨442, 18, (64 : ℚ) / 93⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(1 : ℚ) / 1283, (13 : ℚ) / 1600, (7 : ℚ) / 646, (5 : ℚ) / 346], (27055 : ℚ) / 122, ⟨443, 18, (32 : ℚ) / 61⟩⟩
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
  ⟨3, 9, 27, (101400 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (3 : ℚ) / 86, (10 : ℚ) / 189], (14077 : ℚ) / 57, ⟨493, 18, (53 : ℚ) / 57⟩⟩,
  ⟨3, 9, 45, (169000 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (3 : ℚ) / 86, (10 : ℚ) / 189], (60569 : ℚ) / 242, ⟨500, 18, (69 : ℚ) / 121⟩⟩,
  ⟨3, 9, 45, (169000 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (3 : ℚ) / 86, (19 : ℚ) / 134], (21949 : ℚ) / 90, ⟨487, 18, (34 : ℚ) / 45⟩⟩,
  ⟨3, 9, 63, (33800 : ℚ) / 371, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (19 : ℚ) / 251, (21 : ℚ) / 208], (22621 : ℚ) / 93, ⟨486, 18, (44 : ℚ) / 93⟩⟩,
  ⟨3, 9, 63, (33800 : ℚ) / 371, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (8 : ℚ) / 167, (26 : ℚ) / 407, (4 : ℚ) / 45], (74607 : ℚ) / 310, ⟨481, 18, (52 : ℚ) / 155⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (14 : ℚ) / 447, (18 : ℚ) / 431, (24 : ℚ) / 431, (4 : ℚ) / 45], (29293 : ℚ) / 122, ⟨480, 18, (13 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (4 : ℚ) / 187, (16 : ℚ) / 561, (17 : ℚ) / 447, (10 : ℚ) / 189, (4 : ℚ) / 45], (31409 : ℚ) / 132, ⟨475, 18, (59 : ℚ) / 66⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (11 : ℚ) / 741, (23 : ℚ) / 1162, (9 : ℚ) / 341, (12 : ℚ) / 341, (10 : ℚ) / 189, (4 : ℚ) / 45], (33923 : ℚ) / 144, ⟨471, 18, (11 : ℚ) / 72⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573, (3 : ℚ) / 86, (10 : ℚ) / 189, (4 : ℚ) / 45], (16069 : ℚ) / 69, ⟨465, 18, (53 : ℚ) / 69⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(2 : ℚ) / 2651, (7 : ℚ) / 928, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615, (7 : ℚ) / 292, (3 : ℚ) / 86, (10 : ℚ) / 189, (4 : ℚ) / 45], (32955 : ℚ) / 142, ⟨464, 18, (11 : ℚ) / 71⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (3 : ℚ) / 86], (30057 : ℚ) / 124, ⟨484, 18, (49 : ℚ) / 62⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (3 : ℚ) / 86], (62259 : ℚ) / 250, ⟨498, 18, (9 : ℚ) / 125⟩⟩,
  ⟨4, 8, 525, (35490000 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (18 : ℚ) / 205], (40707 : ℚ) / 166, ⟨490, 18, (37 : ℚ) / 83⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (8 : ℚ) / 167, (26 : ℚ) / 407], (8458 : ℚ) / 35, ⟨483, 18, (11 : ℚ) / 35⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (14 : ℚ) / 447, (18 : ℚ) / 431, (24 : ℚ) / 431], (12537 : ℚ) / 52, ⟨482, 18, (5 : ℚ) / 26⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (4 : ℚ) / 187, (16 : ℚ) / 561, (17 : ℚ) / 447, (10 : ℚ) / 189], (27425 : ℚ) / 114, ⟨481, 18, (8 : ℚ) / 57⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (11 : ℚ) / 741, (23 : ℚ) / 1162, (9 : ℚ) / 341, (12 : ℚ) / 341, (10 : ℚ) / 189], (30417 : ℚ) / 127, ⟨479, 18, (1 : ℚ) / 127⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573, (3 : ℚ) / 86, (10 : ℚ) / 189], (26669 : ℚ) / 112, ⟨476, 18, (13 : ℚ) / 56⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(2 : ℚ) / 2651, (7 : ℚ) / 928, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615, (7 : ℚ) / 292, (3 : ℚ) / 86, (10 : ℚ) / 189], (65437 : ℚ) / 276, ⟨474, 18, (25 : ℚ) / 138⟩⟩,
  ⟨5, 7, 1875, (507000 : ℚ) / 59, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292], (13261 : ℚ) / 55, ⟨482, 18, (12 : ℚ) / 55⟩⟩,
  ⟨5, 7, 3125, (845000 : ℚ) / 59, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292], (34709 : ℚ) / 142, ⟨488, 18, (61 : ℚ) / 71⟩⟩,
  ⟨5, 7, 4375, (1183000 : ℚ) / 59, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530, (58 : ℚ) / 985], (33227 : ℚ) / 138, ⟨481, 18, (38 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6125, (1656200 : ℚ) / 59, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (13 : ℚ) / 400, (13 : ℚ) / 300], (17333 : ℚ) / 72, ⟨481, 18, (17 : ℚ) / 36⟩⟩,
  ⟨5, 7, 6561, (8870472 : ℚ) / 295, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (4 : ℚ) / 187, (16 : ℚ) / 561, (17 : ℚ) / 447], (32049 : ℚ) / 134, ⟨478, 18, (23 : ℚ) / 67⟩⟩,
  ⟨5, 7, 8019, (10841688 : ℚ) / 295, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (11 : ℚ) / 741, (23 : ℚ) / 1162, (9 : ℚ) / 341, (12 : ℚ) / 341], (51907 : ℚ) / 218, ⟨476, 18, (23 : ℚ) / 109⟩⟩,
  ⟨5, 7, 11979, (16195608 : ℚ) / 295, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573, (3 : ℚ) / 86], (21660 : ℚ) / 91, ⟨476, 18, (4 : ℚ) / 91⟩⟩,
  ⟨5, 7, 14157, (19140264 : ℚ) / 295, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(2 : ℚ) / 2651, (7 : ℚ) / 928, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615, (7 : ℚ) / 292, (3 : ℚ) / 86], (22162 : ℚ) / 93, ⟨476, 18, (56 : ℚ) / 93⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530], (26755 : ℚ) / 114, ⟨469, 18, (22 : ℚ) / 57⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (9 : ℚ) / 530], (5922 : ℚ) / 25, ⟨473, 18, (19 : ℚ) / 25⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579, (12 : ℚ) / 293], (50279 : ℚ) / 212, ⟨474, 18, (35 : ℚ) / 106⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (45 : ℚ) / 1979, (60 : ℚ) / 1979], (16921 : ℚ) / 72, ⟨470, 18, (1 : ℚ) / 36⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (29 : ℚ) / 1944, (11 : ℚ) / 553, (10 : ℚ) / 377], (12436 : ℚ) / 53, ⟨469, 18, (15 : ℚ) / 53⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573], (15188 : ℚ) / 65, ⟨467, 18, (21 : ℚ) / 65⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(2 : ℚ) / 2651, (7 : ℚ) / 928, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615, (7 : ℚ) / 292], (19651 : ℚ) / 84, ⟨467, 18, (37 : ℚ) / 42⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579], (29229 : ℚ) / 130, ⟨449, 18, (44 : ℚ) / 65⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (7 : ℚ) / 579], (6991 : ℚ) / 30, ⟨466, 18, (1 : ℚ) / 15⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583, (5 : ℚ) / 172], (29481 : ℚ) / 130, ⟨453, 18, (36 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 562, (6 : ℚ) / 281], (37039 : ℚ) / 160, ⟨462, 18, (79 : ℚ) / 80⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54], (16607 : ℚ) / 72, ⟨461, 18, (11 : ℚ) / 36⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(2 : ℚ) / 2651, (7 : ℚ) / 928, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615], (10117 : ℚ) / 44, ⟨459, 18, (19 : ℚ) / 22⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583], (10505 : ℚ) / 48, ⟨437, 18, (17 : ℚ) / 24⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641], [(2 : ℚ) / 2651, (3 : ℚ) / 622, (2 : ℚ) / 311, (5 : ℚ) / 583], (16715 : ℚ) / 76, ⟨439, 18, (33 : ℚ) / 38⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (17 : ℚ) / 834], (16901 : ℚ) / 76, ⟨444, 18, (29 : ℚ) / 38⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (7 : ℚ) / 632, (7 : ℚ) / 474], (30673 : ℚ) / 138, ⟨444, 18, (37 : ℚ) / 69⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(2 : ℚ) / 2651, (5 : ℚ) / 644, (5 : ℚ) / 483, (7 : ℚ) / 507], (27635 : ℚ) / 124, ⟨445, 18, (45 : ℚ) / 62⟩⟩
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

def cells_13_B_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 27, (70200 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181, (14 : ℚ) / 277], (7656 : ℚ) / 31, ⟨493, 18, (29 : ℚ) / 31⟩⟩,
  ⟨3, 9, 45, (117000 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181, (14 : ℚ) / 277], (16519 : ℚ) / 66, ⟨500, 18, (19 : ℚ) / 33⟩⟩,
  ⟨3, 9, 45, (117000 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181, (25 : ℚ) / 186], (38541 : ℚ) / 158, ⟨487, 18, (68 : ℚ) / 79⟩⟩,
  ⟨3, 9, 63, (23400 : ℚ) / 413, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (14 : ℚ) / 195, (9 : ℚ) / 94], (49633 : ℚ) / 204, ⟨486, 18, (61 : ℚ) / 102⟩⟩,
  ⟨3, 9, 63, (23400 : ℚ) / 413, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (46 : ℚ) / 1011, (91 : ℚ) / 1500, (14 : ℚ) / 167], (29361 : ℚ) / 122, ⟨481, 18, (20 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 169, (20 : ℚ) / 507, (80 : ℚ) / 1521, (14 : ℚ) / 167], (29273 : ℚ) / 122, ⟨479, 18, (54 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (9 : ℚ) / 452, (3 : ℚ) / 113, (4 : ℚ) / 113, (14 : ℚ) / 277, (14 : ℚ) / 167], (4988 : ℚ) / 21, ⟨475, 18, (1 : ℚ) / 21⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983, (6 : ℚ) / 181, (14 : ℚ) / 277, (14 : ℚ) / 167], (80175949 : ℚ) / 340992, ⟨470, 20, (42829 : ℚ) / 170496⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265, (6 : ℚ) / 181, (14 : ℚ) / 277, (14 : ℚ) / 167], (90339 : ℚ) / 388, ⟨465, 18, (129 : ℚ) / 194⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025, (1918225 : ℚ) / 8116801], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (9 : ℚ) / 401, (6 : ℚ) / 181, (14 : ℚ) / 277, (14 : ℚ) / 167], (33921 : ℚ) / 146, ⟨464, 18, (49 : ℚ) / 73⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 37639, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181], (16249 : ℚ) / 67, ⟨485, 18, (3 : ℚ) / 67⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 37639, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181], (12209 : ℚ) / 49, ⟨498, 18, (16 : ℚ) / 49⟩⟩,
  ⟨4, 8, 525, (5070000 : ℚ) / 5377, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (19 : ℚ) / 227], (23061 : ℚ) / 94, ⟨490, 18, (31 : ℚ) / 47⟩⟩,
  ⟨4, 8, 441, (4258800 : ℚ) / 5377, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (46 : ℚ) / 1011, (91 : ℚ) / 1500], (19819 : ℚ) / 82, ⟨483, 18, (16 : ℚ) / 41⟩⟩,
  ⟨4, 8, 567, (5475600 : ℚ) / 5377, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 169, (20 : ℚ) / 507, (80 : ℚ) / 1521], (9157 : ℚ) / 38, ⟨481, 18, (18 : ℚ) / 19⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 37639, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (9 : ℚ) / 452, (3 : ℚ) / 113, (4 : ℚ) / 113, (14 : ℚ) / 277], (29303 : ℚ) / 122, ⟨480, 18, (23 : ℚ) / 61⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 37639, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983, (6 : ℚ) / 181, (14 : ℚ) / 277], (7651 : ℚ) / 32, ⟨478, 18, (3 : ℚ) / 16⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 37639, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265, (6 : ℚ) / 181, (14 : ℚ) / 277], (15715 : ℚ) / 66, ⟨476, 18, (7 : ℚ) / 33⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 37639, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (9 : ℚ) / 401, (6 : ℚ) / 181, (14 : ℚ) / 277], (34659 : ℚ) / 146, ⟨474, 18, (57 : ℚ) / 73⟩⟩,
  ⟨5, 7, 1875, (7921875 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401], (20568 : ℚ) / 85, ⟨483, 18, (81 : ℚ) / 85⟩⟩,
  ⟨5, 7, 3125, (13203125 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401], (15699 : ℚ) / 64, ⟨490, 18, (19 : ℚ) / 32⟩⟩,
  ⟨5, 7, 4375, (18484375 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (60 : ℚ) / 1079], (25125 : ℚ) / 104, ⟨483, 18, (9 : ℚ) / 52⟩⟩,
  ⟨5, 7, 6125, (25878125 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (6 : ℚ) / 197, (8 : ℚ) / 197], (41041 : ℚ) / 170, ⟨482, 18, (71 : ℚ) / 85⟩⟩,
  ⟨5, 7, 6561, (27720225 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (9 : ℚ) / 452, (3 : ℚ) / 113, (4 : ℚ) / 113], (22519 : ℚ) / 94, ⟨479, 18, (6 : ℚ) / 47⟩⟩,
  ⟨5, 7, 8019, (33880275 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983, (6 : ℚ) / 181], (19316 : ℚ) / 81, ⟨476, 18, (76 : ℚ) / 81⟩⟩,
  ⟨5, 7, 11979, (50611275 : ℚ) / 1178, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265, (6 : ℚ) / 181], (3343 : ℚ) / 14, ⟨477, 18, (4 : ℚ) / 7⟩⟩,
  ⟨5, 7, 14157, (59813325 : ℚ) / 1178, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (9 : ℚ) / 401, (6 : ℚ) / 181], (48593 : ℚ) / 203, ⟨478, 18, (152 : ℚ) / 203⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323], (12073 : ℚ) / 51, ⟨473, 18, (23 : ℚ) / 51⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323], (19113 : ℚ) / 80, ⟨477, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (11 : ℚ) / 290], (27735 : ℚ) / 116, ⟨478, 18, (11 : ℚ) / 58⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (11 : ℚ) / 527, (29 : ℚ) / 1042], (63913 : ℚ) / 270, ⟨473, 18, (58 : ℚ) / 135⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983], (20795 : ℚ) / 88, ⟨472, 18, (27 : ℚ) / 44⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265], (88147 : ℚ) / 374, ⟨471, 18, (70 : ℚ) / 187⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (9 : ℚ) / 401], (31661 : ℚ) / 134, ⟨472, 18, (37 : ℚ) / 67⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (31904 : ℚ) / 141, ⟨452, 18, (76 : ℚ) / 141⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (65181 : ℚ) / 278, ⟨468, 18, (129 : ℚ) / 139⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (10 : ℚ) / 381], (23715 : ℚ) / 104, ⟨456, 18, (3 : ℚ) / 52⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 343, (20 : ℚ) / 1029], (34449 : ℚ) / 148, ⟨465, 18, (39 : ℚ) / 74⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (5 : ℚ) / 521, (7 : ℚ) / 547, (5 : ℚ) / 293], (14867 : ℚ) / 64, ⟨464, 18, (19 : ℚ) / 32⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321], (20170 : ℚ) / 87, ⟨463, 18, (59 : ℚ) / 87⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (30283 : ℚ) / 138, ⟨438, 18, (61 : ℚ) / 69⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (29991 : ℚ) / 136, ⟨441, 18, (3 : ℚ) / 68⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (36 : ℚ) / 1943], (18067 : ℚ) / 81, ⟨446, 18, (8 : ℚ) / 81⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (3 : ℚ) / 292, (1 : ℚ) / 73], (31261 : ℚ) / 140, ⟨446, 18, (41 : ℚ) / 70⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846], (10532 : ℚ) / 47, ⟨448, 18, (8 : ℚ) / 47⟩⟩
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

def prevCells_13_B_baseLcm_i3_s3 : List CellRow := [
  ⟨3, 9, 27, (70200 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (3 : ℚ) / 136, (1 : ℚ) / 34, (2 : ℚ) / 51], (35929 : ℚ) / 144, ⟨499, 18, (1 : ℚ) / 72⟩⟩,
  ⟨3, 9, 45, (117000 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (3 : ℚ) / 136, (1 : ℚ) / 34, (2 : ℚ) / 51], (27811 : ℚ) / 110, ⟨505, 18, (36 : ℚ) / 55⟩⟩,
  ⟨3, 9, 45, (117000 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181, (11 : ℚ) / 107], (13512 : ℚ) / 55, ⟨491, 18, (19 : ℚ) / 55⟩⟩,
  ⟨3, 9, 63, (23400 : ℚ) / 413, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (19 : ℚ) / 326, (38 : ℚ) / 489], (22141 : ℚ) / 90, ⟨492, 18, (1 : ℚ) / 45⟩⟩,
  ⟨3, 9, 63, (23400 : ℚ) / 413, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (19 : ℚ) / 493, (63 : ℚ) / 1226, (42 : ℚ) / 613], (41991 : ℚ) / 172, ⟨488, 18, (23 : ℚ) / 86⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675, (13 : ℚ) / 192], (21714 : ℚ) / 89, ⟨487, 18, (85 : ℚ) / 89⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491, (13 : ℚ) / 192], (21289 : ℚ) / 88, ⟨483, 18, (37 : ℚ) / 44⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318, (13 : ℚ) / 192], (46477 : ℚ) / 194, ⟨479, 18, (14 : ℚ) / 97⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (7 : ℚ) / 739, (6 : ℚ) / 475, (8 : ℚ) / 475, (17 : ℚ) / 757, (33 : ℚ) / 1102, (22 : ℚ) / 551, (13 : ℚ) / 192], (38067 : ℚ) / 160, ⟨475, 18, (67 : ℚ) / 80⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049, (463761 : ℚ) / 2265025], [(2 : ℚ) / 2673, (11 : ℚ) / 1572, (11 : ℚ) / 1179, (13 : ℚ) / 1045, (52 : ℚ) / 3135, (37 : ℚ) / 1673, (91 : ℚ) / 3086, (182 : ℚ) / 4629, (13 : ℚ) / 192], (34975 : ℚ) / 148, ⟨472, 18, (47 : ℚ) / 74⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 37639, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181], (16249 : ℚ) / 67, ⟨485, 18, (3 : ℚ) / 67⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 37639, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181], (12209 : ℚ) / 49, ⟨498, 18, (16 : ℚ) / 49⟩⟩,
  ⟨4, 8, 525, (5070000 : ℚ) / 5377, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (20 : ℚ) / 293], (36505 : ℚ) / 148, ⟨493, 18, (23 : ℚ) / 74⟩⟩,
  ⟨4, 8, 441, (4258800 : ℚ) / 5377, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (11 : ℚ) / 283, (17 : ℚ) / 328], (31199 : ℚ) / 128, ⟨487, 18, (31 : ℚ) / 64⟩⟩,
  ⟨4, 8, 567, (5475600 : ℚ) / 5377, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (12181 : ℚ) / 50, ⟨487, 18, (6 : ℚ) / 25⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 37639, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (14835 : ℚ) / 61, ⟨486, 18, (24 : ℚ) / 61⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 37639, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318], (14287 : ℚ) / 59, ⟨484, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 37639, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (7 : ℚ) / 739, (6 : ℚ) / 475, (8 : ℚ) / 475, (17 : ℚ) / 757, (33 : ℚ) / 1102, (22 : ℚ) / 551], (13541 : ℚ) / 56, ⟨483, 18, (17 : ℚ) / 28⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 37639, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (11 : ℚ) / 1572, (11 : ℚ) / 1179, (13 : ℚ) / 1045, (52 : ℚ) / 3135, (37 : ℚ) / 1673, (91 : ℚ) / 3086, (182 : ℚ) / 4629], (15119 : ℚ) / 63, ⟨479, 18, (61 : ℚ) / 63⟩⟩,
  ⟨5, 7, 1875, (7921875 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401], (20568 : ℚ) / 85, ⟨483, 18, (81 : ℚ) / 85⟩⟩,
  ⟨5, 7, 3125, (13203125 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401], (15699 : ℚ) / 64, ⟨490, 18, (19 : ℚ) / 32⟩⟩,
  ⟨5, 7, 4375, (18484375 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (60 : ℚ) / 1079], (25125 : ℚ) / 104, ⟨483, 18, (9 : ℚ) / 52⟩⟩,
  ⟨5, 7, 6125, (25878125 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (6 : ℚ) / 197, (8 : ℚ) / 197], (41041 : ℚ) / 170, ⟨482, 18, (71 : ℚ) / 85⟩⟩,
  ⟨5, 7, 6561, (27720225 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (9 : ℚ) / 452, (3 : ℚ) / 113, (4 : ℚ) / 113], (22519 : ℚ) / 94, ⟨479, 18, (6 : ℚ) / 47⟩⟩,
  ⟨5, 7, 8019, (33880275 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983, (6 : ℚ) / 181], (19316 : ℚ) / 81, ⟨476, 18, (76 : ℚ) / 81⟩⟩,
  ⟨5, 7, 11979, (50611275 : ℚ) / 1178, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (8 : ℚ) / 823, (13 : ℚ) / 1003, (22 : ℚ) / 1273, (38 : ℚ) / 1649, (6 : ℚ) / 181], (22045 : ℚ) / 92, ⟨479, 18, (11 : ℚ) / 46⟩⟩,
  ⟨5, 7, 14157, (59813325 : ℚ) / 1178, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (9 : ℚ) / 401, (6 : ℚ) / 181], (48593 : ℚ) / 203, ⟨478, 18, (152 : ℚ) / 203⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323], (12073 : ℚ) / 51, ⟨473, 18, (23 : ℚ) / 51⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323], (19113 : ℚ) / 80, ⟨477, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (11 : ℚ) / 290], (27735 : ℚ) / 116, ⟨478, 18, (11 : ℚ) / 58⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (11 : ℚ) / 527, (29 : ℚ) / 1042], (63913 : ℚ) / 270, ⟨473, 18, (58 : ℚ) / 135⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983], (20795 : ℚ) / 88, ⟨472, 18, (27 : ℚ) / 44⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (8 : ℚ) / 823, (13 : ℚ) / 1003, (22 : ℚ) / 1273, (38 : ℚ) / 1649], (16793 : ℚ) / 71, ⟨473, 18, (3 : ℚ) / 71⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (9 : ℚ) / 401], (31661 : ℚ) / 134, ⟨472, 18, (37 : ℚ) / 67⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (31904 : ℚ) / 141, ⟨452, 18, (76 : ℚ) / 141⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (65181 : ℚ) / 278, ⟨468, 18, (129 : ℚ) / 139⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (10 : ℚ) / 381], (23715 : ℚ) / 104, ⟨456, 18, (3 : ℚ) / 52⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 343, (20 : ℚ) / 1029], (34449 : ℚ) / 148, ⟨465, 18, (39 : ℚ) / 74⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (8 : ℚ) / 811, (32 : ℚ) / 2433, (43 : ℚ) / 2452], (79239 : ℚ) / 340, ⟨466, 18, (19 : ℚ) / 170⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321], (20170 : ℚ) / 87, ⟨463, 18, (59 : ℚ) / 87⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (30283 : ℚ) / 138, ⟨438, 18, (61 : ℚ) / 69⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (29991 : ℚ) / 136, ⟨441, 18, (3 : ℚ) / 68⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (36 : ℚ) / 1943], (18067 : ℚ) / 81, ⟨446, 18, (8 : ℚ) / 81⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (12 : ℚ) / 1117, (5 : ℚ) / 349], (50177 : ℚ) / 224, ⟨448, 18, (1 : ℚ) / 112⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846], (10532 : ℚ) / 47, ⟨448, 18, (8 : ℚ) / 47⟩⟩
]

theorem prevCells_13_B_baseLcm_i3_s3_ok_p1 :
    (prevCells_13_B_baseLcm_i3_s3.take 22).all (checkCellRow 13 ((27811 : ℚ) / 110)) = true := by
  decide +kernel

theorem prevCells_13_B_baseLcm_i3_s3_ok_p2 :
    (prevCells_13_B_baseLcm_i3_s3.drop 22).all (checkCellRow 13 ((27811 : ℚ) / 110)) = true := by
  decide +kernel

theorem prevCells_13_B_baseLcm_i3_s3_ok :
    prevCells_13_B_baseLcm_i3_s3.all (checkCellRow 13 ((27811 : ℚ) / 110)) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_B_baseLcm_i3_s3 (checkCellRow 13 ((27811 : ℚ) / 110)) prevCells_13_B_baseLcm_i3_s3_ok_p1 prevCells_13_B_baseLcm_i3_s3_ok_p2

def lam_13_B_baseLcm_i3_s3 : List (ℕ × ℚ) := [(3, (58687383071883857879 : ℚ)), (4, (16724607517802048423 : ℚ)), (5, (4620057325359681885 : ℚ)), (6, (1045068872272898731 : ℚ)), (7, (388477325624201667 : ℚ)), (8, (58990075141561815 : ℚ))]

theorem lam_13_B_baseLcm_i3_s3_ok_p1_p1 :
    ((prevCells_13_B_baseLcm_i3_s3.take 22).take 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s3_ok_p1_p2 :
    ((prevCells_13_B_baseLcm_i3_s3.take 22).drop 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s3_ok_p1 :
    (prevCells_13_B_baseLcm_i3_s3.take 22).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_B_baseLcm_i3_s3.take 22) (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) lam_13_B_baseLcm_i3_s3_ok_p1_p1 lam_13_B_baseLcm_i3_s3_ok_p1_p2

theorem lam_13_B_baseLcm_i3_s3_ok_p2_p1 :
    ((prevCells_13_B_baseLcm_i3_s3.drop 22).take 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s3_ok_p2_p2 :
    ((prevCells_13_B_baseLcm_i3_s3.drop 22).drop 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s3_ok_p2 :
    (prevCells_13_B_baseLcm_i3_s3.drop 22).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_B_baseLcm_i3_s3.drop 22) (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) lam_13_B_baseLcm_i3_s3_ok_p2_p1 lam_13_B_baseLcm_i3_s3_ok_p2_p2

theorem lam_13_B_baseLcm_i3_s3_ok :
    prevCells_13_B_baseLcm_i3_s3.all (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_B_baseLcm_i3_s3 (checkCellLambdaRow lam_13_B_baseLcm_i3_s3) lam_13_B_baseLcm_i3_s3_ok_p1 lam_13_B_baseLcm_i3_s3_ok_p2

def dmaxW_13_B_baseLcm_i3_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 401, 2, (431649 : ℚ) / 63123025, (1 : ℚ), ⟨471, 18, (107 : ℚ) / 168⟩⟩
]

theorem dmaxW_13_B_baseLcm_i3_s3_ok :
    dmaxW_13_B_baseLcm_i3_s3.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_B_baseLcm lam_13_B_baseLcm_i3_s3) = true := by
  decide +kernel

def B_prior_13_B_baseLcm_i3_s3 : ℚ := (27811 : ℚ) / 110

def pdW_13_B_baseLcm_i3_s3 : List PddWitness := [
  ⟨2, 7, 401, (5 : ℚ) / 2, ⟨504, 18, (26 : ℚ) / 31⟩, 253, 1, 17, 100⟩,
  ⟨2, 8, 401, (2 : ℚ), ⟨496, 18, (74 : ℚ) / 297⟩, 253, 1, 17, 100⟩,
  ⟨2, 9, 401, (2 : ℚ), ⟨490, 18, (29 : ℚ) / 44⟩, 253, 1, 17, 100⟩,
  ⟨2, 10, 401, (3 : ℚ), ⟨489, 18, (41 : ℚ) / 53⟩, 253, 1, 17, 100⟩,
  ⟨9, 2, 160, (58 : ℚ), ⟨498, 18, (13 : ℚ) / 19⟩, 253, 1, 17, 100⟩,
  ⟨9, 3, 160, (387 : ℚ), ⟨491, 18, (41 : ℚ) / 43⟩, 253, 1, 17, 100⟩,
  ⟨9, 4, 160, (1345 : ℚ), ⟨487, 18, (10 : ℚ) / 39⟩, 253, 1, 17, 100⟩,
  ⟨10, 2, 105, (59 : ℚ), ⟨498, 18, (41 : ℚ) / 64⟩, 253, 1, 17, 100⟩,
  ⟨10, 3, 105, (398 : ℚ), ⟨491, 18, (41 : ℚ) / 43⟩, 253, 1, 17, 100⟩,
  ⟨11, 2, 39, (51 : ℚ), ⟨499, 18, (1 : ℚ) / 18⟩, 253, 1, 17, 100⟩
]

theorem pdW_13_B_baseLcm_i3_s3_ok :
    pdW_13_B_baseLcm_i3_s3.all (checkPddWitnessRowQ 128 13 B_prior_13_B_baseLcm_i3_s3 StagedCellsLow.sharpM_13 lam_13_B_baseLcm_i3_s3 NQ_13_B_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_B_baseLcm_i4 : List CellRow := [
  ⟨3, 9, 27, (121680 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (8 : ℚ) / 267, (32 : ℚ) / 801], (29955 : ℚ) / 122, ⟨491, 18, (4 : ℚ) / 61⟩⟩,
  ⟨3, 9, 45, (202800 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (8 : ℚ) / 267, (32 : ℚ) / 801], (18664 : ℚ) / 75, ⟨497, 18, (53 : ℚ) / 75⟩⟩,
  ⟨3, 9, 45, (202800 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (11 : ℚ) / 353, (21 : ℚ) / 202], (13331 : ℚ) / 55, ⟨484, 18, (42 : ℚ) / 55⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (15 : ℚ) / 259, (19 : ℚ) / 246], (12851 : ℚ) / 53, ⟨484, 18, (50 : ℚ) / 53⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (10 : ℚ) / 263, (18 : ℚ) / 355, (19 : ℚ) / 281], (20675 : ℚ) / 86, ⟨480, 18, (35 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675, (3 : ℚ) / 46], (39835 : ℚ) / 166, ⟨479, 18, (78 : ℚ) / 83⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491, (3 : ℚ) / 46], (8798 : ℚ) / 37, ⟨475, 18, (21 : ℚ) / 37⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318, (3 : ℚ) / 46], (15073 : ℚ) / 64, ⟨471, 18, (1 : ℚ) / 32⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 12031, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 937, (12 : ℚ) / 937, (9 : ℚ) / 527, (11 : ℚ) / 483, (14 : ℚ) / 461, (23 : ℚ) / 568, (3 : ℚ) / 46], (17857 : ℚ) / 76, ⟨469, 18, (35 : ℚ) / 38⟩⟩,
  ⟨3, 9, 81, (365040 : ℚ) / 12031, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (8 : ℚ) / 267, (32 : ℚ) / 801, (3 : ℚ) / 46], (30057 : ℚ) / 130, ⟨462, 18, (27 : ℚ) / 65⟩⟩,
  ⟨4, 8, 135, (570375 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (11 : ℚ) / 353], (35417 : ℚ) / 148, ⟨478, 18, (45 : ℚ) / 74⟩⟩,
  ⟨4, 8, 375, (1584375 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (11 : ℚ) / 353], (58043 : ℚ) / 236, ⟨491, 18, (105 : ℚ) / 118⟩⟩,
  ⟨4, 8, 525, (2218125 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330, (10 : ℚ) / 143], (21859 : ℚ) / 90, ⟨485, 18, (34 : ℚ) / 45⟩⟩,
  ⟨4, 8, 441, (1863225 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (5 : ℚ) / 128, (5 : ℚ) / 96], (13183 : ℚ) / 55, ⟨479, 18, (21 : ℚ) / 55⟩⟩,
  ⟨4, 8, 567, (2395575 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (29203 : ℚ) / 122, ⟨478, 18, (45 : ℚ) / 61⟩⟩,
  ⟨4, 8, 729, (3080025 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (11702 : ℚ) / 49, ⟨477, 18, (31 : ℚ) / 49⟩⟩,
  ⟨4, 8, 891, (3764475 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (3 : ℚ) / 232, (1 : ℚ) / 58, (2 : ℚ) / 87, (8 : ℚ) / 261, (13 : ℚ) / 318], (20931 : ℚ) / 88, ⟨475, 18, (31 : ℚ) / 44⟩⟩,
  ⟨4, 8, 1089, (4601025 : ℚ) / 5648, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 937, (12 : ℚ) / 937, (9 : ℚ) / 527, (11 : ℚ) / 483, (14 : ℚ) / 461, (23 : ℚ) / 568], (28155 : ℚ) / 118, ⟨477, 18, (12 : ℚ) / 59⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 5648, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (8 : ℚ) / 267, (32 : ℚ) / 801], (10793 : ℚ) / 46, ⟨469, 18, (6 : ℚ) / 23⟩⟩,
  ⟨5, 7, 1875, (10562500 : ℚ) / 3771, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330], (31463 : ℚ) / 132, ⟨476, 18, (47 : ℚ) / 66⟩⟩,
  ⟨5, 7, 3125, (52812500 : ℚ) / 11313, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (7 : ℚ) / 330], (8217 : ℚ) / 34, ⟨483, 18, (6 : ℚ) / 17⟩⟩,
  ⟨5, 7, 4375, (73937500 : ℚ) / 11313, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409, (11 : ℚ) / 210], (19515 : ℚ) / 82, ⟨475, 18, (40 : ℚ) / 41⟩⟩,
  ⟨5, 7, 6125, (103512500 : ℚ) / 11313, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (5 : ℚ) / 173, (19 : ℚ) / 493], (23309 : ℚ) / 98, ⟨475, 18, (34 : ℚ) / 49⟩⟩,
  ⟨5, 7, 6561, (4106700 : ℚ) / 419, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207], (9443 : ℚ) / 40, ⟨472, 18, (3 : ℚ) / 20⟩⟩,
  ⟨5, 7, 8019, (5019300 : ℚ) / 419, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986], (21167 : ℚ) / 90, ⟨470, 18, (17 : ℚ) / 45⟩⟩,
  ⟨5, 7, 11979, (22493900 : ℚ) / 1257, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (7 : ℚ) / 718, (10 : ℚ) / 769, (40 : ℚ) / 2307, (43 : ℚ) / 1860, (11 : ℚ) / 353], (49829 : ℚ) / 210, ⟨474, 18, (59 : ℚ) / 105⟩⟩,
  ⟨5, 7, 14157, (26583700 : ℚ) / 1257, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353], (15264 : ℚ) / 65, ⟨469, 18, (43 : ℚ) / 65⟩⟩,
  ⟨6, 6, 21875, (16250000 : ℚ) / 249, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409], (20806 : ℚ) / 89, ⟨467, 18, (49 : ℚ) / 89⟩⟩,
  ⟨6, 6, 30625, (22750000 : ℚ) / 249, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (37 : ℚ) / 2409], (12506 : ℚ) / 53, ⟨471, 18, (49 : ℚ) / 53⟩⟩,
  ⟨6, 6, 77175, (19110000 : ℚ) / 83, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601, (7 : ℚ) / 193], (31647 : ℚ) / 134, ⟨472, 18, (23 : ℚ) / 67⟩⟩,
  ⟨6, 6, 77175, (19110000 : ℚ) / 83, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (5 : ℚ) / 248, (5 : ℚ) / 186], (10522 : ℚ) / 45, ⟨467, 18, (29 : ℚ) / 45⟩⟩,
  ⟨6, 6, 101871, (25225200 : ℚ) / 83, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (13784 : ℚ) / 59, ⟨467, 18, (15 : ℚ) / 59⟩⟩,
  ⟨6, 6, 131769, (228399600 : ℚ) / 581, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (7 : ℚ) / 718, (10 : ℚ) / 769, (40 : ℚ) / 2307, (43 : ℚ) / 1860], (34753 : ℚ) / 148, ⟨469, 18, (47 : ℚ) / 74⟩⟩,
  ⟨6, 6, 155727, (269926800 : ℚ) / 581, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667], (11386 : ℚ) / 49, ⟨464, 18, (36 : ℚ) / 49⟩⟩,
  ⟨7, 5, 214375, (7245875000 : ℚ) / 5673, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601], (65693 : ℚ) / 291, ⟨451, 18, (145 : ℚ) / 291⟩⟩,
  ⟨7, 5, 756315, (8521149000 : ℚ) / 1891, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 458, (2 : ℚ) / 229, (7 : ℚ) / 601], (25032 : ℚ) / 107, ⟨467, 18, (95 : ℚ) / 107⟩⟩,
  ⟨7, 5, 694575, (7825545000 : ℚ) / 1891, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 433, (4 : ℚ) / 433, (11 : ℚ) / 426], (32303 : ℚ) / 142, ⟨454, 18, (69 : ℚ) / 71⟩⟩,
  ⟨7, 5, 2066715, (23284989000 : ℚ) / 1891, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 1070, (2 : ℚ) / 139, (8 : ℚ) / 417], (58091 : ℚ) / 250, ⟨464, 18, (91 : ℚ) / 125⟩⟩,
  ⟨7, 5, 2657205, (29937843000 : ℚ) / 1891, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (9 : ℚ) / 881, (12 : ℚ) / 881, (16 : ℚ) / 881], (10972 : ℚ) / 47, ⟨466, 18, (42 : ℚ) / 47⟩⟩,
  ⟨7, 5, 2657205, (29937843000 : ℚ) / 1891, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 431, (4 : ℚ) / 431, (5 : ℚ) / 404, (5 : ℚ) / 303], (48785 : ℚ) / 212, ⟨460, 18, (25 : ℚ) / 106⟩⟩,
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
  ⟨(13 : ℚ) / 8, (33 : ℚ) / 16, cells_13_B_baseLcm_i1⟩,
  ⟨(33 : ℚ) / 16, (43 : ℚ) / 16, cells_13_B_baseLcm_i2⟩,
  ⟨(43 : ℚ) / 16, (65 : ℚ) / 16, cells_13_B_baseLcm_i3⟩,
  ⟨(65 : ℚ) / 16, (13 : ℚ) / 2, cells_13_B_baseLcm_i4⟩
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
(`D = 360360`, `B_scen = 250.2879`, `B_target = 250.3038`,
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
    251 1 69 100 modulus_13_B_baseLcm_p_gt_14 primes_13_B_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `B/baseLcm/B191`
(`D = 360360`, `B_scen = 250.2879`, `B_target = 250.3038`,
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
    251 1 69 100 modulus_13_B_baseLcm_B191 primes_13_B_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_B_baseLcm

/-! ### `n = 14` (`k = 15`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 323.4946`, `B_target = 333.0935`, `1` intervals) -/

section Track_14_P_baseLcm

def B_scen_14_P_baseLcm : ℚ := (30085 : ℚ) / 93
def B_target_14_P_baseLcm : ℚ := (666187 : ℚ) / 2000
theorem B_scen_le_target_14_P_baseLcm : B_scen_14_P_baseLcm ≤ B_target_14_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_15` (`65` primes, `[17..359]`). -/
def primes_14_P_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359
]
def NQ_14_P_baseLcm_p_gt_15 : ℕ := 13297958814646255165333295800987301364400277626810529267221351248731060536284499852863306111963495129503556167536222215261791126996424581851
def modulus_14_P_baseLcm_p_gt_15 : ℕ := 4792052438445924511379506474843783919675284045597442326735886135992724974855482366977820990507165104867901500533353037491739050524431562315826360

theorem primes_14_P_baseLcm_p_gt_15_prod_eq : (primes_14_P_baseLcm_p_gt_15.prod : ℕ) = NQ_14_P_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_P_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 16 56 1000 modulus_14_P_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_p_gt_15 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 16 56 1000 modulus_14_P_baseLcm_p_gt_15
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
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 90 100 modulus_14_P_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_B211 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 90 100 modulus_14_P_baseLcm_B211
    primes_14_P_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_P_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (11 : ℚ) / 387, (23 : ℚ) / 495], (11837 : ℚ) / 37, ⟨639, 18, (31 : ℚ) / 37⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (11 : ℚ) / 387, (23 : ℚ) / 495], (30085 : ℚ) / 93, ⟨646, 18, (92 : ℚ) / 93⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (11 : ℚ) / 387, (23 : ℚ) / 495], (30085 : ℚ) / 93, ⟨646, 18, (92 : ℚ) / 93⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (2010724 : ℚ) / 14175225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (13 : ℚ) / 405, (11 : ℚ) / 257], (45897 : ℚ) / 142, ⟨646, 18, (31 : ℚ) / 71⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 596, (1 : ℚ) / 149, (4 : ℚ) / 447, (16 : ℚ) / 1341, (7 : ℚ) / 440, (14 : ℚ) / 635, (56 : ℚ) / 1905, (39 : ℚ) / 995], (45547 : ℚ) / 142, ⟨641, 18, (36 : ℚ) / 71⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 590, (2 : ℚ) / 295, (8 : ℚ) / 885, (24 : ℚ) / 1991, (30 : ℚ) / 1831, (13 : ℚ) / 595, (19 : ℚ) / 652, (19 : ℚ) / 489], (24995 : ℚ) / 78, ⟨640, 18, (35 : ℚ) / 39⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (4 : ℚ) / 775, (7 : ℚ) / 1017, (27 : ℚ) / 2942, (18 : ℚ) / 1471, (24 : ℚ) / 1471, (32 : ℚ) / 1471, (128 : ℚ) / 4413, (512 : ℚ) / 13239], (18889 : ℚ) / 59, ⟨640, 18, (18 : ℚ) / 59⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (4 : ℚ) / 775, (7 : ℚ) / 1017, (27 : ℚ) / 2942, (18 : ℚ) / 1471, (24 : ℚ) / 1471, (32 : ℚ) / 1471, (128 : ℚ) / 4413, (512 : ℚ) / 13239], (18889 : ℚ) / 59, ⟨640, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (11 : ℚ) / 387], (143544 : ℚ) / 461, ⟨622, 18, (346 : ℚ) / 461⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (11 : ℚ) / 387], (35675 : ℚ) / 112, ⟨637, 18, (3 : ℚ) / 56⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455, (17 : ℚ) / 227], (42253 : ℚ) / 134, ⟨630, 18, (43 : ℚ) / 67⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 596, (1 : ℚ) / 149, (4 : ℚ) / 447, (16 : ℚ) / 1341, (7 : ℚ) / 440, (19 : ℚ) / 489, (43 : ℚ) / 830], (16621 : ℚ) / 54, ⟨615, 18, (16 : ℚ) / 27⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 590, (2 : ℚ) / 295, (8 : ℚ) / 885, (24 : ℚ) / 1991, (16 : ℚ) / 625, (7 : ℚ) / 205, (23 : ℚ) / 495], (49131 : ℚ) / 160, ⟨614, 18, (11 : ℚ) / 80⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 569, (4 : ℚ) / 569, (16 : ℚ) / 1707, (8 : ℚ) / 463, (5 : ℚ) / 217, (20 : ℚ) / 651, (23 : ℚ) / 495], (16179 : ℚ) / 53, ⟨610, 18, (28 : ℚ) / 53⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263, (8 : ℚ) / 653, (23 : ℚ) / 1408, (23 : ℚ) / 1056, (23 : ℚ) / 792, (23 : ℚ) / 495], (5152 : ℚ) / 17, ⟨606, 18, (2 : ℚ) / 17⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (11 : ℚ) / 522, (11 : ℚ) / 387, (23 : ℚ) / 495], (9655 : ℚ) / 32, ⟨603, 18, (7 : ℚ) / 16⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (11 : ℚ) / 522, (11 : ℚ) / 387, (23 : ℚ) / 495], (35135 : ℚ) / 116, ⟨605, 18, (45 : ℚ) / 58⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (5 : ℚ) / 1044, (5 : ℚ) / 783, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (76 : ℚ) / 3765, (11 : ℚ) / 387, (23 : ℚ) / 495], (25677 : ℚ) / 86, ⟨597, 18, (6 : ℚ) / 43⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455], (24222 : ℚ) / 79, ⟨613, 18, (17 : ℚ) / 79⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (14 : ℚ) / 1273, (36 : ℚ) / 2455, (48 : ℚ) / 2455], (18611 : ℚ) / 60, ⟨620, 18, (11 : ℚ) / 30⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 596, (1 : ℚ) / 149, (4 : ℚ) / 447, (16 : ℚ) / 1341, (7 : ℚ) / 440, (11 : ℚ) / 249], (23615 : ℚ) / 78, ⟨605, 18, (20 : ℚ) / 39⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 590, (2 : ℚ) / 295, (8 : ℚ) / 885, (24 : ℚ) / 1991, (16 : ℚ) / 625, (7 : ℚ) / 205], (95843 : ℚ) / 316, ⟨606, 18, (95 : ℚ) / 158⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 569, (4 : ℚ) / 569, (16 : ℚ) / 1707, (8 : ℚ) / 463, (5 : ℚ) / 217, (20 : ℚ) / 651], (13317 : ℚ) / 44, ⟨605, 18, (7 : ℚ) / 22⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263, (8 : ℚ) / 653, (23 : ℚ) / 1408, (23 : ℚ) / 1056, (23 : ℚ) / 792], (13523 : ℚ) / 45, ⟨601, 18, (1 : ℚ) / 45⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (11 : ℚ) / 522, (11 : ℚ) / 387], (12266 : ℚ) / 41, ⟨598, 18, (14 : ℚ) / 41⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (11 : ℚ) / 522, (11 : ℚ) / 387], (58486 : ℚ) / 195, ⟨599, 18, (167 : ℚ) / 195⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (88804 : ℚ) / 931225], [(1 : ℚ) / 1807, (5 : ℚ) / 1044, (5 : ℚ) / 783, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (76 : ℚ) / 3765, (11 : ℚ) / 387], (20181 : ℚ) / 68, ⟨593, 18, (19 : ℚ) / 34⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 596, (1 : ℚ) / 149, (4 : ℚ) / 447, (16 : ℚ) / 1341, (7 : ℚ) / 440], (37787 : ℚ) / 128, ⟨590, 18, (27 : ℚ) / 64⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 596, (1 : ℚ) / 149, (4 : ℚ) / 447, (16 : ℚ) / 1341, (7 : ℚ) / 440], (24004 : ℚ) / 81, ⟨592, 18, (56 : ℚ) / 81⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 590, (2 : ℚ) / 295, (8 : ℚ) / 885, (24 : ℚ) / 1991, (13 : ℚ) / 415], (11385 : ℚ) / 38, ⟨599, 18, (4 : ℚ) / 19⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 569, (4 : ℚ) / 569, (16 : ℚ) / 1707, (9 : ℚ) / 493, (12 : ℚ) / 493], (13667 : ℚ) / 46, ⟨594, 18, (5 : ℚ) / 23⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263, (3 : ℚ) / 242, (2 : ℚ) / 121, (8 : ℚ) / 363], (43717 : ℚ) / 148, ⟨590, 18, (57 : ℚ) / 74⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (11 : ℚ) / 522], (137097 : ℚ) / 466, ⟨588, 18, (93 : ℚ) / 233⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (11 : ℚ) / 522], (97789 : ℚ) / 332, ⟨589, 18, (15 : ℚ) / 166⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (5 : ℚ) / 1044, (5 : ℚ) / 783, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (76 : ℚ) / 3765], (58323 : ℚ) / 200, ⟨583, 18, (23 : ℚ) / 100⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 590, (2 : ℚ) / 295, (8 : ℚ) / 885, (24 : ℚ) / 1991], (24584 : ℚ) / 87, ⟨565, 18, (13 : ℚ) / 87⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 590, (2 : ℚ) / 295, (8 : ℚ) / 885, (24 : ℚ) / 1991], (31603 : ℚ) / 108, ⟨585, 18, (13 : ℚ) / 54⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 569, (4 : ℚ) / 569, (16 : ℚ) / 1707, (17 : ℚ) / 633], (25709 : ℚ) / 90, ⟨571, 18, (14 : ℚ) / 45⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263, (4 : ℚ) / 265, (16 : ℚ) / 795], (668709 : ℚ) / 2330, ⟨573, 18, (1164 : ℚ) / 1165⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (6 : ℚ) / 829, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (18529 : ℚ) / 65, ⟨570, 18, (8 : ℚ) / 65⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (5 : ℚ) / 668, (5 : ℚ) / 501, (7 : ℚ) / 526, (14 : ℚ) / 789], (15689 : ℚ) / 55, ⟨570, 18, (28 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(4 : ℚ) / 7225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (2 : ℚ) / 381, (7 : ℚ) / 1000, (7 : ℚ) / 750, (14 : ℚ) / 1125, (56 : ℚ) / 3375], (57383 : ℚ) / 204, ⟨562, 18, (59 : ℚ) / 102⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 569, (4 : ℚ) / 569, (16 : ℚ) / 1707], (15208 : ℚ) / 55, ⟨553, 18, (1 : ℚ) / 55⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 569, (4 : ℚ) / 569, (16 : ℚ) / 1707], (16938 : ℚ) / 61, ⟨555, 18, (21 : ℚ) / 61⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263, (10 : ℚ) / 509], (11351 : ℚ) / 41, ⟨553, 18, (29 : ℚ) / 41⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (6 : ℚ) / 829, (4 : ℚ) / 363, (16 : ℚ) / 1089], (3090 : ℚ) / 11, ⟨561, 18, (9 : ℚ) / 11⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (4 : ℚ) / 499, (9 : ℚ) / 842, (6 : ℚ) / 421], (30307 : ℚ) / 108, ⟨561, 18, (13 : ℚ) / 54⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (1 : ℚ) / 185, (4 : ℚ) / 555, (16 : ℚ) / 1665, (22 : ℚ) / 1717], (19333 : ℚ) / 70, ⟨552, 18, (13 : ℚ) / 35⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263], (24561 : ℚ) / 94, ⟨522, 18, (27 : ℚ) / 47⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 526, (2 : ℚ) / 263], (113635 : ℚ) / 426, ⟨533, 18, (106 : ℚ) / 213⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (6 : ℚ) / 829, (7 : ℚ) / 485], (20283 : ℚ) / 76, ⟨533, 18, (29 : ℚ) / 38⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (31684 : ℚ) / 12006225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1439, (3 : ℚ) / 323, (4 : ℚ) / 323], (23384 : ℚ) / 87, ⟨537, 18, (49 : ℚ) / 87⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (10 : ℚ) / 1731, (5 : ℚ) / 649, (3 : ℚ) / 292], (7220 : ℚ) / 27, ⟨534, 18, (22 : ℚ) / 27⟩⟩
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

def prevCells_14_P_baseLcm_i0_s21 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (3 : ℚ) / 1042, (2 : ℚ) / 521, (8 : ℚ) / 1563, (17 : ℚ) / 2491, (9 : ℚ) / 989, (12 : ℚ) / 989, (16 : ℚ) / 989, (39 : ℚ) / 1808], (47133 : ℚ) / 134, ⟨703, 18, (32 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (3 : ℚ) / 1042, (2 : ℚ) / 521, (8 : ℚ) / 1563, (17 : ℚ) / 2491, (9 : ℚ) / 989, (12 : ℚ) / 989, (16 : ℚ) / 989, (39 : ℚ) / 1808], (19187 : ℚ) / 54, ⟨710, 18, (17 : ℚ) / 27⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1801, (8 : ℚ) / 1801, (5 : ℚ) / 844, (5 : ℚ) / 633, (15 : ℚ) / 1424, (5 : ℚ) / 356, (5 : ℚ) / 267, (11 : ℚ) / 163], (58509 : ℚ) / 172, ⟨680, 18, (29 : ℚ) / 86⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116, (19 : ℚ) / 347], (36613 : ℚ) / 110, ⟨665, 18, (38 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116, (19 : ℚ) / 347], (36613 : ℚ) / 110, ⟨665, 18, (38 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116, (19 : ℚ) / 347], (36613 : ℚ) / 110, ⟨665, 18, (38 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116, (19 : ℚ) / 347], (36613 : ℚ) / 110, ⟨665, 18, (38 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116, (19 : ℚ) / 347], (36613 : ℚ) / 110, ⟨665, 18, (38 : ℚ) / 55⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1801, (8 : ℚ) / 1801, (5 : ℚ) / 844, (5 : ℚ) / 633, (15 : ℚ) / 1424, (5 : ℚ) / 356, (5 : ℚ) / 267], (21493 : ℚ) / 65, ⟨661, 18, (21 : ℚ) / 65⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1801, (8 : ℚ) / 1801, (5 : ℚ) / 844, (5 : ℚ) / 633, (15 : ℚ) / 1424, (5 : ℚ) / 356, (5 : ℚ) / 267], (36146 : ℚ) / 107, ⟨675, 18, (67 : ℚ) / 107⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (25943 : ℚ) / 78, ⟨665, 18, (8 : ℚ) / 39⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (42921 : ℚ) / 130, ⟨660, 18, (21 : ℚ) / 65⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (47719 : ℚ) / 144, ⟨662, 18, (55 : ℚ) / 72⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (47719 : ℚ) / 144, ⟨662, 18, (55 : ℚ) / 72⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (33097 : ℚ) / 100, ⟨661, 18, (47 : ℚ) / 50⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (33097 : ℚ) / 100, ⟨661, 18, (47 : ℚ) / 50⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (6 : ℚ) / 1505, (8 : ℚ) / 1505, (11 : ℚ) / 1552, (11 : ℚ) / 1164, (11 : ℚ) / 873, (23 : ℚ) / 1369, (25 : ℚ) / 1116], (14282 : ℚ) / 43, ⟨664, 18, (12 : ℚ) / 43⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025, (106276 : ℚ) / 1334025], [(1 : ℚ) / 1807, (1 : ℚ) / 341, (3 : ℚ) / 767, (4 : ℚ) / 767, (16 : ℚ) / 2301, (7 : ℚ) / 755, (9 : ℚ) / 728, (3 : ℚ) / 182, (2 : ℚ) / 91], (10503 : ℚ) / 32, ⟨656, 18, (7 : ℚ) / 16⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (23459 : ℚ) / 76, ⟨617, 18, (13 : ℚ) / 38⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (46837 : ℚ) / 150, ⟨624, 18, (37 : ℚ) / 75⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (23817 : ℚ) / 76, ⟨626, 18, (29 : ℚ) / 38⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (5999 : ℚ) / 19, ⟨631, 18, (9 : ℚ) / 19⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (3169 : ℚ) / 10, ⟨633, 18, (4 : ℚ) / 5⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (3482 : ℚ) / 11, ⟨633, 18, (1 : ℚ) / 11⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (3482 : ℚ) / 11, ⟨633, 18, (1 : ℚ) / 11⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (38 : ℚ) / 1925], (10471 : ℚ) / 33, ⟨634, 18, (20 : ℚ) / 33⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (2 : ℚ) / 587, (8 : ℚ) / 1761, (11 : ℚ) / 1816, (5 : ℚ) / 619, (13 : ℚ) / 1207, (19 : ℚ) / 1323, (9 : ℚ) / 470], (4080 : ℚ) / 13, ⟨627, 18, (9 : ℚ) / 13⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (1 : ℚ) / 146, (2 : ℚ) / 219, (8 : ℚ) / 657, (27 : ℚ) / 1663], (80921 : ℚ) / 272, ⟨595, 18, (1 : ℚ) / 136⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (1 : ℚ) / 146, (2 : ℚ) / 219, (8 : ℚ) / 657, (27 : ℚ) / 1663], (14036 : ℚ) / 47, ⟨597, 18, (13 : ℚ) / 47⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242, (9 : ℚ) / 286], (33211 : ℚ) / 110, ⟨603, 18, (46 : ℚ) / 55⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (4 : ℚ) / 545, (6 : ℚ) / 613, (4 : ℚ) / 217, (16 : ℚ) / 651], (43735 : ℚ) / 146, ⟨599, 18, (8 : ℚ) / 73⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (3 : ℚ) / 347, (6 : ℚ) / 479, (8 : ℚ) / 479, (21 : ℚ) / 943], (55429 : ℚ) / 186, ⟨596, 18, (1 : ℚ) / 93⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 485, (13 : ℚ) / 591], (15785 : ℚ) / 53, ⟨595, 18, (35 : ℚ) / 53⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 743, (7 : ℚ) / 780, (7 : ℚ) / 585, (28 : ℚ) / 1755, (112 : ℚ) / 5265], (21361 : ℚ) / 72, ⟨593, 18, (13 : ℚ) / 36⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (5 : ℚ) / 1044, (5 : ℚ) / 783, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (76 : ℚ) / 3765], (58323 : ℚ) / 200, ⟨583, 18, (23 : ℚ) / 100⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242], (31911 : ℚ) / 112, ⟨569, 18, (47 : ℚ) / 56⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242], (25367 : ℚ) / 86, ⟨589, 18, (40 : ℚ) / 43⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (4 : ℚ) / 545, (6 : ℚ) / 613, (13 : ℚ) / 477], (14983 : ℚ) / 52, ⟨576, 18, (7 : ℚ) / 26⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (3 : ℚ) / 347, (7 : ℚ) / 457, (24 : ℚ) / 1175], (30701 : ℚ) / 106, ⟨579, 18, (14 : ℚ) / 53⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (8 : ℚ) / 741, (11 : ℚ) / 764, (11 : ℚ) / 573], (5201 : ℚ) / 18, ⟨577, 18, (8 : ℚ) / 9⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (8 : ℚ) / 1055, (10 : ℚ) / 989, (23 : ℚ) / 1706, (27 : ℚ) / 1502], (4023 : ℚ) / 14, ⟨574, 18, (5 : ℚ) / 7⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(4 : ℚ) / 7225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (2 : ℚ) / 381, (7 : ℚ) / 1000, (7 : ℚ) / 750, (14 : ℚ) / 1125, (56 : ℚ) / 3375], (57383 : ℚ) / 204, ⟨562, 18, (59 : ℚ) / 102⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (4 : ℚ) / 545, (6 : ℚ) / 613], (3070 : ℚ) / 11, ⟨558, 18, (2 : ℚ) / 11⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (4 : ℚ) / 545, (6 : ℚ) / 613], (17656 : ℚ) / 63, ⟨560, 18, (32 : ℚ) / 63⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (3 : ℚ) / 347, (22 : ℚ) / 1099], (41375 : ℚ) / 148, ⟨559, 18, (9 : ℚ) / 74⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (5 : ℚ) / 407, (20 : ℚ) / 1221], (19081 : ℚ) / 67, ⟨569, 18, (39 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (1 : ℚ) / 123, (4 : ℚ) / 369, (11 : ℚ) / 761], (44681 : ℚ) / 158, ⟨565, 18, (46 : ℚ) / 79⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (4 : ℚ) / 743, (16 : ℚ) / 2229, (64 : ℚ) / 6687, (135 : ℚ) / 10579], (29564 : ℚ) / 107, ⟨552, 18, (64 : ℚ) / 107⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (3 : ℚ) / 347], (86105 : ℚ) / 326, ⟨528, 18, (41 : ℚ) / 163⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (3 : ℚ) / 347], (21567 : ℚ) / 80, ⟨539, 18, (7 : ℚ) / 40⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (2149156 : ℚ) / 317018025, (4251844 : ℚ) / 177822225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 1051, (5 : ℚ) / 292], (15181 : ℚ) / 56, ⟨542, 18, (5 : ℚ) / 28⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (58564 : ℚ) / 28998225, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225], [(1 : ℚ) / 1807, (3 : ℚ) / 2047, (5 : ℚ) / 533, (18 : ℚ) / 1439], (12471 : ℚ) / 46, ⟨542, 18, (5 : ℚ) / 23⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (2149156 : ℚ) / 317018025, (857476 : ℚ) / 55577025, (4251844 : ℚ) / 177822225], [(1 : ℚ) / 1807, (11 : ℚ) / 1937, (15 : ℚ) / 1981, (20 : ℚ) / 1981], (12853 : ℚ) / 48, ⟨535, 18, (13 : ℚ) / 24⟩⟩
]

theorem prevCells_14_P_baseLcm_i0_s21_ok_p1 :
    (prevCells_14_P_baseLcm_i0_s21.take 26).all (checkCellRow 14 ((19187 : ℚ) / 54)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i0_s21_ok_p2 :
    (prevCells_14_P_baseLcm_i0_s21.drop 26).all (checkCellRow 14 ((19187 : ℚ) / 54)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i0_s21_ok :
    prevCells_14_P_baseLcm_i0_s21.all (checkCellRow 14 ((19187 : ℚ) / 54)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i0_s21 (checkCellRow 14 ((19187 : ℚ) / 54)) prevCells_14_P_baseLcm_i0_s21_ok_p1 prevCells_14_P_baseLcm_i0_s21_ok_p2

def lam_14_P_baseLcm_i0_s21 : List (ℕ × ℚ) := [(3, (3729874327062101829909197 : ℚ)), (4, (241000711857198991374286 : ℚ)), (5, (10038707542226131041371 : ℚ)), (6, (861386181651981817536 : ℚ)), (7, (243959023474861983288 : ℚ)), (8, (43121427705652586877 : ℚ)), (9, (4573400052608101998 : ℚ))]

theorem lam_14_P_baseLcm_i0_s21_ok_p1_p1 :
    ((prevCells_14_P_baseLcm_i0_s21.take 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i0_s21_ok_p1_p2 :
    ((prevCells_14_P_baseLcm_i0_s21.take 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i0_s21_ok_p1 :
    (prevCells_14_P_baseLcm_i0_s21.take 26).all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i0_s21.take 26) (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) lam_14_P_baseLcm_i0_s21_ok_p1_p1 lam_14_P_baseLcm_i0_s21_ok_p1_p2

theorem lam_14_P_baseLcm_i0_s21_ok_p2_p1 :
    ((prevCells_14_P_baseLcm_i0_s21.drop 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i0_s21_ok_p2_p2 :
    ((prevCells_14_P_baseLcm_i0_s21.drop 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i0_s21_ok_p2 :
    (prevCells_14_P_baseLcm_i0_s21.drop 26).all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i0_s21.drop 26) (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) lam_14_P_baseLcm_i0_s21_ok_p2_p1 lam_14_P_baseLcm_i0_s21_ok_p2_p2

theorem lam_14_P_baseLcm_i0_s21_ok :
    prevCells_14_P_baseLcm_i0_s21.all (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i0_s21 (checkCellLambdaRow lam_14_P_baseLcm_i0_s21) lam_14_P_baseLcm_i0_s21_ok_p1 lam_14_P_baseLcm_i0_s21_ok_p2

def dmaxW_14_P_baseLcm_i0_s21 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 12, 278, 2, (31684 : ℚ) / 12006225, (1 : ℚ), ⟨637, 18, (25 : ℚ) / 224⟩⟩,
  ⟨3, 11, 436, 6, (6724 : ℚ) / 680625, (1 : ℚ), ⟨638, 18, (6 : ℚ) / 35⟩⟩,
  ⟨4, 10, 422, 48, (872356 : ℚ) / 54686025, (1 : ℚ), ⟨649, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 9, 395, 480, (2116 : ℚ) / 87025, (1 : ℚ), ⟨664, 18, (9 : ℚ) / 20⟩⟩
]

theorem dmaxW_14_P_baseLcm_i0_s21_ok :
    dmaxW_14_P_baseLcm_i0_s21.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_P_baseLcm lam_14_P_baseLcm_i0_s21) = true := by
  decide +kernel

def B_prior_14_P_baseLcm_i0_s21 : ℚ := (19187 : ℚ) / 54

def pdW_14_P_baseLcm_i0_s21 : List PddWitness := [
  ⟨2, 9, 278, (22 : ℚ), ⟨710, 18, (89 : ℚ) / 148⟩, 356, 4, 17, 100⟩,
  ⟨2, 10, 278, (17 : ℚ), ⟨702, 18, (79 : ℚ) / 100⟩, 356, 1, 68, 100⟩,
  ⟨2, 11, 278, (14 : ℚ), ⟨691, 18, (67 : ℚ) / 70⟩, 356, 1, 68, 100⟩,
  ⟨3, 7, 436, (63 : ℚ), ⟨707, 18, (42 : ℚ) / 47⟩, 356, 1, 68, 100⟩,
  ⟨3, 8, 436, (40 : ℚ), ⟨697, 18, (11 : ℚ) / 89⟩, 356, 1, 68, 100⟩,
  ⟨3, 9, 436, (31 : ℚ), ⟨688, 18, (1 : ℚ) / 272⟩, 356, 1, 68, 100⟩,
  ⟨3, 10, 436, (27 : ℚ), ⟨680, 18, (5 : ℚ) / 57⟩, 356, 1, 68, 100⟩,
  ⟨4, 6, 422, (176 : ℚ), ⟨698, 18, (1 : ℚ) / 37⟩, 356, 1, 68, 100⟩,
  ⟨4, 7, 422, (120 : ℚ), ⟨687, 18, (5 : ℚ) / 46⟩, 356, 1, 68, 100⟩,
  ⟨4, 8, 422, (109 : ℚ), ⟨679, 18, (2 : ℚ) / 19⟩, 356, 1, 68, 100⟩,
  ⟨4, 9, 422, (112 : ℚ), ⟨672, 18, (30 : ℚ) / 37⟩, 356, 1, 68, 100⟩,
  ⟨5, 5, 395, (676 : ℚ), ⟨697, 18, (27 : ℚ) / 40⟩, 356, 1, 68, 100⟩,
  ⟨5, 6, 395, (468 : ℚ), ⟨686, 18, (29 : ℚ) / 40⟩, 356, 1, 68, 100⟩,
  ⟨5, 7, 395, (494 : ℚ), ⟨680, 18, (2 : ℚ) / 47⟩, 356, 1, 68, 100⟩,
  ⟨5, 8, 395, (564 : ℚ), ⟨674, 18, (75 : ℚ) / 109⟩, 356, 1, 68, 100⟩,
  ⟨6, 4, 357, (4207 : ℚ), ⟨704, 18, (51 : ℚ) / 58⟩, 356, 1, 68, 100⟩,
  ⟨6, 5, 357, (1807 : ℚ), ⟨690, 18, (9 : ℚ) / 29⟩, 356, 1, 68, 100⟩,
  ⟨6, 6, 357, (2040 : ℚ), ⟨683, 18, (65 : ℚ) / 86⟩, 356, 1, 68, 100⟩,
  ⟨6, 7, 357, (2505 : ℚ), ⟨678, 18, (55 : ℚ) / 79⟩, 356, 1, 68, 100⟩,
  ⟨6, 8, 357, (3004 : ℚ), ⟨673, 18, (29 : ℚ) / 31⟩, 356, 1, 68, 100⟩,
  ⟨9, 3, 189, (227291 : ℚ), ⟨710, 18, (16 : ℚ) / 37⟩, 356, 64, 107, 10000⟩,
  ⟨9, 4, 189, (52475 : ℚ), ⟨692, 18, (25 : ℚ) / 34⟩, 356, 1, 68, 100⟩,
  ⟨9, 5, 189, (78872 : ℚ), ⟨687, 18, (40 : ℚ) / 61⟩, 356, 1, 68, 100⟩,
  ⟨10, 3, 138, (241330 : ℚ), ⟨707, 18, (50 : ℚ) / 51⟩, 356, 4, 17, 100⟩,
  ⟨10, 4, 138, (81838 : ℚ), ⟨692, 18, (32 : ℚ) / 59⟩, 356, 1, 68, 100⟩,
  ⟨11, 3, 10, (580163 : ℚ), ⟨699, 18, (23 : ℚ) / 56⟩, 356, 1, 68, 100⟩
]

theorem pdW_14_P_baseLcm_i0_s21_ok_p1 :
    (pdW_14_P_baseLcm_i0_s21.take 13).all (checkPddWitnessRowQ 128 14 B_prior_14_P_baseLcm_i0_s21 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i0_s21 NQ_14_P_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

theorem pdW_14_P_baseLcm_i0_s21_ok_p2 :
    (pdW_14_P_baseLcm_i0_s21.drop 13).all (checkPddWitnessRowQ 128 14 B_prior_14_P_baseLcm_i0_s21 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i0_s21 NQ_14_P_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

theorem pdW_14_P_baseLcm_i0_s21_ok :
    pdW_14_P_baseLcm_i0_s21.all (checkPddWitnessRowQ 128 14 B_prior_14_P_baseLcm_i0_s21 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i0_s21 NQ_14_P_baseLcm_p_gt_15 facsBase_14) = true :=
  StagedCells.list_all_of_split 13 pdW_14_P_baseLcm_i0_s21 (checkPddWitnessRowQ 128 14 B_prior_14_P_baseLcm_i0_s21 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i0_s21 NQ_14_P_baseLcm_p_gt_15 facsBase_14) pdW_14_P_baseLcm_i0_s21_ok_p1 pdW_14_P_baseLcm_i0_s21_ok_p2

def tables_14_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ), cells_14_P_baseLcm_i0⟩
]

theorem tables_14_P_baseLcm_cover :
    checkWCover 14 (tables_14_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_P_baseLcm_all_ok :
    ∀ t ∈ tables_14_P_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  intro t ht
  simp only [tables_14_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_14_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_15`
(`D = 360360`, `B_scen = 323.4946`, `B_target = 333.0935`,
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
    334 16 56 1000 modulus_14_P_baseLcm_p_gt_15 primes_14_P_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/B211`
(`D = 360360`, `B_scen = 323.4946`, `B_target = 333.0935`,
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
    334 1 90 100 modulus_14_P_baseLcm_B211 primes_14_P_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_P_baseLcm

/-! ### `n = 14` (`k = 15`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 306.1098`, `B_target = 306.1341`, `4` intervals) -/

section Track_14_B_baseLcm

def B_scen_14_B_baseLcm : ℚ := (25101 : ℚ) / 82
def B_target_14_B_baseLcm : ℚ := (3061341 : ℚ) / 10000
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
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 307 1 86 100 modulus_14_B_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_p_gt_15 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 307 1 86 100 modulus_14_B_baseLcm_p_gt_15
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
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 307 1 86 100 modulus_14_B_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_B211 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 307 1 86 100 modulus_14_B_baseLcm_B211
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
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737, (12 : ℚ) / 223], (26623 : ℚ) / 88, ⟨605, 18, (3 : ℚ) / 44⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737, (12 : ℚ) / 223], (25101 : ℚ) / 82, ⟨612, 18, (9 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (2316484 : ℚ) / 8910225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737, (80 : ℚ) / 561], (19753 : ℚ) / 66, ⟨598, 18, (19 : ℚ) / 33⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (12 : ℚ) / 157, (16 : ℚ) / 157], (12445 : ℚ) / 42, ⟨592, 18, (13 : ℚ) / 21⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (22 : ℚ) / 449, (23 : ℚ) / 352, (27 : ℚ) / 304], (40519 : ℚ) / 138, ⟨587, 18, (16 : ℚ) / 69⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (12 : ℚ) / 373, (13 : ℚ) / 303, (23 : ℚ) / 402, (27 : ℚ) / 304], (20397 : ℚ) / 70, ⟨582, 18, (27 : ℚ) / 35⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (37 : ℚ) / 1664, (37 : ℚ) / 1248, (37 : ℚ) / 936, (12 : ℚ) / 223, (27 : ℚ) / 304], (15325 : ℚ) / 53, ⟨578, 18, (16 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (10 : ℚ) / 643, (9 : ℚ) / 434, (6 : ℚ) / 217, (8 : ℚ) / 217, (12 : ℚ) / 223, (27 : ℚ) / 304], (35025 : ℚ) / 122, ⟨574, 18, (11 : ℚ) / 61⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737], (12171 : ℚ) / 41, ⟨593, 18, (29 : ℚ) / 41⟩⟩,
  ⟨4, 9, 375, (1400000 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737], (56545 : ℚ) / 186, ⟨608, 18, (1 : ℚ) / 93⟩⟩,
  ⟨4, 9, 625, (7000000 : ℚ) / 4437, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (23 : ℚ) / 257], (22586 : ℚ) / 75, ⟨602, 18, (22 : ℚ) / 75⟩⟩,
  ⟨4, 9, 441, (548800 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (22 : ℚ) / 449, (23 : ℚ) / 352], (3850 : ℚ) / 13, ⟨592, 18, (4 : ℚ) / 13⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (12 : ℚ) / 373, (13 : ℚ) / 303, (23 : ℚ) / 402], (30695 : ℚ) / 104, ⟨590, 18, (15 : ℚ) / 52⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (37 : ℚ) / 1664, (37 : ℚ) / 1248, (37 : ℚ) / 936, (12 : ℚ) / 223], (3222 : ℚ) / 11, ⟨585, 18, (9 : ℚ) / 11⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (10 : ℚ) / 643, (9 : ℚ) / 434, (6 : ℚ) / 217, (8 : ℚ) / 217, (12 : ℚ) / 223], (20621 : ℚ) / 71, ⟨580, 18, (62 : ℚ) / 71⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556, (62 : ℚ) / 1737, (12 : ℚ) / 223], (343295 : ℚ) / 1192, ⟨575, 18, (595 : ℚ) / 596⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404, (62 : ℚ) / 1737, (12 : ℚ) / 223], (20043 : ℚ) / 70, ⟨572, 18, (23 : ℚ) / 35⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (26 : ℚ) / 2513, (49 : ℚ) / 3552, (49 : ℚ) / 2664, (4 : ℚ) / 161, (62 : ℚ) / 1737, (12 : ℚ) / 223], (21707 : ℚ) / 76, ⟨571, 18, (9 : ℚ) / 38⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (26531 : ℚ) / 90, ⟨589, 18, (26 : ℚ) / 45⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (25361 : ℚ) / 85, ⟨596, 18, (62 : ℚ) / 85⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (25 : ℚ) / 413], (23168 : ℚ) / 79, ⟨586, 18, (42 : ℚ) / 79⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (11 : ℚ) / 327, (17 : ℚ) / 379], (43411 : ℚ) / 148, ⟨586, 18, (47 : ℚ) / 74⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (37 : ℚ) / 1664, (37 : ℚ) / 1248, (37 : ℚ) / 936], (7311 : ℚ) / 25, ⟨584, 18, (22 : ℚ) / 25⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (10 : ℚ) / 643, (9 : ℚ) / 434, (6 : ℚ) / 217, (8 : ℚ) / 217], (11601 : ℚ) / 40, ⟨580, 18, (1 : ℚ) / 20⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556, (62 : ℚ) / 1737], (32785 : ℚ) / 114, ⟨575, 18, (10 : ℚ) / 57⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404, (62 : ℚ) / 1737], (27694 : ℚ) / 97, ⟨571, 18, (1 : ℚ) / 97⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (26 : ℚ) / 2513, (49 : ℚ) / 3552, (49 : ℚ) / 2664, (4 : ℚ) / 161, (62 : ℚ) / 1737], (8007 : ℚ) / 28, ⟨571, 18, (13 : ℚ) / 14⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (30808 : ℚ) / 107, ⟨575, 18, (91 : ℚ) / 107⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (14453 : ℚ) / 50, ⟨578, 18, (3 : ℚ) / 25⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (8 : ℚ) / 187], (12233 : ℚ) / 42, ⟨582, 18, (11 : ℚ) / 21⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (10 : ℚ) / 419, (19 : ℚ) / 597], (42111 : ℚ) / 146, ⟨576, 18, (63 : ℚ) / 73⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604], (56143 : ℚ) / 196, ⟨572, 18, (87 : ℚ) / 98⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556], (47179 : ℚ) / 166, ⟨568, 18, (35 : ℚ) / 83⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404], (20847 : ℚ) / 74, ⟨563, 18, (16 : ℚ) / 37⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (26 : ℚ) / 2513, (49 : ℚ) / 3552, (49 : ℚ) / 2664, (4 : ℚ) / 161], (29369 : ℚ) / 104, ⟨564, 18, (41 : ℚ) / 52⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155], (12715 : ℚ) / 46, ⟨552, 18, (19 : ℚ) / 23⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155], (55573 : ℚ) / 194, ⟨572, 18, (89 : ℚ) / 97⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (12 : ℚ) / 389], (24619 : ℚ) / 88, ⟨559, 18, (23 : ℚ) / 44⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (28 : ℚ) / 1623, (55 : ℚ) / 2391], (19974 : ℚ) / 71, ⟨562, 18, (46 : ℚ) / 71⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (5 : ℚ) / 439, (13 : ℚ) / 856, (13 : ℚ) / 642], (21213 : ℚ) / 76, ⟨558, 18, (9 : ℚ) / 38⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 633, (16 : ℚ) / 1519, (64 : ℚ) / 4557, (87 : ℚ) / 4646], (53699 : ℚ) / 194, ⟨553, 18, (58 : ℚ) / 97⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (26 : ℚ) / 2513, (49 : ℚ) / 3552, (49 : ℚ) / 2664], (38189 : ℚ) / 138, ⟨553, 18, (32 : ℚ) / 69⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532], (14394 : ℚ) / 53, ⟨543, 18, (9 : ℚ) / 53⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532], (61641 : ℚ) / 226, ⟨545, 18, (56 : ℚ) / 113⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (6 : ℚ) / 269], (6804 : ℚ) / 25, ⟨544, 18, (8 : ℚ) / 25⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (5 : ℚ) / 404, (5 : ℚ) / 303], (16007 : ℚ) / 58, ⟨551, 18, (28 : ℚ) / 29⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (8 : ℚ) / 989, (7 : ℚ) / 649, (15 : ℚ) / 1043], (16409 : ℚ) / 60, ⟨546, 18, (29 : ℚ) / 30⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (6 : ℚ) / 1019, (8 : ℚ) / 1019, (17 : ℚ) / 1624, (11 : ℚ) / 788], (8458 : ℚ) / 31, ⟨545, 18, (21 : ℚ) / 31⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875], (28323 : ℚ) / 110, ⟨514, 18, (53 : ℚ) / 55⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875], (18669 : ℚ) / 71, ⟨525, 18, (63 : ℚ) / 71⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (8 : ℚ) / 501], (20767 : ℚ) / 79, ⟨525, 18, (59 : ℚ) / 79⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (3 : ℚ) / 344, (1 : ℚ) / 86], (17602 : ℚ) / 67, ⟨525, 18, (29 : ℚ) / 67⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (4 : ℚ) / 651, (16 : ℚ) / 1953, (11 : ℚ) / 1007], (81671 : ℚ) / 308, ⟨530, 18, (51 : ℚ) / 154⟩⟩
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

def prevCells_14_B_baseLcm_i1_s4 : List CellRow := [
  ⟨3, 10, 27, (2116800 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737, (12 : ℚ) / 223], (16642 : ℚ) / 55, ⟨605, 18, (9 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737, (12 : ℚ) / 223], (44699 : ℚ) / 146, ⟨612, 18, (23 : ℚ) / 73⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737, (80 : ℚ) / 561], (41907 : ℚ) / 140, ⟨598, 18, (47 : ℚ) / 70⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (12 : ℚ) / 157, (16 : ℚ) / 157], (77942 : ℚ) / 263, ⟨592, 18, (188 : ℚ) / 263⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (22 : ℚ) / 449, (23 : ℚ) / 352, (27 : ℚ) / 304], (32303 : ℚ) / 110, ⟨587, 18, (18 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (12 : ℚ) / 373, (13 : ℚ) / 303, (23 : ℚ) / 402, (27 : ℚ) / 304], (24189 : ℚ) / 83, ⟨582, 18, (72 : ℚ) / 83⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (37 : ℚ) / 1664, (37 : ℚ) / 1248, (37 : ℚ) / 936, (12 : ℚ) / 223, (27 : ℚ) / 304], (39331 : ℚ) / 136, ⟨578, 18, (27 : ℚ) / 68⟩⟩,
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225, (2316484 : ℚ) / 8910225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (10 : ℚ) / 643, (9 : ℚ) / 434, (6 : ℚ) / 217, (8 : ℚ) / 217, (12 : ℚ) / 223, (27 : ℚ) / 304], (8327 : ℚ) / 29, ⟨574, 18, (8 : ℚ) / 29⟩⟩,
  ⟨4, 9, 135, (168000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737], (18111 : ℚ) / 61, ⟨593, 18, (49 : ℚ) / 61⟩⟩,
  ⟨4, 9, 375, (1400000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (62 : ℚ) / 1737], (28581 : ℚ) / 94, ⟨608, 18, (5 : ℚ) / 47⟩⟩,
  ⟨4, 9, 625, (7000000 : ℚ) / 4437, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (23 : ℚ) / 257], (10843 : ℚ) / 36, ⟨602, 18, (7 : ℚ) / 18⟩⟩,
  ⟨4, 9, 441, (548800 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (22 : ℚ) / 449, (23 : ℚ) / 352], (36729 : ℚ) / 124, ⟨592, 18, (25 : ℚ) / 62⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (12 : ℚ) / 373, (13 : ℚ) / 303, (23 : ℚ) / 402], (50773 : ℚ) / 172, ⟨590, 18, (33 : ℚ) / 86⟩⟩,
  ⟨4, 9, 525, (1960000 : ℚ) / 1479, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (37 : ℚ) / 1664, (37 : ℚ) / 1248, (37 : ℚ) / 936, (12 : ℚ) / 223], (33983 : ℚ) / 116, ⟨585, 18, (53 : ℚ) / 58⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (10 : ℚ) / 643, (9 : ℚ) / 434, (6 : ℚ) / 217, (8 : ℚ) / 217, (12 : ℚ) / 223], (18591 : ℚ) / 64, ⟨580, 18, (31 : ℚ) / 32⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556, (62 : ℚ) / 1737, (12 : ℚ) / 223], (32261 : ℚ) / 112, ⟨576, 18, (5 : ℚ) / 56⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404, (62 : ℚ) / 1737, (12 : ℚ) / 223], (23483 : ℚ) / 82, ⟨572, 18, (31 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1590, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (17 : ℚ) / 1643, (31 : ℚ) / 2247, (69 : ℚ) / 3751, (4 : ℚ) / 161, (62 : ℚ) / 1737, (12 : ℚ) / 223], (18283 : ℚ) / 64, ⟨571, 18, (11 : ℚ) / 32⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (14447 : ℚ) / 49, ⟨589, 18, (33 : ℚ) / 49⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (23873 : ℚ) / 80, ⟨596, 18, (33 : ℚ) / 40⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (25 : ℚ) / 413], (34611 : ℚ) / 118, ⟨586, 18, (37 : ℚ) / 59⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (11 : ℚ) / 327, (17 : ℚ) / 379], (15255 : ℚ) / 52, ⟨586, 18, (19 : ℚ) / 26⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (37 : ℚ) / 1664, (37 : ℚ) / 1248, (37 : ℚ) / 936], (11992 : ℚ) / 41, ⟨584, 18, (40 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (10 : ℚ) / 643, (9 : ℚ) / 434, (6 : ℚ) / 217, (8 : ℚ) / 217], (15954 : ℚ) / 55, ⟨580, 18, (8 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556, (62 : ℚ) / 1737], (22723 : ℚ) / 79, ⟨575, 18, (21 : ℚ) / 79⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404, (62 : ℚ) / 1737], (31411 : ℚ) / 110, ⟨571, 18, (6 : ℚ) / 55⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1590, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (17 : ℚ) / 1643, (31 : ℚ) / 2247, (69 : ℚ) / 3751, (4 : ℚ) / 161, (62 : ℚ) / 1737], (48623 : ℚ) / 170, ⟨572, 18, (3 : ℚ) / 85⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (10655 : ℚ) / 37, ⟨575, 18, (35 : ℚ) / 37⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (29489 : ℚ) / 102, ⟨578, 18, (11 : ℚ) / 51⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155, (8 : ℚ) / 187], (53601 : ℚ) / 184, ⟨582, 18, (57 : ℚ) / 92⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (10 : ℚ) / 419, (19 : ℚ) / 597], (55965 : ℚ) / 194, ⟨576, 18, (93 : ℚ) / 97⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604], (34379 : ℚ) / 120, ⟨572, 18, (59 : ℚ) / 60⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556], (23309 : ℚ) / 82, ⟨568, 18, (21 : ℚ) / 41⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404], (44519 : ℚ) / 158, ⟨563, 18, (42 : ℚ) / 79⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1590, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (17 : ℚ) / 1643, (31 : ℚ) / 2247, (69 : ℚ) / 3751, (4 : ℚ) / 161], (18924 : ℚ) / 67, ⟨564, 18, (60 : ℚ) / 67⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155], (28199 : ℚ) / 102, ⟨552, 18, (47 : ℚ) / 51⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (2 : ℚ) / 155], (22061 : ℚ) / 77, ⟨573, 18, (1 : ℚ) / 77⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532, (12 : ℚ) / 389], (30779 : ℚ) / 110, ⟨559, 18, (34 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (28 : ℚ) / 1623, (55 : ℚ) / 2391], (21947 : ℚ) / 78, ⟨562, 18, (29 : ℚ) / 39⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 439, (13 : ℚ) / 856, (13 : ℚ) / 642], (15354 : ℚ) / 55, ⟨558, 18, (18 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 633, (16 : ℚ) / 1519, (64 : ℚ) / 4557, (87 : ℚ) / 4646], (9136 : ℚ) / 33, ⟨553, 18, (23 : ℚ) / 33⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1590, (6 : ℚ) / 1031, (8 : ℚ) / 1031, (17 : ℚ) / 1643, (31 : ℚ) / 2247, (69 : ℚ) / 3751], (117357 : ℚ) / 424, ⟨553, 18, (121 : ℚ) / 212⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532], (13310 : ℚ) / 49, ⟨543, 18, (13 : ℚ) / 49⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (5 : ℚ) / 532], (38737 : ℚ) / 142, ⟨545, 18, (42 : ℚ) / 71⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729, (6 : ℚ) / 269], (35387 : ℚ) / 130, ⟨544, 18, (27 : ℚ) / 65⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 404, (5 : ℚ) / 303], (29259 : ℚ) / 106, ⟨552, 18, (3 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 989, (7 : ℚ) / 649, (15 : ℚ) / 1043], (33371 : ℚ) / 122, ⟨547, 18, (4 : ℚ) / 61⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1590, (5 : ℚ) / 849, (20 : ℚ) / 2547, (41 : ℚ) / 3916, (19 : ℚ) / 1361], (42025 : ℚ) / 154, ⟨545, 18, (60 : ℚ) / 77⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729], (43265 : ℚ) / 168, ⟨515, 18, (5 : ℚ) / 84⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1590, (4 : ℚ) / 1037, (5 : ℚ) / 972, (5 : ℚ) / 729], (31033 : ℚ) / 118, ⟨525, 18, (58 : ℚ) / 59⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (8 : ℚ) / 501], (9728 : ℚ) / 37, ⟨525, 18, (31 : ℚ) / 37⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (3 : ℚ) / 344, (1 : ℚ) / 86], (12350 : ℚ) / 47, ⟨525, 18, (25 : ℚ) / 47⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1590, (4 : ℚ) / 651, (16 : ℚ) / 1953, (11 : ℚ) / 1007], (22809 : ℚ) / 86, ⟨530, 18, (19 : ℚ) / 43⟩⟩
]

theorem prevCells_14_B_baseLcm_i1_s4_ok_p1 :
    (prevCells_14_B_baseLcm_i1_s4.take 26).all (checkCellRow 14 ((44699 : ℚ) / 146)) = true := by
  decide +kernel

theorem prevCells_14_B_baseLcm_i1_s4_ok_p2 :
    (prevCells_14_B_baseLcm_i1_s4.drop 26).all (checkCellRow 14 ((44699 : ℚ) / 146)) = true := by
  decide +kernel

theorem prevCells_14_B_baseLcm_i1_s4_ok :
    prevCells_14_B_baseLcm_i1_s4.all (checkCellRow 14 ((44699 : ℚ) / 146)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_B_baseLcm_i1_s4 (checkCellRow 14 ((44699 : ℚ) / 146)) prevCells_14_B_baseLcm_i1_s4_ok_p1 prevCells_14_B_baseLcm_i1_s4_ok_p2

def lam_14_B_baseLcm_i1_s4 : List (ℕ × ℚ) := [(3, (5064866708475256972871 : ℚ)), (4, (2271240676446303575279 : ℚ)), (5, (675575330741080510782 : ℚ)), (6, (189245180595637677704 : ℚ)), (7, (72864454560887234196 : ℚ)), (8, (12331716828234837466 : ℚ)), (9, (1972213866841637229 : ℚ))]

theorem lam_14_B_baseLcm_i1_s4_ok_p1_p1 :
    ((prevCells_14_B_baseLcm_i1_s4.take 26).take 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s4_ok_p1_p2 :
    ((prevCells_14_B_baseLcm_i1_s4.take 26).drop 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s4_ok_p1 :
    (prevCells_14_B_baseLcm_i1_s4.take 26).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_B_baseLcm_i1_s4.take 26) (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) lam_14_B_baseLcm_i1_s4_ok_p1_p1 lam_14_B_baseLcm_i1_s4_ok_p1_p2

theorem lam_14_B_baseLcm_i1_s4_ok_p2_p1 :
    ((prevCells_14_B_baseLcm_i1_s4.drop 26).take 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s4_ok_p2_p2 :
    ((prevCells_14_B_baseLcm_i1_s4.drop 26).drop 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s4_ok_p2 :
    (prevCells_14_B_baseLcm_i1_s4.drop 26).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_B_baseLcm_i1_s4.drop 26) (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) lam_14_B_baseLcm_i1_s4_ok_p2_p1 lam_14_B_baseLcm_i1_s4_ok_p2_p2

theorem lam_14_B_baseLcm_i1_s4_ok :
    prevCells_14_B_baseLcm_i1_s4.all (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_B_baseLcm_i1_s4 (checkCellLambdaRow lam_14_B_baseLcm_i1_s4) lam_14_B_baseLcm_i1_s4_ok_p1 lam_14_B_baseLcm_i1_s4_ok_p2

def dmaxW_14_B_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨607, 18, (30 : ℚ) / 149⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨581, 18, (37 : ℚ) / 52⟩⟩
]

theorem dmaxW_14_B_baseLcm_i1_s4_ok :
    dmaxW_14_B_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_B_baseLcm lam_14_B_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_14_B_baseLcm_i1_s4 : ℚ := (44699 : ℚ) / 146

def pdW_14_B_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 11, 177, (3 : ℚ) / 2, ⟨607, 18, (29 : ℚ) / 44⟩, 307, 1, 84, 100⟩
]

theorem pdW_14_B_baseLcm_i1_s4_ok :
    pdW_14_B_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 14 B_prior_14_B_baseLcm_i1_s4 StagedCellsLow.sharpM_14 lam_14_B_baseLcm_i1_s4 NQ_14_B_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_B_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 27, (352800 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (13 : ℚ) / 389, (9 : ℚ) / 176], (19967 : ℚ) / 66, ⟨605, 18, (2 : ℚ) / 33⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (13 : ℚ) / 389, (9 : ℚ) / 176], (20203 : ℚ) / 66, ⟨612, 18, (7 : ℚ) / 33⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (13 : ℚ) / 389, (18 : ℚ) / 131], (68813 : ℚ) / 230, ⟨598, 18, (43 : ℚ) / 115⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (8305924 : ℚ) / 51624225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (26 : ℚ) / 355, (104 : ℚ) / 1065], (24279 : ℚ) / 82, ⟨592, 18, (7 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (11 : ℚ) / 238, (22 : ℚ) / 357, (17 : ℚ) / 197], (7334 : ℚ) / 25, ⟨586, 18, (18 : ℚ) / 25⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (40 : ℚ) / 1319, (93 : ℚ) / 2300, (31 : ℚ) / 575, (17 : ℚ) / 197], (35515 : ℚ) / 122, ⟨582, 18, (13 : ℚ) / 61⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (7 : ℚ) / 337, (10 : ℚ) / 361, (14 : ℚ) / 379, (9 : ℚ) / 176, (17 : ℚ) / 197], (5488 : ℚ) / 19, ⟨577, 18, (13 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (8 : ℚ) / 553, (6 : ℚ) / 311, (8 : ℚ) / 311, (13 : ℚ) / 379, (9 : ℚ) / 176, (17 : ℚ) / 197], (20907 : ℚ) / 73, ⟨572, 18, (58 : ℚ) / 73⟩⟩,
  ⟨4, 9, 135, (5292000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (13 : ℚ) / 389], (105135 : ℚ) / 353, ⟨595, 18, (235 : ℚ) / 353⟩⟩,
  ⟨4, 9, 375, (14700000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (13 : ℚ) / 389], (19824 : ℚ) / 65, ⟨609, 18, (63 : ℚ) / 65⟩⟩,
  ⟨4, 9, 625, (24500000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (23 : ℚ) / 272], (34133 : ℚ) / 113, ⟨604, 18, (14 : ℚ) / 113⟩⟩,
  ⟨4, 9, 441, (17287200 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (11 : ℚ) / 238, (22 : ℚ) / 357], (40991 : ℚ) / 138, ⟨594, 18, (5 : ℚ) / 69⟩⟩,
  ⟨4, 9, 525, (20580000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (40 : ℚ) / 1319, (93 : ℚ) / 2300, (31 : ℚ) / 575], (87617 : ℚ) / 296, ⟨592, 18, (1 : ℚ) / 148⟩⟩,
  ⟨4, 9, 525, (20580000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (7 : ℚ) / 337, (10 : ℚ) / 361, (14 : ℚ) / 379, (9 : ℚ) / 176], (25849 : ℚ) / 88, ⟨587, 18, (21 : ℚ) / 44⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (8 : ℚ) / 553, (6 : ℚ) / 311, (8 : ℚ) / 311, (13 : ℚ) / 379, (9 : ℚ) / 176], (41887 : ℚ) / 144, ⟨581, 18, (55 : ℚ) / 72⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535, (13 : ℚ) / 389, (9 : ℚ) / 176], (10092 : ℚ) / 35, ⟨576, 18, (24 : ℚ) / 35⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859, (13 : ℚ) / 389, (9 : ℚ) / 176], (33295 : ℚ) / 116, ⟨574, 18, (3 : ℚ) / 58⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 22717, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225, (8305924 : ℚ) / 51624225], [(2 : ℚ) / 3155, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (23 : ℚ) / 1339, (20 : ℚ) / 859, (13 : ℚ) / 389, (9 : ℚ) / 176], (17484 : ℚ) / 61, ⟨573, 18, (15 : ℚ) / 61⟩⟩,
  ⟨5, 8, 1875, (29400000 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859], (35025 : ℚ) / 118, ⟨593, 18, (38 : ℚ) / 59⟩⟩,
  ⟨5, 8, 3125, (49000000 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859], (26435 : ℚ) / 88, ⟨600, 18, (35 : ℚ) / 44⟩⟩,
  ⟨5, 8, 3675, (57624000 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (11 : ℚ) / 194], (28349 : ℚ) / 96, ⟨590, 18, (29 : ℚ) / 48⟩⟩,
  ⟨5, 8, 5145, (80673600 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (4 : ℚ) / 127, (16 : ℚ) / 381], (24811 : ℚ) / 84, ⟨590, 18, (31 : ℚ) / 42⟩⟩,
  ⟨5, 8, 6075, (95256000 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (7 : ℚ) / 337, (10 : ℚ) / 361, (14 : ℚ) / 379], (36509 : ℚ) / 124, ⟨588, 18, (53 : ℚ) / 62⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 443, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (8 : ℚ) / 553, (6 : ℚ) / 311, (8 : ℚ) / 311, (13 : ℚ) / 379], (22747 : ℚ) / 78, ⟨583, 18, (10 : ℚ) / 39⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 443, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535, (13 : ℚ) / 389], (13009 : ℚ) / 45, ⟨578, 18, (8 : ℚ) / 45⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859, (13 : ℚ) / 389], (53449 : ℚ) / 186, ⟨574, 18, (67 : ℚ) / 93⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (23 : ℚ) / 1339, (20 : ℚ) / 859, (13 : ℚ) / 389], (43219 : ℚ) / 150, ⟨576, 18, (19 : ℚ) / 75⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535], (19183 : ℚ) / 66, ⟨581, 18, (10 : ℚ) / 33⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535], (56023 : ℚ) / 192, ⟨583, 18, (55 : ℚ) / 96⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (16 : ℚ) / 399], (37043 : ℚ) / 126, ⟨587, 18, (62 : ℚ) / 63⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (8 : ℚ) / 359, (20 : ℚ) / 673], (2911 : ℚ) / 10, ⟨582, 18, (1 : ℚ) / 5⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (8 : ℚ) / 545, (11 : ℚ) / 562, (13 : ℚ) / 498], (20213 : ℚ) / 70, ⟨577, 18, (18 : ℚ) / 35⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535], (50979 : ℚ) / 178, ⟨572, 18, (71 : ℚ) / 89⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859], (34111 : ℚ) / 120, ⟨568, 18, (31 : ℚ) / 60⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (23 : ℚ) / 1339, (20 : ℚ) / 859], (22249 : ℚ) / 78, ⟨570, 18, (19 : ℚ) / 39⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429], (51279 : ℚ) / 184, ⟨557, 18, (35 : ℚ) / 92⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429], (15303 : ℚ) / 53, ⟨577, 18, (25 : ℚ) / 53⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (11 : ℚ) / 383], (18892 : ℚ) / 67, ⟨563, 18, (63 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (12 : ℚ) / 755, (16 : ℚ) / 755], (134237 : ℚ) / 474, ⟨566, 18, (95 : ℚ) / 237⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643], (35393 : ℚ) / 126, ⟨561, 18, (50 : ℚ) / 63⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403], (21197 : ℚ) / 76, ⟨557, 18, (31 : ℚ) / 38⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (23 : ℚ) / 1339], (37403 : ℚ) / 134, ⟨558, 18, (17 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695], (25143 : ℚ) / 92, ⟨546, 18, (27 : ℚ) / 46⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695], (12625 : ℚ) / 46, ⟨548, 18, (21 : ℚ) / 23⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (11 : ℚ) / 543], (123103 : ℚ) / 450, ⟨547, 18, (28 : ℚ) / 225⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (5 : ℚ) / 443, (9 : ℚ) / 598], (37163 : ℚ) / 134, ⟨554, 18, (45 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (11 : ℚ) / 1475, (9 : ℚ) / 905, (5 : ℚ) / 377], (4403 : ℚ) / 16, ⟨550, 18, (3 : ℚ) / 8⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (5 : ℚ) / 911, (8 : ℚ) / 1093, (13 : ℚ) / 1332, (13 : ℚ) / 999], (16763 : ℚ) / 61, ⟨549, 18, (37 : ℚ) / 61⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151], (4906 : ℚ) / 19, ⟨516, 18, (8 : ℚ) / 19⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151], (15293 : ℚ) / 58, ⟨527, 18, (10 : ℚ) / 29⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (7 : ℚ) / 485], (11864 : ℚ) / 45, ⟨527, 18, (13 : ℚ) / 45⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (3 : ℚ) / 373, (4 : ℚ) / 373], (43799 : ℚ) / 166, ⟨527, 18, (58 : ℚ) / 83⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 521, (4 : ℚ) / 521, (3 : ℚ) / 293], (9595 : ℚ) / 36, ⟨533, 18, (1 : ℚ) / 18⟩⟩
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
  ⟨3, 10, 27, (423360 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (5 : ℚ) / 169, (20 : ℚ) / 507], (40311 : ℚ) / 134, ⟨601, 18, (44 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (5 : ℚ) / 169, (20 : ℚ) / 507], (14307 : ℚ) / 47, ⟨608, 18, (38 : ℚ) / 47⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349, (13 : ℚ) / 122], (55243 : ℚ) / 186, ⟨594, 18, (1 : ℚ) / 93⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (10 : ℚ) / 169, (40 : ℚ) / 507], (213363 : ℚ) / 724, ⟨589, 18, (145 : ℚ) / 362⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (19 : ℚ) / 489, (43 : ℚ) / 830, (86 : ℚ) / 1245], (24274 : ℚ) / 83, ⟨584, 18, (76 : ℚ) / 83⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (10 : ℚ) / 387, (40 : ℚ) / 1161, (30 : ℚ) / 653, (23 : ℚ) / 333], (13658 : ℚ) / 47, ⟨581, 18, (9 : ℚ) / 47⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923, (6 : ℚ) / 331, (8 : ℚ) / 331, (32 : ℚ) / 993, (11 : ℚ) / 256, (23 : ℚ) / 333], (10387 : ℚ) / 36, ⟨577, 18, (1 : ℚ) / 18⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717, (5 : ℚ) / 383, (9 : ℚ) / 517, (12 : ℚ) / 517, (16 : ℚ) / 517, (30 : ℚ) / 727, (23 : ℚ) / 333], (18613 : ℚ) / 65, ⟨572, 18, (46 : ℚ) / 65⟩⟩,
  ⟨4, 9, 135, (2116800 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349], (20571 : ℚ) / 70, ⟨587, 18, (26 : ℚ) / 35⟩⟩,
  ⟨4, 9, 375, (5880000 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (11 : ℚ) / 349], (39133 : ℚ) / 130, ⟨602, 18, (3 : ℚ) / 65⟩⟩,
  ⟨4, 9, 625, (9800000 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185, (31 : ℚ) / 449], (24527 : ℚ) / 82, ⟨598, 18, (9 : ℚ) / 41⟩⟩,
  ⟨4, 9, 441, (6914880 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (19 : ℚ) / 489, (43 : ℚ) / 830], (17380 : ℚ) / 59, ⟨589, 18, (9 : ℚ) / 59⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (10 : ℚ) / 387, (40 : ℚ) / 1161, (30 : ℚ) / 653], (31157 : ℚ) / 106, ⟨587, 18, (46 : ℚ) / 53⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923, (6 : ℚ) / 331, (8 : ℚ) / 331, (32 : ℚ) / 993, (11 : ℚ) / 256], (23933 : ℚ) / 82, ⟨583, 18, (30 : ℚ) / 41⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717, (5 : ℚ) / 383, (9 : ℚ) / 517, (12 : ℚ) / 517, (16 : ℚ) / 517, (30 : ℚ) / 727], (7232 : ℚ) / 25, ⟨578, 18, (14 : ℚ) / 25⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (10 : ℚ) / 1631, (1 : ℚ) / 105, (4 : ℚ) / 315, (16 : ℚ) / 945, (27 : ℚ) / 1196, (9 : ℚ) / 299, (12 : ℚ) / 299], (20087 : ℚ) / 70, ⟨573, 18, (32 : ℚ) / 35⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (12 : ℚ) / 1693, (5 : ℚ) / 529, (3 : ℚ) / 238, (2 : ℚ) / 119, (8 : ℚ) / 357, (15 : ℚ) / 502, (10 : ℚ) / 251], (12934 : ℚ) / 45, ⟨574, 18, (38 : ℚ) / 45⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 23207, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (5 : ℚ) / 169, (20 : ℚ) / 507], (68507371 : ℚ) / 240640, ⟨569, 20, (45291 : ℚ) / 120320⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185], (23728 : ℚ) / 81, ⟨585, 18, (71 : ℚ) / 81⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (4 : ℚ) / 185], (21349 : ℚ) / 72, ⟨593, 18, (1 : ℚ) / 36⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578, (11 : ℚ) / 207], (13985 : ℚ) / 48, ⟨582, 18, (17 : ℚ) / 24⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (21 : ℚ) / 713, (28 : ℚ) / 713], (21561 : ℚ) / 74, ⟨582, 18, (27 : ℚ) / 37⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923, (5 : ℚ) / 257, (11 : ℚ) / 424, (11 : ℚ) / 318], (24969 : ℚ) / 86, ⟨580, 18, (29 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5775, (11319000 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717, (8 : ℚ) / 587, (32 : ℚ) / 1761, (11 : ℚ) / 454, (17 : ℚ) / 526], (25327 : ℚ) / 88, ⟨575, 18, (27 : ℚ) / 44⟩⟩,
  ⟨5, 8, 5775, (11319000 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (10 : ℚ) / 1631, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (11 : ℚ) / 349], (52844 : ℚ) / 185, ⟨571, 18, (53 : ℚ) / 185⟩⟩,
  ⟨5, 8, 6435, (12612600 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (3 : ℚ) / 419, (4 : ℚ) / 419, (9 : ℚ) / 707, (11 : ℚ) / 648, (11 : ℚ) / 486, (11 : ℚ) / 349], (41723 : ℚ) / 146, ⟨571, 18, (40 : ℚ) / 73⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 1451, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (11 : ℚ) / 349], (21047 : ℚ) / 74, ⟨568, 18, (31 : ℚ) / 37⟩⟩,
  ⟨6, 7, 21875, (1715000000 : ℚ) / 29031, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578], (11814 : ℚ) / 41, ⟨576, 18, (12 : ℚ) / 41⟩⟩,
  ⟨6, 7, 25725, (672280000 : ℚ) / 9677, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 578], (9257 : ℚ) / 32, ⟨578, 18, (9 : ℚ) / 16⟩⟩,
  ⟨6, 7, 84035, (6588344000 : ℚ) / 29031, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146, (9 : ℚ) / 242], (21569 : ℚ) / 74, ⟨582, 18, (35 : ℚ) / 37⟩⟩,
  ⟨6, 7, 77175, (2016840000 : ℚ) / 9677, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923, (7 : ℚ) / 337, (10 : ℚ) / 361], (10675 : ℚ) / 37, ⟨577, 18, (1 : ℚ) / 37⟩⟩,
  ⟨6, 7, 76545, (2000376000 : ℚ) / 9677, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (18331 : ℚ) / 64, ⟨572, 18, (27 : ℚ) / 32⟩⟩,
  ⟨6, 7, 77175, (2016840000 : ℚ) / 9677, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (10 : ℚ) / 1631, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (7111 : ℚ) / 25, ⟨568, 18, (22 : ℚ) / 25⟩⟩,
  ⟨6, 7, 81081, (2118916800 : ℚ) / 9677, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (3 : ℚ) / 419, (4 : ℚ) / 419, (9 : ℚ) / 707, (11 : ℚ) / 648, (11 : ℚ) / 486], (12503 : ℚ) / 44, ⟨568, 18, (7 : ℚ) / 22⟩⟩,
  ⟨6, 7, 98865, (2583672000 : ℚ) / 9677, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729], (12453 : ℚ) / 44, ⟨566, 18, (1 : ℚ) / 22⟩⟩,
  ⟨7, 6, 180075, (14117880000 : ℚ) / 14521, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146], (3622 : ℚ) / 13, ⟨557, 18, (3 : ℚ) / 13⟩⟩,
  ⟨7, 6, 756315, (59295096000 : ℚ) / 14521, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (2 : ℚ) / 407, (8 : ℚ) / 1221, (11 : ℚ) / 1259, (25 : ℚ) / 2146], (17031 : ℚ) / 59, ⟨577, 18, (19 : ℚ) / 59⟩⟩,
  ⟨7, 6, 694575, (54454680000 : ℚ) / 14521, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923, (17 : ℚ) / 633], (47913 : ℚ) / 170, ⟨563, 18, (58 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1188495, (93178008000 : ℚ) / 14521, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717, (4 : ℚ) / 265, (16 : ℚ) / 795], (13315 : ℚ) / 47, ⟨566, 18, (28 : ℚ) / 47⟩⟩,
  ⟨7, 6, 1188495, (93178008000 : ℚ) / 14521, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (10 : ℚ) / 1631, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (41071 : ℚ) / 146, ⟨562, 18, (45 : ℚ) / 73⟩⟩,
  ⟨7, 6, 1240029, (97218273600 : ℚ) / 14521, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (3 : ℚ) / 410, (2 : ℚ) / 205, (8 : ℚ) / 615, (23 : ℚ) / 1326], (23321 : ℚ) / 83, ⟨561, 18, (79 : ℚ) / 83⟩⟩,
  ⟨7, 6, 1355211, (8172964800 : ℚ) / 1117, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (5 : ℚ) / 954, (10 : ℚ) / 1431, (13 : ℚ) / 1395, (23 : ℚ) / 1851, (53 : ℚ) / 3199], (23177 : ℚ) / 83, ⟨558, 18, (40 : ℚ) / 83⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923], (25199 : ℚ) / 92, ⟨547, 18, (37 : ℚ) / 46⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (8 : ℚ) / 1599, (10 : ℚ) / 1499, (26 : ℚ) / 2923], (12653 : ℚ) / 46, ⟨550, 18, (3 : ℚ) / 23⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717, (10 : ℚ) / 509], (17559 : ℚ) / 64, ⟨548, 18, (23 : ℚ) / 32⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (10 : ℚ) / 1631, (4 : ℚ) / 363, (16 : ℚ) / 1089], (77385 : ℚ) / 278, ⟨556, 18, (101 : ℚ) / 139⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (9 : ℚ) / 1162, (5 : ℚ) / 484, (5 : ℚ) / 363], (33871 : ℚ) / 122, ⟨555, 18, (16 : ℚ) / 61⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (5 : ℚ) / 927, (20 : ℚ) / 2781, (7 : ℚ) / 730, (5 : ℚ) / 391], (17347 : ℚ) / 63, ⟨550, 18, (44 : ℚ) / 63⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717], (36231 : ℚ) / 140, ⟨517, 18, (41 : ℚ) / 70⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (5 : ℚ) / 956, (5 : ℚ) / 717], (28011 : ℚ) / 106, ⟨528, 18, (27 : ℚ) / 53⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (10 : ℚ) / 1631, (7 : ℚ) / 485], (35421 : ℚ) / 134, ⟨528, 18, (45 : ℚ) / 67⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (91204 : ℚ) / 24354225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (1 : ℚ) / 321, (9 : ℚ) / 1021, (12 : ℚ) / 1021], (42529 : ℚ) / 160, ⟨531, 18, (49 : ℚ) / 80⟩⟩,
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
  ⟨(31 : ℚ) / 16, (21 : ℚ) / 8, cells_14_B_baseLcm_i1⟩,
  ⟨(21 : ℚ) / 8, (63 : ℚ) / 16, cells_14_B_baseLcm_i2⟩,
  ⟨(63 : ℚ) / 16, (7 : ℚ), cells_14_B_baseLcm_i3⟩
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
(`D = 360360`, `B_scen = 306.1098`, `B_target = 306.1341`,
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
    307 1 86 100 modulus_14_B_baseLcm_p_gt_15 primes_14_B_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `B/baseLcm/B211`
(`D = 360360`, `B_scen = 306.1098`, `B_target = 306.1341`,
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
    307 1 86 100 modulus_14_B_baseLcm_B211 primes_14_B_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_B_baseLcm

end LonelyRunner.StagedCellsWLow
