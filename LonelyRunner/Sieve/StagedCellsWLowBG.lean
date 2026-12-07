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
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.GenumCapsLow

@[expose] public section

/-!
# W-Sliced Track BG Staged Cell Certificates & PDD-Sharp PD Verification (`k = 12..15`, `n = 11..14`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Generated deterministically from `scripts/staged_cells_w_low_data.json` by
`scripts/emit_staged_cells_w_low_lean.py`.

Contains purely kernel-checked (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.StagedCellsWLowBG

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

/-! ## §3  W-Sliced Track `BG` (`GenumCapsLow`) Stage-2 Tables, Witnesses & `LonelyRunnerPosInt` Endpoints -/

/-! ### `n = 11` (`k = 12`) Track `BG` / `baseLcm` (`D = 27720`, `B_scen = 156.7364`, `B_target = 156.7495`, `8` intervals) -/

section Track_11_BG_baseLcm

def B_scen_11_BG_baseLcm : ℚ := (17241 : ℚ) / 110
def B_target_11_BG_baseLcm : ℚ := (313499 : ℚ) / 2000
theorem B_scen_le_target_11_BG_baseLcm : B_scen_11_BG_baseLcm ≤ B_target_11_BG_baseLcm := by decide +kernel

/-- `BG/baseLcm` prime list `p_gt_12` (`34` primes, `[17..173]`). -/
def primes_11_BG_baseLcm_p_gt_12 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173
]
def NQ_11_BG_baseLcm_p_gt_12 : ℕ := 5547449343567273372655734110918956252113903083412416318580142657
def modulus_11_BG_baseLcm_p_gt_12 : ℕ := 153775295803684817890016949554673467308597393472192180351041554452040

theorem primes_11_BG_baseLcm_p_gt_12_prod_eq : (primes_11_BG_baseLcm_p_gt_12.prod : ℕ) = NQ_11_BG_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_BG_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_p_gt_12 157 1 25 100 modulus_11_BG_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_BG_baseLcm_p_gt_12 :
    (B_target_11_BG_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_BG_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_p_gt_12 157 1 25 100 modulus_11_BG_baseLcm_p_gt_12
    primes_11_BG_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `BG/baseLcm` prime list `B47` (`31` primes, `[47..199]`). -/
def primes_11_BG_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199
]
def NQ_11_BG_baseLcm_B47 : ℕ := 4351813511472853307687944309758061620421781192201190622241342971
def modulus_11_BG_baseLcm_B47 : ℕ := 120632270538027493689109816266493468118091774647817004048530027156120

theorem primes_11_BG_baseLcm_B47_prod_eq : (primes_11_BG_baseLcm_B47.prod : ℕ) = NQ_11_BG_baseLcm_B47 := by decide +kernel

theorem primes_11_BG_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_B47 157 4 62 1000 modulus_11_BG_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_BG_baseLcm_B47 :
    (B_target_11_BG_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_BG_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_B47 157 4 62 1000 modulus_11_BG_baseLcm_B47
    primes_11_BG_baseLcm_B47_primeCert_ok).2.2.2

/-- `BG/baseLcm` prime list `B137` (`28` primes, `[137..281]`). -/
def primes_11_BG_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281
]
def NQ_11_BG_baseLcm_B137 : ℕ := 46868361871365975647628125840378747246413758632418125026729792793
def modulus_11_BG_baseLcm_B137 : ℕ := 1299190991074264844952251648295298873670589389290630425740949856221960

theorem primes_11_BG_baseLcm_B137_prod_eq : (primes_11_BG_baseLcm_B137.prod : ℕ) = NQ_11_BG_baseLcm_B137 := by decide +kernel

theorem primes_11_BG_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_B137 157 1 25 100 modulus_11_BG_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_BG_baseLcm_B137 :
    (B_target_11_BG_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_BG_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_B137 157 1 25 100 modulus_11_BG_baseLcm_B137
    primes_11_BG_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_BG_baseLcm_i0 : List CellRow := [
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (16641 : ℚ) / 62500, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257, (25 : ℚ) / 253, (39 : ℚ) / 296], (32128 : ℚ) / 205, ⟨313, 18, (91 : ℚ) / 205⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (14 : ℚ) / 307, (56 : ℚ) / 921, (224 : ℚ) / 2763, (227 : ℚ) / 2100], (20857 : ℚ) / 136, ⟨306, 18, (49 : ℚ) / 68⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (19 : ℚ) / 222, (21 : ℚ) / 184], (14947 : ℚ) / 98, ⟨305, 18, (2 : ℚ) / 49⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (5 : ℚ) / 93, (20 : ℚ) / 279, (30 : ℚ) / 299], (2103 : ℚ) / 14, ⟨300, 18, (3 : ℚ) / 7⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (9 : ℚ) / 259, (12 : ℚ) / 259, (16 : ℚ) / 259, (30 : ℚ) / 299], (33773 : ℚ) / 226, ⟨298, 18, (99 : ℚ) / 113⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500], [(1 : ℚ) / 799, (15 : ℚ) / 1441, (7 : ℚ) / 307, (9 : ℚ) / 296, (3 : ℚ) / 74, (13 : ℚ) / 215, (30 : ℚ) / 299], (5001 : ℚ) / 34, ⟨294, 18, (3 : ℚ) / 17⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500], [(1 : ℚ) / 799, (27 : ℚ) / 1702, (11 : ℚ) / 520, (9 : ℚ) / 319, (10 : ℚ) / 257, (13 : ℚ) / 215, (30 : ℚ) / 299], (7787 : ℚ) / 53, ⟨293, 18, (45 : ℚ) / 53⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257], (19421 : ℚ) / 136, ⟨285, 18, (41 : ℚ) / 68⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (16 : ℚ) / 161], (16285 : ℚ) / 108, ⟨301, 18, (31 : ℚ) / 54⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (5 : ℚ) / 93, (20 : ℚ) / 279], (6214 : ℚ) / 41, ⟨303, 18, (5 : ℚ) / 41⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (9 : ℚ) / 259, (12 : ℚ) / 259, (16 : ℚ) / 259], (43469 : ℚ) / 290, ⟨299, 18, (114 : ℚ) / 145⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (15 : ℚ) / 1441, (7 : ℚ) / 307, (9 : ℚ) / 296, (3 : ℚ) / 74, (13 : ℚ) / 215], (22859 : ℚ) / 154, ⟨296, 18, (67 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (27 : ℚ) / 1702, (11 : ℚ) / 520, (9 : ℚ) / 319, (10 : ℚ) / 257, (13 : ℚ) / 215], (10494 : ℚ) / 71, ⟨295, 18, (43 : ℚ) / 71⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461], (12638 : ℚ) / 85, ⟨297, 18, (31 : ℚ) / 85⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461], (18365 : ℚ) / 122, ⟨301, 18, (4 : ℚ) / 61⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (5 : ℚ) / 77], (13787 : ℚ) / 93, ⟨296, 18, (46 : ℚ) / 93⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (22 : ℚ) / 623, (21 : ℚ) / 446], (10987 : ℚ) / 74, ⟨296, 18, (35 : ℚ) / 37⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (15 : ℚ) / 1441, (7 : ℚ) / 307, (9 : ℚ) / 296, (3 : ℚ) / 74], (12283 : ℚ) / 83, ⟨295, 18, (81 : ℚ) / 83⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (27 : ℚ) / 1702, (11 : ℚ) / 520, (9 : ℚ) / 319, (10 : ℚ) / 257], (6297 : ℚ) / 43, ⟨292, 18, (38 : ℚ) / 43⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459], (9159 : ℚ) / 65, ⟨281, 18, (53 : ℚ) / 65⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459], (102869 : ℚ) / 707, ⟨291, 18, (1 : ℚ) / 707⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (77 : ℚ) / 1772], (37903 : ℚ) / 262, ⟨289, 18, (44 : ℚ) / 131⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (15 : ℚ) / 1441, (7 : ℚ) / 298, (12 : ℚ) / 383], (3880 : ℚ) / 27, ⟨287, 18, (11 : ℚ) / 27⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (27 : ℚ) / 1702, (11 : ℚ) / 520, (9 : ℚ) / 319], (5801 : ℚ) / 40, ⟨290, 18, (1 : ℚ) / 20⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402], (32771 : ℚ) / 240, ⟨273, 18, (11 : ℚ) / 120⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402], (22159 : ℚ) / 158, ⟨280, 18, (39 : ℚ) / 79⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (15 : ℚ) / 1441, (15 : ℚ) / 521], (8374 : ℚ) / 61, ⟨274, 18, (34 : ℚ) / 61⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (13 : ℚ) / 774, (11 : ℚ) / 491], (21481 : ℚ) / 152, ⟨282, 18, (49 : ℚ) / 76⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 1/1]` (`B ≤ 156.722`). -/
theorem cells_11_BG_baseLcm_i0_ok :
            cells_11_BG_baseLcm_i0.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def cells_11_BG_baseLcm_i1 : List CellRow := [
  ⟨2, 8, 15, (145200 : ℚ) / 3941, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (21025 : ℚ) / 79524, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (31 : ℚ) / 807, (15 : ℚ) / 151, (20 : ℚ) / 151], (17241 : ℚ) / 110, ⟨313, 18, (26 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (145200 : ℚ) / 3941, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764, (21025 : ℚ) / 79524, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (10 : ℚ) / 219, (26 : ℚ) / 427, (41 : ℚ) / 505, (143 : ℚ) / 1321], (16553 : ℚ) / 108, ⟨306, 18, (29 : ℚ) / 54⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (4 : ℚ) / 47, (16 : ℚ) / 141], (33005 : ℚ) / 216, ⟨305, 18, (65 : ℚ) / 108⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 132, (7 : ℚ) / 99, (19 : ℚ) / 189], (15051 : ℚ) / 100, ⟨301, 18, (1 : ℚ) / 50⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (11 : ℚ) / 321, (17 : ℚ) / 372, (17 : ℚ) / 279, (19 : ℚ) / 189], (15271 : ℚ) / 102, ⟨299, 18, (22 : ℚ) / 51⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (8 : ℚ) / 773, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874, (9 : ℚ) / 151, (19 : ℚ) / 189], (10907 : ℚ) / 74, ⟨294, 18, (29 : ℚ) / 37⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (7 : ℚ) / 446, (14 : ℚ) / 669, (31 : ℚ) / 1111, (31 : ℚ) / 807, (9 : ℚ) / 151, (19 : ℚ) / 189], (4859 : ℚ) / 33, ⟨294, 18, (16 : ℚ) / 33⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (31 : ℚ) / 807], (14309 : ℚ) / 100, ⟨286, 18, (9 : ℚ) / 50⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (5 : ℚ) / 51], (13295 : ℚ) / 88, ⟨302, 18, (7 : ℚ) / 44⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 132, (7 : ℚ) / 99], (14883 : ℚ) / 98, ⟨303, 18, (36 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (11 : ℚ) / 321, (17 : ℚ) / 372, (17 : ℚ) / 279], (24029 : ℚ) / 160, ⟨300, 18, (29 : ℚ) / 80⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (8 : ℚ) / 773, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874, (9 : ℚ) / 151], (49236 : ℚ) / 331, ⟨297, 18, (165 : ℚ) / 331⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (7 : ℚ) / 446, (14 : ℚ) / 669, (31 : ℚ) / 1111, (31 : ℚ) / 807, (9 : ℚ) / 151], (14665 : ℚ) / 99, ⟨296, 18, (26 : ℚ) / 99⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272], (41841 : ℚ) / 281, ⟨297, 18, (225 : ℚ) / 281⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272], (79295 : ℚ) / 526, ⟨301, 18, (132 : ℚ) / 263⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (12 : ℚ) / 187], (9205 : ℚ) / 62, ⟨296, 18, (29 : ℚ) / 31⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (10 : ℚ) / 287, (21 : ℚ) / 452], (18139 : ℚ) / 122, ⟨297, 18, (22 : ℚ) / 61⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (8 : ℚ) / 773, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874], (13933 : ℚ) / 94, ⟨296, 18, (21 : ℚ) / 47⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (7 : ℚ) / 446, (14 : ℚ) / 669, (31 : ℚ) / 1111, (31 : ℚ) / 807], (13789 : ℚ) / 94, ⟨293, 18, (18 : ℚ) / 47⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467], (29059 : ℚ) / 206, ⟨282, 18, (13 : ℚ) / 103⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467], (22431 : ℚ) / 154, ⟨291, 18, (24 : ℚ) / 77⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (3 : ℚ) / 70], (21431 : ℚ) / 148, ⟨289, 18, (45 : ℚ) / 74⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (8 : ℚ) / 773, (11 : ℚ) / 474, (13 : ℚ) / 420], (18703 : ℚ) / 130, ⟨287, 18, (48 : ℚ) / 65⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (7 : ℚ) / 446, (14 : ℚ) / 669, (31 : ℚ) / 1111], (7115 : ℚ) / 49, ⟨290, 18, (20 : ℚ) / 49⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485], (4508 : ℚ) / 33, ⟨273, 18, (7 : ℚ) / 33⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485], (19643 : ℚ) / 140, ⟨280, 18, (43 : ℚ) / 70⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (8 : ℚ) / 773, (11 : ℚ) / 387], (2885 : ℚ) / 21, ⟨274, 18, (16 : ℚ) / 21⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 361, (8 : ℚ) / 361], (3536 : ℚ) / 25, ⟨282, 18, (22 : ℚ) / 25⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 17/16]` (`B ≤ 156.7364`). -/
theorem cells_11_BG_baseLcm_i1_ok :
            cells_11_BG_baseLcm_i1.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def prevCells_11_BG_baseLcm_i1_s4 : List CellRow := [
  ⟨2, 8, 15, (145200 : ℚ) / 3941, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (529 : ℚ) / 2916, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (7 : ℚ) / 272, (31 : ℚ) / 807, (22 : ℚ) / 285, (17 : ℚ) / 128], (3414805 : ℚ) / 21504, ⟨317, 20, (6421 : ℚ) / 10752⟩⟩,
  ⟨2, 8, 15, (145200 : ℚ) / 3941, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (11 : ℚ) / 320, (11 : ℚ) / 240, (11 : ℚ) / 180, (17 : ℚ) / 128], (8191 : ℚ) / 52, ⟨315, 18, (1 : ℚ) / 26⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (7 : ℚ) / 272, (11 : ℚ) / 222, (22 : ℚ) / 333], (29337 : ℚ) / 184, ⟨318, 18, (81 : ℚ) / 92⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (11 : ℚ) / 320, (11 : ℚ) / 240, (11 : ℚ) / 180], (33963 : ℚ) / 214, ⟨317, 18, (44 : ℚ) / 107⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (6 : ℚ) / 461, (10 : ℚ) / 409, (40 : ℚ) / 1227, (160 : ℚ) / 3681, (55 : ℚ) / 949], (42293 : ℚ) / 266, ⟨317, 18, (132 : ℚ) / 133⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (14 : ℚ) / 793, (23 : ℚ) / 977, (92 : ℚ) / 2931, (66 : ℚ) / 1577, (19 : ℚ) / 333], (5215 : ℚ) / 33, ⟨316, 18, (2 : ℚ) / 33⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(1 : ℚ) / 900, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (7 : ℚ) / 548, (7 : ℚ) / 411, (28 : ℚ) / 1233, (38 : ℚ) / 1255, (13 : ℚ) / 322, (19 : ℚ) / 333], (4578 : ℚ) / 29, ⟨315, 18, (21 : ℚ) / 29⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (7 : ℚ) / 272, (31 : ℚ) / 807], (12365 : ℚ) / 86, ⟨287, 18, (24 : ℚ) / 43⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (7 : ℚ) / 272, (12 : ℚ) / 205], (5875 : ℚ) / 38, ⟨309, 18, (4 : ℚ) / 19⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (13 : ℚ) / 360, (13 : ℚ) / 270], (9407 : ℚ) / 60, ⟨313, 18, (17 : ℚ) / 30⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (6 : ℚ) / 461, (11 : ℚ) / 446, (22 : ℚ) / 669, (31 : ℚ) / 707], (20005 : ℚ) / 128, ⟨312, 18, (37 : ℚ) / 64⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (14 : ℚ) / 793, (23 : ℚ) / 977, (92 : ℚ) / 2931, (66 : ℚ) / 1577], (35005 : ℚ) / 224, ⟨312, 18, (61 : ℚ) / 112⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(1 : ℚ) / 900, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (7 : ℚ) / 548, (7 : ℚ) / 411, (28 : ℚ) / 1233, (38 : ℚ) / 1255, (13 : ℚ) / 322], (21789 : ℚ) / 140, ⟨311, 18, (19 : ℚ) / 70⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (7 : ℚ) / 272], (8377 : ℚ) / 56, ⟨299, 18, (5 : ℚ) / 28⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (7 : ℚ) / 272], (3786 : ℚ) / 25, ⟨302, 18, (22 : ℚ) / 25⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161, (12 : ℚ) / 187], (7607 : ℚ) / 51, ⟨298, 18, (16 : ℚ) / 51⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (6 : ℚ) / 461, (10 : ℚ) / 287, (21 : ℚ) / 452], (17027 : ℚ) / 114, ⟨298, 18, (41 : ℚ) / 57⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515], (9567 : ℚ) / 64, ⟨298, 18, (31 : ℚ) / 32⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(1 : ℚ) / 900, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 900, (5 : ℚ) / 318, (10 : ℚ) / 477, (13 : ℚ) / 465, (31 : ℚ) / 807], (2799 : ℚ) / 19, ⟨294, 18, (12 : ℚ) / 19⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161], (31469 : ℚ) / 222, ⟨283, 18, (56 : ℚ) / 111⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (5 : ℚ) / 387, (20 : ℚ) / 1161], (20781 : ℚ) / 142, ⟨292, 18, (49 : ℚ) / 71⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (6 : ℚ) / 461, (3 : ℚ) / 70], (17749 : ℚ) / 122, ⟨290, 18, (59 : ℚ) / 61⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (4 : ℚ) / 167, (16 : ℚ) / 501], (22488 : ℚ) / 155, ⟨290, 18, (26 : ℚ) / 155⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(1 : ℚ) / 900, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 900, (5 : ℚ) / 318, (10 : ℚ) / 477, (13 : ℚ) / 465], (19541 : ℚ) / 134, ⟨291, 18, (44 : ℚ) / 67⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (6 : ℚ) / 461], (44755 : ℚ) / 326, ⟨274, 18, (93 : ℚ) / 163⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (534361 : ℚ) / 23328900], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (6 : ℚ) / 461], (10433 : ℚ) / 74, ⟨281, 18, (36 : ℚ) / 37⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(1 : ℚ) / 900, (82369 : ℚ) / 8328996, (175561 : ℚ) / 4384836], [(1 : ℚ) / 900, (13 : ℚ) / 1481, (11 : ℚ) / 365], (12753 : ℚ) / 92, ⟨277, 18, (11 : ℚ) / 46⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(1 : ℚ) / 900, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 900, (17 : ℚ) / 1019, (68 : ℚ) / 3057], (10654 : ℚ) / 75, ⟨284, 18, (8 : ℚ) / 75⟩⟩
]

theorem prevCells_11_BG_baseLcm_i1_s4_ok :
    prevCells_11_BG_baseLcm_i1_s4.all (checkCellRow 11 ((29337 : ℚ) / 184)) = true := by
  decide +kernel

def lam_11_BG_baseLcm_i1_s4 : List (ℕ × ℚ) := [(2, (681796224296986 : ℚ)), (3, (574168556720882 : ℚ)), (4, (272641734175902 : ℚ)), (5, (78315246962308 : ℚ)), (6, (23227841571098 : ℚ)), (7, (7876432123977 : ℚ))]

theorem lam_11_BG_baseLcm_i1_s4_ok_p1 :
    (prevCells_11_BG_baseLcm_i1_s4.take 14).all (checkCellLambdaRow lam_11_BG_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_11_BG_baseLcm_i1_s4_ok_p2 :
    (prevCells_11_BG_baseLcm_i1_s4.drop 14).all (checkCellLambdaRow lam_11_BG_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_11_BG_baseLcm_i1_s4_ok :
    prevCells_11_BG_baseLcm_i1_s4.all (checkCellLambdaRow lam_11_BG_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 14 prevCells_11_BG_baseLcm_i1_s4 (checkCellLambdaRow lam_11_BG_baseLcm_i1_s4) lam_11_BG_baseLcm_i1_s4_ok_p1 lam_11_BG_baseLcm_i1_s4_ok_p2

def dmaxW_11_BG_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨294, 18, (25 : ℚ) / 124⟩⟩,
  ⟨2, 8, 347, 6, (4489 : ℚ) / 386884, (1 : ℚ), ⟨313, 18, (3 : ℚ) / 8⟩⟩,
  ⟨2, 9, 347, 2, (4489 : ℚ) / 386884, (1 : ℚ), ⟨288, 18, (13 : ℚ) / 64⟩⟩
]

theorem dmaxW_11_BG_baseLcm_i1_s4_ok :
    dmaxW_11_BG_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_BG_baseLcm lam_11_BG_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_11_BG_baseLcm_i1_s4 : ℚ := (29337 : ℚ) / 184

def pdW_11_BG_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 9, 141, (2 : ℚ), ⟨314, 18, (52 : ℚ) / 87⟩, 160, 1, 55, 100⟩,
  ⟨2, 6, 347, (3 : ℚ), ⟨313, 18, (11 : ℚ) / 30⟩, 160, 1, 55, 100⟩,
  ⟨2, 7, 347, (3 : ℚ), ⟨309, 18, (26 : ℚ) / 49⟩, 160, 1, 55, 100⟩,
  ⟨7, 2, 192, (85 : ℚ), ⟨314, 18, (64 : ℚ) / 69⟩, 160, 1, 55, 100⟩,
  ⟨7, 3, 192, (81 : ℚ), ⟨305, 18, (41 : ℚ) / 44⟩, 160, 1, 55, 100⟩,
  ⟨7, 4, 192, (133 : ℚ), ⟨300, 18, (31 : ℚ) / 41⟩, 160, 1, 55, 100⟩,
  ⟨8, 2, 136, (89 : ℚ), ⟨314, 18, (29 : ℚ) / 57⟩, 160, 1, 55, 100⟩,
  ⟨8, 3, 136, (93 : ℚ), ⟨305, 18, (137 : ℚ) / 160⟩, 160, 1, 55, 100⟩,
  ⟨9, 2, 41, (122 : ℚ), ⟨312, 18, (71 : ℚ) / 133⟩, 160, 1, 55, 100⟩
]

theorem pdW_11_BG_baseLcm_i1_s4_ok :
    pdW_11_BG_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 11 B_prior_11_BG_baseLcm_i1_s4 StagedCellsLow.sharpM_11 lam_11_BG_baseLcm_i1_s4 NQ_11_BG_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_BG_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2617, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (37249 : ℚ) / 142884, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493, (23 : ℚ) / 231, (17 : ℚ) / 128], (23177 : ℚ) / 148, ⟨313, 18, (15 : ℚ) / 74⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 2617, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (8 : ℚ) / 175, (5 : ℚ) / 82, (10 : ℚ) / 123, (40 : ℚ) / 369], (12247 : ℚ) / 80, ⟨306, 18, (7 : ℚ) / 40⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (14 : ℚ) / 167, (37 : ℚ) / 331], (21143 : ℚ) / 138, ⟨306, 18, (29 : ℚ) / 69⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (18 : ℚ) / 341, (24 : ℚ) / 341, (23 : ℚ) / 235], (20521 : ℚ) / 136, ⟨301, 18, (53 : ℚ) / 68⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (20 : ℚ) / 587, (80 : ℚ) / 1761, (55 : ℚ) / 908, (23 : ℚ) / 235], (27315 : ℚ) / 182, ⟨300, 18, (15 : ℚ) / 91⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (4 : ℚ) / 389, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201, (10 : ℚ) / 169, (23 : ℚ) / 235], (1034 : ℚ) / 7, ⟨295, 18, (3 : ℚ) / 7⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (7 : ℚ) / 451, (22 : ℚ) / 1063, (88 : ℚ) / 3189, (19 : ℚ) / 493, (10 : ℚ) / 169, (23 : ℚ) / 235], (11660 : ℚ) / 79, ⟨295, 18, (15 : ℚ) / 79⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493], (30383 : ℚ) / 212, ⟨286, 18, (67 : ℚ) / 106⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (17 : ℚ) / 174], (11048 : ℚ) / 73, ⟨302, 18, (50 : ℚ) / 73⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (18 : ℚ) / 341, (24 : ℚ) / 341], (74833 : ℚ) / 492, ⟨304, 18, (49 : ℚ) / 246⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (20 : ℚ) / 587, (80 : ℚ) / 1761, (55 : ℚ) / 908], (28877 : ℚ) / 192, ⟨300, 18, (77 : ℚ) / 96⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (4 : ℚ) / 389, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201, (10 : ℚ) / 169], (9829 : ℚ) / 66, ⟨297, 18, (28 : ℚ) / 33⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (7 : ℚ) / 451, (22 : ℚ) / 1063, (88 : ℚ) / 3189, (19 : ℚ) / 493, (10 : ℚ) / 169], (14537 : ℚ) / 98, ⟨296, 18, (33 : ℚ) / 49⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393], (17599 : ℚ) / 118, ⟨298, 18, (17 : ℚ) / 59⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393], (27783 : ℚ) / 184, ⟨301, 18, (91 : ℚ) / 92⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (19 : ℚ) / 297], (48563007 : ℚ) / 326656, ⟨297, 20, (54591 : ℚ) / 163328⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (6 : ℚ) / 173, (8 : ℚ) / 173], (8187 : ℚ) / 55, ⟨297, 18, (39 : ℚ) / 55⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (4 : ℚ) / 389, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201], (7863 : ℚ) / 53, ⟨296, 18, (38 : ℚ) / 53⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (7 : ℚ) / 451, (22 : ℚ) / 1063, (88 : ℚ) / 3189, (19 : ℚ) / 493], (52281 : ℚ) / 356, ⟨293, 18, (127 : ℚ) / 178⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59], (6356 : ℚ) / 45, ⟨282, 18, (22 : ℚ) / 45⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59], (24209 : ℚ) / 166, ⟨291, 18, (56 : ℚ) / 83⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (17 : ℚ) / 401], (11019 : ℚ) / 76, ⟨289, 18, (37 : ℚ) / 38⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (4 : ℚ) / 389, (5 : ℚ) / 218, (10 : ℚ) / 327], (4033 : ℚ) / 28, ⟨288, 18, (1 : ℚ) / 14⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (7 : ℚ) / 451, (22 : ℚ) / 1063, (88 : ℚ) / 3189], (20645 : ℚ) / 142, ⟨290, 18, (55 : ℚ) / 71⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327], (8067 : ℚ) / 59, ⟨273, 18, (27 : ℚ) / 59⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327], (14043 : ℚ) / 100, ⟨280, 18, (43 : ℚ) / 50⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (4 : ℚ) / 389, (8 : ℚ) / 285], (9349 : ℚ) / 68, ⟨274, 18, (33 : ℚ) / 34⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 365, (8 : ℚ) / 365], (13873 : ℚ) / 98, ⟨283, 18, (6 : ℚ) / 49⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[17/16, 9/8]` (`B ≤ 156.6014`). -/
theorem cells_11_BG_baseLcm_i2_ok :
            cells_11_BG_baseLcm_i2.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def cells_11_BG_baseLcm_i3 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2771, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (83521 : ℚ) / 324900, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (27 : ℚ) / 269, (36 : ℚ) / 269], (12847 : ℚ) / 82, ⟨313, 18, (14 : ℚ) / 41⟩⟩,
  ⟨2, 8, 15, (90750 : ℚ) / 2771, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (17 : ℚ) / 371, (30 : ℚ) / 491, (40 : ℚ) / 491, (34 : ℚ) / 313], (20501 : ℚ) / 134, ⟨305, 18, (66 : ℚ) / 67⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 133, (15 : ℚ) / 136], (20445 : ℚ) / 133, ⟨307, 18, (59 : ℚ) / 133⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (31 : ℚ) / 599, (57 : ℚ) / 826, (18 : ℚ) / 185], (16049 : ℚ) / 106, ⟨302, 18, (43 : ℚ) / 53⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (12 : ℚ) / 359, (16 : ℚ) / 359, (23 : ℚ) / 387, (18 : ℚ) / 185], (15061 : ℚ) / 100, ⟨301, 18, (11 : ℚ) / 50⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (17 : ℚ) / 1684, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409, (15 : ℚ) / 259, (18 : ℚ) / 185], (70271 : ℚ) / 474, ⟨296, 18, (119 : ℚ) / 237⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (15 : ℚ) / 983, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 291, (15 : ℚ) / 259, (18 : ℚ) / 185], (5629 : ℚ) / 38, ⟨296, 18, (5 : ℚ) / 19⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291], (26888 : ℚ) / 187, ⟨287, 18, (107 : ℚ) / 187⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (9 : ℚ) / 94], (15789 : ℚ) / 104, ⟨303, 18, (33 : ℚ) / 52⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (31 : ℚ) / 599, (57 : ℚ) / 826], (1831 : ℚ) / 12, ⟨305, 18, (1 : ℚ) / 6⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (12 : ℚ) / 359, (16 : ℚ) / 359, (23 : ℚ) / 387], (11619 : ℚ) / 77, ⟨301, 18, (61 : ℚ) / 77⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (17 : ℚ) / 1684, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409, (15 : ℚ) / 259], (1046 : ℚ) / 7, ⟨298, 18, (6 : ℚ) / 7⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (15 : ℚ) / 983, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 291, (15 : ℚ) / 259], (6549 : ℚ) / 44, ⟨297, 18, (15 : ℚ) / 22⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40], (9718 : ℚ) / 65, ⟨299, 18, (1 : ℚ) / 65⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40], (18163 : ℚ) / 120, ⟨302, 18, (43 : ℚ) / 60⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (13 : ℚ) / 207], (4322 : ℚ) / 29, ⟨298, 18, (2 : ℚ) / 29⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (14 : ℚ) / 411, (56 : ℚ) / 1233], (17311 : ℚ) / 116, ⟨298, 18, (27 : ℚ) / 58⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (17 : ℚ) / 1684, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409], (6991 : ℚ) / 47, ⟨297, 18, (23 : ℚ) / 47⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (15 : ℚ) / 983, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 291], (21203 : ℚ) / 144, ⟨294, 18, (35 : ℚ) / 72⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899], (6368 : ℚ) / 45, ⟨283, 18, (1 : ℚ) / 45⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899], (15487 : ℚ) / 106, ⟨292, 18, (11 : ℚ) / 53⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (59 : ℚ) / 1415], (17431 : ℚ) / 120, ⟨290, 18, (31 : ℚ) / 60⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (17 : ℚ) / 1684, (16 : ℚ) / 709, (30 : ℚ) / 997], (13277 : ℚ) / 92, ⟨288, 18, (29 : ℚ) / 46⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (15 : ℚ) / 983, (7 : ℚ) / 344, (7 : ℚ) / 258], (99345 : ℚ) / 682, ⟨291, 18, (114 : ℚ) / 341⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831], (1506 : ℚ) / 11, ⟨273, 18, (9 : ℚ) / 11⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831], (8296 : ℚ) / 59, ⟨281, 18, (13 : ℚ) / 59⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (17 : ℚ) / 1684, (11 : ℚ) / 398], (8398 : ℚ) / 61, ⟨275, 18, (21 : ℚ) / 61⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 371, (8 : ℚ) / 371], (22395 : ℚ) / 158, ⟨283, 18, (38 : ℚ) / 79⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[9/8, 5/4]` (`B ≤ 156.6707`). -/
theorem cells_11_BG_baseLcm_i3_ok :
            cells_11_BG_baseLcm_i3.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def cells_11_BG_baseLcm_i4 : List CellRow := [
  ⟨2, 8, 15, (242000 : ℚ) / 8237, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (15 : ℚ) / 148, (5 : ℚ) / 37], (14093 : ℚ) / 90, ⟨313, 18, (8 : ℚ) / 45⟩⟩,
  ⟨2, 8, 15, (242000 : ℚ) / 8237, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 283, (28 : ℚ) / 457, (54 : ℚ) / 661, (72 : ℚ) / 661], (22599 : ℚ) / 148, ⟨305, 18, (29 : ℚ) / 74⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (11 : ℚ) / 137, (44 : ℚ) / 411], (2318 : ℚ) / 15, ⟨309, 18, (1 : ℚ) / 15⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (13 : ℚ) / 258, (17 : ℚ) / 253, (21 : ℚ) / 223], (10200 : ℚ) / 67, ⟨304, 18, (32 : ℚ) / 67⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259, (21 : ℚ) / 223], (14843 : ℚ) / 98, ⟨302, 18, (45 : ℚ) / 49⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (8 : ℚ) / 807, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302, (21 : ℚ) / 223], (70069 : ℚ) / 470, ⟨298, 18, (39 : ℚ) / 235⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 799, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603, (8 : ℚ) / 217, (17 : ℚ) / 302, (21 : ℚ) / 223], (37243 : ℚ) / 250, ⟨297, 18, (118 : ℚ) / 125⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (7076 : ℚ) / 49, ⟨288, 18, (40 : ℚ) / 49⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444], [(1 : ℚ) / 799, (7 : ℚ) / 793, (19 : ℚ) / 1614, (9 : ℚ) / 551, (12 : ℚ) / 491, (15 : ℚ) / 161], (15855 : ℚ) / 104, ⟨304, 18, (47 : ℚ) / 52⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[5/4, 23/16]` (`B ≤ 156.5889`). -/
theorem cells_11_BG_baseLcm_i4_ok :
            cells_11_BG_baseLcm_i4.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def cells_11_BG_baseLcm_i5 : List CellRow := [
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (36481 : ℚ) / 152100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (19 : ℚ) / 184, (19 : ℚ) / 138], (11121 : ℚ) / 71, ⟨313, 18, (19 : ℚ) / 71⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316, (36481 : ℚ) / 152100, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (31 : ℚ) / 692, (31 : ℚ) / 519, (37 : ℚ) / 443, (148 : ℚ) / 1329], (10824 : ℚ) / 71, ⟨304, 18, (64 : ℚ) / 71⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (17689 : ℚ) / 125316, (36481 : ℚ) / 152100], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (37 : ℚ) / 480, (37 : ℚ) / 360], (17427 : ℚ) / 112, ⟨311, 18, (11 : ℚ) / 56⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316, (36481 : ℚ) / 152100], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (31 : ℚ) / 692, (31 : ℚ) / 519, (15 : ℚ) / 152], (3933209 : ℚ) / 25600, ⟨307, 20, (3609 : ℚ) / 12800⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316, (36481 : ℚ) / 152100], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (14 : ℚ) / 479, (26 : ℚ) / 667, (25 : ℚ) / 481, (15 : ℚ) / 152], (13781 : ℚ) / 90, ⟨306, 18, (11 : ℚ) / 45⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316, (36481 : ℚ) / 152100], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 249, (20 : ℚ) / 747, (80 : ℚ) / 2241, (107 : ℚ) / 2248, (15 : ℚ) / 152], (16567 : ℚ) / 110, ⟨301, 18, (12 : ℚ) / 55⟩⟩,
  ⟨3, 7, 165, (1996500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316, (36481 : ℚ) / 152100], [(1 : ℚ) / 799, (27 : ℚ) / 1891, (19 : ℚ) / 998, (13 : ℚ) / 512, (4 : ℚ) / 115, (16 : ℚ) / 345, (15 : ℚ) / 152], (9179 : ℚ) / 61, ⟨300, 18, (58 : ℚ) / 61⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428], (15731 : ℚ) / 108, ⟨291, 18, (17 : ℚ) / 54⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (17689 : ℚ) / 125316], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (25 : ℚ) / 308], (17885 : ℚ) / 116, ⟨308, 18, (21 : ℚ) / 58⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (31 : ℚ) / 692, (31 : ℚ) / 519], (621 : ℚ) / 4, ⟨310, 18, (1 : ℚ) / 2⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (14 : ℚ) / 479, (26 : ℚ) / 667, (25 : ℚ) / 481], (10615 : ℚ) / 69, ⟨307, 18, (47 : ℚ) / 69⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316], [(1 : ℚ) / 799, (4 : ℚ) / 411, (5 : ℚ) / 249, (20 : ℚ) / 747, (80 : ℚ) / 2241, (107 : ℚ) / 2248], (27095 : ℚ) / 178, ⟨304, 18, (39 : ℚ) / 89⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (17689 : ℚ) / 125316], [(1 : ℚ) / 799, (27 : ℚ) / 1891, (19 : ℚ) / 998, (13 : ℚ) / 512, (4 : ℚ) / 115, (16 : ℚ) / 345], (7126 : ℚ) / 47, ⟨303, 18, (11 : ℚ) / 47⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257], (4076 : ℚ) / 27, ⟨301, 18, (25 : ℚ) / 27⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257], (9016 : ℚ) / 59, ⟨305, 18, (37 : ℚ) / 59⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (8 : ℚ) / 137], (5569 : ℚ) / 37, ⟨301, 18, (1 : ℚ) / 37⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (2 : ℚ) / 63, (8 : ℚ) / 189], (29545 : ℚ) / 196, ⟨301, 18, (47 : ℚ) / 98⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (4 : ℚ) / 411, (11 : ℚ) / 538, (22 : ℚ) / 807, (88 : ℚ) / 2421], (29431 : ℚ) / 196, ⟨300, 18, (31 : ℚ) / 98⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (27 : ℚ) / 1891, (19 : ℚ) / 998, (13 : ℚ) / 512, (15 : ℚ) / 428], (6694 : ℚ) / 45, ⟨297, 18, (23 : ℚ) / 45⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383], (14259 : ℚ) / 100, ⟨285, 18, (9 : ℚ) / 50⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383], (15307 : ℚ) / 104, ⟨294, 18, (19 : ℚ) / 52⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (11 : ℚ) / 282], (2049 : ℚ) / 14, ⟨292, 18, (5 : ℚ) / 7⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (4 : ℚ) / 411, (8 : ℚ) / 381, (32 : ℚ) / 1143], (6103 : ℚ) / 42, ⟨290, 18, (13 : ℚ) / 21⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (27 : ℚ) / 1891, (19 : ℚ) / 998, (13 : ℚ) / 512], (8072 : ℚ) / 55, ⟨293, 18, (29 : ℚ) / 55⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977], (12663 : ℚ) / 92, ⟨275, 18, (13 : ℚ) / 46⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977], (15265 : ℚ) / 108, ⟨282, 18, (37 : ℚ) / 54⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (4 : ℚ) / 411, (48 : ℚ) / 1873], (19637 : ℚ) / 142, ⟨276, 18, (41 : ℚ) / 71⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (29 : ℚ) / 1913, (19 : ℚ) / 940], (10399 : ℚ) / 73, ⟨284, 18, (66 : ℚ) / 73⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 15/8]` (`B ≤ 156.6338`). -/
theorem cells_11_BG_baseLcm_i5_ok :
            cells_11_BG_baseLcm_i5.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def cells_11_BG_baseLcm_i6 : List CellRow := [
  ⟨2, 8, 15, (33000 : ℚ) / 1937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (3969 : ℚ) / 17956, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (19 : ℚ) / 903, (14 : ℚ) / 437, (11 : ℚ) / 103, (44 : ℚ) / 309], (8618 : ℚ) / 55, ⟨313, 18, (21 : ℚ) / 55⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 1937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116, (3969 : ℚ) / 17956, (1423249 : ℚ) / 4235364], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (18 : ℚ) / 407, (22 : ℚ) / 373, (9 : ℚ) / 107, (10 : ℚ) / 87], (14567 : ℚ) / 96, ⟨303, 18, (23 : ℚ) / 48⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (124609 : ℚ) / 910116, (3969 : ℚ) / 17956], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (19 : ℚ) / 903, (27 : ℚ) / 379, (19 : ℚ) / 200], (6426 : ℚ) / 41, ⟨313, 18, (19 : ℚ) / 41⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116, (3969 : ℚ) / 17956], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (18 : ℚ) / 407, (22 : ℚ) / 373, (9 : ℚ) / 107], (7409 : ℚ) / 48, ⟨308, 18, (17 : ℚ) / 24⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116, (3969 : ℚ) / 17956], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (13 : ℚ) / 458, (19 : ℚ) / 502, (27 : ℚ) / 535, (9 : ℚ) / 107], (23601 : ℚ) / 154, ⟨306, 18, (39 : ℚ) / 77⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116, (3969 : ℚ) / 17956], [(1 : ℚ) / 799, (4 : ℚ) / 411, (4 : ℚ) / 217, (16 : ℚ) / 651, (33 : ℚ) / 1007, (20 : ℚ) / 399, (9 : ℚ) / 107], (9208 : ℚ) / 61, ⟨301, 18, (55 : ℚ) / 61⟩⟩,
  ⟨3, 7, 165, (3993000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116, (3969 : ℚ) / 17956], [(1 : ℚ) / 799, (8 : ℚ) / 615, (20 : ℚ) / 1153, (38 : ℚ) / 1643, (14 : ℚ) / 437, (20 : ℚ) / 399, (9 : ℚ) / 107], (36603 : ℚ) / 242, ⟨302, 18, (61 : ℚ) / 121⟩⟩,
  ⟨4, 6, 55, (1331000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (19 : ℚ) / 903, (14 : ℚ) / 437], (16579 : ℚ) / 112, ⟨296, 18, (3 : ℚ) / 56⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (124609 : ℚ) / 910116], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (19 : ℚ) / 903, (23 : ℚ) / 280], (16847 : ℚ) / 108, ⟨311, 18, (53 : ℚ) / 54⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (18 : ℚ) / 407, (22 : ℚ) / 373], (7678 : ℚ) / 49, ⟨313, 18, (19 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1125, (27225000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (13 : ℚ) / 458, (19 : ℚ) / 502, (27 : ℚ) / 535], (13459 : ℚ) / 87, ⟨309, 18, (35 : ℚ) / 87⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116], [(1 : ℚ) / 799, (4 : ℚ) / 411, (4 : ℚ) / 217, (16 : ℚ) / 651, (33 : ℚ) / 1007, (20 : ℚ) / 399], (4752 : ℚ) / 31, ⟨306, 18, (18 : ℚ) / 31⟩⟩,
  ⟨4, 6, 1485, (35937000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900, (124609 : ℚ) / 910116], [(1 : ℚ) / 799, (8 : ℚ) / 615, (20 : ℚ) / 1153, (38 : ℚ) / 1643, (14 : ℚ) / 437, (20 : ℚ) / 399], (18681 : ℚ) / 122, ⟨306, 18, (15 : ℚ) / 61⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (19 : ℚ) / 903], (2905 : ℚ) / 19, ⟨305, 18, (15 : ℚ) / 19⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (19 : ℚ) / 903], (16403 : ℚ) / 106, ⟨309, 18, (26 : ℚ) / 53⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (11881 : ℚ) / 136900], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (6 : ℚ) / 113], (8839 : ℚ) / 58, ⟨304, 18, (23 : ℚ) / 29⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (17 : ℚ) / 596, (7 : ℚ) / 184], (10969 : ℚ) / 72, ⟨304, 18, (25 : ℚ) / 36⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900], [(1 : ℚ) / 799, (4 : ℚ) / 411, (4 : ℚ) / 217, (16 : ℚ) / 651, (33 : ℚ) / 1007], (21869 : ℚ) / 144, ⟨303, 18, (53 : ℚ) / 72⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284, (11881 : ℚ) / 136900], [(1 : ℚ) / 799, (8 : ℚ) / 615, (20 : ℚ) / 1153, (38 : ℚ) / 1643, (14 : ℚ) / 437], (16285 : ℚ) / 108, ⟨301, 18, (31 : ℚ) / 54⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713], (2879 : ℚ) / 20, ⟨287, 18, (9 : ℚ) / 10⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713], (24361 : ℚ) / 164, ⟨297, 18, (7 : ℚ) / 82⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (89401 : ℚ) / 1633284], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739, (24 : ℚ) / 695], (8995 : ℚ) / 61, ⟨294, 18, (56 : ℚ) / 61⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284], [(1 : ℚ) / 799, (4 : ℚ) / 411, (3 : ℚ) / 160, (1 : ℚ) / 40], (21397 : ℚ) / 146, ⟨293, 18, (8 : ℚ) / 73⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (89401 : ℚ) / 1633284], [(1 : ℚ) / 799, (8 : ℚ) / 615, (20 : ℚ) / 1153, (38 : ℚ) / 1643], (12309 : ℚ) / 83, ⟨296, 18, (50 : ℚ) / 83⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (13255 : ℚ) / 96, ⟨276, 18, (7 : ℚ) / 48⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (4395 : ℚ) / 31, ⟨283, 18, (17 : ℚ) / 31⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (4 : ℚ) / 411, (15 : ℚ) / 661], (6531 : ℚ) / 47, ⟨277, 18, (43 : ℚ) / 47⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (17 : ℚ) / 1223, (45 : ℚ) / 2428], (14484 : ℚ) / 101, ⟨286, 18, (82 : ℚ) / 101⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 13/4]` (`B ≤ 156.7317`). -/
theorem cells_11_BG_baseLcm_i6_ok :
            cells_11_BG_baseLcm_i6.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def cells_11_BG_baseLcm_i7 : List CellRow := [
  ⟨2, 8, 15, (72600 : ℚ) / 10039, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (529 : ℚ) / 2916, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 442, (10 : ℚ) / 663, (18 : ℚ) / 895, (2 : ℚ) / 67, (19 : ℚ) / 194, (17 : ℚ) / 128], (22921 : ℚ) / 148, ⟨309, 18, (55 : ℚ) / 74⟩⟩,
  ⟨2, 8, 15, (72600 : ℚ) / 10039, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (3 : ℚ) / 263, (4 : ℚ) / 263, (6 : ℚ) / 167, (8 : ℚ) / 167, (29 : ℚ) / 454, (17 : ℚ) / 128], (10745 : ℚ) / 71, ⟨302, 18, (48 : ℚ) / 71⟩⟩,
  ⟨3, 7, 105, (847000 : ℚ) / 8369, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 442, (10 : ℚ) / 663, (18 : ℚ) / 895, (23 : ℚ) / 420, (13 : ℚ) / 178], (9550 : ℚ) / 61, ⟨313, 18, (7 : ℚ) / 61⟩⟩,
  ⟨3, 7, 105, (847000 : ℚ) / 8369, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (3 : ℚ) / 263, (4 : ℚ) / 263, (6 : ℚ) / 167, (8 : ℚ) / 167, (29 : ℚ) / 454], (13463 : ℚ) / 87, ⟨309, 18, (43 : ℚ) / 87⟩⟩,
  ⟨3, 7, 135, (1089000 : ℚ) / 8369, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 533, (9 : ℚ) / 362, (6 : ℚ) / 181, (8 : ℚ) / 181, (27 : ℚ) / 458], (7083 : ℚ) / 46, ⟨307, 18, (22 : ℚ) / 23⟩⟩,
  ⟨3, 7, 135, (1089000 : ℚ) / 8369, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (13 : ℚ) / 719, (23 : ℚ) / 954, (46 : ℚ) / 1431, (166 : ℚ) / 3873, (331 : ℚ) / 5792], (16513 : ℚ) / 108, ⟨305, 18, (43 : ℚ) / 54⟩⟩,
  ⟨3, 7, 165, (1331000 : ℚ) / 8369, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764, (529 : ℚ) / 2916], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 269, (19 : ℚ) / 333], (18445 : ℚ) / 122, ⟨302, 18, (23 : ℚ) / 61⟩⟩,
  ⟨4, 6, 55, (665500 : ℚ) / 6279, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 442, (10 : ℚ) / 663, (18 : ℚ) / 895, (2 : ℚ) / 67], (5976 : ℚ) / 41, ⟨291, 18, (21 : ℚ) / 41⟩⟩,
  ⟨4, 6, 600, (2420000 : ℚ) / 2093, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 442, (10 : ℚ) / 663, (18 : ℚ) / 895, (22 : ℚ) / 311], (23123 : ℚ) / 150, ⟨308, 18, (23 : ℚ) / 75⟩⟩,
  ⟨4, 6, 1029, (592900 : ℚ) / 299, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (3 : ℚ) / 263, (4 : ℚ) / 263, (4 : ℚ) / 103, (13 : ℚ) / 251], (18770 : ℚ) / 121, ⟨310, 18, (30 : ℚ) / 121⟩⟩,
  ⟨4, 6, 1125, (4537500 : ℚ) / 2093, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 533, (2 : ℚ) / 79, (8 : ℚ) / 237, (14 : ℚ) / 311], (19351 : ℚ) / 126, ⟨307, 18, (10 : ℚ) / 63⟩⟩,
  ⟨4, 6, 1323, (762300 : ℚ) / 299, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 387, (13 : ℚ) / 539, (21 : ℚ) / 653, (25 : ℚ) / 583], (14737 : ℚ) / 96, ⟨307, 18, (1 : ℚ) / 48⟩⟩,
  ⟨4, 6, 1485, (5989500 : ℚ) / 2093, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764, (11 : ℚ) / 269], (151333 : ℚ) / 1000, ⟨302, 18, (333 : ℚ) / 500⟩⟩,
  ⟨5, 5, 3125, (6875000 : ℚ) / 571, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 442, (10 : ℚ) / 663, (18 : ℚ) / 895], (5489 : ℚ) / 36, ⟨304, 18, (17 : ℚ) / 18⟩⟩,
  ⟨5, 5, 4375, (9625000 : ℚ) / 571, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (5 : ℚ) / 442, (10 : ℚ) / 663, (18 : ℚ) / 895], (14815 : ℚ) / 96, ⟨308, 18, (31 : ℚ) / 48⟩⟩,
  ⟨5, 5, 7203, (15846600 : ℚ) / 571, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (3 : ℚ) / 263, (4 : ℚ) / 263, (9 : ℚ) / 181], (29791 : ℚ) / 196, ⟨303, 18, (97 : ℚ) / 98⟩⟩,
  ⟨5, 5, 11025, (24255000 : ℚ) / 571, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 533, (11 : ℚ) / 406, (22 : ℚ) / 609], (56597 : ℚ) / 372, ⟨304, 18, (53 : ℚ) / 186⟩⟩,
  ⟨5, 5, 15309, (33679800 : ℚ) / 571, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 377, (13 : ℚ) / 525, (7 : ℚ) / 212], (23261 : ℚ) / 152, ⟨306, 18, (5 : ℚ) / 76⟩⟩,
  ⟨5, 5, 14553, (32016600 : ℚ) / 571, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 315, (16 : ℚ) / 945, (17 : ℚ) / 753, (23 : ℚ) / 764], (5254 : ℚ) / 35, ⟨300, 18, (8 : ℚ) / 35⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (3 : ℚ) / 263, (4 : ℚ) / 263], (6827 : ℚ) / 47, ⟨290, 18, (24 : ℚ) / 47⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (3 : ℚ) / 263, (4 : ℚ) / 263], (16783 : ℚ) / 112, ⟨299, 18, (39 : ℚ) / 56⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 533, (28 : ℚ) / 839], (18171 : ℚ) / 122, ⟨297, 18, (54 : ℚ) / 61⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (11 : ℚ) / 552, (11 : ℚ) / 414], (15521 : ℚ) / 104, ⟨298, 18, (25 : ℚ) / 52⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (8 : ℚ) / 627, (9 : ℚ) / 529, (12 : ℚ) / 529], (10300 : ℚ) / 69, ⟨298, 18, (38 : ℚ) / 69⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 533], (17003 : ℚ) / 122, ⟨278, 18, (45 : ℚ) / 61⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 533], (14307 : ℚ) / 100, ⟨286, 18, (7 : ℚ) / 50⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(1 : ℚ) / 900, (265225 : ℚ) / 37527876, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (10 : ℚ) / 1679, (7 : ℚ) / 263], (13295 : ℚ) / 94, ⟨282, 18, (41 : ℚ) / 47⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(1 : ℚ) / 900, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (11 : ℚ) / 788, (11 : ℚ) / 591], (10225 : ℚ) / 71, ⟨288, 18, (2 : ℚ) / 71⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/4, 11/2]` (`B ≤ 156.5574`). -/
theorem cells_11_BG_baseLcm_i7_ok :
            cells_11_BG_baseLcm_i7.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
          decide +kernel

def tables_11_BG_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (1 : ℚ), cells_11_BG_baseLcm_i0⟩,
  ⟨(1 : ℚ), (17 : ℚ) / 16, cells_11_BG_baseLcm_i1⟩,
  ⟨(17 : ℚ) / 16, (9 : ℚ) / 8, cells_11_BG_baseLcm_i2⟩,
  ⟨(9 : ℚ) / 8, (5 : ℚ) / 4, cells_11_BG_baseLcm_i3⟩,
  ⟨(5 : ℚ) / 4, (23 : ℚ) / 16, cells_11_BG_baseLcm_i4⟩,
  ⟨(23 : ℚ) / 16, (15 : ℚ) / 8, cells_11_BG_baseLcm_i5⟩,
  ⟨(15 : ℚ) / 8, (13 : ℚ) / 4, cells_11_BG_baseLcm_i6⟩,
  ⟨(13 : ℚ) / 4, (11 : ℚ) / 2, cells_11_BG_baseLcm_i7⟩
]

theorem tables_11_BG_baseLcm_cover :
    checkWCover 11 (tables_11_BG_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_BG_baseLcm_all_ok :
    ∀ t ∈ tables_11_BG_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_BG_baseLcm) = true := by
  intro t ht
  simp only [tables_11_BG_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_11_BG_baseLcm_i0_ok
  · exact cells_11_BG_baseLcm_i1_ok
  · exact cells_11_BG_baseLcm_i2_ok
  · exact cells_11_BG_baseLcm_i3_ok
  · exact cells_11_BG_baseLcm_i4_ok
  · exact cells_11_BG_baseLcm_i5_ok
  · exact cells_11_BG_baseLcm_i6_ok
  · exact cells_11_BG_baseLcm_i7_ok

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `BG/baseLcm/p_gt_12`
    (`D = 27720`, `B_scen = 156.7364`, `B_target = 156.7495`,
    `34` primes in `[17..173]`). -/
    theorem lonelyRunnerPosInt_W_11_BG_baseLcm_p_gt_12 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11)
(hD : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
        (hq : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_11_BG_baseLcm_p_gt_12.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_11_BG_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_11 : ℝ) →
          (∀ q ∈ primes_11_BG_baseLcm_p_gt_12.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_11_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_11 tables_11_BG_baseLcm
        StagedCellsLow.B_allok_11 B_target_11_BG_baseLcm B_scen_11_BG_baseLcm 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_p_gt_12
        157 1 25 100 modulus_11_BG_baseLcm_p_gt_12 primes_11_BG_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_BG_baseLcm
        StagedCellsLow.allokCells_ok_11 tables_11_BG_baseLcm_cover tables_11_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `BG/baseLcm/B47`
    (`D = 27720`, `B_scen = 156.7364`, `B_target = 156.7495`,
    `31` primes in `[47..199]`). -/
    theorem lonelyRunnerPosInt_W_11_BG_baseLcm_B47 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11)
(hD : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
        (hq : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_11_BG_baseLcm_B47.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_11_BG_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_11 : ℝ) →
          (∀ q ∈ primes_11_BG_baseLcm_B47.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_11_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_11 tables_11_BG_baseLcm
        StagedCellsLow.B_allok_11 B_target_11_BG_baseLcm B_scen_11_BG_baseLcm 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_B47
        157 4 62 1000 modulus_11_BG_baseLcm_B47 primes_11_BG_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_BG_baseLcm
        StagedCellsLow.allokCells_ok_11 tables_11_BG_baseLcm_cover tables_11_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `BG/baseLcm/B137`
    (`D = 27720`, `B_scen = 156.7364`, `B_target = 156.7495`,
    `28` primes in `[137..281]`). -/
    theorem lonelyRunnerPosInt_W_11_BG_baseLcm_B137 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11)
(hD : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
        (hq : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_11_BG_baseLcm_B137.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_11_BG_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_11 : ℝ) →
          (∀ q ∈ primes_11_BG_baseLcm_B137.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_11_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_11 tables_11_BG_baseLcm
        StagedCellsLow.B_allok_11 B_target_11_BG_baseLcm B_scen_11_BG_baseLcm 27720 B_target_11_BG_baseLcm primes_11_BG_baseLcm_B137
        157 1 25 100 modulus_11_BG_baseLcm_B137 primes_11_BG_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_BG_baseLcm
        StagedCellsLow.allokCells_ok_11 tables_11_BG_baseLcm_cover tables_11_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_BG_baseLcm

/-! ### `n = 12` (`k = 13`) Track `BG` / `baseLcm` (`D = 360360`, `B_scen = 195.0882`, `B_target = 195.104`, `12` intervals) -/

section Track_12_BG_baseLcm

def B_scen_12_BG_baseLcm : ℚ := (6633 : ℚ) / 34
def B_target_12_BG_baseLcm : ℚ := (24388 : ℚ) / 125
theorem B_scen_le_target_12_BG_baseLcm : B_scen_12_BG_baseLcm ≤ B_target_12_BG_baseLcm := by decide +kernel

/-- `BG/baseLcm` prime list `p_gt_13` (`41` primes, `[17..211]`). -/
def primes_12_BG_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211
]
def NQ_12_BG_baseLcm_p_gt_13 : ℕ := 54804647046127552039146886827691998933771805616704936710443884522053144659698697
def modulus_12_BG_baseLcm_p_gt_13 : ℕ := 19749402609542524652826972137227088735774007872035790992975558226367071209569022450920

theorem primes_12_BG_baseLcm_p_gt_13_prod_eq : (primes_12_BG_baseLcm_p_gt_13.prod : ℕ) = NQ_12_BG_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_BG_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_p_gt_13 196 1 89 100 modulus_12_BG_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_BG_baseLcm_p_gt_13 :
    (B_target_12_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_BG_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_p_gt_13 196 1 89 100 modulus_12_BG_baseLcm_p_gt_13
    primes_12_BG_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `BG/baseLcm` prime list `B157` (`34` primes, `[157..349]`). -/
def primes_12_BG_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349
]
def NQ_12_BG_baseLcm_B157 : ℕ := 1160781312866063274240078954787884327001414823082807285326192548611862440510885707
def modulus_12_BG_baseLcm_B157 : ℕ := 418299153904414561505154852147361996078229845646120433340146746817770749062502773374520

theorem primes_12_BG_baseLcm_B157_prod_eq : (primes_12_BG_baseLcm_B157.prod : ℕ) = NQ_12_BG_baseLcm_B157 := by decide +kernel

theorem primes_12_BG_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_B157 196 1 89 100 modulus_12_BG_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_BG_baseLcm_B157 :
    (B_target_12_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_BG_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_B157 196 1 89 100 modulus_12_BG_baseLcm_B157
    primes_12_BG_baseLcm_B157_primeCert_ok).2.2.2

/-- `BG/baseLcm` prime list `B167` (`33` primes, `[167..353]`). -/
def primes_12_BG_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353
]
def NQ_12_BG_baseLcm_B167 : ℕ := 16011715190563883232650067251773012677562402115909146642184594961509415087348781
def modulus_12_BG_baseLcm_B167 : ℕ := 5769981686071600961717778234848922848486387226489020083977640640329532820877006721160

theorem primes_12_BG_baseLcm_B167_prod_eq : (primes_12_BG_baseLcm_B167.prod : ℕ) = NQ_12_BG_baseLcm_B167 := by decide +kernel

theorem primes_12_BG_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_B167 196 16 56 1000 modulus_12_BG_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_BG_baseLcm_B167 :
    (B_target_12_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_BG_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_B167 196 16 56 1000 modulus_12_BG_baseLcm_B167
    primes_12_BG_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_BG_baseLcm_i0 : List CellRow := [
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1454436 : ℚ) / 8862529, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (17 : ℚ) / 213, (28 : ℚ) / 263], (27273 : ℚ) / 140, ⟨389, 18, (43 : ℚ) / 70⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (17 : ℚ) / 336, (11 : ℚ) / 163, (16 : ℚ) / 171], (13279 : ℚ) / 69, ⟨384, 18, (62 : ℚ) / 69⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (3 : ℚ) / 91, (4 : ℚ) / 91, (16 : ℚ) / 273, (16 : ℚ) / 171], (13620 : ℚ) / 71, ⟨383, 18, (47 : ℚ) / 71⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (16 : ℚ) / 287, (16 : ℚ) / 171], (8154 : ℚ) / 43, ⟨379, 18, (11 : ℚ) / 43⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (16 : ℚ) / 287, (16 : ℚ) / 171], (17327 : ℚ) / 92, ⟨376, 18, (31 : ℚ) / 46⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529, (6522916 : ℚ) / 25310961], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (16 : ℚ) / 287, (16 : ℚ) / 171], (209627 : ℚ) / 1120, ⟨374, 18, (187 : ℚ) / 560⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379], (16055 : ℚ) / 86, ⟨373, 18, (16 : ℚ) / 43⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (19 : ℚ) / 205], (24837 : ℚ) / 128, ⟨388, 18, (5 : ℚ) / 64⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (17 : ℚ) / 336, (11 : ℚ) / 163], (14820 : ℚ) / 77, ⟨384, 18, (72 : ℚ) / 77⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (3 : ℚ) / 91, (4 : ℚ) / 91, (16 : ℚ) / 273], (26161 : ℚ) / 136, ⟨384, 18, (49 : ℚ) / 68⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (16 : ℚ) / 287], (19391 : ℚ) / 102, ⟨380, 18, (11 : ℚ) / 51⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (16 : ℚ) / 287], (15483 : ℚ) / 82, ⟨377, 18, (26 : ℚ) / 41⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (11 : ℚ) / 1013, (15 : ℚ) / 1036, (5 : ℚ) / 259, (6 : ℚ) / 233, (14 : ℚ) / 379, (16 : ℚ) / 287], (21529 : ℚ) / 114, ⟨377, 18, (40 : ℚ) / 57⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (7516 : ℚ) / 39, ⟨385, 18, (17 : ℚ) / 39⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (7263 : ℚ) / 38, ⟨382, 18, (5 : ℚ) / 19⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[1/2, 13/8]` (`B ≤ 194.8071`). -/
theorem cells_12_BG_baseLcm_i0_ok :
            cells_12_BG_baseLcm_i0.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i1 : List CellRow := [
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (1444804 : ℚ) / 9018009, (6482116 : ℚ) / 25836889], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (13 : ℚ) / 167, (30 : ℚ) / 289], (19843 : ℚ) / 102, ⟨389, 18, (4 : ℚ) / 51⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009, (6482116 : ℚ) / 25836889], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (5 : ℚ) / 101, (20 : ℚ) / 303, (30 : ℚ) / 331], (18829 : ℚ) / 98, ⟨384, 18, (13 : ℚ) / 49⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009, (6482116 : ℚ) / 25836889], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (21 : ℚ) / 652, (7 : ℚ) / 163, (13 : ℚ) / 227, (30 : ℚ) / 331], (22595 : ℚ) / 118, ⟨382, 18, (57 : ℚ) / 59⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009, (6482116 : ℚ) / 25836889], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (3 : ℚ) / 139, (4 : ℚ) / 139, (16 : ℚ) / 417, (16 : ℚ) / 289, (30 : ℚ) / 331], (16283 : ℚ) / 86, ⟨378, 18, (29 : ℚ) / 43⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009, (6482116 : ℚ) / 25836889], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309, (16 : ℚ) / 289, (30 : ℚ) / 331], (25933 : ℚ) / 138, ⟨375, 18, (58 : ℚ) / 69⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009, (6482116 : ℚ) / 25836889], [(1 : ℚ) / 1015, (1 : ℚ) / 95, (4 : ℚ) / 285, (16 : ℚ) / 855, (13 : ℚ) / 521, (11 : ℚ) / 309, (16 : ℚ) / 289, (30 : ℚ) / 331], (12707 : ℚ) / 68, ⟨373, 18, (25 : ℚ) / 34⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (11 : ℚ) / 309], (22541 : ℚ) / 120, ⟨375, 18, (41 : ℚ) / 60⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (96 : ℚ) / 1055], (37651 : ℚ) / 193, ⟨390, 18, (32 : ℚ) / 193⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (5 : ℚ) / 101, (20 : ℚ) / 303], (12962 : ℚ) / 67, ⟨386, 18, (62 : ℚ) / 67⟩⟩,
  ⟨4, 7, 735, (2880 : ℚ), [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (21 : ℚ) / 652, (7 : ℚ) / 163, (13 : ℚ) / 227], (7153 : ℚ) / 37, ⟨386, 18, (24 : ℚ) / 37⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (3 : ℚ) / 139, (4 : ℚ) / 139, (16 : ℚ) / 417, (16 : ℚ) / 289], (5925 : ℚ) / 31, ⟨382, 18, (8 : ℚ) / 31⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309, (16 : ℚ) / 289], (12521 : ℚ) / 66, ⟨379, 18, (14 : ℚ) / 33⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (1 : ℚ) / 95, (4 : ℚ) / 285, (16 : ℚ) / 855, (13 : ℚ) / 521, (11 : ℚ) / 309, (16 : ℚ) / 289], (34745 : ℚ) / 183, ⟨379, 18, (133 : ℚ) / 183⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (17235 : ℚ) / 89, ⟨387, 18, (27 : ℚ) / 89⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (32267 : ℚ) / 168, ⟨384, 18, (11 : ℚ) / 84⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (8 : ℚ) / 133], (13771 : ℚ) / 72, ⟨382, 18, (19 : ℚ) / 36⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (11 : ℚ) / 333, (27 : ℚ) / 613], (33403 : ℚ) / 172, ⟨388, 18, (35 : ℚ) / 86⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (3 : ℚ) / 139, (4 : ℚ) / 139, (16 : ℚ) / 417], (17627 : ℚ) / 92, ⟨383, 18, (9 : ℚ) / 46⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309], (9811 : ℚ) / 52, ⟨377, 18, (9 : ℚ) / 26⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (1 : ℚ) / 95, (4 : ℚ) / 285, (16 : ℚ) / 855, (13 : ℚ) / 521, (11 : ℚ) / 309], (13193 : ℚ) / 70, ⟨376, 18, (33 : ℚ) / 35⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591], (13671 : ℚ) / 74, ⟨369, 18, (18 : ℚ) / 37⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591], (33603 : ℚ) / 178, ⟨377, 18, (50 : ℚ) / 89⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (9 : ℚ) / 217], (32121 : ℚ) / 170, ⟨377, 18, (76 : ℚ) / 85⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (13 : ℚ) / 571, (17 : ℚ) / 560], (30543 : ℚ) / 164, ⟨372, 18, (39 : ℚ) / 82⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221], (31539 : ℚ) / 170, ⟨371, 18, (4 : ℚ) / 85⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (1 : ℚ) / 95, (4 : ℚ) / 285, (16 : ℚ) / 855, (13 : ℚ) / 521], (25831 : ℚ) / 140, ⟨369, 18, (1 : ℚ) / 70⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601], (24879 : ℚ) / 140, ⟨355, 18, (29 : ℚ) / 70⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601], (16676 : ℚ) / 91, ⟨366, 18, (46 : ℚ) / 91⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (1 : ℚ) / 35], (8762 : ℚ) / 49, ⟨357, 18, (31 : ℚ) / 49⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (7 : ℚ) / 453, (15 : ℚ) / 728], (27737 : ℚ) / 150, ⟨369, 18, (62 : ℚ) / 75⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (7 : ℚ) / 659, (5 : ℚ) / 353, (17 : ℚ) / 900], (26859 : ℚ) / 146, ⟨367, 18, (68 : ℚ) / 73⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811], (15516 : ℚ) / 91, ⟨341, 18, (1 : ℚ) / 91⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811], (3449 : ℚ) / 20, ⟨344, 18, (9 : ℚ) / 10⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (5 : ℚ) / 656, (7 : ℚ) / 366], (23491 : ℚ) / 134, ⟨350, 18, (41 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (4 : ℚ) / 349, (7 : ℚ) / 458], (9407 : ℚ) / 54, ⟨348, 18, (11 : ℚ) / 27⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 31/16]` (`B ≤ 195.0829`). -/
theorem cells_12_BG_baseLcm_i1_ok :
            cells_12_BG_baseLcm_i1.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i2 : List CellRow := [
  ⟨3, 8, 63, (725760 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (1435204 : ℚ) / 9174841, (1612900 : ℚ) / 6558721], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (3 : ℚ) / 125, (19 : ℚ) / 249, (23 : ℚ) / 226], (18257 : ℚ) / 94, ⟨388, 18, (21 : ℚ) / 47⟩⟩,
  ⟨3, 8, 63, (725760 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841, (1612900 : ℚ) / 6558721], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (18 : ℚ) / 373, (13 : ℚ) / 202, (17 : ℚ) / 190], (9975 : ℚ) / 52, ⟨383, 18, (17 : ℚ) / 26⟩⟩,
  ⟨3, 8, 81, (933120 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841, (1612900 : ℚ) / 6558721], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (11 : ℚ) / 350, (22 : ℚ) / 525, (29 : ℚ) / 519, (17 : ℚ) / 190], (30591 : ℚ) / 160, ⟨382, 18, (31 : ℚ) / 80⟩⟩,
  ⟨3, 8, 81, (933120 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841, (1612900 : ℚ) / 6558721], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (10 : ℚ) / 471, (16 : ℚ) / 565, (27 : ℚ) / 715, (21 : ℚ) / 394, (17 : ℚ) / 190], (23437 : ℚ) / 124, ⟨378, 18, (1 : ℚ) / 62⟩⟩,
  ⟨3, 8, 99, (1140480 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841, (1612900 : ℚ) / 6558721], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 347, (20 : ℚ) / 1041, (27 : ℚ) / 1054, (3 : ℚ) / 85, (21 : ℚ) / 394, (17 : ℚ) / 190], (59641 : ℚ) / 318, ⟨375, 18, (16 : ℚ) / 159⟩⟩,
  ⟨3, 8, 99, (1140480 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841, (1612900 : ℚ) / 6558721], [(1 : ℚ) / 1015, (21 : ℚ) / 2038, (9 : ℚ) / 655, (7 : ℚ) / 382, (13 : ℚ) / 532, (3 : ℚ) / 85, (21 : ℚ) / 394, (17 : ℚ) / 190], (19775 : ℚ) / 106, ⟨373, 18, (6 : ℚ) / 53⟩⟩,
  ⟨4, 7, 55, (88000 : ℚ) / 471, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (3 : ℚ) / 125, (3 : ℚ) / 85], (6005 : ℚ) / 32, ⟨375, 18, (5 : ℚ) / 16⟩⟩,
  ⟨4, 7, 470, (752000 : ℚ) / 471, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (1435204 : ℚ) / 9174841], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (3 : ℚ) / 125, (7 : ℚ) / 79], (33541 : ℚ) / 172, ⟨390, 18, (1 : ℚ) / 86⟩⟩,
  ⟨4, 7, 525, (280000 : ℚ) / 157, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (18 : ℚ) / 373, (13 : ℚ) / 202], (15085 : ℚ) / 78, ⟨386, 18, (31 : ℚ) / 39⟩⟩,
  ⟨4, 7, 735, (392000 : ℚ) / 157, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (11 : ℚ) / 350, (22 : ℚ) / 525, (29 : ℚ) / 519], (21067 : ℚ) / 109, ⟨386, 18, (60 : ℚ) / 109⟩⟩,
  ⟨4, 7, 729, (388800 : ℚ) / 157, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (10 : ℚ) / 471, (16 : ℚ) / 565, (27 : ℚ) / 715, (21 : ℚ) / 394], (33241 : ℚ) / 174, ⟨382, 18, (7 : ℚ) / 87⟩⟩,
  ⟨4, 7, 891, (475200 : ℚ) / 157, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 347, (20 : ℚ) / 1041, (27 : ℚ) / 1054, (3 : ℚ) / 85, (21 : ℚ) / 394], (32229 : ℚ) / 170, ⟨379, 18, (14 : ℚ) / 85⟩⟩,
  ⟨4, 7, 1089, (580800 : ℚ) / 157, [(79524 : ℚ) / 80694289, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049, (1435204 : ℚ) / 9174841], [(1 : ℚ) / 1015, (21 : ℚ) / 2038, (9 : ℚ) / 655, (7 : ℚ) / 382, (13 : ℚ) / 532, (3 : ℚ) / 85, (21 : ℚ) / 394], (26571 : ℚ) / 140, ⟨379, 18, (41 : ℚ) / 70⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (3 : ℚ) / 125], (13599 : ℚ) / 70, ⟨388, 18, (19 : ℚ) / 35⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (3 : ℚ) / 125], (10405 : ℚ) / 54, ⟨385, 18, (10 : ℚ) / 27⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603, (15 : ℚ) / 253], (17649 : ℚ) / 92, ⟨383, 18, (31 : ℚ) / 46⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (4 : ℚ) / 123, (16 : ℚ) / 369], (13633 : ℚ) / 70, ⟨389, 18, (18 : ℚ) / 35⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (10 : ℚ) / 471, (16 : ℚ) / 565, (27 : ℚ) / 715], (26515 : ℚ) / 138, ⟨384, 18, (19 : ℚ) / 69⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 347, (20 : ℚ) / 1041, (27 : ℚ) / 1054, (3 : ℚ) / 85], (23079 : ℚ) / 122, ⟨378, 18, (21 : ℚ) / 61⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (21 : ℚ) / 2038, (9 : ℚ) / 655, (7 : ℚ) / 382, (13 : ℚ) / 532, (3 : ℚ) / 85], (44611 : ℚ) / 236, ⟨378, 18, (7 : ℚ) / 118⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603], (13707 : ℚ) / 74, ⟨370, 18, (17 : ℚ) / 37⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (10 : ℚ) / 603], (21955 : ℚ) / 116, ⟨378, 18, (31 : ℚ) / 58⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138, (11 : ℚ) / 271], (9851 : ℚ) / 52, ⟨378, 18, (23 : ℚ) / 26⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (7 : ℚ) / 314, (14 : ℚ) / 471], (9337 : ℚ) / 50, ⟨373, 18, (12 : ℚ) / 25⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 347, (20 : ℚ) / 1041, (27 : ℚ) / 1054], (12832 : ℚ) / 69, ⟨371, 18, (65 : ℚ) / 69⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1015, (21 : ℚ) / 2038, (9 : ℚ) / 655, (7 : ℚ) / 382, (13 : ℚ) / 532], (13691 : ℚ) / 74, ⟨370, 18, (1 : ℚ) / 37⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138], (17095 : ℚ) / 96, ⟨356, 18, (7 : ℚ) / 48⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (13 : ℚ) / 1138], (13955 : ℚ) / 76, ⟨367, 18, (9 : ℚ) / 38⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529, (3678724 : ℚ) / 83997225], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828, (7 : ℚ) / 250], (19173 : ℚ) / 107, ⟨358, 18, (40 : ℚ) / 107⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 265, (16 : ℚ) / 795], (20005 : ℚ) / 108, ⟨370, 18, (25 : ℚ) / 54⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721, (3678724 : ℚ) / 83997225], [(1 : ℚ) / 1015, (13 : ℚ) / 1249, (18 : ℚ) / 1297, (24 : ℚ) / 1297], (171799 : ℚ) / 932, ⟨368, 18, (311 : ℚ) / 466⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828], (9050 : ℚ) / 53, ⟨341, 18, (27 : ℚ) / 53⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (139876 : ℚ) / 8862529], [(1 : ℚ) / 1015, (4 : ℚ) / 631, (7 : ℚ) / 828], (54573 : ℚ) / 316, ⟨345, 18, (63 : ℚ) / 158⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2965284 : ℚ) / 108972721], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (11 : ℚ) / 590], (37907 : ℚ) / 216, ⟨350, 18, (107 : ℚ) / 108⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (139876 : ℚ) / 8862529, (2965284 : ℚ) / 108972721], [(1 : ℚ) / 1015, (1 : ℚ) / 89, (4 : ℚ) / 267], (12211 : ℚ) / 70, ⟨348, 18, (31 : ℚ) / 35⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[31/16, 35/16]` (`B ≤ 195.0058`). -/
theorem cells_12_BG_baseLcm_i2_ok :
            cells_12_BG_baseLcm_i2.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i3 : List CellRow := [
  ⟨3, 8, 63, (1209600 : ℚ) / 11861, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5731236 : ℚ) / 36857041, (6441444 : ℚ) / 26368225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (8 : ℚ) / 337, (23 : ℚ) / 303, (25 : ℚ) / 247], (17411 : ℚ) / 90, ⟨386, 18, (41 : ℚ) / 45⟩⟩,
  ⟨3, 8, 63, (1209600 : ℚ) / 11861, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041, (6441444 : ℚ) / 26368225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (11 : ℚ) / 229, (18 : ℚ) / 281, (15 : ℚ) / 169], (17384 : ℚ) / 91, ⟨382, 18, (6 : ℚ) / 91⟩⟩,
  ⟨3, 8, 81, (1555200 : ℚ) / 11861, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041, (6441444 : ℚ) / 26368225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (53 : ℚ) / 1695, (141 : ℚ) / 3382, (94 : ℚ) / 1691, (15 : ℚ) / 169], (97853 : ℚ) / 514, ⟨380, 18, (193 : ℚ) / 257⟩⟩,
  ⟨3, 8, 81, (1555200 : ℚ) / 11861, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041, (6441444 : ℚ) / 26368225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (3 : ℚ) / 143, (4 : ℚ) / 143, (16 : ℚ) / 429, (13 : ℚ) / 243, (15 : ℚ) / 169], (941 : ℚ) / 5, ⟨376, 18, (2 : ℚ) / 5⟩⟩,
  ⟨3, 8, 99, (1900800 : ℚ) / 11861, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041, (6441444 : ℚ) / 26368225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 281, (3 : ℚ) / 158, (2 : ℚ) / 79, (16 : ℚ) / 459, (13 : ℚ) / 243, (15 : ℚ) / 169], (64055 : ℚ) / 343, ⟨373, 18, (171 : ℚ) / 343⟩⟩,
  ⟨3, 8, 99, (1900800 : ℚ) / 11861, [(79524 : ℚ) / 80694289, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041, (6441444 : ℚ) / 26368225], [(1 : ℚ) / 1015, (15 : ℚ) / 1471, (11 : ℚ) / 809, (7 : ℚ) / 386, (14 : ℚ) / 579, (16 : ℚ) / 459, (13 : ℚ) / 243, (15 : ℚ) / 169], (26011 : ℚ) / 140, ⟨371, 18, (41 : ℚ) / 70⟩⟩,
  ⟨4, 7, 55, (1584000 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (8 : ℚ) / 337, (16 : ℚ) / 459], (5803 : ℚ) / 31, ⟨374, 18, (12 : ℚ) / 31⟩⟩,
  ⟨4, 7, 470, (13536000 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5731236 : ℚ) / 36857041], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (8 : ℚ) / 337, (19 : ℚ) / 215], (12447 : ℚ) / 64, ⟨388, 18, (31 : ℚ) / 32⟩⟩,
  ⟨4, 7, 525, (15120000 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (11 : ℚ) / 229, (18 : ℚ) / 281], (3857 : ℚ) / 20, ⟨385, 18, (7 : ℚ) / 10⟩⟩,
  ⟨4, 7, 735, (21168000 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (53 : ℚ) / 1695, (141 : ℚ) / 3382, (94 : ℚ) / 1691], (22739 : ℚ) / 118, ⟨385, 18, (24 : ℚ) / 59⟩⟩,
  ⟨4, 7, 729, (20995200 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (3 : ℚ) / 143, (4 : ℚ) / 143, (16 : ℚ) / 429, (13 : ℚ) / 243], (13524 : ℚ) / 71, ⟨380, 18, (68 : ℚ) / 71⟩⟩,
  ⟨4, 7, 891, (25660800 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 281, (3 : ℚ) / 158, (2 : ℚ) / 79, (16 : ℚ) / 459, (13 : ℚ) / 243], (20037 : ℚ) / 106, ⟨378, 18, (3 : ℚ) / 53⟩⟩,
  ⟨4, 7, 1089, (31363200 : ℚ) / 9721, [(79524 : ℚ) / 80694289, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089, (5731236 : ℚ) / 36857041], [(1 : ℚ) / 1015, (15 : ℚ) / 1471, (11 : ℚ) / 809, (7 : ℚ) / 386, (14 : ℚ) / 579, (16 : ℚ) / 459, (13 : ℚ) / 243], (5489 : ℚ) / 29, ⟨378, 18, (16 : ℚ) / 29⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (8 : ℚ) / 337], (31907 : ℚ) / 164, ⟨389, 18, (9 : ℚ) / 82⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (8 : ℚ) / 337], (6175 : ℚ) / 32, ⟨385, 18, (15 : ℚ) / 16⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (5044516 : ℚ) / 49463089], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731, (15 : ℚ) / 256], (87225 : ℚ) / 454, ⟨384, 18, (57 : ℚ) / 227⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (9 : ℚ) / 280, (3 : ℚ) / 70], (7217 : ℚ) / 37, ⟨390, 18, (4 : ℚ) / 37⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (3 : ℚ) / 143, (4 : ℚ) / 143, (16 : ℚ) / 429], (21551 : ℚ) / 112, ⟨384, 18, (47 : ℚ) / 56⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 281, (3 : ℚ) / 158, (2 : ℚ) / 79, (16 : ℚ) / 459], (29177 : ℚ) / 154, ⟨378, 18, (71 : ℚ) / 77⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225, (5044516 : ℚ) / 49463089], [(1 : ℚ) / 1015, (15 : ℚ) / 1471, (11 : ℚ) / 809, (7 : ℚ) / 386, (14 : ℚ) / 579, (16 : ℚ) / 459], (8521 : ℚ) / 45, ⟨378, 18, (32 : ℚ) / 45⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731], (7047 : ℚ) / 38, ⟨370, 18, (17 : ℚ) / 19⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (12 : ℚ) / 731], (25391 : ℚ) / 134, ⟨378, 18, (65 : ℚ) / 67⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (272484 : ℚ) / 4060225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423, (11 : ℚ) / 274], (36795 : ℚ) / 194, ⟨379, 18, (32 : ℚ) / 97⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (5 : ℚ) / 227, (20 : ℚ) / 681], (6917 : ℚ) / 37, ⟨373, 18, (33 : ℚ) / 37⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 281, (3 : ℚ) / 158, (2 : ℚ) / 79], (23087 : ℚ) / 124, ⟨372, 18, (23 : ℚ) / 62⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481, (272484 : ℚ) / 4060225], [(1 : ℚ) / 1015, (15 : ℚ) / 1471, (11 : ℚ) / 809, (7 : ℚ) / 386, (14 : ℚ) / 579], (24455 : ℚ) / 132, ⟨370, 18, (35 : ℚ) / 66⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423], (13189 : ℚ) / 74, ⟨356, 18, (17 : ℚ) / 37⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (16 : ℚ) / 1423], (16356 : ℚ) / 89, ⟨367, 18, (49 : ℚ) / 89⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (3663396 : ℚ) / 84474481], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 217], (6635 : ℚ) / 37, ⟨358, 18, (24 : ℚ) / 37⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (13 : ℚ) / 872, (7 : ℚ) / 352], (8342 : ℚ) / 45, ⟨370, 18, (34 : ℚ) / 45⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225, (3663396 : ℚ) / 84474481], [(1 : ℚ) / 1015, (20 : ℚ) / 1941, (9 : ℚ) / 655, (7 : ℚ) / 382], (14761 : ℚ) / 80, ⟨369, 18, (1 : ℚ) / 40⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070], (26989 : ℚ) / 158, ⟨341, 18, (50 : ℚ) / 79⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070], (11575 : ℚ) / 67, ⟨345, 18, (35 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2951524 : ℚ) / 109516225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 272], (19665 : ℚ) / 112, ⟨351, 18, (9 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2232036 : ℚ) / 142110241, (2951524 : ℚ) / 109516225], [(1 : ℚ) / 1015, (8 : ℚ) / 719, (5 : ℚ) / 337], (23391 : ℚ) / 134, ⟨349, 18, (8 : ℚ) / 67⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[35/16, 37/16]` (`B ≤ 195.0541`). -/
theorem cells_12_BG_baseLcm_i3_ok :
            cells_12_BG_baseLcm_i3.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i4 : List CellRow := [
  ⟨3, 8, 63, (604800 : ℚ) / 6509, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5712100 : ℚ) / 37173409, (401956 : ℚ) / 1656369], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 331, (57 : ℚ) / 566], (10823 : ℚ) / 56, ⟨386, 18, (15 : ℚ) / 28⟩⟩,
  ⟨3, 8, 63, (604800 : ℚ) / 6509, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409, (401956 : ℚ) / 1656369], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (12 : ℚ) / 253, (16 : ℚ) / 253, (17 : ℚ) / 191], (9161 : ℚ) / 48, ⟨381, 18, (17 : ℚ) / 24⟩⟩,
  ⟨3, 8, 81, (777600 : ℚ) / 6509, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409, (401956 : ℚ) / 1656369], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (13 : ℚ) / 421, (7 : ℚ) / 170, (14 : ℚ) / 255, (17 : ℚ) / 191], (21303 : ℚ) / 112, ⟨380, 18, (23 : ℚ) / 56⟩⟩,
  ⟨3, 8, 81, (777600 : ℚ) / 6509, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409, (401956 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (4 : ℚ) / 193, (11 : ℚ) / 398, (15 : ℚ) / 407, (19 : ℚ) / 360, (17 : ℚ) / 191], (10527 : ℚ) / 56, ⟨375, 18, (27 : ℚ) / 28⟩⟩,
  ⟨3, 8, 99, (950400 : ℚ) / 6509, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409, (401956 : ℚ) / 1656369], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726, (19 : ℚ) / 360, (17 : ℚ) / 191], (44397 : ℚ) / 238, ⟨373, 18, (10 : ℚ) / 119⟩⟩,
  ⟨3, 8, 99, (950400 : ℚ) / 6509, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409, (401956 : ℚ) / 1656369], [(1 : ℚ) / 1015, (11 : ℚ) / 1090, (7 : ℚ) / 520, (7 : ℚ) / 390, (14 : ℚ) / 585, (25 : ℚ) / 726, (19 : ℚ) / 360, (17 : ℚ) / 191], (14107 : ℚ) / 76, ⟨371, 18, (9 : ℚ) / 38⟩⟩,
  ⟨4, 7, 55, (99000 : ℚ) / 647, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 726], (124301 : ℚ) / 664, ⟨374, 18, (133 : ℚ) / 332⟩⟩,
  ⟨4, 7, 470, (846000 : ℚ) / 647, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213, (15 : ℚ) / 172], (33259 : ℚ) / 171, ⟨388, 18, (170 : ℚ) / 171⟩⟩,
  ⟨4, 7, 525, (945000 : ℚ) / 647, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (12 : ℚ) / 253, (16 : ℚ) / 253], (16201 : ℚ) / 84, ⟨385, 18, (31 : ℚ) / 42⟩⟩,
  ⟨4, 7, 735, (1323000 : ℚ) / 647, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (13 : ℚ) / 421, (7 : ℚ) / 170, (14 : ℚ) / 255], (12913 : ℚ) / 67, ⟨385, 18, (31 : ℚ) / 67⟩⟩,
  ⟨4, 7, 729, (1312200 : ℚ) / 647, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (4 : ℚ) / 193, (11 : ℚ) / 398, (15 : ℚ) / 407, (19 : ℚ) / 360], (16189 : ℚ) / 85, ⟨380, 18, (78 : ℚ) / 85⟩⟩,
  ⟨4, 7, 891, (1603800 : ℚ) / 647, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726, (19 : ℚ) / 360], (10207 : ℚ) / 54, ⟨378, 18, (1 : ℚ) / 27⟩⟩,
  ⟨4, 7, 1089, (1960200 : ℚ) / 647, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (11 : ℚ) / 1090, (7 : ℚ) / 520, (7 : ℚ) / 390, (14 : ℚ) / 585, (25 : ℚ) / 726, (19 : ℚ) / 360], (38617 : ℚ) / 204, ⟨378, 18, (61 : ℚ) / 102⟩⟩,
  ⟨5, 6, 3125, (60000000 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213], (36577 : ℚ) / 188, ⟨389, 18, (11 : ℚ) / 94⟩⟩,
  ⟨5, 6, 2399, (46060800 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213], (6947 : ℚ) / 36, ⟨385, 18, (17 : ℚ) / 18⟩⟩,
  ⟨5, 6, 5145, (98784000 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (15 : ℚ) / 259], (7301 : ℚ) / 38, ⟨384, 18, (5 : ℚ) / 19⟩⟩,
  ⟨5, 6, 12005, (230496000 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (11 : ℚ) / 346, (22 : ℚ) / 519], (16385 : ℚ) / 84, ⟨390, 18, (5 : ℚ) / 42⟩⟩,
  ⟨5, 6, 10935, (209952000 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (4 : ℚ) / 193, (11 : ℚ) / 398, (15 : ℚ) / 407], (16353 : ℚ) / 85, ⟨384, 18, (66 : ℚ) / 85⟩⟩,
  ⟨5, 6, 10395, (199584000 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726], (25385 : ℚ) / 134, ⟨378, 18, (59 : ℚ) / 67⟩⟩,
  ⟨5, 6, 11979, (229996800 : ℚ) / 3961, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (11 : ℚ) / 1090, (7 : ℚ) / 520, (7 : ℚ) / 390, (14 : ℚ) / 585, (25 : ℚ) / 726], (20073 : ℚ) / 106, ⟨378, 18, (39 : ℚ) / 53⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554], (10213 : ℚ) / 55, ⟨371, 18, (21 : ℚ) / 55⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554], (13281 : ℚ) / 70, ⟨379, 18, (16 : ℚ) / 35⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (17 : ℚ) / 428], (18991 : ℚ) / 100, ⟨379, 18, (41 : ℚ) / 50⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (16 : ℚ) / 735, (53 : ℚ) / 1826], (14036 : ℚ) / 75, ⟨374, 18, (22 : ℚ) / 75⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239], (23859 : ℚ) / 128, ⟨372, 18, (51 : ℚ) / 64⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (11 : ℚ) / 1090, (7 : ℚ) / 520, (7 : ℚ) / 390, (14 : ℚ) / 585], (8348 : ℚ) / 45, ⟨371, 18, (1 : ℚ) / 45⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90], (23907 : ℚ) / 134, ⟨356, 18, (55 : ℚ) / 67⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90], (20971 : ℚ) / 114, ⟨367, 18, (52 : ℚ) / 57⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 293], (17587 : ℚ) / 98, ⟨358, 18, (45 : ℚ) / 49⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 543, (21 : ℚ) / 1069], (25231 : ℚ) / 136, ⟨371, 18, (3 : ℚ) / 68⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (1 : ℚ) / 98, (2 : ℚ) / 147, (8 : ℚ) / 441], (17915 : ℚ) / 97, ⟨369, 18, (37 : ℚ) / 97⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239], (39985 : ℚ) / 234, ⟨341, 18, (88 : ℚ) / 117⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239], (18319 : ℚ) / 106, ⟨345, 18, (34 : ℚ) / 53⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (6 : ℚ) / 331], (23539 : ℚ) / 134, ⟨351, 18, (22 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (5 : ℚ) / 454, (10 : ℚ) / 681], (24805 : ℚ) / 142, ⟨349, 18, (26 : ℚ) / 71⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[37/16, 39/16]` (`B ≤ 195.0595`). -/
theorem cells_12_BG_baseLcm_i4_ok :
            cells_12_BG_baseLcm_i4.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i5 : List CellRow := [
  ⟨3, 8, 63, (3628800 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (13 : ℚ) / 560, (23 : ℚ) / 309, (27 : ℚ) / 272], (8501 : ℚ) / 44, ⟨386, 18, (9 : ℚ) / 22⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (17 : ℚ) / 363, (68 : ℚ) / 1089, (12 : ℚ) / 137], (23659 : ℚ) / 124, ⟨381, 18, (37 : ℚ) / 62⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (14 : ℚ) / 459, (17 : ℚ) / 418, (25 : ℚ) / 461, (12 : ℚ) / 137], (4754 : ℚ) / 25, ⟨380, 18, (8 : ℚ) / 25⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 342, (14 : ℚ) / 513, (27 : ℚ) / 742, (14 : ℚ) / 269, (12 : ℚ) / 137], (6199 : ℚ) / 33, ⟨375, 18, (23 : ℚ) / 33⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (10 : ℚ) / 719, (13 : ℚ) / 701, (43 : ℚ) / 1739, (13 : ℚ) / 382, (14 : ℚ) / 269, (12 : ℚ) / 137], (19019 : ℚ) / 102, ⟨372, 18, (47 : ℚ) / 51⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (8 : ℚ) / 801, (11 : ℚ) / 826, (10 : ℚ) / 563, (40 : ℚ) / 1689, (13 : ℚ) / 382, (14 : ℚ) / 269, (12 : ℚ) / 137], (5753 : ℚ) / 31, ⟨371, 18, (5 : ℚ) / 31⟩⟩,
  ⟨4, 7, 55, (396000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (13 : ℚ) / 560, (13 : ℚ) / 382], (11233 : ℚ) / 60, ⟨374, 18, (13 : ℚ) / 30⟩⟩,
  ⟨4, 7, 470, (3384000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (13 : ℚ) / 560, (13 : ℚ) / 151], (19063 : ℚ) / 98, ⟨389, 18, (2 : ℚ) / 49⟩⟩,
  ⟨4, 7, 525, (3780000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (17 : ℚ) / 363, (68 : ℚ) / 1089], (56327 : ℚ) / 292, ⟨385, 18, (117 : ℚ) / 146⟩⟩,
  ⟨4, 7, 735, (5292000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (14 : ℚ) / 459, (17 : ℚ) / 418, (25 : ℚ) / 461], (22940 : ℚ) / 119, ⟨385, 18, (65 : ℚ) / 119⟩⟩,
  ⟨4, 7, 729, (5248800 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 342, (14 : ℚ) / 513, (27 : ℚ) / 742, (14 : ℚ) / 269], (15233 : ℚ) / 80, ⟨380, 18, (33 : ℚ) / 40⟩⟩,
  ⟨4, 7, 891, (6415200 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (10 : ℚ) / 719, (13 : ℚ) / 701, (43 : ℚ) / 1739, (13 : ℚ) / 382, (14 : ℚ) / 269], (23061 : ℚ) / 122, ⟨378, 18, (3 : ℚ) / 61⟩⟩,
  ⟨4, 7, 1089, (7840800 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (8 : ℚ) / 801, (11 : ℚ) / 826, (10 : ℚ) / 563, (40 : ℚ) / 1689, (13 : ℚ) / 382, (14 : ℚ) / 269], (12497 : ℚ) / 66, ⟨378, 18, (23 : ℚ) / 33⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (13 : ℚ) / 560], (21590 : ℚ) / 111, ⟨389, 18, (1 : ℚ) / 111⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (13 : ℚ) / 560], (21221 : ℚ) / 110, ⟨385, 18, (46 : ℚ) / 55⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (5008644 : ℚ) / 50197225], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373, (15 : ℚ) / 262], (26507 : ℚ) / 138, ⟨384, 18, (11 : ℚ) / 69⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (11 : ℚ) / 350, (22 : ℚ) / 525], (11311 : ℚ) / 58, ⟨390, 18, (1 : ℚ) / 29⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 342, (14 : ℚ) / 513, (27 : ℚ) / 742], (5960 : ℚ) / 31, ⟨384, 18, (16 : ℚ) / 31⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (10 : ℚ) / 719, (13 : ℚ) / 701, (43 : ℚ) / 1739, (13 : ℚ) / 382], (15149 : ℚ) / 80, ⟨378, 18, (29 : ℚ) / 40⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521, (5008644 : ℚ) / 50197225], [(1 : ℚ) / 1015, (8 : ℚ) / 801, (11 : ℚ) / 826, (10 : ℚ) / 563, (40 : ℚ) / 1689, (13 : ℚ) / 382], (568 : ℚ) / 3, ⟨378, 18, (2 : ℚ) / 3⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373], (28261 : ℚ) / 152, ⟨371, 18, (65 : ℚ) / 76⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (6 : ℚ) / 373], (27355 : ℚ) / 144, ⟨379, 18, (67 : ℚ) / 72⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (100 : ℚ) / 1521], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727, (9 : ℚ) / 229], (10078 : ℚ) / 53, ⟨380, 18, (16 : ℚ) / 53⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 326, (13 : ℚ) / 454], (5432 : ℚ) / 29, ⟨374, 18, (18 : ℚ) / 29⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (10 : ℚ) / 719, (13 : ℚ) / 701, (43 : ℚ) / 1739], (14742 : ℚ) / 79, ⟨373, 18, (17 : ℚ) / 79⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049, (100 : ℚ) / 1521], [(1 : ℚ) / 1015, (8 : ℚ) / 801, (11 : ℚ) / 826, (10 : ℚ) / 563, (40 : ℚ) / 1689], (10217 : ℚ) / 55, ⟨371, 18, (29 : ℚ) / 55⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727], (32503 : ℚ) / 182, ⟨357, 18, (16 : ℚ) / 91⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289], [(1 : ℚ) / 1015, (5 : ℚ) / 808, (5 : ℚ) / 606, (8 : ℚ) / 727], (37195 : ℚ) / 202, ⟨368, 18, (27 : ℚ) / 101⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3632836 : ℚ) / 85433049], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239, (5 : ℚ) / 186], (6823 : ℚ) / 38, ⟨359, 18, (2 : ℚ) / 19⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (7 : ℚ) / 481, (28 : ℚ) / 1443], (19681 : ℚ) / 106, ⟨371, 18, (18 : ℚ) / 53⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289, (3632836 : ℚ) / 85433049], [(1 : ℚ) / 1015, (1 : ℚ) / 99, (4 : ℚ) / 297, (16 : ℚ) / 891], (27731 : ℚ) / 150, ⟨369, 18, (56 : ℚ) / 75⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239], (39985 : ℚ) / 234, ⟨341, 18, (88 : ℚ) / 117⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239], (18319 : ℚ) / 106, ⟨345, 18, (34 : ℚ) / 53⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2924100 : ℚ) / 110607289], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (22 : ℚ) / 1231], (112831 : ℚ) / 642, ⟨351, 18, (160 : ℚ) / 321⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (556516 : ℚ) / 35605089, (2924100 : ℚ) / 110607289], [(1 : ℚ) / 1015, (7 : ℚ) / 642, (9 : ℚ) / 619], (13285 : ℚ) / 76, ⟨349, 18, (23 : ℚ) / 38⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[39/16, 21/8]` (`B ≤ 195.0172`). -/
theorem cells_12_BG_baseLcm_i5_ok :
            cells_12_BG_baseLcm_i5.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i6 : List CellRow := [
  ⟨3, 8, 63, (3628800 : ℚ) / 48691, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (10 : ℚ) / 433, (22 : ℚ) / 295, (18 : ℚ) / 181], (12901 : ℚ) / 67, ⟨385, 18, (7 : ℚ) / 67⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 48691, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (13 : ℚ) / 277, (43 : ℚ) / 687, (12 : ℚ) / 137], (42965 : ℚ) / 226, ⟨380, 18, (25 : ℚ) / 113⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 48691, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (4 : ℚ) / 131, (16 : ℚ) / 393, (19 : ℚ) / 350, (12 : ℚ) / 137], (29175 : ℚ) / 154, ⟨378, 18, (69 : ℚ) / 77⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 48691, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304, (62 : ℚ) / 1179, (12 : ℚ) / 137], (5428 : ℚ) / 29, ⟨374, 18, (10 : ℚ) / 29⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 48691, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (7 : ℚ) / 207, (62 : ℚ) / 1179, (12 : ℚ) / 137], (28979 : ℚ) / 156, ⟨371, 18, (41 : ℚ) / 78⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 48691, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1015, (8 : ℚ) / 805, (11 : ℚ) / 830, (22 : ℚ) / 1245, (88 : ℚ) / 3735, (7 : ℚ) / 207, (62 : ℚ) / 1179, (12 : ℚ) / 137], (36979 : ℚ) / 200, ⟨369, 18, (79 : ℚ) / 100⟩⟩,
  ⟨4, 7, 55, (99000 : ℚ) / 761, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (10 : ℚ) / 433, (7 : ℚ) / 207], (16998 : ℚ) / 91, ⟨373, 18, (53 : ℚ) / 91⟩⟩,
  ⟨4, 7, 470, (846000 : ℚ) / 761, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (10 : ℚ) / 433, (7 : ℚ) / 81], (17075 : ℚ) / 88, ⟨388, 18, (3 : ℚ) / 44⟩⟩,
  ⟨4, 7, 525, (945000 : ℚ) / 761, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (13 : ℚ) / 277, (43 : ℚ) / 687], (23855 : ℚ) / 124, ⟨384, 18, (47 : ℚ) / 62⟩⟩,
  ⟨4, 7, 735, (1323000 : ℚ) / 761, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (4 : ℚ) / 131, (16 : ℚ) / 393, (19 : ℚ) / 350], (27873 : ℚ) / 145, ⟨384, 18, (66 : ℚ) / 145⟩⟩,
  ⟨4, 7, 729, (1312200 : ℚ) / 761, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304, (62 : ℚ) / 1179], (13673 : ℚ) / 72, ⟨379, 18, (29 : ℚ) / 36⟩⟩,
  ⟨4, 7, 891, (1603800 : ℚ) / 761, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (7 : ℚ) / 207, (62 : ℚ) / 1179], (27143 : ℚ) / 144, ⟨376, 18, (71 : ℚ) / 72⟩⟩,
  ⟨4, 7, 1089, (1960200 : ℚ) / 761, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1015, (8 : ℚ) / 805, (11 : ℚ) / 830, (22 : ℚ) / 1245, (88 : ℚ) / 3735, (7 : ℚ) / 207, (62 : ℚ) / 1179], (29835 : ℚ) / 158, ⟨377, 18, (52 : ℚ) / 79⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (10 : ℚ) / 433], (19457 : ℚ) / 100, ⟨389, 18, (7 : ℚ) / 50⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (10 : ℚ) / 433], (11772 : ℚ) / 61, ⟨385, 18, (59 : ℚ) / 61⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125, (7 : ℚ) / 123], (47269 : ℚ) / 246, ⟨384, 18, (37 : ℚ) / 123⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (1 : ℚ) / 32, (1 : ℚ) / 24], (6633 : ℚ) / 34, ⟨390, 18, (3 : ℚ) / 17⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304], (10194 : ℚ) / 53, ⟨384, 18, (36 : ℚ) / 53⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (7 : ℚ) / 207], (8524 : ℚ) / 45, ⟨378, 18, (38 : ℚ) / 45⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 12797, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (8 : ℚ) / 805, (11 : ℚ) / 830, (22 : ℚ) / 1245, (88 : ℚ) / 3735, (7 : ℚ) / 207], (21971 : ℚ) / 116, ⟨378, 18, (47 : ℚ) / 58⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125], (11349 : ℚ) / 61, ⟨372, 18, (6 : ℚ) / 61⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (2 : ℚ) / 125], (4372 : ℚ) / 23, ⟨380, 18, (4 : ℚ) / 23⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274, (12 : ℚ) / 307], (36913 : ℚ) / 194, ⟨380, 18, (53 : ℚ) / 97⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 515, (9 : ℚ) / 316], (7685 : ℚ) / 41, ⟨374, 18, (36 : ℚ) / 41⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (13817 : ℚ) / 74, ⟨373, 18, (16 : ℚ) / 37⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1015, (8 : ℚ) / 805, (11 : ℚ) / 830, (22 : ℚ) / 1245, (88 : ℚ) / 3735], (22492 : ℚ) / 121, ⟨371, 18, (93 : ℚ) / 121⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274], (5539 : ℚ) / 31, ⟨357, 18, (11 : ℚ) / 31⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1015, (5 : ℚ) / 812, (5 : ℚ) / 609, (3 : ℚ) / 274], (23949 : ℚ) / 130, ⟨368, 18, (29 : ℚ) / 65⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (8 : ℚ) / 299], (14192 : ℚ) / 79, ⟨359, 18, (23 : ℚ) / 79⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (6 : ℚ) / 415, (7 : ℚ) / 363], (25633 : ℚ) / 138, ⟨371, 18, (34 : ℚ) / 69⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1015, (2 : ℚ) / 199, (8 : ℚ) / 597, (22 : ℚ) / 1231], (14797 : ℚ) / 80, ⟨369, 18, (37 : ℚ) / 40⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (20171 : ℚ) / 118, ⟨341, 18, (52 : ℚ) / 59⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (16597 : ℚ) / 96, ⟨345, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 451], (43597 : ℚ) / 248, ⟨351, 18, (73 : ℚ) / 124⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1015, (6 : ℚ) / 553, (8 : ℚ) / 553], (13989 : ℚ) / 80, ⟨349, 18, (29 : ℚ) / 40⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/8, 43/16]` (`B ≤ 195.0882`). -/
theorem cells_12_BG_baseLcm_i6_ok :
            cells_12_BG_baseLcm_i6.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def prevCells_12_BG_baseLcm_i6_s3 : List CellRow := [
  ⟨3, 8, 63, (3628800 : ℚ) / 48691, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (10 : ℚ) / 433, (22 : ℚ) / 295, (18 : ℚ) / 181], (17371 : ℚ) / 90, ⟨386, 18, (1 : ℚ) / 45⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 48691, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (13 : ℚ) / 277, (43 : ℚ) / 687, (12 : ℚ) / 137], (13721 : ℚ) / 72, ⟨381, 18, (5 : ℚ) / 36⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 48691, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (4 : ℚ) / 131, (16 : ℚ) / 393, (19 : ℚ) / 350, (12 : ℚ) / 137], (8166 : ℚ) / 43, ⟨379, 18, (35 : ℚ) / 43⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 48691, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304, (62 : ℚ) / 1179, (12 : ℚ) / 137], (27769 : ℚ) / 148, ⟨375, 18, (19 : ℚ) / 74⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 48691, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (7 : ℚ) / 207, (62 : ℚ) / 1179, (12 : ℚ) / 137], (7635 : ℚ) / 41, ⟨372, 18, (18 : ℚ) / 41⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 48691, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129, (1602756 : ℚ) / 6692569], [(1 : ℚ) / 1107, (2 : ℚ) / 201, (8 : ℚ) / 603, (17 : ℚ) / 961, (23 : ℚ) / 975, (7 : ℚ) / 207, (62 : ℚ) / 1179, (12 : ℚ) / 137], (9084 : ℚ) / 49, ⟨370, 18, (38 : ℚ) / 49⟩⟩,
  ⟨4, 7, 55, (99000 : ℚ) / 761, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (10 : ℚ) / 433, (7 : ℚ) / 207], (749 : ℚ) / 4, ⟨374, 18, (1 : ℚ) / 2⟩⟩,
  ⟨4, 7, 470, (846000 : ℚ) / 761, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (10 : ℚ) / 433, (7 : ℚ) / 81], (13420 : ℚ) / 69, ⟨388, 18, (68 : ℚ) / 69⟩⟩,
  ⟨4, 7, 525, (945000 : ℚ) / 761, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (13 : ℚ) / 277, (43 : ℚ) / 687], (7135 : ℚ) / 37, ⟨385, 18, (25 : ℚ) / 37⟩⟩,
  ⟨4, 7, 735, (1323000 : ℚ) / 761, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (4 : ℚ) / 131, (16 : ℚ) / 393, (19 : ℚ) / 350], (9827 : ℚ) / 51, ⟨385, 18, (19 : ℚ) / 51⟩⟩,
  ⟨4, 7, 729, (1312200 : ℚ) / 761, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304, (62 : ℚ) / 1179], (10089 : ℚ) / 53, ⟨380, 18, (38 : ℚ) / 53⟩⟩,
  ⟨4, 7, 891, (1603800 : ℚ) / 761, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (7 : ℚ) / 207, (62 : ℚ) / 1179], (48749 : ℚ) / 258, ⟨377, 18, (116 : ℚ) / 129⟩⟩,
  ⟨4, 7, 1089, (1960200 : ℚ) / 761, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529, (5692996 : ℚ) / 37491129], [(1 : ℚ) / 1107, (2 : ℚ) / 201, (8 : ℚ) / 603, (17 : ℚ) / 961, (23 : ℚ) / 975, (7 : ℚ) / 207, (62 : ℚ) / 1179], (11170 : ℚ) / 59, ⟨378, 18, (38 : ℚ) / 59⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (10 : ℚ) / 433], (20283 : ℚ) / 104, ⟨390, 18, (3 : ℚ) / 52⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (10 : ℚ) / 433], (33659 : ℚ) / 174, ⟨386, 18, (77 : ℚ) / 87⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (7396 : ℚ) / 74529], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125, (7 : ℚ) / 123], (21187 : ℚ) / 110, ⟨385, 18, (12 : ℚ) / 55⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (1 : ℚ) / 32, (1 : ℚ) / 24], (12515 : ℚ) / 64, ⟨391, 18, (3 : ℚ) / 32⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304], (8483 : ℚ) / 44, ⟨385, 18, (13 : ℚ) / 22⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (7 : ℚ) / 207], (6266 : ℚ) / 33, ⟨379, 18, (25 : ℚ) / 33⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 12797, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625, (7396 : ℚ) / 74529], [(1 : ℚ) / 1107, (2 : ℚ) / 201, (8 : ℚ) / 603, (17 : ℚ) / 961, (23 : ℚ) / 975, (7 : ℚ) / 207], (20509 : ℚ) / 108, ⟨379, 18, (43 : ℚ) / 54⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125], (23127 : ℚ) / 124, ⟨373, 18, (1 : ℚ) / 62⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (2 : ℚ) / 125], (54115 : ℚ) / 284, ⟨381, 18, (13 : ℚ) / 142⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913, (12 : ℚ) / 307], (26321 : ℚ) / 138, ⟨381, 18, (32 : ℚ) / 69⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (11 : ℚ) / 515, (9 : ℚ) / 316], (3570 : ℚ) / 19, ⟨375, 18, (15 : ℚ) / 19⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (20589 : ℚ) / 110, ⟨374, 18, (19 : ℚ) / 55⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (2 : ℚ) / 201, (8 : ℚ) / 603, (17 : ℚ) / 961, (23 : ℚ) / 975], (9878 : ℚ) / 53, ⟨372, 18, (40 : ℚ) / 53⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913], (30274 : ℚ) / 169, ⟨358, 18, (46 : ℚ) / 169⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1107, (6 : ℚ) / 971, (8 : ℚ) / 971, (32 : ℚ) / 2913], (4063 : ℚ) / 22, ⟨369, 18, (4 : ℚ) / 11⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 299], (23053 : ℚ) / 128, ⟨360, 18, (13 : ℚ) / 64⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (6 : ℚ) / 415, (7 : ℚ) / 363], (11917 : ℚ) / 64, ⟨372, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225, (56644 : ℚ) / 1338649], [(1 : ℚ) / 1107, (7 : ℚ) / 695, (13 : ℚ) / 968, (13 : ℚ) / 726], (20399 : ℚ) / 110, ⟨370, 18, (49 : ℚ) / 55⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (9941 : ℚ) / 58, ⟨342, 18, (23 : ℚ) / 29⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (21841 : ℚ) / 126, ⟨346, 18, (43 : ℚ) / 63⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (8 : ℚ) / 451], (44239 : ℚ) / 251, ⟨352, 18, (126 : ℚ) / 251⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (729316 : ℚ) / 27720225], [(1 : ℚ) / 1107, (7 : ℚ) / 643, (9 : ℚ) / 620], (19463 : ℚ) / 111, ⟨350, 18, (76 : ℚ) / 111⟩⟩
]

theorem prevCells_12_BG_baseLcm_i6_s3_ok :
    prevCells_12_BG_baseLcm_i6_s3.all (checkCellRow 12 ((12515 : ℚ) / 64)) = true := by
  decide +kernel

def lam_12_BG_baseLcm_i6_s3 : List (ℕ × ℚ) := [(3, (45503962593231053 : ℚ)), (4, (29133193951382542 : ℚ)), (5, (18249826250003828 : ℚ)), (6, (5471383455811695 : ℚ)), (7, (1929075946227887 : ℚ)), (8, (272880786917122 : ℚ))]

theorem lam_12_BG_baseLcm_i6_s3_ok_p1 :
    (prevCells_12_BG_baseLcm_i6_s3.take 17).all (checkCellLambdaRow lam_12_BG_baseLcm_i6_s3) = true := by
  decide +kernel

theorem lam_12_BG_baseLcm_i6_s3_ok_p2 :
    (prevCells_12_BG_baseLcm_i6_s3.drop 17).all (checkCellLambdaRow lam_12_BG_baseLcm_i6_s3) = true := by
  decide +kernel

theorem lam_12_BG_baseLcm_i6_s3_ok :
    prevCells_12_BG_baseLcm_i6_s3.all (checkCellLambdaRow lam_12_BG_baseLcm_i6_s3) = true :=
  StagedCells.list_all_of_split 17 prevCells_12_BG_baseLcm_i6_s3 (checkCellLambdaRow lam_12_BG_baseLcm_i6_s3) lam_12_BG_baseLcm_i6_s3_ok_p1 lam_12_BG_baseLcm_i6_s3_ok_p2

def dmaxW_12_BG_baseLcm_i6_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 154, 2, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨389, 18, (31 : ℚ) / 52⟩⟩,
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨367, 18, (27 : ℚ) / 56⟩⟩
]

theorem dmaxW_12_BG_baseLcm_i6_s3_ok :
    dmaxW_12_BG_baseLcm_i6_s3.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_BG_baseLcm lam_12_BG_baseLcm_i6_s3) = true := by
  decide +kernel

def B_prior_12_BG_baseLcm_i6_s3 : ℚ := (12515 : ℚ) / 64

def cells_12_BG_baseLcm_i7 : List CellRow := [
  ⟨3, 8, 63, (1209600 : ℚ) / 16931, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 392, (69 : ℚ) / 932, (23 : ℚ) / 233], (11360 : ℚ) / 59, ⟨385, 18, (5 : ℚ) / 59⟩⟩,
  ⟨3, 8, 63, (1209600 : ℚ) / 16931, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 193, (12 : ℚ) / 193, (85 : ℚ) / 978], (9315 : ℚ) / 49, ⟨380, 18, (10 : ℚ) / 49⟩⟩,
  ⟨3, 8, 81, (1555200 : ℚ) / 16931, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (20 : ℚ) / 659, (73 : ℚ) / 1804, (73 : ℚ) / 1353, (85 : ℚ) / 978], (15913 : ℚ) / 84, ⟨378, 18, (37 : ℚ) / 42⟩⟩,
  ⟨3, 8, 81, (1555200 : ℚ) / 16931, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304, (29 : ℚ) / 561, (85 : ℚ) / 978], (13656 : ℚ) / 73, ⟨374, 18, (10 : ℚ) / 73⟩⟩,
  ⟨3, 8, 99, (1900800 : ℚ) / 16931, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 291, (16 : ℚ) / 873, (38 : ℚ) / 1555, (7 : ℚ) / 205, (29 : ℚ) / 561, (85 : ℚ) / 978], (28227 : ℚ) / 152, ⟨371, 18, (31 : ℚ) / 76⟩⟩,
  ⟨3, 8, 99, (1900800 : ℚ) / 16931, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (6 : ℚ) / 607, (7 : ℚ) / 531, (9 : ℚ) / 512, (3 : ℚ) / 128, (7 : ℚ) / 205, (29 : ℚ) / 561, (85 : ℚ) / 978], (30317 : ℚ) / 164, ⟨369, 18, (59 : ℚ) / 82⟩⟩,
  ⟨4, 7, 55, (3168000 : ℚ) / 25403, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 392, (7 : ℚ) / 205], (11758 : ℚ) / 63, ⟨373, 18, (17 : ℚ) / 63⟩⟩,
  ⟨4, 7, 470, (27072000 : ℚ) / 25403, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 392, (17 : ℚ) / 198], (7759 : ℚ) / 40, ⟨387, 18, (19 : ℚ) / 20⟩⟩,
  ⟨4, 7, 525, (4320000 : ℚ) / 3629, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 193, (12 : ℚ) / 193], (13655 : ℚ) / 71, ⟨384, 18, (46 : ℚ) / 71⟩⟩,
  ⟨4, 7, 735, (6048000 : ℚ) / 3629, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (20 : ℚ) / 659, (73 : ℚ) / 1804, (73 : ℚ) / 1353], (14413 : ℚ) / 75, ⟨384, 18, (26 : ℚ) / 75⟩⟩,
  ⟨4, 7, 729, (41990400 : ℚ) / 25403, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304, (29 : ℚ) / 561], (22960 : ℚ) / 121, ⟨379, 18, (61 : ℚ) / 121⟩⟩,
  ⟨4, 7, 891, (51321600 : ℚ) / 25403, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 291, (16 : ℚ) / 873, (38 : ℚ) / 1555, (7 : ℚ) / 205, (29 : ℚ) / 561], (15071 : ℚ) / 80, ⟨376, 18, (31 : ℚ) / 40⟩⟩,
  ⟨4, 7, 1089, (62726400 : ℚ) / 25403, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (6 : ℚ) / 607, (7 : ℚ) / 531, (9 : ℚ) / 512, (3 : ℚ) / 128, (7 : ℚ) / 205, (29 : ℚ) / 561], (17176 : ℚ) / 91, ⟨377, 18, (45 : ℚ) / 91⟩⟩,
  ⟨5, 6, 3125, (90000000 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 392], (41641 : ℚ) / 214, ⟨389, 18, (18 : ℚ) / 107⟩⟩,
  ⟨5, 6, 2399, (69091200 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (9 : ℚ) / 392], (80673 : ℚ) / 418, ⟨385, 18, (208 : ℚ) / 209⟩⟩,
  ⟨5, 6, 5145, (148176000 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691, (39 : ℚ) / 683], (29969 : ℚ) / 156, ⟨384, 18, (17 : ℚ) / 78⟩⟩,
  ⟨5, 6, 12005, (345744000 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (17 : ℚ) / 543, (45 : ℚ) / 1078], (13651 : ℚ) / 70, ⟨390, 18, (1 : ℚ) / 35⟩⟩,
  ⟨5, 6, 10935, (314928000 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (7 : ℚ) / 344, (7 : ℚ) / 258, (11 : ℚ) / 304], (22295 : ℚ) / 116, ⟨384, 18, (23 : ℚ) / 58⟩⟩,
  ⟨5, 6, 10395, (299376000 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 291, (16 : ℚ) / 873, (38 : ℚ) / 1555, (7 : ℚ) / 205], (16850 : ℚ) / 89, ⟨378, 18, (58 : ℚ) / 89⟩⟩,
  ⟨5, 6, 11979, (344995200 : ℚ) / 6551, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761, (7396 : ℚ) / 74529], [(1 : ℚ) / 1015, (6 : ℚ) / 607, (7 : ℚ) / 531, (9 : ℚ) / 512, (3 : ℚ) / 128, (7 : ℚ) / 205], (93909 : ℚ) / 496, ⟨378, 18, (165 : ℚ) / 248⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691], (23085 : ℚ) / 124, ⟨372, 18, (21 : ℚ) / 62⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (11 : ℚ) / 691], (5516 : ℚ) / 29, ⟨380, 18, (12 : ℚ) / 29⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (1077444 : ℚ) / 16556761], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459, (7 : ℚ) / 180], (28559 : ℚ) / 150, ⟨380, 18, (59 : ℚ) / 75⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (8 : ℚ) / 377, (32 : ℚ) / 1131], (10501 : ℚ) / 56, ⟨375, 18, (1 : ℚ) / 28⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (4 : ℚ) / 291, (16 : ℚ) / 873, (38 : ℚ) / 1555], (13451 : ℚ) / 72, ⟨373, 18, (23 : ℚ) / 36⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361, (1077444 : ℚ) / 16556761], [(1 : ℚ) / 1015, (6 : ℚ) / 607, (7 : ℚ) / 531, (9 : ℚ) / 512, (3 : ℚ) / 128], (15997 : ℚ) / 86, ⟨372, 18, (1 : ℚ) / 43⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459], (31463 : ℚ) / 176, ⟨357, 18, (47 : ℚ) / 88⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849], [(1 : ℚ) / 1015, (5 : ℚ) / 816, (5 : ℚ) / 612, (5 : ℚ) / 459], (2949 : ℚ) / 16, ⟨368, 18, (5 : ℚ) / 8⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3617604 : ℚ) / 85914361], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (3 : ℚ) / 113], (2336 : ℚ) / 13, ⟨359, 18, (5 : ℚ) / 13⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (7 : ℚ) / 487, (17 : ℚ) / 887], (2044 : ℚ) / 11, ⟨371, 18, (7 : ℚ) / 11⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849, (3617604 : ℚ) / 85914361], [(1 : ℚ) / 1015, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225], (17025 : ℚ) / 92, ⟨370, 18, (5 : ℚ) / 46⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (20171 : ℚ) / 118, ⟨341, 18, (52 : ℚ) / 59⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (16597 : ℚ) / 96, ⟨345, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2910436 : ℚ) / 111154849], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (9 : ℚ) / 511], (16177 : ℚ) / 92, ⟨351, 18, (31 : ℚ) / 46⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2910436 : ℚ) / 111154849], [(1 : ℚ) / 1015, (5 : ℚ) / 463, (20 : ℚ) / 1389], (15043 : ℚ) / 86, ⟨349, 18, (36 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[43/16, 11/4]` (`B ≤ 195.0143`). -/
theorem cells_12_BG_baseLcm_i7_ok :
            cells_12_BG_baseLcm_i7.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i8 : List CellRow := [
  ⟨3, 8, 63, (1814400 : ℚ) / 26479, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 219, (21 : ℚ) / 283, (28 : ℚ) / 283], (120453 : ℚ) / 626, ⟨384, 18, (261 : ℚ) / 313⟩⟩,
  ⟨3, 8, 63, (1814400 : ℚ) / 26479, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 107, (20 : ℚ) / 321, (85 : ℚ) / 978], (17475 : ℚ) / 92, ⟨379, 18, (41 : ℚ) / 46⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 26479, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (12 : ℚ) / 395, (16 : ℚ) / 395, (64 : ℚ) / 1185, (85 : ℚ) / 978], (9463 : ℚ) / 50, ⟨378, 18, (13 : ℚ) / 25⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 26479, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 544, (11 : ℚ) / 408, (11 : ℚ) / 306, (7 : ℚ) / 134, (85 : ℚ) / 978], (14389 : ℚ) / 77, ⟨373, 18, (57 : ℚ) / 77⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 26479, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 366, (9 : ℚ) / 494, (6 : ℚ) / 247, (11 : ℚ) / 324, (7 : ℚ) / 134, (85 : ℚ) / 978], (33025 : ℚ) / 178, ⟨371, 18, (6 : ℚ) / 89⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 26479, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289, (6400900 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 305, (4 : ℚ) / 305, (16 : ℚ) / 915, (9 : ℚ) / 386, (11 : ℚ) / 324, (7 : ℚ) / 134, (85 : ℚ) / 978], (18101 : ℚ) / 98, ⟨369, 18, (20 : ℚ) / 49⟩⟩,
  ⟨4, 7, 55, (1584000 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 219, (11 : ℚ) / 324], (1306 : ℚ) / 7, ⟨373, 18, (1 : ℚ) / 7⟩⟩,
  ⟨4, 7, 470, (13536000 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 219, (5 : ℚ) / 58], (18416 : ℚ) / 95, ⟨387, 18, (67 : ℚ) / 95⟩⟩,
  ⟨4, 7, 525, (15120000 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 107, (20 : ℚ) / 321], (34398 : ℚ) / 179, ⟨384, 18, (60 : ℚ) / 179⟩⟩,
  ⟨4, 7, 735, (21168000 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (12 : ℚ) / 395, (16 : ℚ) / 395, (64 : ℚ) / 1185], (26111 : ℚ) / 136, ⟨383, 18, (67 : ℚ) / 68⟩⟩,
  ⟨4, 7, 729, (20995200 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 544, (11 : ℚ) / 408, (11 : ℚ) / 306, (7 : ℚ) / 134], (12321 : ℚ) / 65, ⟨379, 18, (7 : ℚ) / 65⟩⟩,
  ⟨4, 7, 891, (25660800 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 366, (9 : ℚ) / 494, (6 : ℚ) / 247, (11 : ℚ) / 324, (7 : ℚ) / 134], (28609 : ℚ) / 152, ⟨376, 18, (33 : ℚ) / 76⟩⟩,
  ⟨4, 7, 1089, (31363200 : ℚ) / 13243, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321, (88804 : ℚ) / 588289], [(1 : ℚ) / 1015, (3 : ℚ) / 305, (4 : ℚ) / 305, (16 : ℚ) / 915, (9 : ℚ) / 386, (11 : ℚ) / 324, (7 : ℚ) / 134], (13390 : ℚ) / 71, ⟨377, 18, (13 : ℚ) / 71⟩⟩,
  ⟨5, 6, 3125, (60000000 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 219], (23741 : ℚ) / 122, ⟨389, 18, (12 : ℚ) / 61⟩⟩,
  ⟨5, 6, 2399, (46060800 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (5 : ℚ) / 219], (15827 : ℚ) / 82, ⟨386, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 6, 5145, (98784000 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4990756 : ℚ) / 50566321], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442, (13 : ℚ) / 229], (177139 : ℚ) / 922, ⟨384, 18, (115 : ℚ) / 461⟩⟩,
  ⟨5, 6, 12005, (230496000 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (8 : ℚ) / 257, (32 : ℚ) / 771], (41347 : ℚ) / 212, ⟨390, 18, (7 : ℚ) / 106⟩⟩,
  ⟨5, 6, 10935, (209952000 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 544, (11 : ℚ) / 408, (11 : ℚ) / 306], (10954 : ℚ) / 57, ⟨384, 18, (20 : ℚ) / 57⟩⟩,
  ⟨5, 6, 10395, (199584000 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 366, (9 : ℚ) / 494, (6 : ℚ) / 247, (11 : ℚ) / 324], (26885 : ℚ) / 142, ⟨378, 18, (47 : ℚ) / 71⟩⟩,
  ⟨5, 6, 11979, (229996800 : ℚ) / 4469, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801, (4990756 : ℚ) / 50566321], [(1 : ℚ) / 1015, (3 : ℚ) / 305, (4 : ℚ) / 305, (16 : ℚ) / 915, (9 : ℚ) / 386, (11 : ℚ) / 324], (16663 : ℚ) / 88, ⟨378, 18, (31 : ℚ) / 44⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442], (10991 : ℚ) / 59, ⟨372, 18, (34 : ℚ) / 59⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 442], (25123 : ℚ) / 132, ⟨380, 18, (43 : ℚ) / 66⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (4301476 : ℚ) / 66438801], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369, (7 : ℚ) / 181], (26291 : ℚ) / 138, ⟨381, 18, (2 : ℚ) / 69⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 427, (12 : ℚ) / 427], (30391 : ℚ) / 162, ⟨375, 18, (16 : ℚ) / 81⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 366, (9 : ℚ) / 494, (6 : ℚ) / 247], (25983 : ℚ) / 139, ⟨373, 18, (119 : ℚ) / 139⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881, (4301476 : ℚ) / 66438801], [(1 : ℚ) / 1015, (3 : ℚ) / 305, (4 : ℚ) / 305, (16 : ℚ) / 915, (9 : ℚ) / 386], (9679 : ℚ) / 52, ⟨372, 18, (7 : ℚ) / 26⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369], (12341 : ℚ) / 69, ⟨357, 18, (49 : ℚ) / 69⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321], [(1 : ℚ) / 1015, (1 : ℚ) / 164, (1 : ℚ) / 123, (4 : ℚ) / 369], (53845 : ℚ) / 292, ⟨368, 18, (117 : ℚ) / 146⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (902500 : ℚ) / 21538881], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (23 : ℚ) / 873], (30915 : ℚ) / 172, ⟨359, 18, (41 : ℚ) / 86⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (1 : ℚ) / 70, (2 : ℚ) / 105], (18961 : ℚ) / 102, ⟨371, 18, (40 : ℚ) / 51⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321, (902500 : ℚ) / 21538881], [(1 : ℚ) / 1015, (2 : ℚ) / 201, (8 : ℚ) / 603, (17 : ℚ) / 961], (24439 : ℚ) / 132, ⟨370, 18, (19 : ℚ) / 66⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (20171 : ℚ) / 118, ⟨341, 18, (52 : ℚ) / 59⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (16597 : ℚ) / 96, ⟨345, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (181476 : ℚ) / 6964321], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (6 : ℚ) / 343], (7211 : ℚ) / 41, ⟨351, 18, (31 : ℚ) / 41⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (181476 : ℚ) / 6964321], [(1 : ℚ) / 1015, (10 : ℚ) / 931, (5 : ℚ) / 349], (9274 : ℚ) / 53, ⟨349, 18, (51 : ℚ) / 53⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/4, 45/16]` (`B ≤ 195.033`). -/
theorem cells_12_BG_baseLcm_i8_ok :
            cells_12_BG_baseLcm_i8.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i9 : List CellRow := [
  ⟨3, 8, 63, (4800 : ℚ) / 73, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (7 : ℚ) / 95, (28 : ℚ) / 285], (12891 : ℚ) / 67, ⟨384, 18, (54 : ℚ) / 67⟩⟩,
  ⟨3, 8, 63, (4800 : ℚ) / 73, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210, (22 : ℚ) / 255], (32669 : ℚ) / 172, ⟨379, 18, (75 : ℚ) / 86⟩⟩,
  ⟨3, 8, 81, (43200 : ℚ) / 511, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354, (22 : ℚ) / 255], (6624 : ℚ) / 35, ⟨378, 18, (18 : ℚ) / 35⟩⟩,
  ⟨3, 8, 81, (43200 : ℚ) / 511, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212, (22 : ℚ) / 255], (28771 : ℚ) / 154, ⟨373, 18, (50 : ℚ) / 77⟩⟩,
  ⟨3, 8, 99, (52800 : ℚ) / 511, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (14099 : ℚ) / 76, ⟨371, 18, (1 : ℚ) / 38⟩⟩,
  ⟨3, 8, 99, (52800 : ℚ) / 511, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201, (24964 : ℚ) / 105625], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212, (22 : ℚ) / 255], (8681 : ℚ) / 47, ⟨369, 18, (19 : ℚ) / 47⟩⟩,
  ⟨4, 7, 55, (3168000 : ℚ) / 27601, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326], (9139 : ℚ) / 49, ⟨373, 18, (1 : ℚ) / 49⟩⟩,
  ⟨4, 7, 470, (27072000 : ℚ) / 27601, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (25 : ℚ) / 292], (27519 : ℚ) / 142, ⟨387, 18, (42 : ℚ) / 71⟩⟩,
  ⟨4, 7, 525, (4320000 : ℚ) / 3943, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210], (8453 : ℚ) / 44, ⟨384, 18, (5 : ℚ) / 22⟩⟩,
  ⟨4, 7, 735, (6048000 : ℚ) / 3943, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354], (17659 : ℚ) / 92, ⟨383, 18, (41 : ℚ) / 46⟩⟩,
  ⟨4, 7, 729, (41990400 : ℚ) / 27601, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212], (52671 : ℚ) / 278, ⟨378, 18, (129 : ℚ) / 139⟩⟩,
  ⟨4, 7, 891, (51321600 : ℚ) / 27601, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212], (11101 : ℚ) / 59, ⟨376, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 7, 1089, (62726400 : ℚ) / 27601, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326, (11 : ℚ) / 212], (65991 : ℚ) / 350, ⟨377, 18, (16 : ℚ) / 175⟩⟩,
  ⟨5, 6, 3125, (45000000 : ℚ) / 3451, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (24127 : ℚ) / 124, ⟨389, 18, (9 : ℚ) / 62⟩⟩,
  ⟨5, 6, 2399, (34545600 : ℚ) / 3451, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (14088 : ℚ) / 73, ⟨385, 18, (71 : ℚ) / 73⟩⟩,
  ⟨5, 6, 5145, (10584000 : ℚ) / 493, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (7 : ℚ) / 124], (32849 : ℚ) / 171, ⟨384, 18, (34 : ℚ) / 171⟩⟩,
  ⟨5, 6, 12005, (24696000 : ℚ) / 493, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (13 : ℚ) / 420, (13 : ℚ) / 315], (14236 : ℚ) / 73, ⟨390, 18, (2 : ℚ) / 73⟩⟩,
  ⟨5, 6, 10935, (157464000 : ℚ) / 3451, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28], (3266 : ℚ) / 17, ⟨384, 18, (4 : ℚ) / 17⟩⟩,
  ⟨5, 6, 10395, (21384000 : ℚ) / 493, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326], (10790 : ℚ) / 57, ⟨378, 18, (34 : ℚ) / 57⟩⟩,
  ⟨5, 6, 11979, (172497600 : ℚ) / 3451, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (5 : ℚ) / 511, (14 : ℚ) / 1073, (27 : ℚ) / 1552, (9 : ℚ) / 388, (11 : ℚ) / 326], (12875 : ℚ) / 68, ⟨378, 18, (23 : ℚ) / 34⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[45/16, 47/16]` (`B ≤ 195.0137`). -/
theorem cells_12_BG_baseLcm_i9_ok :
            cells_12_BG_baseLcm_i9.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i10 : List CellRow := [
  ⟨3, 8, 63, (1814400 : ℚ) / 29923, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (5635876 : ℚ) / 38452401, (37636 : ℚ) / 162409], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223, (19 : ℚ) / 263, (21 : ℚ) / 218], (25823 : ℚ) / 134, ⟨385, 18, (28 : ℚ) / 67⟩⟩,
  ⟨3, 8, 63, (1814400 : ℚ) / 29923, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401, (37636 : ℚ) / 162409], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (21 : ℚ) / 463, (15 : ℚ) / 248, (31 : ℚ) / 364], (23215 : ℚ) / 122, ⟨380, 18, (35 : ℚ) / 61⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401, (37636 : ℚ) / 162409], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (39 : ℚ) / 1327, (27 : ℚ) / 689, (15 : ℚ) / 287, (31 : ℚ) / 364], (7391 : ℚ) / 39, ⟨379, 18, (1 : ℚ) / 39⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401, (37636 : ℚ) / 162409], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 562, (13 : ℚ) / 498, (26 : ℚ) / 747, (5 : ℚ) / 99, (31 : ℚ) / 364], (4302 : ℚ) / 23, ⟨374, 18, (2 : ℚ) / 23⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401, (37636 : ℚ) / 162409], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (11 : ℚ) / 334, (5 : ℚ) / 99, (31 : ℚ) / 364], (4646 : ℚ) / 25, ⟨371, 18, (17 : ℚ) / 25⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401, (37636 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 313, (4 : ℚ) / 313, (16 : ℚ) / 939, (64 : ℚ) / 2817, (11 : ℚ) / 334, (5 : ℚ) / 99, (31 : ℚ) / 364], (28135 : ℚ) / 152, ⟨370, 18, (15 : ℚ) / 76⟩⟩,
  ⟨4, 7, 55, (96000 : ℚ) / 907, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223, (11 : ℚ) / 334], (12884 : ℚ) / 69, ⟨373, 18, (31 : ℚ) / 69⟩⟩,
  ⟨4, 7, 470, (9024000 : ℚ) / 9977, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223, (56 : ℚ) / 671], (10671 : ℚ) / 55, ⟨388, 18, (2 : ℚ) / 55⟩⟩,
  ⟨4, 7, 525, (10080000 : ℚ) / 9977, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (21 : ℚ) / 463, (15 : ℚ) / 248], (20393 : ℚ) / 106, ⟨384, 18, (41 : ℚ) / 53⟩⟩,
  ⟨4, 7, 735, (14112000 : ℚ) / 9977, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (39 : ℚ) / 1327, (27 : ℚ) / 689, (15 : ℚ) / 287], (15562 : ℚ) / 81, ⟨384, 18, (20 : ℚ) / 81⟩⟩,
  ⟨4, 7, 729, (13996800 : ℚ) / 9977, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 562, (13 : ℚ) / 498, (26 : ℚ) / 747, (5 : ℚ) / 99], (7205 : ℚ) / 38, ⟨379, 18, (4 : ℚ) / 19⟩⟩,
  ⟨4, 7, 891, (1555200 : ℚ) / 907, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (11 : ℚ) / 334, (5 : ℚ) / 99], (22985 : ℚ) / 122, ⟨376, 18, (49 : ℚ) / 61⟩⟩,
  ⟨4, 7, 1089, (1900800 : ℚ) / 907, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 313, (4 : ℚ) / 313, (16 : ℚ) / 939, (64 : ℚ) / 2817, (11 : ℚ) / 334, (5 : ℚ) / 99], (11143 : ℚ) / 59, ⟨377, 18, (43 : ℚ) / 59⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223], (13041 : ℚ) / 67, ⟨389, 18, (19 : ℚ) / 67⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223], (3475 : ℚ) / 18, ⟨386, 18, (1 : ℚ) / 9⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (15 : ℚ) / 271], (9995 : ℚ) / 52, ⟨384, 18, (11 : ℚ) / 26⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (6 : ℚ) / 199, (8 : ℚ) / 199], (7801 : ℚ) / 40, ⟨390, 18, (1 : ℚ) / 20⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (11 : ℚ) / 562, (13 : ℚ) / 498, (26 : ℚ) / 747], (25741 : ℚ) / 134, ⟨384, 18, (13 : ℚ) / 67⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (11 : ℚ) / 334], (18181 : ℚ) / 96, ⟨378, 18, (37 : ℚ) / 48⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 14969, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (3 : ℚ) / 313, (4 : ℚ) / 313, (16 : ℚ) / 939, (64 : ℚ) / 2817, (11 : ℚ) / 334], (19139 : ℚ) / 101, ⟨378, 18, (100 : ℚ) / 101⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200], (30649 : ℚ) / 164, ⟨373, 18, (63 : ℚ) / 82⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200], (12219 : ℚ) / 64, ⟨381, 18, (27 : ℚ) / 32⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (11 : ℚ) / 294], (11459 : ℚ) / 60, ⟨381, 18, (29 : ℚ) / 30⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (12 : ℚ) / 589, (5 : ℚ) / 184], (42865 : ℚ) / 228, ⟨376, 18, (1 : ℚ) / 114⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212], (48365 : ℚ) / 258, ⟨374, 18, (119 : ℚ) / 129⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 313, (4 : ℚ) / 313, (16 : ℚ) / 939, (64 : ℚ) / 2817], (14567 : ℚ) / 78, ⟨373, 18, (20 : ℚ) / 39⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030], (68605 : ℚ) / 383, ⟨358, 18, (96 : ℚ) / 383⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030], (15143 : ℚ) / 82, ⟨369, 18, (14 : ℚ) / 41⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841, (5 : ℚ) / 199], (7921 : ℚ) / 44, ⟨360, 18, (1 : ℚ) / 22⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (3 : ℚ) / 218, (2 : ℚ) / 109], (8199 : ℚ) / 44, ⟨372, 18, (15 : ℚ) / 22⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (5 : ℚ) / 518, (3 : ℚ) / 233, (4 : ℚ) / 233], (6499 : ℚ) / 35, ⟨371, 18, (13 : ℚ) / 35⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (20171 : ℚ) / 118, ⟨341, 18, (52 : ℚ) / 59⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (16597 : ℚ) / 96, ⟨345, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (1 : ℚ) / 132, (7 : ℚ) / 409], (19713 : ℚ) / 112, ⟨352, 18, (1 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (2 : ℚ) / 189, (7 : ℚ) / 496], (15239 : ℚ) / 87, ⟨350, 18, (28 : ℚ) / 87⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[47/16, 27/8]` (`B ≤ 195.025`). -/
theorem cells_12_BG_baseLcm_i10_ok :
            cells_12_BG_baseLcm_i10.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def cells_12_BG_baseLcm_i11 : List CellRow := [
  ⟨3, 8, 63, (907200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (14 : ℚ) / 205, (49 : ℚ) / 538], (55971 : ℚ) / 290, ⟨386, 18, (1 : ℚ) / 145⟩⟩,
  ⟨3, 8, 63, (907200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283, (14 : ℚ) / 173], (5524 : ℚ) / 29, ⟨380, 18, (28 : ℚ) / 29⟩⟩,
  ⟨3, 8, 81, (1166400 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102, (14 : ℚ) / 173], (36443 : ℚ) / 192, ⟨379, 18, (59 : ℚ) / 96⟩⟩,
  ⟨3, 8, 81, (1166400 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589, (14 : ℚ) / 173], (27389 : ℚ) / 146, ⟨375, 18, (14 : ℚ) / 73⟩⟩,
  ⟨3, 8, 99, (1425600 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (20897 : ℚ) / 112, ⟨373, 18, (9 : ℚ) / 56⟩⟩,
  ⟨3, 8, 99, (1425600 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281, (6280036 : ℚ) / 28547649], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589, (14 : ℚ) / 173], (15625 : ℚ) / 84, ⟨372, 18, (1 : ℚ) / 42⟩⟩,
  ⟨4, 7, 55, (352000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356], (21287 : ℚ) / 114, ⟨373, 18, (26 : ℚ) / 57⟩⟩,
  ⟨4, 7, 470, (3008000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (4 : ℚ) / 51], (17073 : ℚ) / 88, ⟨388, 18, (1 : ℚ) / 44⟩⟩,
  ⟨4, 7, 525, (3360000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283], (25765 : ℚ) / 134, ⟨384, 18, (37 : ℚ) / 67⟩⟩,
  ⟨4, 7, 735, (4704000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102], (29201 : ℚ) / 152, ⟨384, 18, (17 : ℚ) / 76⟩⟩,
  ⟨4, 7, 729, (4665600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589], (8923 : ℚ) / 47, ⟨379, 18, (33 : ℚ) / 47⟩⟩,
  ⟨4, 7, 891, (5702400 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589], (14918 : ℚ) / 79, ⟨377, 18, (53 : ℚ) / 79⟩⟩,
  ⟨4, 7, 1089, (6969600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356, (28 : ℚ) / 589], (26147 : ℚ) / 138, ⟨378, 18, (65 : ℚ) / 69⟩⟩,
  ⟨5, 6, 3125, (20000000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (15541 : ℚ) / 80, ⟨388, 18, (21 : ℚ) / 40⟩⟩,
  ⟨5, 6, 2399, (15353600 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (13680 : ℚ) / 71, ⟨385, 18, (25 : ℚ) / 71⟩⟩,
  ⟨5, 6, 5145, (32928000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (13 : ℚ) / 253], (20516 : ℚ) / 107, ⟨383, 18, (51 : ℚ) / 107⟩⟩,
  ⟨5, 6, 12005, (76832000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (13 : ℚ) / 461, (27 : ℚ) / 718], (24917 : ℚ) / 128, ⟨389, 18, (21 : ℚ) / 64⟩⟩,
  ⟨5, 6, 10935, (69984000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335], (9407 : ℚ) / 49, ⟨383, 18, (47 : ℚ) / 49⟩⟩,
  ⟨5, 6, 10395, (66528000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356], (12883 : ℚ) / 68, ⟨378, 18, (31 : ℚ) / 34⟩⟩,
  ⟨5, 6, 11979, (76665600 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (11 : ℚ) / 356], (16697 : ℚ) / 88, ⟨379, 18, (21 : ℚ) / 44⟩⟩,
  ⟨6, 5, 21875, (78750000 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (29883 : ℚ) / 160, ⟨373, 18, (43 : ℚ) / 80⟩⟩,
  ⟨6, 5, 42875, (154350000 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (5915 : ℚ) / 31, ⟨381, 18, (19 : ℚ) / 31⟩⟩,
  ⟨6, 5, 108045, (388962000 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (20 : ℚ) / 573], (13946 : ℚ) / 73, ⟨382, 18, (6 : ℚ) / 73⟩⟩,
  ⟨6, 5, 98415, (354294000 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239, (6 : ℚ) / 311, (7 : ℚ) / 272], (25985 : ℚ) / 138, ⟨376, 18, (41 : ℚ) / 69⟩⟩,
  ⟨6, 5, 130977, (471517200 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 653, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489], (28193 : ℚ) / 150, ⟨375, 18, (68 : ℚ) / 75⟩⟩,
  ⟨6, 5, 131769, (474368400 : ℚ) / 613, [(1156 : ℚ) / 1279161, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733], (3561 : ℚ) / 19, ⟨374, 18, (16 : ℚ) / 19⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[27/8, 6/1]` (`B ≤ 194.6641`). -/
theorem cells_12_BG_baseLcm_i11_ok :
            cells_12_BG_baseLcm_i11.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
          decide +kernel

def tables_12_BG_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (13 : ℚ) / 8, cells_12_BG_baseLcm_i0⟩,
  ⟨(13 : ℚ) / 8, (31 : ℚ) / 16, cells_12_BG_baseLcm_i1⟩,
  ⟨(31 : ℚ) / 16, (35 : ℚ) / 16, cells_12_BG_baseLcm_i2⟩,
  ⟨(35 : ℚ) / 16, (37 : ℚ) / 16, cells_12_BG_baseLcm_i3⟩,
  ⟨(37 : ℚ) / 16, (39 : ℚ) / 16, cells_12_BG_baseLcm_i4⟩,
  ⟨(39 : ℚ) / 16, (21 : ℚ) / 8, cells_12_BG_baseLcm_i5⟩,
  ⟨(21 : ℚ) / 8, (43 : ℚ) / 16, cells_12_BG_baseLcm_i6⟩,
  ⟨(43 : ℚ) / 16, (11 : ℚ) / 4, cells_12_BG_baseLcm_i7⟩,
  ⟨(11 : ℚ) / 4, (45 : ℚ) / 16, cells_12_BG_baseLcm_i8⟩,
  ⟨(45 : ℚ) / 16, (47 : ℚ) / 16, cells_12_BG_baseLcm_i9⟩,
  ⟨(47 : ℚ) / 16, (27 : ℚ) / 8, cells_12_BG_baseLcm_i10⟩,
  ⟨(27 : ℚ) / 8, (6 : ℚ), cells_12_BG_baseLcm_i11⟩
]

theorem tables_12_BG_baseLcm_cover :
    checkWCover 12 (tables_12_BG_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_BG_baseLcm_all_ok :
    ∀ t ∈ tables_12_BG_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_BG_baseLcm) = true := by
  intro t ht
  simp only [tables_12_BG_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_12_BG_baseLcm_i0_ok
  · exact cells_12_BG_baseLcm_i1_ok
  · exact cells_12_BG_baseLcm_i2_ok
  · exact cells_12_BG_baseLcm_i3_ok
  · exact cells_12_BG_baseLcm_i4_ok
  · exact cells_12_BG_baseLcm_i5_ok
  · exact cells_12_BG_baseLcm_i6_ok
  · exact cells_12_BG_baseLcm_i7_ok
  · exact cells_12_BG_baseLcm_i8_ok
  · exact cells_12_BG_baseLcm_i9_ok
  · exact cells_12_BG_baseLcm_i10_ok
  · exact cells_12_BG_baseLcm_i11_ok

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `BG/baseLcm/p_gt_13`
    (`D = 360360`, `B_scen = 195.0882`, `B_target = 195.104`,
    `41` primes in `[17..211]`). -/
    theorem lonelyRunnerPosInt_W_12_BG_baseLcm_p_gt_13 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12)
(hD : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_12_BG_baseLcm_p_gt_13.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_12_BG_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
          (∀ q ∈ primes_12_BG_baseLcm_p_gt_13.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_12_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_12 tables_12_BG_baseLcm
        StagedCellsLow.B_allok_12 B_target_12_BG_baseLcm B_scen_12_BG_baseLcm 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_p_gt_13
        196 1 89 100 modulus_12_BG_baseLcm_p_gt_13 primes_12_BG_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_BG_baseLcm
        StagedCellsLow.allokCells_ok_12 tables_12_BG_baseLcm_cover tables_12_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `BG/baseLcm/B157`
    (`D = 360360`, `B_scen = 195.0882`, `B_target = 195.104`,
    `34` primes in `[157..349]`). -/
    theorem lonelyRunnerPosInt_W_12_BG_baseLcm_B157 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12)
(hD : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_12_BG_baseLcm_B157.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_12_BG_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
          (∀ q ∈ primes_12_BG_baseLcm_B157.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_12_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_12 tables_12_BG_baseLcm
        StagedCellsLow.B_allok_12 B_target_12_BG_baseLcm B_scen_12_BG_baseLcm 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_B157
        196 1 89 100 modulus_12_BG_baseLcm_B157 primes_12_BG_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_BG_baseLcm
        StagedCellsLow.allokCells_ok_12 tables_12_BG_baseLcm_cover tables_12_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `BG/baseLcm/B167`
    (`D = 360360`, `B_scen = 195.0882`, `B_target = 195.104`,
    `33` primes in `[167..353]`). -/
    theorem lonelyRunnerPosInt_W_12_BG_baseLcm_B167 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12)
(hD : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_12_BG_baseLcm_B167.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_12_BG_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
          (∀ q ∈ primes_12_BG_baseLcm_B167.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_12_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_12 tables_12_BG_baseLcm
        StagedCellsLow.B_allok_12 B_target_12_BG_baseLcm B_scen_12_BG_baseLcm 360360 B_target_12_BG_baseLcm primes_12_BG_baseLcm_B167
        196 16 56 1000 modulus_12_BG_baseLcm_B167 primes_12_BG_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_BG_baseLcm
        StagedCellsLow.allokCells_ok_12 tables_12_BG_baseLcm_cover tables_12_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_BG_baseLcm

/-! ### `n = 13` (`k = 14`) Track `BG` / `baseLcm` (`D = 360360`, `B_scen = 240.9537`, `B_target = 240.9583`, `19` intervals) -/

section Track_13_BG_baseLcm

def B_scen_13_BG_baseLcm : ℚ := (26023 : ℚ) / 108
def B_target_13_BG_baseLcm : ℚ := (2409583 : ℚ) / 10000
theorem B_scen_le_target_13_BG_baseLcm : B_scen_13_BG_baseLcm ≤ B_target_13_BG_baseLcm := by decide +kernel

/-- `BG/baseLcm` prime list `p_gt_14` (`49` primes, `[17..263]`). -/
def primes_13_BG_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263
]
def NQ_13_BG_baseLcm_p_gt_14 : ℕ := 1280084391441114406409431266580900179288470435733428219464876564143993729431460753636431663745091987
def modulus_13_BG_baseLcm_p_gt_14 : ℕ := 461291211299719987493702651225093188608393206220898193166362918654929580337921197180424514347181348435320

theorem primes_13_BG_baseLcm_p_gt_14_prod_eq : (primes_13_BG_baseLcm_p_gt_14.prod : ℕ) = NQ_13_BG_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_BG_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_BG_baseLcm primes_13_BG_baseLcm_p_gt_14 241 1 4 100 modulus_13_BG_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_BG_baseLcm_p_gt_14 :
    (B_target_13_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_BG_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_BG_baseLcm primes_13_BG_baseLcm_p_gt_14 241 1 4 100 modulus_13_BG_baseLcm_p_gt_14
    primes_13_BG_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `BG/baseLcm` prime list `B191` (`41` primes, `[191..431]`). -/
def primes_13_BG_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431
]
def NQ_13_BG_baseLcm_B191 : ℕ := 234980694249511426935999282770867586246981559743835999673668797709788872813970580364030457964816466321
def modulus_13_BG_baseLcm_B191 : ℕ := 84677642979753937810656701539309843379962274869288740842403287942699518207242438339982015832201261803435560

theorem primes_13_BG_baseLcm_B191_prod_eq : (primes_13_BG_baseLcm_B191.prod : ℕ) = NQ_13_BG_baseLcm_B191 := by decide +kernel

theorem primes_13_BG_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_BG_baseLcm primes_13_BG_baseLcm_B191 241 1 4 100 modulus_13_BG_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_BG_baseLcm_B191 :
    (B_target_13_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_BG_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_BG_baseLcm primes_13_BG_baseLcm_B191 241 1 4 100 modulus_13_BG_baseLcm_B191
    primes_13_BG_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_BG_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 57, (38532 : ℚ) / 239, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295, (27 : ℚ) / 320, (9 : ℚ) / 80], (23589 : ℚ) / 98, ⟨481, 18, (20 : ℚ) / 49⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (12 : ℚ) / 223, (15 : ℚ) / 209, (6 : ℚ) / 61], (9553 : ℚ) / 40, ⟨477, 18, (13 : ℚ) / 20⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (8 : ℚ) / 227, (32 : ℚ) / 681, (51 : ℚ) / 814, (6 : ℚ) / 61], (35030 : ℚ) / 147, ⟨476, 18, (88 : ℚ) / 147⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (2 : ℚ) / 83, (8 : ℚ) / 249, (32 : ℚ) / 747, (13 : ℚ) / 219, (6 : ℚ) / 61], (31169 : ℚ) / 132, ⟨472, 18, (17 : ℚ) / 66⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (6 : ℚ) / 1105, (8 : ℚ) / 1105, (3 : ℚ) / 179, (4 : ℚ) / 179, (9 : ℚ) / 302, (6 : ℚ) / 151, (13 : ℚ) / 219, (6 : ℚ) / 61], (11697 : ℚ) / 50, ⟨467, 18, (22 : ℚ) / 25⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (5 : ℚ) / 808, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (12 : ℚ) / 307, (13 : ℚ) / 219, (6 : ℚ) / 61], (19901 : ℚ) / 86, ⟨462, 18, (35 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(85849 : ℚ) / 110103049, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625, (1990921 : ℚ) / 7112889], [(1 : ℚ) / 1283, (3 : ℚ) / 353, (4 : ℚ) / 353, (6 : ℚ) / 397, (8 : ℚ) / 397, (8 : ℚ) / 295, (12 : ℚ) / 307, (13 : ℚ) / 219, (6 : ℚ) / 61], (14041 : ℚ) / 61, ⟨460, 18, (22 : ℚ) / 61⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295, (12 : ℚ) / 307], (12575 : ℚ) / 54, ⟨465, 18, (20 : ℚ) / 27⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295, (13 : ℚ) / 132], (19283 : ℚ) / 81, ⟨476, 18, (10 : ℚ) / 81⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (12 : ℚ) / 223, (15 : ℚ) / 209], (92343 : ℚ) / 388, ⟨475, 18, (193 : ℚ) / 194⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (8 : ℚ) / 227, (32 : ℚ) / 681, (51 : ℚ) / 814], (33721 : ℚ) / 142, ⟨474, 18, (67 : ℚ) / 71⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (2 : ℚ) / 83, (8 : ℚ) / 249, (32 : ℚ) / 747, (13 : ℚ) / 219], (10899 : ℚ) / 46, ⟨473, 18, (20 : ℚ) / 23⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (6 : ℚ) / 1105, (8 : ℚ) / 1105, (3 : ℚ) / 179, (4 : ℚ) / 179, (9 : ℚ) / 302, (6 : ℚ) / 151, (13 : ℚ) / 219], (42017 : ℚ) / 178, ⟨472, 18, (9 : ℚ) / 89⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (5 : ℚ) / 808, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (12 : ℚ) / 307, (13 : ℚ) / 219], (40859 : ℚ) / 174, ⟨469, 18, (56 : ℚ) / 87⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 353, (4 : ℚ) / 353, (6 : ℚ) / 397, (8 : ℚ) / 397, (8 : ℚ) / 295, (12 : ℚ) / 307, (13 : ℚ) / 219], (34073 : ℚ) / 146, ⟨466, 18, (55 : ℚ) / 73⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (32151 : ℚ) / 136, ⟨472, 18, (55 : ℚ) / 68⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (36095 : ℚ) / 152, ⟨474, 18, (71 : ℚ) / 76⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (10 : ℚ) / 151], (28333 : ℚ) / 120, ⟨472, 18, (13 : ℚ) / 60⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (10 : ℚ) / 273, (17 : ℚ) / 348], (21485 : ℚ) / 91, ⟨472, 18, (18 : ℚ) / 91⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (2 : ℚ) / 83, (8 : ℚ) / 249, (32 : ℚ) / 747], (8443 : ℚ) / 36, ⟨469, 18, (1 : ℚ) / 18⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (6 : ℚ) / 1105, (8 : ℚ) / 1105, (3 : ℚ) / 179, (4 : ℚ) / 179, (9 : ℚ) / 302, (6 : ℚ) / 151], (43925 : ℚ) / 188, ⟨467, 18, (27 : ℚ) / 94⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (5 : ℚ) / 808, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (12 : ℚ) / 307], (34123 : ℚ) / 146, ⟨467, 18, (32 : ℚ) / 73⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 353, (4 : ℚ) / 353, (6 : ℚ) / 397, (8 : ℚ) / 397, (8 : ℚ) / 295, (12 : ℚ) / 307], (23825 : ℚ) / 102, ⟨467, 18, (8 : ℚ) / 51⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467], (12917 : ℚ) / 56, ⟨461, 18, (9 : ℚ) / 28⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467], (10711 : ℚ) / 46, ⟨465, 18, (16 : ℚ) / 23⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 194], (12823 : ℚ) / 55, ⟨466, 18, (16 : ℚ) / 55⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (10 : ℚ) / 389, (23 : ℚ) / 671], (7160 : ℚ) / 31, ⟨461, 18, (29 : ℚ) / 31⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1105, (8 : ℚ) / 1105, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133], (33229 : ℚ) / 144, ⟨461, 18, (37 : ℚ) / 72⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (5 : ℚ) / 808, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762], (22537 : ℚ) / 98, ⟨459, 18, (46 : ℚ) / 49⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 353, (4 : ℚ) / 353, (6 : ℚ) / 397, (8 : ℚ) / 397, (8 : ℚ) / 295], (8044 : ℚ) / 35, ⟨459, 18, (23 : ℚ) / 35⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368], (29255 : ℚ) / 132, ⟨443, 18, (17 : ℚ) / 66⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368], (3907 : ℚ) / 17, ⟨459, 18, (11 : ℚ) / 17⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (9 : ℚ) / 274], (13859 : ℚ) / 62, ⟨447, 18, (2 : ℚ) / 31⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (6 : ℚ) / 1105, (8 : ℚ) / 1105, (1 : ℚ) / 55, (4 : ℚ) / 165], (47509 : ℚ) / 208, ⟨456, 18, (85 : ℚ) / 104⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (5 : ℚ) / 808, (12 : ℚ) / 1009, (16 : ℚ) / 1009, (7 : ℚ) / 331], (32795 : ℚ) / 144, ⟨455, 18, (35 : ℚ) / 72⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 353, (4 : ℚ) / 353, (6 : ℚ) / 397, (8 : ℚ) / 397], (31727 : ℚ) / 140, ⟨453, 18, (17 : ℚ) / 70⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807], (13417 : ℚ) / 62, ⟨432, 18, (25 : ℚ) / 31⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807], (13049 : ℚ) / 60, ⟨434, 18, (29 : ℚ) / 30⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (6 : ℚ) / 1105, (8 : ℚ) / 1105, (11 : ℚ) / 475], (35659 : ℚ) / 162, ⟨440, 18, (19 : ℚ) / 81⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (5 : ℚ) / 808, (4 : ℚ) / 315, (16 : ℚ) / 945], (42052 : ℚ) / 191, ⟨440, 18, (64 : ℚ) / 191⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (4 : ℚ) / 459, (16 : ℚ) / 1377, (11 : ℚ) / 710], (64357 : ℚ) / 292, ⟨440, 18, (117 : ℚ) / 146⟩⟩
]

theorem cells_13_BG_baseLcm_i0_ok_p1 :
    (cells_13_BG_baseLcm_i0.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i0_ok_p2 :
    (cells_13_BG_baseLcm_i0.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i0_ok :
    cells_13_BG_baseLcm_i0.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i0 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i0_ok_p1 cells_13_BG_baseLcm_i0_ok_p2

def cells_13_BG_baseLcm_i1 : List CellRow := [
  ⟨3, 9, 57, (385320 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257, (17 : ℚ) / 203, (22 : ℚ) / 197], (9863 : ℚ) / 41, ⟨481, 18, (5 : ℚ) / 41⟩⟩,
  ⟨3, 9, 63, (425880 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (32 : ℚ) / 597, (124 : ℚ) / 1735, (45 : ℚ) / 461], (21007 : ℚ) / 88, ⟨477, 18, (19 : ℚ) / 44⟩⟩,
  ⟨3, 9, 81, (547560 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 257, (12 : ℚ) / 257, (16 : ℚ) / 257, (45 : ℚ) / 461], (12145 : ℚ) / 51, ⟨476, 18, (14 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (547560 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (13 : ℚ) / 542, (15 : ℚ) / 469, (9 : ℚ) / 211, (24 : ℚ) / 407, (45 : ℚ) / 461], (26903 : ℚ) / 114, ⟨471, 18, (56 : ℚ) / 57⟩⟩,
  ⟨3, 9, 81, (547560 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (1 : ℚ) / 185, (4 : ℚ) / 555, (1 : ℚ) / 60, (1 : ℚ) / 45, (4 : ℚ) / 135, (13 : ℚ) / 329, (24 : ℚ) / 407, (45 : ℚ) / 461], (9817 : ℚ) / 42, ⟨467, 18, (10 : ℚ) / 21⟩⟩,
  ⟨3, 9, 81, (547560 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (5 : ℚ) / 812, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (15 : ℚ) / 386, (24 : ℚ) / 407, (45 : ℚ) / 461], (21271 : ℚ) / 92, ⟨462, 18, (19 : ℚ) / 46⟩⟩,
  ⟨3, 9, 81, (547560 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649, (497025 : ℚ) / 1787569], [(1 : ℚ) / 1283, (5 : ℚ) / 594, (10 : ℚ) / 891, (11 : ℚ) / 735, (9 : ℚ) / 451, (7 : ℚ) / 257, (15 : ℚ) / 386, (24 : ℚ) / 407, (45 : ℚ) / 461], (33125 : ℚ) / 144, ⟨460, 18, (5 : ℚ) / 72⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257, (15 : ℚ) / 386], (20752 : ℚ) / 89, ⟨466, 18, (30 : ℚ) / 89⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257, (9 : ℚ) / 92], (12395 : ℚ) / 52, ⟨476, 18, (19 : ℚ) / 26⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (32 : ℚ) / 597, (124 : ℚ) / 1735], (14777 : ℚ) / 62, ⟨476, 18, (21 : ℚ) / 31⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 257, (12 : ℚ) / 257, (16 : ℚ) / 257], (5944 : ℚ) / 25, ⟨475, 18, (13 : ℚ) / 25⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (13 : ℚ) / 542, (15 : ℚ) / 469, (9 : ℚ) / 211, (24 : ℚ) / 407], (22064 : ℚ) / 93, ⟨474, 18, (46 : ℚ) / 93⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (1 : ℚ) / 185, (4 : ℚ) / 555, (1 : ℚ) / 60, (1 : ℚ) / 45, (4 : ℚ) / 135, (13 : ℚ) / 329, (24 : ℚ) / 407], (15832 : ℚ) / 67, ⟨472, 18, (40 : ℚ) / 67⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (5 : ℚ) / 812, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (15 : ℚ) / 386, (24 : ℚ) / 407], (3291 : ℚ) / 14, ⟨470, 18, (1 : ℚ) / 7⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (5 : ℚ) / 594, (10 : ℚ) / 891, (11 : ℚ) / 735, (9 : ℚ) / 451, (7 : ℚ) / 257, (15 : ℚ) / 386, (24 : ℚ) / 407], (27107 : ℚ) / 116, ⟨467, 18, (21 : ℚ) / 58⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (34553 : ℚ) / 146, ⟨473, 18, (24 : ℚ) / 73⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (67039 : ℚ) / 282, ⟨475, 18, (64 : ℚ) / 141⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (15 : ℚ) / 227], (21277 : ℚ) / 90, ⟨472, 18, (37 : ℚ) / 45⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (11 : ℚ) / 302, (17 : ℚ) / 350], (20325 : ℚ) / 86, ⟨472, 18, (29 : ℚ) / 43⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (13 : ℚ) / 542, (15 : ℚ) / 469, (9 : ℚ) / 211], (17375 : ℚ) / 74, ⟨469, 18, (22 : ℚ) / 37⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (1 : ℚ) / 185, (4 : ℚ) / 555, (1 : ℚ) / 60, (1 : ℚ) / 45, (4 : ℚ) / 135, (13 : ℚ) / 329], (7717 : ℚ) / 33, ⟨467, 18, (23 : ℚ) / 33⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (5 : ℚ) / 812, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (15 : ℚ) / 386], (6316 : ℚ) / 27, ⟨467, 18, (23 : ℚ) / 27⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (5 : ℚ) / 594, (10 : ℚ) / 891, (11 : ℚ) / 735, (9 : ℚ) / 451, (7 : ℚ) / 257, (15 : ℚ) / 386], (24787 : ℚ) / 106, ⟨467, 18, (36 : ℚ) / 53⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476], (13626 : ℚ) / 59, ⟨461, 18, (53 : ℚ) / 59⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476], (34271 : ℚ) / 147, ⟨466, 18, (40 : ℚ) / 147⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (28 : ℚ) / 607], (28935 : ℚ) / 124, ⟨466, 18, (43 : ℚ) / 62⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (19 : ℚ) / 742, (7 : ℚ) / 205], (160453 : ℚ) / 694, ⟨462, 18, (139 : ℚ) / 347⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (1 : ℚ) / 185, (4 : ℚ) / 555, (7 : ℚ) / 416, (7 : ℚ) / 312, (7 : ℚ) / 234], (19859 : ℚ) / 86, ⟨461, 18, (36 : ℚ) / 43⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 812, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253], (6674 : ℚ) / 29, ⟨460, 18, (8 : ℚ) / 29⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 594, (10 : ℚ) / 891, (11 : ℚ) / 735, (9 : ℚ) / 451, (7 : ℚ) / 257], (17714 : ℚ) / 77, ⟨460, 18, (8 : ℚ) / 77⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367], (6432 : ℚ) / 29, ⟨443, 18, (17 : ℚ) / 29⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367], (18859 : ℚ) / 82, ⟨459, 18, (40 : ℚ) / 41⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (15 : ℚ) / 461], (10965 : ℚ) / 49, ⟨447, 18, (27 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (1 : ℚ) / 185, (4 : ℚ) / 555, (8 : ℚ) / 445, (7 : ℚ) / 292], (10059 : ℚ) / 44, ⟨457, 18, (5 : ℚ) / 22⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 812, (11 : ℚ) / 934, (22 : ℚ) / 1401, (25 : ℚ) / 1194], (13906 : ℚ) / 61, ⟨455, 18, (57 : ℚ) / 61⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 594, (10 : ℚ) / 891, (11 : ℚ) / 735, (9 : ℚ) / 451], (14293 : ℚ) / 63, ⟨453, 18, (47 : ℚ) / 63⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043], (8880 : ℚ) / 41, ⟨433, 18, (7 : ℚ) / 41⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043], (50063 : ℚ) / 230, ⟨435, 18, (38 : ℚ) / 115⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (1 : ℚ) / 185, (4 : ℚ) / 555, (13 : ℚ) / 564], (20259 : ℚ) / 92, ⟨440, 18, (19 : ℚ) / 46⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (5 : ℚ) / 812, (10 : ℚ) / 791, (13 : ℚ) / 771], (10352 : ℚ) / 47, ⟨440, 18, (24 : ℚ) / 47⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (7 : ℚ) / 807, (11 : ℚ) / 951, (25 : ℚ) / 1621], (22049 : ℚ) / 100, ⟨440, 18, (49 : ℚ) / 50⟩⟩
]

theorem cells_13_BG_baseLcm_i1_ok_p1 :
    (cells_13_BG_baseLcm_i1.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i1_ok_p2 :
    (cells_13_BG_baseLcm_i1.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i1_ok :
    cells_13_BG_baseLcm_i1.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i1 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i1_ok_p1 cells_13_BG_baseLcm_i1_ok_p2

def cells_13_BG_baseLcm_i2 : List CellRow := [
  ⟨3, 9, 57, (19760 : ℚ) / 139, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75, (17 : ℚ) / 206, (23 : ℚ) / 209], (48391 : ℚ) / 201, ⟨481, 18, (101 : ℚ) / 201⟩⟩,
  ⟨3, 9, 63, (21840 : ℚ) / 139, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 169, (12 : ℚ) / 169, (17 : ℚ) / 179], (16480 : ℚ) / 69, ⟨477, 18, (47 : ℚ) / 69⟩⟩,
  ⟨3, 9, 81, (28080 : ℚ) / 139, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (10 : ℚ) / 287, (40 : ℚ) / 861, (160 : ℚ) / 2583, (17 : ℚ) / 179], (8817 : ℚ) / 37, ⟨476, 18, (22 : ℚ) / 37⟩⟩,
  ⟨3, 9, 81, (28080 : ℚ) / 139, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (12 : ℚ) / 503, (16 : ℚ) / 503, (26 : ℚ) / 613, (12 : ℚ) / 205, (17 : ℚ) / 179], (12277 : ℚ) / 52, ⟨472, 18, (5 : ℚ) / 26⟩⟩,
  ⟨3, 9, 81, (28080 : ℚ) / 139, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (5 : ℚ) / 934, (10 : ℚ) / 1401, (7 : ℚ) / 422, (14 : ℚ) / 633, (11 : ℚ) / 373, (44 : ℚ) / 1119, (12 : ℚ) / 205, (17 : ℚ) / 179], (11227 : ℚ) / 48, ⟨467, 18, (19 : ℚ) / 24⟩⟩,
  ⟨3, 9, 81, (28080 : ℚ) / 139, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (8 : ℚ) / 205, (12 : ℚ) / 205, (17 : ℚ) / 179], (24065 : ℚ) / 104, ⟨462, 18, (41 : ℚ) / 52⟩⟩,
  ⟨3, 9, 81, (28080 : ℚ) / 139, [(85849 : ℚ) / 110103049, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681, (121 : ℚ) / 441], [(1 : ℚ) / 1283, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611, (2 : ℚ) / 75, (8 : ℚ) / 205, (12 : ℚ) / 205, (17 : ℚ) / 179], (9437 : ℚ) / 41, ⟨460, 18, (14 : ℚ) / 41⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75, (8 : ℚ) / 205], (25447 : ℚ) / 109, ⟨466, 18, (100 : ℚ) / 109⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75, (4 : ℚ) / 41], (58243 : ℚ) / 244, ⟨477, 18, (49 : ℚ) / 122⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 169, (12 : ℚ) / 169], (15032 : ℚ) / 63, ⟨477, 18, (13 : ℚ) / 63⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (10 : ℚ) / 287, (40 : ℚ) / 861, (160 : ℚ) / 2583], (15950 : ℚ) / 67, ⟨476, 18, (8 : ℚ) / 67⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (12 : ℚ) / 503, (16 : ℚ) / 503, (26 : ℚ) / 613, (12 : ℚ) / 205], (15437 : ℚ) / 65, ⟨474, 18, (64 : ℚ) / 65⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (5 : ℚ) / 934, (10 : ℚ) / 1401, (7 : ℚ) / 422, (14 : ℚ) / 633, (11 : ℚ) / 373, (44 : ℚ) / 1119, (12 : ℚ) / 205], (39275 : ℚ) / 166, ⟨473, 18, (16 : ℚ) / 83⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (8 : ℚ) / 205, (12 : ℚ) / 205], (39547 : ℚ) / 168, ⟨470, 18, (67 : ℚ) / 84⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611, (2 : ℚ) / 75, (8 : ℚ) / 205, (12 : ℚ) / 205], (16377 : ℚ) / 70, ⟨467, 18, (32 : ℚ) / 35⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (13271 : ℚ) / 56, ⟨473, 18, (27 : ℚ) / 28⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (26661 : ℚ) / 112, ⟨476, 18, (5 : ℚ) / 56⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 137], (21060 : ℚ) / 89, ⟨473, 18, (23 : ℚ) / 89⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (9 : ℚ) / 248, (3 : ℚ) / 62], (14905 : ℚ) / 63, ⟨473, 18, (11 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (12 : ℚ) / 503, (16 : ℚ) / 503, (26 : ℚ) / 613], (42299 : ℚ) / 180, ⟨469, 18, (89 : ℚ) / 90⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (5 : ℚ) / 934, (10 : ℚ) / 1401, (7 : ℚ) / 422, (14 : ℚ) / 633, (11 : ℚ) / 373, (44 : ℚ) / 1119], (30901 : ℚ) / 132, ⟨468, 18, (13 : ℚ) / 66⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (8 : ℚ) / 205], (17097 : ℚ) / 73, ⟨468, 18, (30 : ℚ) / 73⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611, (2 : ℚ) / 75, (8 : ℚ) / 205], (24109 : ℚ) / 103, ⟨468, 18, (14 : ℚ) / 103⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369], (7165 : ℚ) / 31, ⟨462, 18, (8 : ℚ) / 31⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369], (31731 : ℚ) / 136, ⟨466, 18, (43 : ℚ) / 68⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (11 : ℚ) / 241], (10980 : ℚ) / 47, ⟨467, 18, (11 : ℚ) / 47⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (17 : ℚ) / 672, (11 : ℚ) / 326], (34717 : ℚ) / 150, ⟨462, 18, (67 : ℚ) / 75⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (5 : ℚ) / 934, (10 : ℚ) / 1401, (21 : ℚ) / 1261, (28 : ℚ) / 1261, (13 : ℚ) / 439], (11331 : ℚ) / 49, ⟨462, 18, (24 : ℚ) / 49⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461], (37793 : ℚ) / 164, ⟨460, 18, (73 : ℚ) / 82⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611, (2 : ℚ) / 75], (2994 : ℚ) / 13, ⟨460, 18, (8 : ℚ) / 13⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224], (40403 : ℚ) / 182, ⟨443, 18, (90 : ℚ) / 91⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224], (30385 : ℚ) / 132, ⟨460, 18, (25 : ℚ) / 66⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (9 : ℚ) / 278], (15449 : ℚ) / 69, ⟨447, 18, (55 : ℚ) / 69⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (5 : ℚ) / 934, (10 : ℚ) / 1401, (5 : ℚ) / 279, (13 : ℚ) / 544], (9380 : ℚ) / 41, ⟨457, 18, (23 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48], (24635 : ℚ) / 108, ⟨456, 18, (11 : ℚ) / 54⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611], (25877 : ℚ) / 114, ⟨453, 18, (56 : ℚ) / 57⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738], (24701 : ℚ) / 114, ⟨433, 18, (20 : ℚ) / 57⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738], (9799 : ℚ) / 45, ⟨435, 18, (23 : ℚ) / 45⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (5 : ℚ) / 934, (10 : ℚ) / 1401, (9 : ℚ) / 394], (34381 : ℚ) / 156, ⟨440, 18, (61 : ℚ) / 78⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (9 : ℚ) / 719, (11 : ℚ) / 659], (15650 : ℚ) / 71, ⟨440, 18, (60 : ℚ) / 71⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (8 : ℚ) / 931, (11 : ℚ) / 960, (9 : ℚ) / 589], (12137 : ℚ) / 55, ⟨441, 18, (19 : ℚ) / 55⟩⟩
]

theorem cells_13_BG_baseLcm_i2_ok_p1 :
    (cells_13_BG_baseLcm_i2.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i2_ok_p2 :
    (cells_13_BG_baseLcm_i2.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i2_ok :
    cells_13_BG_baseLcm_i2.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i2 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i2_ok_p1 cells_13_BG_baseLcm_i2_ok_p2

def cells_13_BG_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264, (24 : ℚ) / 293, (13 : ℚ) / 119], (19499 : ℚ) / 81, ⟨481, 18, (37 : ℚ) / 81⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (10 : ℚ) / 189, (23 : ℚ) / 326, (18 : ℚ) / 191], (32957 : ℚ) / 138, ⟨477, 18, (44 : ℚ) / 69⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (9 : ℚ) / 260, (3 : ℚ) / 65, (4 : ℚ) / 65, (18 : ℚ) / 191], (48611 : ℚ) / 204, ⟨476, 18, (59 : ℚ) / 102⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (9 : ℚ) / 382, (6 : ℚ) / 191, (8 : ℚ) / 191, (71 : ℚ) / 1208, (18 : ℚ) / 191], (15822 : ℚ) / 67, ⟨472, 18, (20 : ℚ) / 67⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (4 : ℚ) / 751, (5 : ℚ) / 704, (1 : ℚ) / 61, (4 : ℚ) / 183, (13 : ℚ) / 446, (11 : ℚ) / 283, (71 : ℚ) / 1208, (18 : ℚ) / 191], (13103 : ℚ) / 56, ⟨467, 18, (27 : ℚ) / 28⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469, (9 : ℚ) / 236, (71 : ℚ) / 1208, (18 : ℚ) / 191], (9719 : ℚ) / 42, ⟨462, 18, (17 : ℚ) / 21⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 28417, [(85849 : ℚ) / 110103049, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241, (40401 : ℚ) / 148225], [(1 : ℚ) / 1283, (11 : ℚ) / 1319, (29 : ℚ) / 2608, (29 : ℚ) / 1956, (29 : ℚ) / 1467, (7 : ℚ) / 264, (9 : ℚ) / 236, (71 : ℚ) / 1208, (18 : ℚ) / 191], (49723 : ℚ) / 216, ⟨460, 18, (43 : ℚ) / 108⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264, (9 : ℚ) / 236], (14963 : ℚ) / 64, ⟨467, 18, (19 : ℚ) / 32⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264, (19 : ℚ) / 196], (31061 : ℚ) / 130, ⟨477, 18, (56 : ℚ) / 65⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (10 : ℚ) / 189, (23 : ℚ) / 326], (16241 : ℚ) / 68, ⟨477, 18, (23 : ℚ) / 34⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (9 : ℚ) / 260, (3 : ℚ) / 65, (4 : ℚ) / 65], (16205 : ℚ) / 68, ⟨476, 18, (21 : ℚ) / 34⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (9 : ℚ) / 382, (6 : ℚ) / 191, (8 : ℚ) / 191, (71 : ℚ) / 1208], (20451 : ℚ) / 86, ⟨475, 18, (26 : ℚ) / 43⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (4 : ℚ) / 751, (5 : ℚ) / 704, (1 : ℚ) / 61, (4 : ℚ) / 183, (13 : ℚ) / 446, (11 : ℚ) / 283, (71 : ℚ) / 1208], (7819 : ℚ) / 33, ⟨473, 18, (29 : ℚ) / 33⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469, (9 : ℚ) / 236, (71 : ℚ) / 1208], (707 : ℚ) / 3, ⟨471, 18, (1 : ℚ) / 3⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(1 : ℚ) / 1283, (11 : ℚ) / 1319, (29 : ℚ) / 2608, (29 : ℚ) / 1956, (29 : ℚ) / 1467, (7 : ℚ) / 264, (9 : ℚ) / 236, (71 : ℚ) / 1208], (7730 : ℚ) / 33, ⟨468, 18, (16 : ℚ) / 33⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264], (20871 : ℚ) / 88, ⟨474, 18, (15 : ℚ) / 44⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264], (41929 : ℚ) / 176, ⟨476, 18, (41 : ℚ) / 88⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324, (15 : ℚ) / 232], (16345 : ℚ) / 69, ⟨473, 18, (53 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (14 : ℚ) / 391, (37 : ℚ) / 775], (22267 : ℚ) / 94, ⟨473, 18, (36 : ℚ) / 47⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (9 : ℚ) / 382, (6 : ℚ) / 191, (8 : ℚ) / 191], (33417 : ℚ) / 142, ⟨470, 18, (47 : ℚ) / 71⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (4 : ℚ) / 751, (5 : ℚ) / 704, (1 : ℚ) / 61, (4 : ℚ) / 183, (13 : ℚ) / 446, (11 : ℚ) / 283], (11020 : ℚ) / 47, ⟨468, 18, (44 : ℚ) / 47⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469, (9 : ℚ) / 236], (211753 : ℚ) / 903, ⟨468, 18, (902 : ℚ) / 903⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889], [(1 : ℚ) / 1283, (11 : ℚ) / 1319, (29 : ℚ) / 2608, (29 : ℚ) / 1956, (29 : ℚ) / 1467, (7 : ℚ) / 264, (9 : ℚ) / 236], (18516 : ℚ) / 79, ⟨468, 18, (60 : ℚ) / 79⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324], (18965 : ℚ) / 82, ⟨462, 18, (23 : ℚ) / 41⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (25 : ℚ) / 1324], (21479 : ℚ) / 92, ⟨466, 18, (43 : ℚ) / 46⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75, (30 : ℚ) / 661], (42547 : ℚ) / 182, ⟨467, 18, (50 : ℚ) / 91⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (11 : ℚ) / 437, (24 : ℚ) / 715], (8801 : ℚ) / 38, ⟨463, 18, (4 : ℚ) / 19⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (4 : ℚ) / 751, (5 : ℚ) / 704, (3 : ℚ) / 181, (4 : ℚ) / 181, (16 : ℚ) / 543], (31471 : ℚ) / 136, ⟨462, 18, (55 : ℚ) / 68⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469], (12913 : ℚ) / 56, ⟨461, 18, (5 : ℚ) / 28⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(1 : ℚ) / 1283, (11 : ℚ) / 1319, (29 : ℚ) / 2608, (29 : ℚ) / 1956, (29 : ℚ) / 1467, (7 : ℚ) / 264], (15211 : ℚ) / 66, ⟨460, 18, (31 : ℚ) / 33⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75], (21101 : ℚ) / 95, ⟨444, 18, (22 : ℚ) / 95⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (1 : ℚ) / 75], (6679 : ℚ) / 29, ⟨460, 18, (18 : ℚ) / 29⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165, (19 : ℚ) / 590], (17698 : ℚ) / 79, ⟨448, 18, (4 : ℚ) / 79⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(1 : ℚ) / 1283, (4 : ℚ) / 751, (5 : ℚ) / 704, (12 : ℚ) / 673, (16 : ℚ) / 673], (13048 : ℚ) / 57, ⟨457, 18, (47 : ℚ) / 57⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (5 : ℚ) / 429, (3 : ℚ) / 193, (4 : ℚ) / 193], (18941 : ℚ) / 83, ⟨456, 18, (34 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(1 : ℚ) / 1283, (11 : ℚ) / 1319, (29 : ℚ) / 2608, (29 : ℚ) / 1956, (29 : ℚ) / 1467], (9766 : ℚ) / 43, ⟨454, 18, (10 : ℚ) / 43⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165], (30781 : ℚ) / 142, ⟨433, 18, (38 : ℚ) / 71⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(1 : ℚ) / 1283, (3 : ℚ) / 565, (4 : ℚ) / 565, (11 : ℚ) / 1165], (10021 : ℚ) / 46, ⟨435, 18, (16 : ℚ) / 23⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225], [(1 : ℚ) / 1283, (4 : ℚ) / 751, (5 : ℚ) / 704, (44 : ℚ) / 1935], (31309 : ℚ) / 142, ⟨440, 18, (69 : ℚ) / 71⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 490, (3 : ℚ) / 241, (4 : ℚ) / 241], (48509 : ℚ) / 220, ⟨440, 18, (109 : ℚ) / 110⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(1 : ℚ) / 1283, (9 : ℚ) / 1052, (3 : ℚ) / 263, (4 : ℚ) / 263], (10155 : ℚ) / 46, ⟨441, 18, (12 : ℚ) / 23⟩⟩
]

theorem cells_13_BG_baseLcm_i3_ok_p1 :
    (cells_13_BG_baseLcm_i3.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i3_ok_p2 :
    (cells_13_BG_baseLcm_i3.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i3_ok :
    cells_13_BG_baseLcm_i3.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i3 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i3_ok_p1 cells_13_BG_baseLcm_i3_ok_p2

def cells_13_BG_baseLcm_i4 : List CellRow := [
  ⟨3, 9, 57, (321100 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305, (15 : ℚ) / 184, (5 : ℚ) / 46], (13730 : ℚ) / 57, ⟨481, 18, (43 : ℚ) / 57⟩⟩,
  ⟨3, 9, 63, (354900 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (7 : ℚ) / 134, (14 : ℚ) / 201, (19 : ℚ) / 201], (36325 : ℚ) / 152, ⟨477, 18, (73 : ℚ) / 76⟩⟩,
  ⟨3, 9, 81, (456300 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (4 : ℚ) / 117, (15 : ℚ) / 329, (20 : ℚ) / 329, (19 : ℚ) / 201], (52937 : ℚ) / 222, ⟨476, 18, (101 : ℚ) / 111⟩⟩,
  ⟨3, 9, 81, (456300 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (11 : ℚ) / 469, (33 : ℚ) / 1055, (44 : ℚ) / 1055, (16 : ℚ) / 279, (19 : ℚ) / 201], (7324 : ℚ) / 31, ⟨472, 18, (16 : ℚ) / 31⟩⟩,
  ⟨3, 9, 81, (456300 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 566, (2 : ℚ) / 283, (3 : ℚ) / 184, (1 : ℚ) / 46, (2 : ℚ) / 69, (8 : ℚ) / 207, (16 : ℚ) / 279, (19 : ℚ) / 201], (14276 : ℚ) / 61, ⟨468, 18, (4 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (456300 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297, (9 : ℚ) / 235, (16 : ℚ) / 279, (19 : ℚ) / 201], (29173 : ℚ) / 126, ⟨463, 18, (4 : ℚ) / 63⟩⟩,
  ⟨3, 9, 81, (456300 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025, (494209 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1090, (5 : ℚ) / 454, (10 : ℚ) / 681, (27 : ℚ) / 1379, (8 : ℚ) / 305, (9 : ℚ) / 235, (16 : ℚ) / 279, (19 : ℚ) / 201], (22573 : ℚ) / 98, ⟨460, 18, (33 : ℚ) / 49⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305, (9 : ℚ) / 235], (26225 : ℚ) / 112, ⟨468, 18, (17 : ℚ) / 56⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305, (11 : ℚ) / 115], (182423 : ℚ) / 762, ⟨478, 18, (305 : ℚ) / 381⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (7 : ℚ) / 134, (14 : ℚ) / 201], (9812 : ℚ) / 41, ⟨478, 18, (26 : ℚ) / 41⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (4 : ℚ) / 117, (15 : ℚ) / 329, (20 : ℚ) / 329], (5731 : ℚ) / 24, ⟨477, 18, (7 : ℚ) / 12⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (11 : ℚ) / 469, (33 : ℚ) / 1055, (44 : ℚ) / 1055, (16 : ℚ) / 279], (8338 : ℚ) / 35, ⟨476, 18, (16 : ℚ) / 35⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 566, (2 : ℚ) / 283, (3 : ℚ) / 184, (1 : ℚ) / 46, (2 : ℚ) / 69, (8 : ℚ) / 207, (16 : ℚ) / 279], (70243 : ℚ) / 296, ⟨474, 18, (91 : ℚ) / 148⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297, (9 : ℚ) / 235, (16 : ℚ) / 279], (66111 : ℚ) / 280, ⟨472, 18, (31 : ℚ) / 140⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (9 : ℚ) / 1090, (5 : ℚ) / 454, (10 : ℚ) / 681, (27 : ℚ) / 1379, (8 : ℚ) / 305, (9 : ℚ) / 235, (16 : ℚ) / 279], (17837 : ℚ) / 76, ⟨469, 18, (15 : ℚ) / 38⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305], (31357 : ℚ) / 132, ⟨475, 18, (7 : ℚ) / 66⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305], (51541 : ℚ) / 216, ⟨477, 18, (25 : ℚ) / 108⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (2 : ℚ) / 31], (41749 : ℚ) / 176, ⟨474, 18, (37 : ℚ) / 88⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (22 : ℚ) / 617, (30 : ℚ) / 631], (14468 : ℚ) / 61, ⟨474, 18, (22 : ℚ) / 61⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (11 : ℚ) / 469, (33 : ℚ) / 1055, (44 : ℚ) / 1055], (18141 : ℚ) / 77, ⟨471, 18, (15 : ℚ) / 77⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 566, (2 : ℚ) / 283, (3 : ℚ) / 184, (1 : ℚ) / 46, (2 : ℚ) / 69, (8 : ℚ) / 207], (7979 : ℚ) / 34, ⟨469, 18, (6 : ℚ) / 17⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297, (9 : ℚ) / 235], (20661 : ℚ) / 88, ⟨469, 18, (25 : ℚ) / 44⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1090, (5 : ℚ) / 454, (10 : ℚ) / 681, (27 : ℚ) / 1379, (8 : ℚ) / 305, (9 : ℚ) / 235], (48343 : ℚ) / 206, ⟨469, 18, (36 : ℚ) / 103⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017], (6253 : ℚ) / 27, ⟨463, 18, (5 : ℚ) / 27⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017], (13793 : ℚ) / 59, ⟨467, 18, (33 : ℚ) / 59⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (15 : ℚ) / 334], (18961 : ℚ) / 81, ⟨468, 18, (14 : ℚ) / 81⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 281, (19 : ℚ) / 572], (26903 : ℚ) / 116, ⟨463, 18, (49 : ℚ) / 58⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 566, (2 : ℚ) / 283, (33 : ℚ) / 2014, (13 : ℚ) / 595, (19 : ℚ) / 652], (17145 : ℚ) / 74, ⟨463, 18, (14 : ℚ) / 37⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297], (30479 : ℚ) / 132, ⟨461, 18, (53 : ℚ) / 66⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1090, (5 : ℚ) / 454, (10 : ℚ) / 681, (27 : ℚ) / 1379, (8 : ℚ) / 305], (30003 : ℚ) / 130, ⟨461, 18, (38 : ℚ) / 65⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530], (20457 : ℚ) / 92, ⟨444, 18, (33 : ℚ) / 46⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530], (12911 : ℚ) / 56, ⟨461, 18, (3 : ℚ) / 28⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (14 : ℚ) / 439], (22427 : ℚ) / 100, ⟨448, 18, (27 : ℚ) / 50⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 566, (2 : ℚ) / 283, (10 : ℚ) / 567, (21 : ℚ) / 893], (25203 : ℚ) / 110, ⟨458, 18, (13 : ℚ) / 55⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (3 : ℚ) / 260, (1 : ℚ) / 65, (4 : ℚ) / 195], (13021 : ℚ) / 57, ⟨456, 18, (50 : ℚ) / 57⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (9 : ℚ) / 1090, (5 : ℚ) / 454, (10 : ℚ) / 681, (27 : ℚ) / 1379], (4320 : ℚ) / 19, ⟨454, 18, (14 : ℚ) / 19⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962], (12800 : ℚ) / 59, ⟨433, 18, (53 : ℚ) / 59⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962], (37501 : ℚ) / 172, ⟨436, 18, (5 : ℚ) / 86⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 566, (2 : ℚ) / 283, (2 : ℚ) / 89], (31329 : ℚ) / 142, ⟨441, 18, (18 : ℚ) / 71⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (6 : ℚ) / 487, (8 : ℚ) / 487], (28245 : ℚ) / 128, ⟨441, 18, (21 : ℚ) / 64⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531], (12152 : ℚ) / 55, ⟨441, 18, (49 : ℚ) / 55⟩⟩
]

theorem cells_13_BG_baseLcm_i4_ok_p1 :
    (cells_13_BG_baseLcm_i4.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i4_ok_p2 :
    (cells_13_BG_baseLcm_i4.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i4_ok :
    cells_13_BG_baseLcm_i4.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i4 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i4_ok_p1 cells_13_BG_baseLcm_i4_ok_p2

def cells_13_BG_baseLcm_i5 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (14 : ℚ) / 173, (56 : ℚ) / 519], (10117 : ℚ) / 42, ⟨481, 18, (16 : ℚ) / 21⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159, (53 : ℚ) / 565], (19119 : ℚ) / 80, ⟨477, 18, (39 : ℚ) / 40⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480, (53 : ℚ) / 565], (3100 : ℚ) / 13, ⟨476, 18, (12 : ℚ) / 13⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281, (53 : ℚ) / 565], (41111 : ℚ) / 174, ⟨472, 18, (47 : ℚ) / 87⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511, (16 : ℚ) / 281, (53 : ℚ) / 565], (25749 : ℚ) / 110, ⟨468, 18, (9 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281, (53 : ℚ) / 565], (28245 : ℚ) / 122, ⟨463, 18, (2 : ℚ) / 61⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201, (1974025 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281, (53 : ℚ) / 565], (9905 : ℚ) / 43, ⟨460, 18, (30 : ℚ) / 43⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (11 : ℚ) / 289], (18751 : ℚ) / 80, ⟨468, 18, (31 : ℚ) / 40⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (19 : ℚ) / 200], (27319 : ℚ) / 114, ⟨479, 18, (16 : ℚ) / 57⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159], (21321 : ℚ) / 89, ⟨479, 18, (11 : ℚ) / 89⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480], (26533 : ℚ) / 111, ⟨478, 18, (8 : ℚ) / 111⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281], (43403 : ℚ) / 182, ⟨476, 18, (87 : ℚ) / 91⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (5 : ℚ) / 952, (5 : ℚ) / 714, (8 : ℚ) / 493, (14 : ℚ) / 647, (53 : ℚ) / 1837, (212 : ℚ) / 5511, (16 : ℚ) / 281], (16394 : ℚ) / 69, ⟨475, 18, (13 : ℚ) / 69⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281], (159761 : ℚ) / 676, ⟨472, 18, (225 : ℚ) / 338⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 365, (4 : ℚ) / 365, (7 : ℚ) / 479, (25 : ℚ) / 1283, (17 : ℚ) / 652, (11 : ℚ) / 289, (16 : ℚ) / 281], (31013 : ℚ) / 132, ⟨469, 18, (59 : ℚ) / 66⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (42557 : ℚ) / 179, ⟨475, 18, (89 : ℚ) / 179⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (12657 : ℚ) / 53, ⟨477, 18, (33 : ℚ) / 53⟩⟩,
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

theorem cells_13_BG_baseLcm_i5_ok_p1 :
    (cells_13_BG_baseLcm_i5.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i5_ok_p2 :
    (cells_13_BG_baseLcm_i5.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i5_ok :
    cells_13_BG_baseLcm_i5.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i5 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i5_ok_p1 cells_13_BG_baseLcm_i5_ok_p2

def cells_13_BG_baseLcm_i6 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420, (20 : ℚ) / 249, (80 : ℚ) / 747], (12768 : ℚ) / 53, ⟨481, 18, (43 : ℚ) / 53⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (17 : ℚ) / 329, (35 : ℚ) / 508, (4 : ℚ) / 43], (22949 : ℚ) / 96, ⟨478, 18, (5 : ℚ) / 48⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (13 : ℚ) / 385, (19 : ℚ) / 422, (29 : ℚ) / 483, (4 : ℚ) / 43], (17647 : ℚ) / 74, ⟨476, 18, (35 : ℚ) / 37⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (8 : ℚ) / 345, (3 : ℚ) / 97, (4 : ℚ) / 97, (19 : ℚ) / 336, (4 : ℚ) / 43], (34025 : ℚ) / 144, ⟨472, 18, (41 : ℚ) / 72⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 574, (2 : ℚ) / 287, (24 : ℚ) / 1487, (32 : ℚ) / 1487, (47 : ℚ) / 1638, (94 : ℚ) / 2457, (19 : ℚ) / 336, (4 : ℚ) / 43], (10769 : ℚ) / 46, ⟨468, 18, (5 : ℚ) / 23⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103, (7 : ℚ) / 185, (19 : ℚ) / 336, (4 : ℚ) / 43], (13891 : ℚ) / 60, ⟨463, 18, (1 : ℚ) / 30⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (11 : ℚ) / 420, (7 : ℚ) / 185, (19 : ℚ) / 336, (4 : ℚ) / 43], (132727 : ℚ) / 576, ⟨460, 18, (247 : ℚ) / 288⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420, (7 : ℚ) / 185], (30481 : ℚ) / 130, ⟨468, 18, (61 : ℚ) / 65⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420, (27 : ℚ) / 286], (37397 : ℚ) / 156, ⟨479, 18, (35 : ℚ) / 78⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (17 : ℚ) / 329, (35 : ℚ) / 508], (26126 : ℚ) / 109, ⟨479, 18, (41 : ℚ) / 109⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (13 : ℚ) / 385, (19 : ℚ) / 422, (29 : ℚ) / 483], (10999 : ℚ) / 46, ⟨478, 18, (5 : ℚ) / 23⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (8 : ℚ) / 345, (3 : ℚ) / 97, (4 : ℚ) / 97, (19 : ℚ) / 336], (17653 : ℚ) / 74, ⟨477, 18, (4 : ℚ) / 37⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (3 : ℚ) / 574, (2 : ℚ) / 287, (24 : ℚ) / 1487, (32 : ℚ) / 1487, (47 : ℚ) / 1638, (94 : ℚ) / 2457, (19 : ℚ) / 336], (20203 : ℚ) / 85, ⟨475, 18, (31 : ℚ) / 85⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103, (7 : ℚ) / 185, (19 : ℚ) / 336], (8983 : ℚ) / 38, ⟨472, 18, (15 : ℚ) / 19⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (11 : ℚ) / 420, (7 : ℚ) / 185, (19 : ℚ) / 336], (7993 : ℚ) / 34, ⟨470, 18, (3 : ℚ) / 17⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420], (78049 : ℚ) / 328, ⟨475, 18, (149 : ℚ) / 164⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420], (14102 : ℚ) / 59, ⟨478, 18, (2 : ℚ) / 59⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (21 : ℚ) / 328], (26617 : ℚ) / 112, ⟨475, 18, (17 : ℚ) / 56⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 312, (11 : ℚ) / 234], (22331 : ℚ) / 94, ⟨475, 18, (6 : ℚ) / 47⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (8 : ℚ) / 345, (3 : ℚ) / 97, (4 : ℚ) / 97], (39175 : ℚ) / 166, ⟨471, 18, (82 : ℚ) / 83⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (3 : ℚ) / 574, (2 : ℚ) / 287, (24 : ℚ) / 1487, (32 : ℚ) / 1487, (47 : ℚ) / 1638, (94 : ℚ) / 2457], (21161 : ℚ) / 90, ⟨470, 18, (11 : ℚ) / 45⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103, (7 : ℚ) / 185], (18576 : ℚ) / 79, ⟨470, 18, (22 : ℚ) / 79⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (11 : ℚ) / 420, (7 : ℚ) / 185], (17165 : ℚ) / 73, ⟨470, 18, (20 : ℚ) / 73⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603], (14847 : ℚ) / 64, ⟨463, 18, (31 : ℚ) / 32⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603], (8196 : ℚ) / 35, ⟨468, 18, (12 : ℚ) / 35⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (41 : ℚ) / 923], (24377 : ℚ) / 104, ⟨468, 18, (41 : ℚ) / 52⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 284, (7 : ℚ) / 213], (12773 : ℚ) / 55, ⟨464, 18, (26 : ℚ) / 55⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 574, (2 : ℚ) / 287, (5 : ℚ) / 308, (5 : ℚ) / 231, (11 : ℚ) / 381], (17404 : ℚ) / 75, ⟨464, 18, (8 : ℚ) / 75⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103], (27279 : ℚ) / 118, ⟨462, 18, (21 : ℚ) / 59⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (11 : ℚ) / 420], (24967 : ℚ) / 108, ⟨462, 18, (19 : ℚ) / 54⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535], (19811 : ℚ) / 89, ⟨445, 18, (17 : ℚ) / 89⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535], (18694 : ℚ) / 81, ⟨461, 18, (47 : ℚ) / 81⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (12 : ℚ) / 383], (14821 : ℚ) / 66, ⟨449, 18, (4 : ℚ) / 33⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 574, (2 : ℚ) / 287, (15 : ℚ) / 863, (7 : ℚ) / 302], (10786 : ℚ) / 47, ⟨458, 18, (46 : ℚ) / 47⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (9 : ℚ) / 793, (12 : ℚ) / 793, (9 : ℚ) / 446], (5719 : ℚ) / 25, ⟨457, 18, (13 : ℚ) / 25⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570], (29151 : ℚ) / 128, ⟨455, 18, (31 : ℚ) / 64⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805], (158501 : ℚ) / 730, ⟨434, 18, (91 : ℚ) / 365⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805], (26621 : ℚ) / 122, ⟨436, 18, (25 : ℚ) / 61⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 574, (2 : ℚ) / 287, (5 : ℚ) / 224], (28490 : ℚ) / 129, ⟨441, 18, (91 : ℚ) / 129⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (10 : ℚ) / 821, (7 : ℚ) / 431], (54099 : ℚ) / 245, ⟨441, 18, (153 : ℚ) / 245⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (8 : ℚ) / 953, (3 : ℚ) / 268, (1 : ℚ) / 67], (29189 : ℚ) / 132, ⟨442, 18, (17 : ℚ) / 66⟩⟩
]

theorem cells_13_BG_baseLcm_i6_ok_p1 :
    (cells_13_BG_baseLcm_i6.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i6_ok_p2 :
    (cells_13_BG_baseLcm_i6.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i6_ok :
    cells_13_BG_baseLcm_i6.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i6 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i6_ok_p1 cells_13_BG_baseLcm_i6_ok_p2

def cells_13_BG_baseLcm_i7 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (19 : ℚ) / 236, (19 : ℚ) / 177], (45283 : ℚ) / 188, ⟨481, 18, (69 : ℚ) / 94⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555, (19 : ℚ) / 202], (15297 : ℚ) / 64, ⟨478, 18, (1 : ℚ) / 32⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385, (19 : ℚ) / 202], (20509 : ℚ) / 86, ⟨476, 18, (41 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317, (19 : ℚ) / 202], (30249 : ℚ) / 128, ⟨472, 18, (41 : ℚ) / 64⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (4 : ℚ) / 769, (11 : ℚ) / 1586, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529, (9 : ℚ) / 238, (18 : ℚ) / 317, (19 : ℚ) / 202], (17090 : ℚ) / 73, ⟨468, 18, (16 : ℚ) / 73⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317, (19 : ℚ) / 202], (37957 : ℚ) / 164, ⟨462, 18, (73 : ℚ) / 82⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609, (123201 : ℚ) / 461041], [(1 : ℚ) / 1283, (7 : ℚ) / 864, (7 : ℚ) / 648, (7 : ℚ) / 486, (14 : ℚ) / 729, (5 : ℚ) / 192, (20 : ℚ) / 541, (18 : ℚ) / 317, (19 : ℚ) / 202], (79940 : ℚ) / 347, ⟨460, 18, (260 : ℚ) / 347⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 9987, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541], (19942 : ℚ) / 85, ⟨469, 18, (19 : ℚ) / 85⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 9987, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (3 : ℚ) / 32], (43157 : ℚ) / 180, ⟨479, 18, (47 : ℚ) / 90⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555], (11267 : ℚ) / 47, ⟨479, 18, (21 : ℚ) / 47⟩⟩,
  ⟨4, 8, 567, (6388200 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385], (40183 : ℚ) / 168, ⟨478, 18, (31 : ℚ) / 84⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (15513 : ℚ) / 65, ⟨477, 18, (21 : ℚ) / 65⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (4 : ℚ) / 769, (11 : ℚ) / 1586, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529, (9 : ℚ) / 238, (18 : ℚ) / 317], (22349 : ℚ) / 94, ⟨475, 18, (24 : ℚ) / 47⟩⟩,
  ⟨4, 8, 1089, (12269400 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (19148 : ℚ) / 81, ⟨472, 18, (64 : ℚ) / 81⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (7 : ℚ) / 864, (7 : ℚ) / 648, (7 : ℚ) / 486, (14 : ℚ) / 729, (5 : ℚ) / 192, (20 : ℚ) / 541, (18 : ℚ) / 317], (37617 : ℚ) / 160, ⟨470, 18, (17 : ℚ) / 80⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (34303 : ℚ) / 144, ⟨476, 18, (31 : ℚ) / 72⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (4307 : ℚ) / 18, ⟨478, 18, (5 : ℚ) / 9⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (10709 : ℚ) / 45, ⟨475, 18, (43 : ℚ) / 45⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (13 : ℚ) / 373, (27 : ℚ) / 581], (29983 : ℚ) / 126, ⟨475, 18, (58 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515], (23167 : ℚ) / 98, ⟨472, 18, (39 : ℚ) / 49⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (4 : ℚ) / 769, (11 : ℚ) / 1586, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529, (9 : ℚ) / 238], (13894 : ℚ) / 59, ⟨470, 18, (58 : ℚ) / 59⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541], (32961 : ℚ) / 140, ⟨470, 18, (61 : ℚ) / 70⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (7 : ℚ) / 864, (7 : ℚ) / 648, (7 : ℚ) / 486, (14 : ℚ) / 729, (5 : ℚ) / 192, (20 : ℚ) / 541], (19307 : ℚ) / 82, ⟨470, 18, (37 : ℚ) / 41⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437], (29026 : ℚ) / 125, ⟨464, 18, (52 : ℚ) / 125⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437], (29065 : ℚ) / 124, ⟨468, 18, (49 : ℚ) / 62⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (11 : ℚ) / 248], (34259 : ℚ) / 146, ⟨469, 18, (22 : ℚ) / 73⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 285, (15 : ℚ) / 458], (10926 : ℚ) / 47, ⟨464, 18, (44 : ℚ) / 47⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (4 : ℚ) / 769, (11 : ℚ) / 1586, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557], (25543 : ℚ) / 110, ⟨464, 18, (23 : ℚ) / 55⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981], (7865 : ℚ) / 34, ⟨462, 18, (11 : ℚ) / 17⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (7 : ℚ) / 864, (7 : ℚ) / 648, (7 : ℚ) / 486, (14 : ℚ) / 729, (5 : ℚ) / 192], (13649 : ℚ) / 59, ⟨462, 18, (40 : ℚ) / 59⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540], (4234 : ℚ) / 19, ⟨445, 18, (13 : ℚ) / 19⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540], (6238 : ℚ) / 27, ⟨462, 18, (2 : ℚ) / 27⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (32 : ℚ) / 1023], (7417 : ℚ) / 33, ⟨449, 18, (17 : ℚ) / 33⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (4 : ℚ) / 769, (11 : ℚ) / 1586, (5 : ℚ) / 289, (20 : ℚ) / 867], (18369 : ℚ) / 80, ⟨459, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (6637 : ℚ) / 29, ⟨457, 18, (21 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (7 : ℚ) / 864, (7 : ℚ) / 648, (7 : ℚ) / 486, (14 : ℚ) / 729], (8659 : ℚ) / 38, ⟨455, 18, (14 : ℚ) / 19⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980], (9779 : ℚ) / 45, ⟨434, 18, (28 : ℚ) / 45⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980], (34069 : ℚ) / 156, ⟨436, 18, (61 : ℚ) / 78⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (4 : ℚ) / 769, (11 : ℚ) / 1586, (3 : ℚ) / 136], (26077 : ℚ) / 118, ⟨441, 18, (58 : ℚ) / 59⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (5 : ℚ) / 821, (1 : ℚ) / 83, (4 : ℚ) / 249], (4861 : ℚ) / 22, ⟨441, 18, (10 : ℚ) / 11⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(1 : ℚ) / 1283, (4 : ℚ) / 481, (6 : ℚ) / 541, (8 : ℚ) / 541], (29213 : ℚ) / 132, ⟨442, 18, (41 : ℚ) / 66⟩⟩
]

theorem cells_13_BG_baseLcm_i7_ok_p1 :
    (cells_13_BG_baseLcm_i7.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i7_ok_p2 :
    (cells_13_BG_baseLcm_i7.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i7_ok :
    cells_13_BG_baseLcm_i7.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i7 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i7_ok_p1 cells_13_BG_baseLcm_i7_ok_p2

def cells_13_BG_baseLcm_i8 : List CellRow := [
  ⟨3, 9, 57, (1284400 : ℚ) / 11901, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196, (31 : ℚ) / 387, (91 : ℚ) / 852], (22641 : ℚ) / 94, ⟨481, 18, (34 : ℚ) / 47⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 98, (10 : ℚ) / 147, (7 : ℚ) / 75], (13142 : ℚ) / 55, ⟨477, 18, (49 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (18 : ℚ) / 539, (24 : ℚ) / 539, (32 : ℚ) / 539, (7 : ℚ) / 75], (23841 : ℚ) / 100, ⟨476, 18, (41 : ℚ) / 50⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (6 : ℚ) / 263, (8 : ℚ) / 263, (32 : ℚ) / 789, (11 : ℚ) / 195, (7 : ℚ) / 75], (30949 : ℚ) / 131, ⟨472, 18, (66 : ℚ) / 131⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (4 : ℚ) / 773, (8 : ℚ) / 1159, (21 : ℚ) / 1324, (7 : ℚ) / 331, (11 : ℚ) / 390, (17 : ℚ) / 452, (11 : ℚ) / 195, (7 : ℚ) / 75], (20129 : ℚ) / 86, ⟨468, 18, (5 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (13 : ℚ) / 350, (11 : ℚ) / 195, (7 : ℚ) / 75], (11342 : ℚ) / 49, ⟨462, 18, (46 : ℚ) / 49⟩⟩,
  ⟨3, 9, 81, (608400 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369, (1968409 : ℚ) / 7414729], [(1 : ℚ) / 1283, (15 : ℚ) / 1861, (20 : ℚ) / 1861, (9 : ℚ) / 628, (3 : ℚ) / 157, (5 : ℚ) / 196, (13 : ℚ) / 350, (11 : ℚ) / 195, (7 : ℚ) / 75], (28103 : ℚ) / 122, ⟨460, 18, (43 : ℚ) / 61⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196, (13 : ℚ) / 350], (44105 : ℚ) / 188, ⟨469, 18, (19 : ℚ) / 94⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196, (13 : ℚ) / 139], (41245 : ℚ) / 172, ⟨479, 18, (51 : ℚ) / 86⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 98, (10 : ℚ) / 147], (21093 : ℚ) / 88, ⟨479, 18, (17 : ℚ) / 44⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (18 : ℚ) / 539, (24 : ℚ) / 539, (32 : ℚ) / 539], (53093 : ℚ) / 222, ⟨478, 18, (35 : ℚ) / 111⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (6 : ℚ) / 263, (8 : ℚ) / 263, (32 : ℚ) / 789, (11 : ℚ) / 195], (26011 : ℚ) / 109, ⟨477, 18, (29 : ℚ) / 109⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (4 : ℚ) / 773, (8 : ℚ) / 1159, (21 : ℚ) / 1324, (7 : ℚ) / 331, (11 : ℚ) / 390, (17 : ℚ) / 452, (11 : ℚ) / 195], (19495 : ℚ) / 82, ⟨475, 18, (20 : ℚ) / 41⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (13 : ℚ) / 350, (11 : ℚ) / 195], (8749 : ℚ) / 37, ⟨472, 18, (34 : ℚ) / 37⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (15 : ℚ) / 1861, (20 : ℚ) / 1861, (9 : ℚ) / 628, (3 : ℚ) / 157, (5 : ℚ) / 196, (13 : ℚ) / 350, (11 : ℚ) / 195], (58781 : ℚ) / 250, ⟨470, 18, (31 : ℚ) / 125⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (53423 : ℚ) / 224, ⟨476, 18, (111 : ℚ) / 112⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (28747 : ℚ) / 120, ⟨479, 18, (7 : ℚ) / 60⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (25 : ℚ) / 399], (8812 : ℚ) / 37, ⟨476, 18, (12 : ℚ) / 37⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (7 : ℚ) / 202, (11 : ℚ) / 238], (33817 : ℚ) / 142, ⟨476, 18, (21 : ℚ) / 71⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (6 : ℚ) / 263, (8 : ℚ) / 263, (32 : ℚ) / 789], (14905 : ℚ) / 63, ⟨473, 18, (11 : ℚ) / 63⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (4 : ℚ) / 773, (8 : ℚ) / 1159, (21 : ℚ) / 1324, (7 : ℚ) / 331, (11 : ℚ) / 390, (17 : ℚ) / 452], (12492 : ℚ) / 53, ⟨471, 18, (21 : ℚ) / 53⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (13 : ℚ) / 350], (9193 : ℚ) / 39, ⟨471, 18, (17 : ℚ) / 39⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (15 : ℚ) / 1861, (20 : ℚ) / 1861, (9 : ℚ) / 628, (3 : ℚ) / 157, (5 : ℚ) / 196, (13 : ℚ) / 350], (23333 : ℚ) / 99, ⟨471, 18, (37 : ℚ) / 99⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494], (25559 : ℚ) / 110, ⟨464, 18, (39 : ℚ) / 55⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494], (5629 : ℚ) / 24, ⟨469, 18, (1 : ℚ) / 12⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (8 : ℚ) / 183], (11743 : ℚ) / 50, ⟨469, 18, (18 : ℚ) / 25⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (5 : ℚ) / 206, (10 : ℚ) / 309], (15126 : ℚ) / 65, ⟨465, 18, (27 : ℚ) / 65⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (4 : ℚ) / 773, (8 : ℚ) / 1159, (5 : ℚ) / 313, (15 : ℚ) / 704, (5 : ℚ) / 176], (14647 : ℚ) / 63, ⟨464, 18, (62 : ℚ) / 63⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572], (2548 : ℚ) / 11, ⟨463, 18, (3 : ℚ) / 11⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (15 : ℚ) / 1861, (20 : ℚ) / 1861, (9 : ℚ) / 628, (3 : ℚ) / 157, (5 : ℚ) / 196], (8801 : ℚ) / 38, ⟨463, 18, (4 : ℚ) / 19⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155], (15607 : ℚ) / 70, ⟨445, 18, (32 : ℚ) / 35⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155], (18261 : ℚ) / 79, ⟨462, 18, (24 : ℚ) / 79⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (15 : ℚ) / 482], (52621 : ℚ) / 234, ⟨449, 18, (88 : ℚ) / 117⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (4 : ℚ) / 773, (8 : ℚ) / 1159, (12 : ℚ) / 697, (9 : ℚ) / 392], (45029 : ℚ) / 196, ⟨459, 18, (47 : ℚ) / 98⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (1 : ℚ) / 89, (4 : ℚ) / 267, (16 : ℚ) / 801], (32517 : ℚ) / 142, ⟨457, 18, (70 : ℚ) / 71⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (15 : ℚ) / 1861, (20 : ℚ) / 1861, (9 : ℚ) / 628, (3 : ℚ) / 157], (256729 : ℚ) / 1126, ⟨456, 18, (1 : ℚ) / 563⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063], (11522 : ℚ) / 53, ⟨434, 18, (42 : ℚ) / 53⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063], (4588 : ℚ) / 21, ⟨436, 18, (20 : ℚ) / 21⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (4 : ℚ) / 773, (8 : ℚ) / 1159, (11 : ℚ) / 501], (5085 : ℚ) / 23, ⟨442, 18, (4 : ℚ) / 23⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 417, (11 : ℚ) / 688], (29179 : ℚ) / 132, ⟨442, 18, (7 : ℚ) / 66⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (5 : ℚ) / 604, (5 : ℚ) / 453, (14 : ℚ) / 951], (62435 : ℚ) / 282, ⟨442, 18, (113 : ℚ) / 141⟩⟩
]

theorem cells_13_BG_baseLcm_i8_ok_p1 :
    (cells_13_BG_baseLcm_i8.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i8_ok_p2 :
    (cells_13_BG_baseLcm_i8.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i8_ok :
    cells_13_BG_baseLcm_i8.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i8 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i8_ok_p1 cells_13_BG_baseLcm_i8_ok_p2

def cells_13_BG_baseLcm_i9 : List CellRow := [
  ⟨3, 9, 57, (59280 : ℚ) / 581, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276, (19 : ℚ) / 239, (30 : ℚ) / 283], (34914 : ℚ) / 145, ⟨481, 18, (83 : ℚ) / 145⟩⟩,
  ⟨3, 9, 63, (9360 : ℚ) / 83, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (11 : ℚ) / 217, (24 : ℚ) / 355, (5 : ℚ) / 54], (34397 : ℚ) / 144, ⟨477, 18, (53 : ℚ) / 72⟩⟩,
  ⟨3, 9, 81, (84240 : ℚ) / 581, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (7 : ℚ) / 211, (5 : ℚ) / 113, (20 : ℚ) / 339, (5 : ℚ) / 54], (9057 : ℚ) / 38, ⟨476, 18, (13 : ℚ) / 19⟩⟩,
  ⟨3, 9, 81, (84240 : ℚ) / 581, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (11 : ℚ) / 485, (15 : ℚ) / 496, (5 : ℚ) / 124, (7 : ℚ) / 125, (5 : ℚ) / 54], (4960 : ℚ) / 21, ⟨472, 18, (8 : ℚ) / 21⟩⟩,
  ⟨3, 9, 81, (84240 : ℚ) / 581, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (6 : ℚ) / 1165, (5 : ℚ) / 728, (8 : ℚ) / 507, (17 : ℚ) / 808, (14 : ℚ) / 499, (41 : ℚ) / 1096, (7 : ℚ) / 125, (5 : ℚ) / 54], (29951 : ℚ) / 128, ⟨467, 18, (63 : ℚ) / 64⟩⟩,
  ⟨3, 9, 81, (84240 : ℚ) / 581, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987, (11 : ℚ) / 298, (7 : ℚ) / 125, (5 : ℚ) / 54], (50441 : ℚ) / 218, ⟨462, 18, (83 : ℚ) / 109⟩⟩,
  ⟨3, 9, 81, (84240 : ℚ) / 581, [(85849 : ℚ) / 110103049, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025, (491401 : ℚ) / 1863225], [(1 : ℚ) / 1283, (8 : ℚ) / 997, (11 : ℚ) / 1028, (11 : ℚ) / 771, (30 : ℚ) / 1577, (12 : ℚ) / 473, (11 : ℚ) / 298, (7 : ℚ) / 125, (5 : ℚ) / 54], (32239 : ℚ) / 140, ⟨460, 18, (39 : ℚ) / 70⟩⟩,
  ⟨4, 8, 55, (232375 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276, (11 : ℚ) / 298], (20643 : ℚ) / 88, ⟨469, 18, (7 : ℚ) / 44⟩⟩,
  ⟨4, 8, 308, (185900 : ℚ) / 193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276, (21 : ℚ) / 226], (26855 : ℚ) / 112, ⟨479, 18, (31 : ℚ) / 56⟩⟩,
  ⟨4, 8, 441, (266175 : ℚ) / 193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (11 : ℚ) / 217, (24 : ℚ) / 355], (17017 : ℚ) / 71, ⟨479, 18, (25 : ℚ) / 71⟩⟩,
  ⟨4, 8, 567, (342225 : ℚ) / 193, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (7 : ℚ) / 211, (5 : ℚ) / 113, (20 : ℚ) / 339], (4783 : ℚ) / 20, ⟨478, 18, (3 : ℚ) / 10⟩⟩,
  ⟨4, 8, 729, (3080025 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (11 : ℚ) / 485, (15 : ℚ) / 496, (5 : ℚ) / 124, (7 : ℚ) / 125], (25295 : ℚ) / 106, ⟨477, 18, (14 : ℚ) / 53⟩⟩,
  ⟨4, 8, 891, (3764475 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (6 : ℚ) / 1165, (5 : ℚ) / 728, (8 : ℚ) / 507, (17 : ℚ) / 808, (14 : ℚ) / 499, (41 : ℚ) / 1096, (7 : ℚ) / 125], (9985 : ℚ) / 42, ⟨475, 18, (10 : ℚ) / 21⟩⟩,
  ⟨4, 8, 1089, (4601025 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987, (11 : ℚ) / 298, (7 : ℚ) / 125], (13713 : ℚ) / 58, ⟨472, 18, (25 : ℚ) / 29⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(1 : ℚ) / 1283, (8 : ℚ) / 997, (11 : ℚ) / 1028, (11 : ℚ) / 771, (30 : ℚ) / 1577, (12 : ℚ) / 473, (11 : ℚ) / 298, (7 : ℚ) / 125], (27743 : ℚ) / 118, ⟨470, 18, (13 : ℚ) / 59⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276], (19811 : ℚ) / 83, ⟨477, 18, (31 : ℚ) / 83⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276], (86070 : ℚ) / 359, ⟨479, 18, (179 : ℚ) / 359⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331, (17 : ℚ) / 273], (24789 : ℚ) / 104, ⟨476, 18, (37 : ℚ) / 52⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (37 : ℚ) / 1074, (13 : ℚ) / 283], (41949 : ℚ) / 176, ⟨476, 18, (61 : ℚ) / 88⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (11 : ℚ) / 485, (15 : ℚ) / 496, (5 : ℚ) / 124], (5683 : ℚ) / 24, ⟨473, 18, (7 : ℚ) / 12⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (6 : ℚ) / 1165, (5 : ℚ) / 728, (8 : ℚ) / 507, (17 : ℚ) / 808, (14 : ℚ) / 499, (41 : ℚ) / 1096], (20759 : ℚ) / 88, ⟨471, 18, (35 : ℚ) / 44⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987, (11 : ℚ) / 298], (29251 : ℚ) / 124, ⟨471, 18, (49 : ℚ) / 62⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089], [(1 : ℚ) / 1283, (8 : ℚ) / 997, (11 : ℚ) / 1028, (11 : ℚ) / 771, (30 : ℚ) / 1577, (12 : ℚ) / 473, (11 : ℚ) / 298], (33023 : ℚ) / 140, ⟨471, 18, (53 : ℚ) / 70⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331], (14648 : ℚ) / 63, ⟨465, 18, (1 : ℚ) / 63⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (6 : ℚ) / 331], (13847 : ℚ) / 59, ⟨469, 18, (23 : ℚ) / 59⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545, (86 : ℚ) / 1977], (18331 : ℚ) / 78, ⟨470, 18, (1 : ℚ) / 39⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 290, (14 : ℚ) / 435], (12575 : ℚ) / 54, ⟨465, 18, (20 : ℚ) / 27⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (6 : ℚ) / 1165, (5 : ℚ) / 728, (10 : ℚ) / 629, (23 : ℚ) / 1085, (29 : ℚ) / 1026], (27453 : ℚ) / 118, ⟨465, 18, (18 : ℚ) / 59⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987], (22482 : ℚ) / 97, ⟨463, 18, (53 : ℚ) / 97⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(1 : ℚ) / 1283, (8 : ℚ) / 997, (11 : ℚ) / 1028, (11 : ℚ) / 771, (30 : ℚ) / 1577, (12 : ℚ) / 473], (35227 : ℚ) / 152, ⟨463, 18, (39 : ℚ) / 76⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545], (20077 : ℚ) / 90, ⟨446, 18, (7 : ℚ) / 45⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 545], (77245 : ℚ) / 334, ⟨462, 18, (91 : ℚ) / 167⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099, (7 : ℚ) / 226], (82799 : ℚ) / 368, ⟨449, 18, (183 : ℚ) / 184⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(1 : ℚ) / 1283, (6 : ℚ) / 1165, (5 : ℚ) / 728, (11 : ℚ) / 642, (13 : ℚ) / 569], (25745 : ℚ) / 112, ⟨459, 18, (41 : ℚ) / 56⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (11 : ℚ) / 984, (11 : ℚ) / 738, (22 : ℚ) / 1107], (14891 : ℚ) / 65, ⟨458, 18, (12 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(1 : ℚ) / 1283, (8 : ℚ) / 997, (11 : ℚ) / 1028, (11 : ℚ) / 771, (30 : ℚ) / 1577], (9809 : ℚ) / 43, ⟨456, 18, (10 : ℚ) / 43⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099], (16529 : ℚ) / 76, ⟨434, 18, (37 : ℚ) / 38⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(1 : ℚ) / 1283, (5 : ℚ) / 977, (11 : ℚ) / 1612, (10 : ℚ) / 1099], (27758 : ℚ) / 127, ⟨437, 18, (17 : ℚ) / 127⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729], [(1 : ℚ) / 1283, (6 : ℚ) / 1165, (5 : ℚ) / 728, (4 : ℚ) / 183], (23445 : ℚ) / 106, ⟨442, 18, (19 : ℚ) / 53⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (7 : ℚ) / 587, (9 : ℚ) / 566], (28525 : ℚ) / 129, ⟨442, 18, (32 : ℚ) / 129⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(1 : ℚ) / 1283, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273], (19491 : ℚ) / 88, ⟨442, 18, (43 : ℚ) / 44⟩⟩
]

theorem cells_13_BG_baseLcm_i9_ok_p1 :
    (cells_13_BG_baseLcm_i9.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i9_ok_p2 :
    (cells_13_BG_baseLcm_i9.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i9_ok :
    cells_13_BG_baseLcm_i9.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i9 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i9_ok_p1 cells_13_BG_baseLcm_i9_ok_p2

def cells_13_BG_baseLcm_i10 : List CellRow := [
  ⟨3, 9, 57, (481650 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436, (3 : ℚ) / 38, (2 : ℚ) / 19], (27463 : ℚ) / 114, ⟨481, 18, (46 : ℚ) / 57⟩⟩,
  ⟨3, 9, 63, (532350 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (13 : ℚ) / 258, (26 : ℚ) / 387, (17 : ℚ) / 185], (22943 : ℚ) / 96, ⟨477, 18, (47 : ℚ) / 48⟩⟩,
  ⟨3, 9, 81, (684450 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (19 : ℚ) / 576, (19 : ℚ) / 432, (19 : ℚ) / 324, (17 : ℚ) / 185], (3577 : ℚ) / 15, ⟨476, 18, (14 : ℚ) / 15⟩⟩,
  ⟨3, 9, 81, (684450 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (3 : ℚ) / 133, (4 : ℚ) / 133, (15 : ℚ) / 374, (36 : ℚ) / 647, (17 : ℚ) / 185], (17251 : ℚ) / 73, ⟨472, 18, (46 : ℚ) / 73⟩⟩,
  ⟨3, 9, 81, (684450 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (5 : ℚ) / 978, (10 : ℚ) / 1467, (10 : ℚ) / 637, (13 : ℚ) / 621, (11 : ℚ) / 394, (22 : ℚ) / 591, (36 : ℚ) / 647, (17 : ℚ) / 185], (44023 : ℚ) / 188, ⟨468, 18, (31 : ℚ) / 94⟩⟩,
  ⟨3, 9, 81, (684450 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424, (4 : ℚ) / 109, (36 : ℚ) / 647, (17 : ℚ) / 185], (26389 : ℚ) / 114, ⟨462, 18, (55 : ℚ) / 57⟩⟩,
  ⟨3, 9, 81, (684450 : ℚ) / 4987, [(83521 : ℚ) / 110691441, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529, (1962801 : ℚ) / 7491169], [(2 : ℚ) / 2651, (5 : ℚ) / 626, (9 : ℚ) / 845, (12 : ℚ) / 845, (16 : ℚ) / 845, (23 : ℚ) / 911, (4 : ℚ) / 109, (36 : ℚ) / 647, (17 : ℚ) / 185], (21659 : ℚ) / 94, ⟨460, 18, (39 : ℚ) / 47⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 22449, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436, (4 : ℚ) / 109], (22067 : ℚ) / 94, ⟨469, 18, (24 : ℚ) / 47⟩⟩,
  ⟨4, 8, 308, (2974400 : ℚ) / 3207, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436, (6 : ℚ) / 65], (11278 : ℚ) / 47, ⟨479, 18, (43 : ℚ) / 47⟩⟩,
  ⟨4, 8, 441, (1419600 : ℚ) / 1069, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (13 : ℚ) / 258, (26 : ℚ) / 387], (15351 : ℚ) / 64, ⟨479, 18, (23 : ℚ) / 32⟩⟩,
  ⟨4, 8, 567, (1825200 : ℚ) / 1069, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (19 : ℚ) / 576, (19 : ℚ) / 432, (19 : ℚ) / 324], (24891 : ℚ) / 104, ⟨478, 18, (35 : ℚ) / 52⟩⟩,
  ⟨4, 8, 729, (16426800 : ℚ) / 7483, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (3 : ℚ) / 133, (4 : ℚ) / 133, (15 : ℚ) / 374, (36 : ℚ) / 647], (2627 : ℚ) / 11, ⟨477, 18, (7 : ℚ) / 11⟩⟩,
  ⟨4, 8, 891, (20077200 : ℚ) / 7483, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (5 : ℚ) / 978, (10 : ℚ) / 1467, (10 : ℚ) / 637, (13 : ℚ) / 621, (11 : ℚ) / 394, (22 : ℚ) / 591, (36 : ℚ) / 647], (17372 : ℚ) / 73, ⟨475, 18, (69 : ℚ) / 73⟩⟩,
  ⟨4, 8, 1089, (24538800 : ℚ) / 7483, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424, (4 : ℚ) / 109, (36 : ℚ) / 647], (8754 : ℚ) / 37, ⟨473, 18, (7 : ℚ) / 37⟩⟩,
  ⟨4, 8, 1053, (23727600 : ℚ) / 7483, [(83521 : ℚ) / 110691441, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(2 : ℚ) / 2651, (5 : ℚ) / 626, (9 : ℚ) / 845, (12 : ℚ) / 845, (16 : ℚ) / 845, (23 : ℚ) / 911, (4 : ℚ) / 109, (36 : ℚ) / 647], (28237 : ℚ) / 120, ⟨470, 18, (37 : ℚ) / 60⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436], (13627 : ℚ) / 57, ⟨478, 18, (8 : ℚ) / 57⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436], (23533 : ℚ) / 98, ⟨480, 18, (13 : ℚ) / 49⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499, (13 : ℚ) / 210], (17667 : ℚ) / 74, ⟨477, 18, (18 : ℚ) / 37⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (11 : ℚ) / 321, (26 : ℚ) / 569], (32945 : ℚ) / 138, ⟨477, 18, (32 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (3 : ℚ) / 133, (4 : ℚ) / 133, (15 : ℚ) / 374], (2609 : ℚ) / 11, ⟨474, 18, (4 : ℚ) / 11⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (5 : ℚ) / 978, (10 : ℚ) / 1467, (10 : ℚ) / 637, (13 : ℚ) / 621, (11 : ℚ) / 394, (22 : ℚ) / 591], (27415 : ℚ) / 116, ⟨472, 18, (39 : ℚ) / 58⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424, (4 : ℚ) / 109], (18901 : ℚ) / 80, ⟨472, 18, (21 : ℚ) / 40⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689], [(2 : ℚ) / 2651, (5 : ℚ) / 626, (9 : ℚ) / 845, (12 : ℚ) / 845, (16 : ℚ) / 845, (23 : ℚ) / 911, (4 : ℚ) / 109], (19375 : ℚ) / 82, ⟨472, 18, (23 : ℚ) / 41⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499], (1630 : ℚ) / 7, ⟨465, 18, (5 : ℚ) / 7⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (9 : ℚ) / 499], (15983 : ℚ) / 68, ⟨470, 18, (3 : ℚ) / 34⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313, (17 : ℚ) / 393], (31539 : ℚ) / 134, ⟨470, 18, (49 : ℚ) / 67⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (11 : ℚ) / 458, (9 : ℚ) / 281], (12827 : ℚ) / 55, ⟨466, 18, (24 : ℚ) / 55⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (5 : ℚ) / 978, (10 : ℚ) / 1467, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604], (26567 : ℚ) / 114, ⟨466, 18, (5 : ℚ) / 57⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424], (38529 : ℚ) / 166, ⟨464, 18, (17 : ℚ) / 83⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(2 : ℚ) / 2651, (5 : ℚ) / 626, (9 : ℚ) / 845, (12 : ℚ) / 845, (16 : ℚ) / 845, (23 : ℚ) / 911], (19266 : ℚ) / 83, ⟨464, 18, (20 : ℚ) / 83⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313], (23233 : ℚ) / 104, ⟨446, 18, (41 : ℚ) / 52⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (4 : ℚ) / 313], (16906 : ℚ) / 73, ⟨463, 18, (13 : ℚ) / 73⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772, (9 : ℚ) / 292], (41007 : ℚ) / 182, ⟨450, 18, (57 : ℚ) / 91⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(2 : ℚ) / 2651, (5 : ℚ) / 978, (10 : ℚ) / 1467, (9 : ℚ) / 527, (11 : ℚ) / 483], (19108 : ℚ) / 83, ⟨460, 18, (36 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (16 : ℚ) / 1439, (64 : ℚ) / 4317, (39 : ℚ) / 1973], (30737 : ℚ) / 134, ⟨458, 18, (51 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(2 : ℚ) / 2651, (5 : ℚ) / 626, (7 : ℚ) / 657, (23 : ℚ) / 1619, (29 : ℚ) / 1531], (27413 : ℚ) / 120, ⟨456, 18, (53 : ℚ) / 60⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772], (13284 : ℚ) / 61, ⟨435, 18, (33 : ℚ) / 61⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481], [(2 : ℚ) / 2651, (7 : ℚ) / 1373, (10 : ℚ) / 1471, (7 : ℚ) / 772], (14663 : ℚ) / 67, ⟨437, 18, (47 : ℚ) / 67⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209], [(2 : ℚ) / 2651, (5 : ℚ) / 978, (10 : ℚ) / 1467, (6 : ℚ) / 275], (401357 : ℚ) / 1812, ⟨442, 18, (905 : ℚ) / 906⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (3 : ℚ) / 253, (4 : ℚ) / 253], (26123 : ℚ) / 118, ⟨442, 18, (45 : ℚ) / 59⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(2 : ℚ) / 2651, (5 : ℚ) / 609, (20 : ℚ) / 1827, (41 : ℚ) / 2809], (19738 : ℚ) / 89, ⟨443, 18, (49 : ℚ) / 89⟩⟩
]

theorem cells_13_BG_baseLcm_i10_ok_p1 :
    (cells_13_BG_baseLcm_i10.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i10_ok_p2 :
    (cells_13_BG_baseLcm_i10.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i10_ok :
    cells_13_BG_baseLcm_i10.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i10 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i10_ok_p1 cells_13_BG_baseLcm_i10_ok_p2

def cells_13_BG_baseLcm_i11 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (15 : ℚ) / 191, (20 : ℚ) / 191], (16621 : ℚ) / 69, ⟨481, 18, (53 : ℚ) / 69⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (15 : ℚ) / 301, (20 : ℚ) / 301, (27 : ℚ) / 293], (14102 : ℚ) / 59, ⟨478, 18, (2 : ℚ) / 59⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259, (27 : ℚ) / 293], (38627 : ℚ) / 162, ⟨476, 18, (71 : ℚ) / 81⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (9 : ℚ) / 403, (12 : ℚ) / 403, (16 : ℚ) / 403, (9 : ℚ) / 164, (27 : ℚ) / 293], (14179 : ℚ) / 60, ⟨472, 18, (19 : ℚ) / 30⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (5 : ℚ) / 322, (7 : ℚ) / 338, (14 : ℚ) / 507, (19 : ℚ) / 516, (9 : ℚ) / 164, (27 : ℚ) / 293], (12876 : ℚ) / 55, ⟨468, 18, (12 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (17 : ℚ) / 469, (9 : ℚ) / 164, (27 : ℚ) / 293], (18742 : ℚ) / 81, ⟨462, 18, (62 : ℚ) / 81⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 42103, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081, (625 : ℚ) / 2401], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643, (10 : ℚ) / 397, (17 : ℚ) / 469, (9 : ℚ) / 164, (27 : ℚ) / 293], (78797 : ℚ) / 342, ⟨460, 18, (137 : ℚ) / 171⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 11643, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (17 : ℚ) / 469], (13387 : ℚ) / 57, ⟨469, 18, (41 : ℚ) / 57⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 11643, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (36 : ℚ) / 395], (7442 : ℚ) / 31, ⟨480, 18, (4 : ℚ) / 31⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 3881, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (15 : ℚ) / 301, (20 : ℚ) / 301], (14161 : ℚ) / 59, ⟨480, 18, (2 : ℚ) / 59⟩⟩,
  ⟨4, 8, 567, (6388200 : ℚ) / 3881, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259], (21310 : ℚ) / 89, ⟨478, 18, (78 : ℚ) / 89⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 3881, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (9 : ℚ) / 403, (12 : ℚ) / 403, (16 : ℚ) / 403, (9 : ℚ) / 164], (4779 : ℚ) / 20, ⟨477, 18, (9 : ℚ) / 10⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 3881, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (9 : ℚ) / 1781, (12 : ℚ) / 1781, (5 : ℚ) / 322, (7 : ℚ) / 338, (14 : ℚ) / 507, (19 : ℚ) / 516, (9 : ℚ) / 164], (25233 : ℚ) / 106, ⟨476, 18, (5 : ℚ) / 53⟩⟩,
  ⟨4, 8, 1089, (12269400 : ℚ) / 3881, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (17 : ℚ) / 469, (9 : ℚ) / 164], (1893 : ℚ) / 8, ⟨473, 18, (1 : ℚ) / 4⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3881, [(85849 : ℚ) / 110103049, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(1 : ℚ) / 1283, (14 : ℚ) / 1779, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643, (10 : ℚ) / 397, (17 : ℚ) / 469, (9 : ℚ) / 164], (7769 : ℚ) / 33, ⟨470, 18, (28 : ℚ) / 33⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397], (78501 : ℚ) / 328, ⟨478, 18, (109 : ℚ) / 164⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(1 : ℚ) / 1283, (8 : ℚ) / 1593, (3 : ℚ) / 448, (1 : ℚ) / 112, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397], (29809 : ℚ) / 124, ⟨480, 18, (49 : ℚ) / 62⟩⟩,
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

theorem cells_13_BG_baseLcm_i11_ok_p1 :
    (cells_13_BG_baseLcm_i11.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i11_ok_p2 :
    (cells_13_BG_baseLcm_i11.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i11_ok :
    cells_13_BG_baseLcm_i11.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i11 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i11_ok_p1 cells_13_BG_baseLcm_i11_ok_p2

def cells_13_BG_baseLcm_i12 : List CellRow := [
  ⟨3, 9, 57, (642200 : ℚ) / 7791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444, (9 : ℚ) / 116, (3 : ℚ) / 29], (30841 : ℚ) / 128, ⟨481, 18, (57 : ℚ) / 64⟩⟩,
  ⟨3, 9, 63, (33800 : ℚ) / 371, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 223, (44 : ℚ) / 669, (38 : ℚ) / 419], (9801 : ℚ) / 41, ⟨478, 18, (4 : ℚ) / 41⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (1 : ℚ) / 31, (4 : ℚ) / 93, (16 : ℚ) / 279, (38 : ℚ) / 419], (33865 : ℚ) / 142, ⟨476, 18, (69 : ℚ) / 71⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (13 : ℚ) / 592, (7 : ℚ) / 239, (28 : ℚ) / 717, (11 : ℚ) / 201, (38 : ℚ) / 419], (11581 : ℚ) / 49, ⟨472, 18, (34 : ℚ) / 49⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (5 : ℚ) / 999, (20 : ℚ) / 2997, (15 : ℚ) / 982, (10 : ℚ) / 491, (40 : ℚ) / 1473, (55 : ℚ) / 1519, (11 : ℚ) / 201, (38 : ℚ) / 419], (14983 : ℚ) / 64, ⟨468, 18, (7 : ℚ) / 32⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713, (10 : ℚ) / 281, (11 : ℚ) / 201, (38 : ℚ) / 419], (25219 : ℚ) / 109, ⟨462, 18, (80 : ℚ) / 109⟩⟩,
  ⟨3, 9, 81, (304200 : ℚ) / 2597, [(85849 : ℚ) / 110103049, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025, (488601 : ℚ) / 1901641], [(1 : ℚ) / 1283, (7 : ℚ) / 902, (11 : ℚ) / 1063, (21 : ℚ) / 1522, (14 : ℚ) / 761, (11 : ℚ) / 444, (10 : ℚ) / 281, (11 : ℚ) / 201, (38 : ℚ) / 419], (24196 : ℚ) / 105, ⟨460, 18, (92 : ℚ) / 105⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444, (10 : ℚ) / 281], (37617 : ℚ) / 160, ⟨470, 18, (17 : ℚ) / 80⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444, (14 : ℚ) / 155], (961 : ℚ) / 4, ⟨480, 18, (1 : ℚ) / 2⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 223, (44 : ℚ) / 669], (17052 : ℚ) / 71, ⟨480, 18, (24 : ℚ) / 71⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (1 : ℚ) / 31, (4 : ℚ) / 93, (16 : ℚ) / 279], (7907 : ℚ) / 33, ⟨479, 18, (7 : ℚ) / 33⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (13 : ℚ) / 592, (7 : ℚ) / 239, (28 : ℚ) / 717, (11 : ℚ) / 201], (83207 : ℚ) / 348, ⟨478, 18, (35 : ℚ) / 174⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (5 : ℚ) / 999, (20 : ℚ) / 2997, (15 : ℚ) / 982, (10 : ℚ) / 491, (40 : ℚ) / 1473, (55 : ℚ) / 1519, (11 : ℚ) / 201], (58351 : ℚ) / 245, ⟨476, 18, (82 : ℚ) / 245⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713, (10 : ℚ) / 281, (11 : ℚ) / 201], (11363 : ℚ) / 48, ⟨473, 18, (11 : ℚ) / 24⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 24979, [(85849 : ℚ) / 110103049, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(1 : ℚ) / 1283, (7 : ℚ) / 902, (11 : ℚ) / 1063, (21 : ℚ) / 1522, (14 : ℚ) / 761, (11 : ℚ) / 444, (10 : ℚ) / 281, (11 : ℚ) / 201], (12957 : ℚ) / 55, ⟨471, 18, (9 : ℚ) / 55⟩⟩,
  ⟨5, 7, 1875, (507000 : ℚ) / 59, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444], (17984 : ℚ) / 75, ⟨479, 18, (43 : ℚ) / 75⟩⟩,
  ⟨5, 7, 2208, (2985216 : ℚ) / 295, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444], (30347 : ℚ) / 126, ⟨481, 18, (44 : ℚ) / 63⟩⟩,
  ⟨5, 7, 4375, (1183000 : ℚ) / 59, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343, (16 : ℚ) / 265], (29938 : ℚ) / 125, ⟨479, 18, (1 : ℚ) / 125⟩⟩,
  ⟨5, 7, 6125, (1656200 : ℚ) / 59, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (25 : ℚ) / 749, (66 : ℚ) / 1483], (36879 : ℚ) / 154, ⟨478, 18, (73 : ℚ) / 77⟩⟩,
  ⟨5, 7, 6561, (8870472 : ℚ) / 295, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (13 : ℚ) / 592, (7 : ℚ) / 239, (28 : ℚ) / 717], (33309 : ℚ) / 140, ⟨475, 18, (59 : ℚ) / 70⟩⟩,
  ⟨5, 7, 8019, (10841688 : ℚ) / 295, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (5 : ℚ) / 999, (20 : ℚ) / 2997, (15 : ℚ) / 982, (10 : ℚ) / 491, (40 : ℚ) / 1473, (55 : ℚ) / 1519], (19907 : ℚ) / 84, ⟨473, 18, (41 : ℚ) / 42⟩⟩,
  ⟨5, 7, 11979, (16195608 : ℚ) / 295, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713, (10 : ℚ) / 281], (13027 : ℚ) / 55, ⟨473, 18, (39 : ℚ) / 55⟩⟩,
  ⟨5, 7, 14157, (19140264 : ℚ) / 295, [(85849 : ℚ) / 110103049, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081], [(1 : ℚ) / 1283, (7 : ℚ) / 902, (11 : ℚ) / 1063, (21 : ℚ) / 1522, (14 : ℚ) / 761, (11 : ℚ) / 444, (10 : ℚ) / 281], (20857 : ℚ) / 88, ⟨474, 18, (1 : ℚ) / 44⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343], (17986 : ℚ) / 77, ⟨467, 18, (13 : ℚ) / 77⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (6 : ℚ) / 343], (8252 : ℚ) / 35, ⟨471, 18, (19 : ℚ) / 35⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724, (20 : ℚ) / 473], (16759 : ℚ) / 71, ⟨472, 18, (6 : ℚ) / 71⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (14 : ℚ) / 597, (55 : ℚ) / 1759], (17307 : ℚ) / 74, ⟨467, 18, (28 : ℚ) / 37⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (5 : ℚ) / 999, (20 : ℚ) / 2997, (6 : ℚ) / 389, (8 : ℚ) / 389, (32 : ℚ) / 1167], (20091 : ℚ) / 86, ⟨467, 18, (10 : ℚ) / 43⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713], (23495 : ℚ) / 101, ⟨465, 18, (25 : ℚ) / 101⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(1 : ℚ) / 1283, (7 : ℚ) / 902, (11 : ℚ) / 1063, (21 : ℚ) / 1522, (14 : ℚ) / 761, (11 : ℚ) / 444], (26537 : ℚ) / 114, ⟨465, 18, (32 : ℚ) / 57⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724], (49263 : ℚ) / 220, ⟨447, 18, (93 : ℚ) / 110⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (9 : ℚ) / 724], (3946 : ℚ) / 17, ⟨464, 18, (4 : ℚ) / 17⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930, (12 : ℚ) / 401], (9260 : ℚ) / 41, ⟨451, 18, (29 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(1 : ℚ) / 1283, (5 : ℚ) / 999, (20 : ℚ) / 2997, (7 : ℚ) / 423, (13 : ℚ) / 589], (6690 : ℚ) / 29, ⟨461, 18, (11 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (12 : ℚ) / 1115, (16 : ℚ) / 1115, (34 : ℚ) / 1777], (53551 : ℚ) / 233, ⟨459, 18, (155 : ℚ) / 233⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(1 : ℚ) / 1283, (7 : ℚ) / 902, (11 : ℚ) / 1063, (21 : ℚ) / 1522, (14 : ℚ) / 761], (16487 : ℚ) / 72, ⟨457, 18, (35 : ℚ) / 36⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930], (14614 : ℚ) / 67, ⟨436, 18, (16 : ℚ) / 67⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729], [(1 : ℚ) / 1283, (6 : ℚ) / 1211, (8 : ℚ) / 1211, (17 : ℚ) / 1930], (56115 : ℚ) / 256, ⟨438, 18, (51 : ℚ) / 128⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025], [(1 : ℚ) / 1283, (5 : ℚ) / 999, (20 : ℚ) / 2997, (14 : ℚ) / 663], (20847 : ℚ) / 94, ⟨443, 18, (26 : ℚ) / 47⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (4 : ℚ) / 349, (16 : ℚ) / 1047], (36349 : ℚ) / 164, ⟨443, 18, (23 : ℚ) / 82⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(1 : ℚ) / 1283, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141], (27543 : ℚ) / 124, ⟨444, 18, (15 : ℚ) / 62⟩⟩
]

theorem cells_13_BG_baseLcm_i12_ok_p1 :
    (cells_13_BG_baseLcm_i12.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i12_ok_p2 :
    (cells_13_BG_baseLcm_i12.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i12_ok :
    cells_13_BG_baseLcm_i12.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i12 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i12_ok_p1 cells_13_BG_baseLcm_i12_ok_p2

def cells_13_BG_baseLcm_i13 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (20 : ℚ) / 261, (14 : ℚ) / 137], (116499 : ℚ) / 484, ⟨481, 18, (97 : ℚ) / 242⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (29 : ℚ) / 594, (58 : ℚ) / 891, (36 : ℚ) / 403], (25787 : ℚ) / 108, ⟨477, 18, (29 : ℚ) / 54⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (14 : ℚ) / 439, (29 : ℚ) / 682, (11 : ℚ) / 194, (36 : ℚ) / 403], (12148 : ℚ) / 51, ⟨476, 18, (20 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681, (19 : ℚ) / 352, (36 : ℚ) / 403], (32099 : ℚ) / 136, ⟨472, 18, (3 : ℚ) / 68⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (5 : ℚ) / 331, (11 : ℚ) / 546, (22 : ℚ) / 819, (25 : ℚ) / 698, (19 : ℚ) / 352, (36 : ℚ) / 403], (13089 : ℚ) / 56, ⟨467, 18, (13 : ℚ) / 28⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197, (19 : ℚ) / 352, (36 : ℚ) / 403], (15709 : ℚ) / 68, ⟨462, 18, (1 : ℚ) / 34⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2089, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361, (121801 : ℚ) / 480249], [(1 : ℚ) / 1283, (4 : ℚ) / 523, (16 : ℚ) / 1569, (11 : ℚ) / 809, (7 : ℚ) / 386, (27 : ℚ) / 1108, (7 : ℚ) / 197, (19 : ℚ) / 352, (36 : ℚ) / 403], (26697 : ℚ) / 116, ⟨460, 18, (17 : ℚ) / 58⟩⟩,
  ⟨4, 8, 55, (929500 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197], (24445 : ℚ) / 104, ⟨470, 18, (5 : ℚ) / 52⟩⟩,
  ⟨4, 8, 308, (5205200 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (23 : ℚ) / 257], (14895 : ℚ) / 62, ⟨480, 18, (15 : ℚ) / 31⟩⟩,
  ⟨4, 8, 441, (7452900 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (29 : ℚ) / 594, (58 : ℚ) / 891], (24493 : ℚ) / 102, ⟨480, 18, (13 : ℚ) / 51⟩⟩,
  ⟨4, 8, 567, (9582300 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (14 : ℚ) / 439, (29 : ℚ) / 682, (11 : ℚ) / 194], (34975 : ℚ) / 146, ⟨479, 18, (8 : ℚ) / 73⟩⟩,
  ⟨4, 8, 729, (12320100 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681, (19 : ℚ) / 352], (16492 : ℚ) / 69, ⟨478, 18, (2 : ℚ) / 69⟩⟩,
  ⟨4, 8, 891, (15057900 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (5 : ℚ) / 331, (11 : ℚ) / 546, (22 : ℚ) / 819, (25 : ℚ) / 698, (19 : ℚ) / 352], (24755 : ℚ) / 104, ⟨476, 18, (3 : ℚ) / 52⟩⟩,
  ⟨4, 8, 1089, (18404100 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197, (19 : ℚ) / 352], (32653 : ℚ) / 138, ⟨473, 18, (16 : ℚ) / 69⟩⟩,
  ⟨4, 8, 1053, (17795700 : ℚ) / 6889, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (4 : ℚ) / 523, (16 : ℚ) / 1569, (11 : ℚ) / 809, (7 : ℚ) / 386, (27 : ℚ) / 1108, (7 : ℚ) / 197, (19 : ℚ) / 352], (40511 : ℚ) / 172, ⟨471, 18, (5 : ℚ) / 86⟩⟩,
  ⟨5, 7, 1875, (126750000 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (7671 : ℚ) / 32, ⟨479, 18, (7 : ℚ) / 16⟩⟩,
  ⟨5, 7, 2208, (149260800 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (28653 : ℚ) / 119, ⟨481, 18, (67 : ℚ) / 119⟩⟩,
  ⟨5, 7, 4375, (295750000 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (13 : ℚ) / 217], (6942 : ℚ) / 29, ⟨478, 18, (22 : ℚ) / 29⟩⟩,
  ⟨5, 7, 6125, (414050000 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (4 : ℚ) / 121, (16 : ℚ) / 363], (11009 : ℚ) / 46, ⟨478, 18, (15 : ℚ) / 23⟩⟩,
  ⟨5, 7, 6561, (443523600 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681], (14978 : ℚ) / 63, ⟨475, 18, (31 : ℚ) / 63⟩⟩,
  ⟨5, 7, 8019, (542084400 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (5 : ℚ) / 331, (11 : ℚ) / 546, (22 : ℚ) / 819, (25 : ℚ) / 698], (16810 : ℚ) / 71, ⟨473, 18, (37 : ℚ) / 71⟩⟩,
  ⟨5, 7, 11979, (809780400 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197], (26505 : ℚ) / 112, ⟨473, 18, (17 : ℚ) / 56⟩⟩,
  ⟨5, 7, 14157, (957013200 : ℚ) / 16271, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (4 : ℚ) / 523, (16 : ℚ) / 1569, (11 : ℚ) / 809, (7 : ℚ) / 386, (27 : ℚ) / 1108, (7 : ℚ) / 197], (5448 : ℚ) / 23, ⟨473, 18, (17 : ℚ) / 23⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683], (14979 : ℚ) / 64, ⟨468, 18, (3 : ℚ) / 32⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683], (11103 : ℚ) / 47, ⟨472, 18, (22 : ℚ) / 47⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (26 : ℚ) / 625], (9224 : ℚ) / 39, ⟨473, 18, (1 : ℚ) / 39⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (13 : ℚ) / 563, (25 : ℚ) / 812], (8671 : ℚ) / 37, ⟨468, 18, (26 : ℚ) / 37⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593], (28555 : ℚ) / 122, ⟨468, 18, (7 : ℚ) / 61⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369], (14216 : ℚ) / 61, ⟨466, 18, (6 : ℚ) / 61⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (4 : ℚ) / 523, (16 : ℚ) / 1569, (11 : ℚ) / 809, (7 : ℚ) / 386, (27 : ℚ) / 1108], (55051 : ℚ) / 236, ⟨466, 18, (63 : ℚ) / 118⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408], (17943 : ℚ) / 80, ⟨448, 18, (23 : ℚ) / 40⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408], (13019 : ℚ) / 56, ⟨464, 18, (27 : ℚ) / 28⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (10 : ℚ) / 339], (40267 : ℚ) / 178, ⟨452, 18, (39 : ℚ) / 89⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (8 : ℚ) / 491, (32 : ℚ) / 1473], (11782 : ℚ) / 51, ⟨462, 18, (2 : ℚ) / 51⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (9 : ℚ) / 850, (6 : ℚ) / 425, (8 : ℚ) / 425], (12198 : ℚ) / 53, ⟨460, 18, (16 : ℚ) / 53⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (4 : ℚ) / 523, (16 : ℚ) / 1569, (11 : ℚ) / 809, (7 : ℚ) / 386], (22019 : ℚ) / 96, ⟨458, 18, (35 : ℚ) / 48⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921], (5023 : ℚ) / 23, ⟨436, 18, (18 : ℚ) / 23⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921], (22825 : ℚ) / 104, ⟨438, 18, (49 : ℚ) / 52⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (4 : ℚ) / 807, (13 : ℚ) / 1967, (8 : ℚ) / 385], (30637 : ℚ) / 138, ⟨444, 18, (1 : ℚ) / 69⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (4 : ℚ) / 355, (16 : ℚ) / 1065], (20855 : ℚ) / 94, ⟨443, 18, (34 : ℚ) / 47⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(1 : ℚ) / 1283, (7 : ℚ) / 890, (3 : ℚ) / 286, (2 : ℚ) / 143], (16235 : ℚ) / 73, ⟨444, 18, (58 : ℚ) / 73⟩⟩
]

theorem cells_13_BG_baseLcm_i13_ok_p1 :
    (cells_13_BG_baseLcm_i13.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i13_ok_p2 :
    (cells_13_BG_baseLcm_i13.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i13_ok :
    cells_13_BG_baseLcm_i13.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i13 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i13_ok_p1 cells_13_BG_baseLcm_i13_ok_p2

def cells_13_BG_baseLcm_i14 : List CellRow := [
  ⟨3, 9, 57, (154128 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (19 : ℚ) / 251, (21 : ℚ) / 208], (29821 : ℚ) / 124, ⟨480, 18, (61 : ℚ) / 62⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (8 : ℚ) / 167, (26 : ℚ) / 407, (4 : ℚ) / 45], (16223 : ℚ) / 68, ⟨477, 18, (5 : ℚ) / 34⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (14 : ℚ) / 447, (18 : ℚ) / 431, (24 : ℚ) / 431, (4 : ℚ) / 45], (19041 : ℚ) / 80, ⟨476, 18, (1 : ℚ) / 40⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (4 : ℚ) / 187, (16 : ℚ) / 561, (17 : ℚ) / 447, (10 : ℚ) / 189, (4 : ℚ) / 45], (8019 : ℚ) / 34, ⟨471, 18, (12 : ℚ) / 17⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (4 : ℚ) / 811, (16 : ℚ) / 2433, (11 : ℚ) / 741, (23 : ℚ) / 1162, (9 : ℚ) / 341, (12 : ℚ) / 341, (10 : ℚ) / 189, (4 : ℚ) / 45], (15877 : ℚ) / 68, ⟨466, 18, (33 : ℚ) / 34⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573, (3 : ℚ) / 86, (10 : ℚ) / 189, (4 : ℚ) / 45], (9001 : ℚ) / 39, ⟨461, 18, (23 : ℚ) / 39⟩⟩,
  ⟨3, 9, 81, (219024 : ℚ) / 2507, [(85849 : ℚ) / 110103049, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025, (485809 : ℚ) / 1940449], [(1 : ℚ) / 1283, (5 : ℚ) / 663, (9 : ℚ) / 895, (12 : ℚ) / 895, (16 : ℚ) / 895, (7 : ℚ) / 292, (3 : ℚ) / 86, (10 : ℚ) / 189, (4 : ℚ) / 45], (7819 : ℚ) / 34, ⟨459, 18, (16 : ℚ) / 17⟩⟩,
  ⟨4, 8, 55, (464750 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (3 : ℚ) / 86], (12449 : ℚ) / 53, ⟨469, 18, (41 : ℚ) / 53⟩⟩,
  ⟨4, 8, 308, (2602600 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292, (18 : ℚ) / 205], (31211 : ℚ) / 130, ⟨480, 18, (11 : ℚ) / 65⟩⟩,
  ⟨4, 8, 441, (3726450 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (8 : ℚ) / 167, (26 : ℚ) / 407], (16319 : ℚ) / 68, ⟨479, 18, (33 : ℚ) / 34⟩⟩,
  ⟨4, 8, 567, (4791150 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (14 : ℚ) / 447, (18 : ℚ) / 431, (24 : ℚ) / 431], (7901 : ℚ) / 33, ⟨478, 18, (28 : ℚ) / 33⟩⟩,
  ⟨4, 8, 729, (6160050 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (4 : ℚ) / 187, (16 : ℚ) / 561, (17 : ℚ) / 447, (10 : ℚ) / 189], (14095 : ℚ) / 59, ⟨477, 18, (47 : ℚ) / 59⟩⟩,
  ⟨4, 8, 891, (7528950 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (4 : ℚ) / 811, (16 : ℚ) / 2433, (11 : ℚ) / 741, (23 : ℚ) / 1162, (9 : ℚ) / 341, (12 : ℚ) / 341, (10 : ℚ) / 189], (21643 : ℚ) / 91, ⟨475, 18, (61 : ℚ) / 91⟩⟩,
  ⟨4, 8, 1089, (9202050 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573, (3 : ℚ) / 86, (10 : ℚ) / 189], (11586 : ℚ) / 49, ⟨472, 18, (44 : ℚ) / 49⟩⟩,
  ⟨4, 8, 1053, (8897850 : ℚ) / 3923, [(85849 : ℚ) / 110103049, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609, (436921 : ℚ) / 2706025], [(1 : ℚ) / 1283, (5 : ℚ) / 663, (9 : ℚ) / 895, (12 : ℚ) / 895, (16 : ℚ) / 895, (7 : ℚ) / 292, (3 : ℚ) / 86, (10 : ℚ) / 189], (55085 : ℚ) / 234, ⟨470, 18, (95 : ℚ) / 117⟩⟩,
  ⟨5, 7, 1875, (25350000 : ℚ) / 3563, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292], (11745 : ℚ) / 49, ⟨479, 18, (19 : ℚ) / 49⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 3563, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (7 : ℚ) / 292], (18779 : ℚ) / 78, ⟨481, 18, (20 : ℚ) / 39⟩⟩,
  ⟨5, 7, 4375, (8450000 : ℚ) / 509, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530, (58 : ℚ) / 985], (5984 : ℚ) / 25, ⟨478, 18, (18 : ℚ) / 25⟩⟩,
  ⟨5, 7, 6125, (11830000 : ℚ) / 509, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (13 : ℚ) / 400, (13 : ℚ) / 300], (12684 : ℚ) / 53, ⟨478, 18, (34 : ℚ) / 53⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (4 : ℚ) / 187, (16 : ℚ) / 561, (17 : ℚ) / 447], (18545 : ℚ) / 78, ⟨475, 18, (20 : ℚ) / 39⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (4 : ℚ) / 811, (16 : ℚ) / 2433, (11 : ℚ) / 741, (23 : ℚ) / 1162, (9 : ℚ) / 341, (12 : ℚ) / 341], (20829 : ℚ) / 88, ⟨473, 18, (17 : ℚ) / 44⟩⟩,
  ⟨5, 7, 11979, (161956080 : ℚ) / 3563, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573, (3 : ℚ) / 86], (28630 : ℚ) / 121, ⟨473, 18, (27 : ℚ) / 121⟩⟩,
  ⟨5, 7, 14157, (191402640 : ℚ) / 3563, [(85849 : ℚ) / 110103049, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569, (390625 : ℚ) / 3598609], [(1 : ℚ) / 1283, (5 : ℚ) / 663, (9 : ℚ) / 895, (12 : ℚ) / 895, (16 : ℚ) / 895, (7 : ℚ) / 292, (3 : ℚ) / 86], (27951 : ℚ) / 118, ⟨473, 18, (44 : ℚ) / 59⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530], (47839 : ℚ) / 204, ⟨469, 18, (1 : ℚ) / 102⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (9 : ℚ) / 530], (34557 : ℚ) / 146, ⟨473, 18, (28 : ℚ) / 73⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579, (12 : ℚ) / 293], (30807 : ℚ) / 130, ⟨473, 18, (62 : ℚ) / 65⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (45 : ℚ) / 1979, (60 : ℚ) / 1979], (30997 : ℚ) / 132, ⟨469, 18, (43 : ℚ) / 66⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (4 : ℚ) / 811, (16 : ℚ) / 2433, (29 : ℚ) / 1944, (11 : ℚ) / 553, (10 : ℚ) / 377], (37513 : ℚ) / 160, ⟨468, 18, (73 : ℚ) / 80⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (17 : ℚ) / 1650, (9 : ℚ) / 655, (7 : ℚ) / 382, (14 : ℚ) / 573], (5370 : ℚ) / 23, ⟨466, 18, (22 : ℚ) / 23⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625, (344569 : ℚ) / 4678569], [(1 : ℚ) / 1283, (5 : ℚ) / 663, (9 : ℚ) / 895, (12 : ℚ) / 895, (16 : ℚ) / 895, (7 : ℚ) / 292], (22439 : ℚ) / 96, ⟨467, 18, (23 : ℚ) / 48⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579], (50771 : ℚ) / 226, ⟨449, 18, (34 : ℚ) / 113⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (7 : ℚ) / 579], (16532 : ℚ) / 71, ⟨465, 18, (49 : ℚ) / 71⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (1521 : ℚ) / 30625], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467, (5 : ℚ) / 172], (20393 : ℚ) / 90, ⟨453, 18, (8 : ℚ) / 45⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(1 : ℚ) / 1283, (4 : ℚ) / 811, (16 : ℚ) / 2433, (9 : ℚ) / 562, (6 : ℚ) / 281], (15729 : ℚ) / 68, ⟨462, 18, (21 : ℚ) / 34⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54], (11293 : ℚ) / 49, ⟨460, 18, (46 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681, (1521 : ℚ) / 30625], [(1 : ℚ) / 1283, (5 : ℚ) / 663, (9 : ℚ) / 895, (12 : ℚ) / 895, (16 : ℚ) / 895], (60649 : ℚ) / 264, ⟨459, 18, (61 : ℚ) / 132⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467], (88341 : ℚ) / 404, ⟨437, 18, (67 : ℚ) / 202⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641], [(1 : ℚ) / 1283, (5 : ℚ) / 1038, (3 : ℚ) / 467, (4 : ℚ) / 467], (26809 : ℚ) / 122, ⟨439, 18, (30 : ℚ) / 61⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (20449 : ℚ) / 625681], [(1 : ℚ) / 1283, (4 : ℚ) / 811, (16 : ℚ) / 2433, (17 : ℚ) / 834], (12443 : ℚ) / 56, ⟨444, 18, (11 : ℚ) / 28⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(1 : ℚ) / 1283, (8 : ℚ) / 1321, (7 : ℚ) / 632, (7 : ℚ) / 474], (23541 : ℚ) / 106, ⟨444, 18, (9 : ℚ) / 53⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (613089 : ℚ) / 49885969, (201601 : ℚ) / 9790641, (20449 : ℚ) / 625681], [(1 : ℚ) / 1283, (8 : ℚ) / 1031, (17 : ℚ) / 1643, (68 : ℚ) / 4929], (21821 : ℚ) / 98, ⟨445, 18, (16 : ℚ) / 49⟩⟩
]

theorem cells_13_BG_baseLcm_i14_ok_p1 :
    (cells_13_BG_baseLcm_i14.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i14_ok_p2 :
    (cells_13_BG_baseLcm_i14.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i14_ok :
    cells_13_BG_baseLcm_i14.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i14 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i14_ok_p1 cells_13_BG_baseLcm_i14_ok_p2

def cells_13_BG_baseLcm_i15 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 2891, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (11 : ℚ) / 146, (22 : ℚ) / 219], (3839 : ℚ) / 16, ⟨479, 18, (7 : ℚ) / 8⟩⟩,
  ⟨3, 9, 63, (23400 : ℚ) / 413, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (24 : ℚ) / 503, (32 : ℚ) / 503, (41 : ℚ) / 465], (26655 : ℚ) / 112, ⟨475, 18, (55 : ℚ) / 56⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (11 : ℚ) / 353, (15 : ℚ) / 361, (20 : ℚ) / 361, (41 : ℚ) / 465], (65525 : ℚ) / 276, ⟨474, 18, (113 : ℚ) / 138⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (17 : ℚ) / 320, (41 : ℚ) / 465], (11058 : ℚ) / 47, ⟨470, 18, (26 : ℚ) / 47⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (6 : ℚ) / 409, (8 : ℚ) / 409, (3 : ℚ) / 115, (4 : ℚ) / 115, (17 : ℚ) / 320, (41 : ℚ) / 465], (22118 : ℚ) / 95, ⟨465, 18, (61 : ℚ) / 95⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869, (1 : ℚ) / 29, (17 : ℚ) / 320, (41 : ℚ) / 465], (69515 : ℚ) / 302, ⟨460, 18, (55 : ℚ) / 151⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209, (39601 : ℚ) / 159201], [(2 : ℚ) / 2651, (5 : ℚ) / 669, (20 : ℚ) / 2007, (23 : ℚ) / 1731, (9 : ℚ) / 508, (6 : ℚ) / 253, (1 : ℚ) / 29, (17 : ℚ) / 320, (41 : ℚ) / 465], (6194 : ℚ) / 27, ⟨458, 18, (22 : ℚ) / 27⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 37639, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (1 : ℚ) / 29], (36089 : ℚ) / 154, ⟨468, 18, (53 : ℚ) / 77⟩⟩,
  ⟨4, 8, 308, (2974400 : ℚ) / 5377, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (12 : ℚ) / 137], (6945 : ℚ) / 29, ⟨478, 18, (28 : ℚ) / 29⟩⟩,
  ⟨4, 8, 441, (4258800 : ℚ) / 5377, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (24 : ℚ) / 503, (32 : ℚ) / 503], (60795 : ℚ) / 254, ⟨478, 18, (89 : ℚ) / 127⟩⟩,
  ⟨4, 8, 567, (5475600 : ℚ) / 5377, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (11 : ℚ) / 353, (15 : ℚ) / 361, (20 : ℚ) / 361], (25787 : ℚ) / 108, ⟨477, 18, (29 : ℚ) / 54⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 37639, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (17 : ℚ) / 320], (33596 : ℚ) / 141, ⟨476, 18, (76 : ℚ) / 141⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 37639, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (6 : ℚ) / 409, (8 : ℚ) / 409, (3 : ℚ) / 115, (4 : ℚ) / 115, (17 : ℚ) / 320], (26083 : ℚ) / 110, ⟨474, 18, (13 : ℚ) / 55⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 37639, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869, (1 : ℚ) / 29, (17 : ℚ) / 320], (14147 : ℚ) / 60, ⟨471, 18, (17 : ℚ) / 30⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 37639, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (5 : ℚ) / 669, (20 : ℚ) / 2007, (23 : ℚ) / 1731, (9 : ℚ) / 508, (6 : ℚ) / 253, (1 : ℚ) / 29, (17 : ℚ) / 320], (14557 : ℚ) / 62, ⟨469, 18, (18 : ℚ) / 31⟩⟩,
  ⟨5, 7, 1875, (7921875 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253], (13194 : ℚ) / 55, ⟨479, 18, (43 : ℚ) / 55⟩⟩,
  ⟨5, 7, 2208, (4664400 : ℚ) / 589, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253], (26023 : ℚ) / 108, ⟨481, 18, (49 : ℚ) / 54⟩⟩,
  ⟨5, 7, 4375, (18484375 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (11 : ℚ) / 189], (28508 : ℚ) / 119, ⟨479, 18, (15 : ℚ) / 119⟩⟩,
  ⟨5, 7, 6125, (25878125 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (9 : ℚ) / 280, (3 : ℚ) / 70], (19641 : ℚ) / 82, ⟨479, 18, (2 : ℚ) / 41⟩⟩,
  ⟨5, 7, 6561, (27720225 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319], (7615 : ℚ) / 32, ⟨475, 18, (15 : ℚ) / 16⟩⟩,
  ⟨5, 7, 8019, (33880275 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (6 : ℚ) / 409, (8 : ℚ) / 409, (3 : ℚ) / 115, (4 : ℚ) / 115], (35049 : ℚ) / 148, ⟨473, 18, (47 : ℚ) / 74⟩⟩,
  ⟨5, 7, 11979, (50611275 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869, (1 : ℚ) / 29], (11129 : ℚ) / 47, ⟨473, 18, (27 : ℚ) / 47⟩⟩,
  ⟨5, 7, 14157, (59813325 : ℚ) / 1178, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (5 : ℚ) / 669, (20 : ℚ) / 2007, (23 : ℚ) / 1731, (9 : ℚ) / 508, (6 : ℚ) / 253, (1 : ℚ) / 29], (14810173 : ℚ) / 62464, ⟨474, 20, (6205 : ℚ) / 31232⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119], (129719 : ℚ) / 552, ⟨469, 18, (275 : ℚ) / 276⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119], (29411 : ℚ) / 124, ⟨474, 18, (23 : ℚ) / 62⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (25 : ℚ) / 617], (26597 : ℚ) / 112, ⟨474, 18, (53 : ℚ) / 56⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (9 : ℚ) / 400, (3 : ℚ) / 100], (14355 : ℚ) / 61, ⟨470, 18, (40 : ℚ) / 61⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (6 : ℚ) / 407, (7 : ℚ) / 356, (7 : ℚ) / 267], (5402 : ℚ) / 23, ⟨469, 18, (17 : ℚ) / 23⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869], (17078 : ℚ) / 73, ⟨467, 18, (65 : ℚ) / 73⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (5 : ℚ) / 669, (20 : ℚ) / 2007, (23 : ℚ) / 1731, (9 : ℚ) / 508, (6 : ℚ) / 253], (9136 : ℚ) / 39, ⟨468, 18, (20 : ℚ) / 39⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167], (61671 : ℚ) / 274, ⟨450, 18, (21 : ℚ) / 137⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167], (16329 : ℚ) / 70, ⟨466, 18, (19 : ℚ) / 35⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (15 : ℚ) / 521], (13848 : ℚ) / 61, ⟨454, 18, (2 : ℚ) / 61⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 569, (12 : ℚ) / 569], (19459 : ℚ) / 84, ⟨463, 18, (13 : ℚ) / 42⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (11 : ℚ) / 1068, (5 : ℚ) / 364, (5 : ℚ) / 273], (33707 : ℚ) / 146, ⟨461, 18, (54 : ℚ) / 73⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (5 : ℚ) / 669, (20 : ℚ) / 2007, (23 : ℚ) / 1731, (9 : ℚ) / 508], (10358 : ℚ) / 45, ⟨460, 18, (16 : ℚ) / 45⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353], (35483 : ℚ) / 162, ⟨438, 18, (5 : ℚ) / 81⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353], (85403 : ℚ) / 388, ⟨440, 18, (43 : ℚ) / 194⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (9 : ℚ) / 448], (4672 : ℚ) / 21, ⟨444, 18, (20 : ℚ) / 21⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (3 : ℚ) / 274, (2 : ℚ) / 137], (27135 : ℚ) / 122, ⟨444, 18, (51 : ℚ) / 61⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (1 : ℚ) / 130, (2 : ℚ) / 195, (8 : ℚ) / 585], (53531 : ℚ) / 240, ⟨446, 18, (11 : ℚ) / 120⟩⟩
]

theorem cells_13_BG_baseLcm_i15_ok_p1 :
    (cells_13_BG_baseLcm_i15.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i15_ok_p2 :
    (cells_13_BG_baseLcm_i15.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i15_ok :
    cells_13_BG_baseLcm_i15.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i15 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i15_ok_p1 cells_13_BG_baseLcm_i15_ok_p2

def prevCells_13_BG_baseLcm_i15_s3 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 2891, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (21 : ℚ) / 323, (15 : ℚ) / 173], (27093 : ℚ) / 112, ⟨483, 18, (45 : ℚ) / 56⟩⟩,
  ⟨3, 9, 63, (23400 : ℚ) / 413, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (16 : ℚ) / 397, (23 : ℚ) / 428, (7 : ℚ) / 86], (13723 : ℚ) / 57, ⟨481, 18, (29 : ℚ) / 57⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (12 : ℚ) / 445, (16 : ℚ) / 445, (7 : ℚ) / 146, (7 : ℚ) / 86], (25043 : ℚ) / 104, ⟨481, 18, (31 : ℚ) / 52⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (4 : ℚ) / 211, (16 : ℚ) / 633, (64 : ℚ) / 1899, (67 : ℚ) / 1491, (7 : ℚ) / 86], (34905 : ℚ) / 146, ⟨478, 18, (11 : ℚ) / 73⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (18 : ℚ) / 559, (24 : ℚ) / 559, (7 : ℚ) / 86], (26519 : ℚ) / 112, ⟨473, 18, (31 : ℚ) / 56⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (9 : ℚ) / 1763, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (28 : ℚ) / 1191, (61 : ℚ) / 1946, (27 : ℚ) / 646, (7 : ℚ) / 86], (7748 : ℚ) / 33, ⟨469, 18, (19 : ℚ) / 33⟩⟩,
  ⟨3, 9, 81, (210600 : ℚ) / 2891, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969, (1896129 : ℚ) / 8439025], [(2 : ℚ) / 2673, (3 : ℚ) / 410, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (13 : ℚ) / 562, (26 : ℚ) / 843, (104 : ℚ) / 2529, (7 : ℚ) / 86], (20045 : ℚ) / 86, ⟨466, 18, (7 : ℚ) / 43⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 37639, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (1 : ℚ) / 29], (35159 : ℚ) / 150, ⟨468, 18, (59 : ℚ) / 75⟩⟩,
  ⟨4, 8, 308, (2974400 : ℚ) / 5377, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (14 : ℚ) / 199], (5542 : ℚ) / 23, ⟨481, 18, (21 : ℚ) / 23⟩⟩,
  ⟨4, 8, 441, (4258800 : ℚ) / 5377, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (16 : ℚ) / 397, (23 : ℚ) / 428], (7731 : ℚ) / 32, ⟨483, 18, (3 : ℚ) / 16⟩⟩,
  ⟨4, 8, 567, (5475600 : ℚ) / 5377, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (12 : ℚ) / 445, (16 : ℚ) / 445, (7 : ℚ) / 146], (19331 : ℚ) / 80, ⟨483, 18, (11 : ℚ) / 40⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 37639, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (4 : ℚ) / 211, (16 : ℚ) / 633, (64 : ℚ) / 1899, (67 : ℚ) / 1491], (25121 : ℚ) / 104, ⟨483, 18, (5 : ℚ) / 52⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 37639, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (18 : ℚ) / 559, (24 : ℚ) / 559], (17801 : ℚ) / 74, ⟨481, 18, (4 : ℚ) / 37⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 37639, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (9 : ℚ) / 1763, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (28 : ℚ) / 1191, (61 : ℚ) / 1946, (27 : ℚ) / 646], (5517 : ℚ) / 23, ⟨479, 18, (17 : ℚ) / 23⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 37639, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1692601 : ℚ) / 11812969], [(2 : ℚ) / 2673, (3 : ℚ) / 410, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (13 : ℚ) / 562, (26 : ℚ) / 843, (104 : ℚ) / 2529], (4283 : ℚ) / 18, ⟨475, 18, (8 : ℚ) / 9⟩⟩,
  ⟨5, 7, 1875, (7921875 : ℚ) / 1178, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253], (16076 : ℚ) / 67, ⟨479, 18, (59 : ℚ) / 67⟩⟩,
  ⟨5, 7, 2208, (4664400 : ℚ) / 589, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253], (81941 : ℚ) / 340, ⟨482, 18, (1 : ℚ) / 170⟩⟩,
  ⟨5, 7, 4375, (18484375 : ℚ) / 1178, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119, (11 : ℚ) / 189], (27795 : ℚ) / 116, ⟨479, 18, (13 : ℚ) / 58⟩⟩,
  ⟨5, 7, 6125, (25878125 : ℚ) / 1178, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (9 : ℚ) / 280, (3 : ℚ) / 70], (14614 : ℚ) / 61, ⟨479, 18, (9 : ℚ) / 61⟩⟩,
  ⟨5, 7, 6561, (27720225 : ℚ) / 1178, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319], (13329 : ℚ) / 56, ⟨476, 18, (1 : ℚ) / 28⟩⟩,
  ⟨5, 7, 8019, (33880275 : ℚ) / 1178, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 409, (8 : ℚ) / 409, (3 : ℚ) / 115, (4 : ℚ) / 115], (29845 : ℚ) / 126, ⟨473, 18, (46 : ℚ) / 63⟩⟩,
  ⟨5, 7, 11979, (50611275 : ℚ) / 1178, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (9 : ℚ) / 1763, (3 : ℚ) / 290, (2 : ℚ) / 145, (8 : ℚ) / 435, (9 : ℚ) / 367, (1 : ℚ) / 29], (19483 : ℚ) / 82, ⟨475, 18, (8 : ℚ) / 41⟩⟩,
  ⟨5, 7, 14157, (59813325 : ℚ) / 1178, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 669, (3 : ℚ) / 301, (4 : ℚ) / 301, (16 : ℚ) / 903, (6 : ℚ) / 253, (1 : ℚ) / 29], (36521 : ℚ) / 154, ⟨474, 18, (23 : ℚ) / 77⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119], (44659 : ℚ) / 190, ⟨470, 18, (9 : ℚ) / 95⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (2 : ℚ) / 119], (19216 : ℚ) / 81, ⟨474, 18, (38 : ℚ) / 81⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167, (25 : ℚ) / 617], (15914 : ℚ) / 67, ⟨475, 18, (3 : ℚ) / 67⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (9 : ℚ) / 400, (3 : ℚ) / 100], (26833 : ℚ) / 114, ⟨470, 18, (43 : ℚ) / 57⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (6 : ℚ) / 407, (7 : ℚ) / 356, (7 : ℚ) / 267], (48158 : ℚ) / 205, ⟨469, 18, (171 : ℚ) / 205⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (9 : ℚ) / 1763, (3 : ℚ) / 290, (2 : ℚ) / 145, (8 : ℚ) / 435, (9 : ℚ) / 367], (10564 : ℚ) / 45, ⟨469, 18, (23 : ℚ) / 45⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (5 : ℚ) / 669, (3 : ℚ) / 301, (4 : ℚ) / 301, (16 : ℚ) / 903, (6 : ℚ) / 253], (44987 : ℚ) / 192, ⟨468, 18, (59 : ℚ) / 96⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167], (55381 : ℚ) / 246, ⟨450, 18, (31 : ℚ) / 123⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (2 : ℚ) / 167], (12366 : ℚ) / 53, ⟨466, 18, (34 : ℚ) / 53⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 521], (17257 : ℚ) / 76, ⟨454, 18, (5 : ℚ) / 38⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 569, (12 : ℚ) / 569], (10890 : ℚ) / 47, ⟨463, 18, (19 : ℚ) / 47⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2673, (9 : ℚ) / 1763, (7 : ℚ) / 664, (7 : ℚ) / 498, (14 : ℚ) / 747], (15518 : ℚ) / 67, ⟨463, 18, (15 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2673, (5 : ℚ) / 669, (3 : ℚ) / 301, (4 : ℚ) / 301, (16 : ℚ) / 903], (8058 : ℚ) / 35, ⟨460, 18, (16 : ℚ) / 35⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294], (5477 : ℚ) / 25, ⟨438, 18, (4 : ℚ) / 25⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294], (5504 : ℚ) / 25, ⟨440, 18, (8 : ℚ) / 25⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 448], (37829 : ℚ) / 170, ⟨445, 18, (4 : ℚ) / 85⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (390625 : ℚ) / 66732561, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2673, (9 : ℚ) / 1763, (16 : ℚ) / 1407, (21 : ℚ) / 1385], (24543 : ℚ) / 110, ⟨446, 18, (13 : ℚ) / 55⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2673, (16 : ℚ) / 2079, (31 : ℚ) / 3021, (34 : ℚ) / 2485], (17401 : ℚ) / 78, ⟨446, 18, (7 : ℚ) / 39⟩⟩
]

theorem prevCells_13_BG_baseLcm_i15_s3_ok_p1 :
    (prevCells_13_BG_baseLcm_i15_s3.take 20).all (checkCellRow 13 ((27093 : ℚ) / 112)) = true := by
  decide +kernel

theorem prevCells_13_BG_baseLcm_i15_s3_ok_p2 :
    (prevCells_13_BG_baseLcm_i15_s3.drop 20).all (checkCellRow 13 ((27093 : ℚ) / 112)) = true := by
  decide +kernel

theorem prevCells_13_BG_baseLcm_i15_s3_ok :
    prevCells_13_BG_baseLcm_i15_s3.all (checkCellRow 13 ((27093 : ℚ) / 112)) = true :=
  StagedCells.list_all_of_split 20 prevCells_13_BG_baseLcm_i15_s3 (checkCellRow 13 ((27093 : ℚ) / 112)) prevCells_13_BG_baseLcm_i15_s3_ok_p1 prevCells_13_BG_baseLcm_i15_s3_ok_p2

def lam_13_BG_baseLcm_i15_s3 : List (ℕ × ℚ) := [(3, (10928540697620320278 : ℚ)), (4, (5254358221695675983 : ℚ)), (5, (2386427888206091031 : ℚ)), (6, (820511747896359734 : ℚ)), (7, (325810985793530202 : ℚ)), (8, (50836888971393417 : ℚ))]

theorem lam_13_BG_baseLcm_i15_s3_ok_p1 :
    (prevCells_13_BG_baseLcm_i15_s3.take 20).all (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) = true := by
  decide +kernel

theorem lam_13_BG_baseLcm_i15_s3_ok_p2_p1 :
    ((prevCells_13_BG_baseLcm_i15_s3.drop 20).take 10).all (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) = true := by
  decide +kernel

theorem lam_13_BG_baseLcm_i15_s3_ok_p2_p2 :
    ((prevCells_13_BG_baseLcm_i15_s3.drop 20).drop 10).all (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) = true := by
  decide +kernel

theorem lam_13_BG_baseLcm_i15_s3_ok_p2 :
    (prevCells_13_BG_baseLcm_i15_s3.drop 20).all (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) = true :=
  StagedCells.list_all_of_split 10 (prevCells_13_BG_baseLcm_i15_s3.drop 20) (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) lam_13_BG_baseLcm_i15_s3_ok_p2_p1 lam_13_BG_baseLcm_i15_s3_ok_p2_p2

theorem lam_13_BG_baseLcm_i15_s3_ok :
    prevCells_13_BG_baseLcm_i15_s3.all (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) = true :=
  StagedCells.list_all_of_split 20 prevCells_13_BG_baseLcm_i15_s3 (checkCellLambdaRow lam_13_BG_baseLcm_i15_s3) lam_13_BG_baseLcm_i15_s3_ok_p1 lam_13_BG_baseLcm_i15_s3_ok_p2

def dmaxW_13_BG_baseLcm_i15_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 161, 1, (83521 : ℚ) / 110691441, (1 : ℚ), ⟨464, 18, (13 : ℚ) / 60⟩⟩,
  ⟨2, 10, 401, 6, (431649 : ℚ) / 63123025, (1 : ℚ), ⟨481, 18, (83 : ℚ) / 104⟩⟩,
  ⟨2, 11, 401, 2, (431649 : ℚ) / 63123025, (1 : ℚ), ⟨449, 18, (11 : ℚ) / 14⟩⟩
]

theorem dmaxW_13_BG_baseLcm_i15_s3_ok :
    dmaxW_13_BG_baseLcm_i15_s3.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_BG_baseLcm lam_13_BG_baseLcm_i15_s3) = true := by
  decide +kernel

def B_prior_13_BG_baseLcm_i15_s3 : ℚ := (27093 : ℚ) / 112

def pdW_13_BG_baseLcm_i15_s3 : List PddWitness := [
  ⟨1, 11, 161, (3 : ℚ) / 2, ⟨481, 18, (17 : ℚ) / 24⟩, 242, 1, 9, 100⟩,
  ⟨2, 7, 401, (2 : ℚ), ⟨479, 18, (63 : ℚ) / 73⟩, 242, 1, 9, 100⟩,
  ⟨2, 8, 401, (2 : ℚ), ⟨474, 18, (43 : ℚ) / 108⟩, 242, 1, 9, 100⟩,
  ⟨2, 9, 401, (2 : ℚ), ⟨468, 18, (38 : ℚ) / 47⟩, 242, 1, 9, 100⟩,
  ⟨9, 2, 169, (40 : ℚ), ⟨476, 18, (14 : ℚ) / 51⟩, 242, 1, 9, 100⟩,
  ⟨9, 3, 169, (307 : ℚ), ⟨470, 18, (5 : ℚ) / 48⟩, 242, 1, 9, 100⟩,
  ⟨9, 4, 169, (1067 : ℚ), ⟨465, 18, (20 : ℚ) / 49⟩, 242, 1, 9, 100⟩,
  ⟨10, 2, 113, (40 : ℚ), ⟨476, 18, (20 : ℚ) / 77⟩, 242, 1, 9, 100⟩,
  ⟨10, 3, 113, (308 : ℚ), ⟨470, 18, (9 : ℚ) / 89⟩, 242, 1, 9, 100⟩,
  ⟨11, 2, 39, (40 : ℚ), ⟨476, 18, (17 : ℚ) / 73⟩, 242, 1, 9, 100⟩
]

theorem pdW_13_BG_baseLcm_i15_s3_ok :
    pdW_13_BG_baseLcm_i15_s3.all (checkPddWitnessRowQ 128 13 B_prior_13_BG_baseLcm_i15_s3 StagedCellsLow.sharpM_13 lam_13_BG_baseLcm_i15_s3 NQ_13_BG_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_BG_baseLcm_i16 : List CellRow := [
  ⟨3, 9, 57, (101400 : ℚ) / 2159, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380, (13 : ℚ) / 175, (21 : ℚ) / 212], (31203 : ℚ) / 130, ⟨480, 18, (3 : ℚ) / 65⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (11 : ℚ) / 233, (26 : ℚ) / 413, (29 : ℚ) / 334], (21431 : ℚ) / 90, ⟨476, 18, (11 : ℚ) / 45⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (9 : ℚ) / 292, (3 : ℚ) / 73, (4 : ℚ) / 73, (29 : ℚ) / 334], (47029 : ℚ) / 198, ⟨475, 18, (4 : ℚ) / 99⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (11 : ℚ) / 525, (29 : ℚ) / 1038, (58 : ℚ) / 1557, (12 : ℚ) / 229, (29 : ℚ) / 334], (19535 : ℚ) / 83, ⟨470, 18, (60 : ℚ) / 83⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (25 : ℚ) / 1724, (25 : ℚ) / 1293, (19 : ℚ) / 737, (76 : ℚ) / 2211, (12 : ℚ) / 229, (29 : ℚ) / 334], (12801 : ℚ) / 55, ⟨465, 18, (27 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251, (11 : ℚ) / 323, (12 : ℚ) / 229, (29 : ℚ) / 334], (32223 : ℚ) / 140, ⟨460, 18, (23 : ℚ) / 70⟩⟩,
  ⟨3, 9, 81, (2737800 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721, (1934881 : ℚ) / 7879249], [(2 : ℚ) / 2651, (4 : ℚ) / 543, (5 : ℚ) / 509, (20 : ℚ) / 1527, (23 : ℚ) / 1317, (9 : ℚ) / 380, (11 : ℚ) / 323, (12 : ℚ) / 229, (29 : ℚ) / 334], (25703 : ℚ) / 112, ⟨458, 18, (55 : ℚ) / 56⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 20541, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380, (11 : ℚ) / 323], (13591 : ℚ) / 58, ⟨468, 18, (19 : ℚ) / 29⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 20541, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380, (16 : ℚ) / 185], (14847 : ℚ) / 62, ⟨478, 18, (29 : ℚ) / 31⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (11 : ℚ) / 233, (26 : ℚ) / 413], (28247 : ℚ) / 118, ⟨478, 18, (45 : ℚ) / 59⟩⟩,
  ⟨4, 8, 567, (6388200 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (9 : ℚ) / 292, (3 : ℚ) / 73, (4 : ℚ) / 73], (16237 : ℚ) / 68, ⟨477, 18, (19 : ℚ) / 34⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (11 : ℚ) / 525, (29 : ℚ) / 1038, (58 : ℚ) / 1557, (12 : ℚ) / 229], (14057 : ℚ) / 59, ⟨476, 18, (30 : ℚ) / 59⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (25 : ℚ) / 1724, (25 : ℚ) / 1293, (19 : ℚ) / 737, (76 : ℚ) / 2211, (12 : ℚ) / 229], (28907 : ℚ) / 122, ⟨473, 18, (54 : ℚ) / 61⟩⟩,
  ⟨4, 8, 1089, (12269400 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251, (11 : ℚ) / 323, (12 : ℚ) / 229], (86725 : ℚ) / 368, ⟨471, 18, (61 : ℚ) / 184⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (4 : ℚ) / 543, (5 : ℚ) / 509, (20 : ℚ) / 1527, (23 : ℚ) / 1317, (9 : ℚ) / 380, (11 : ℚ) / 323, (12 : ℚ) / 229], (7278 : ℚ) / 31, ⟨469, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 7, 1875, (31687500 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380], (22061 : ℚ) / 92, ⟨479, 18, (27 : ℚ) / 46⟩⟩,
  ⟨5, 7, 2208, (37315200 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380], (35165 : ℚ) / 146, ⟨481, 18, (52 : ℚ) / 73⟩⟩,
  ⟨5, 7, 4375, (73937500 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (16 : ℚ) / 277], (38321 : ℚ) / 160, ⟨479, 18, (1 : ℚ) / 80⟩⟩,
  ⟨5, 7, 6125, (103512500 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 157, (11 : ℚ) / 259], (39747 : ℚ) / 166, ⟨478, 18, (73 : ℚ) / 83⟩⟩,
  ⟨5, 7, 6561, (110880900 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (11 : ℚ) / 525, (29 : ℚ) / 1038, (58 : ℚ) / 1557], (14034 : ℚ) / 59, ⟨475, 18, (43 : ℚ) / 59⟩⟩,
  ⟨5, 7, 8019, (135521100 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (25 : ℚ) / 1724, (25 : ℚ) / 1293, (19 : ℚ) / 737, (76 : ℚ) / 2211], (31225 : ℚ) / 132, ⟨473, 18, (7 : ℚ) / 66⟩⟩,
  ⟨5, 7, 11979, (202445100 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251, (11 : ℚ) / 323], (7334 : ℚ) / 31, ⟨473, 18, (5 : ℚ) / 31⟩⟩,
  ⟨5, 7, 14157, (239253300 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (4 : ℚ) / 543, (5 : ℚ) / 509, (20 : ℚ) / 1527, (23 : ℚ) / 1317, (9 : ℚ) / 380, (11 : ℚ) / 323], (34127 : ℚ) / 144, ⟨473, 18, (71 : ℚ) / 72⟩⟩,
  ⟨6, 6, 21875, (369687500 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302], (22595 : ℚ) / 96, ⟨470, 18, (35 : ℚ) / 48⟩⟩,
  ⟨6, 6, 30625, (517562500 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302], (32307 : ℚ) / 136, ⟨475, 18, (7 : ℚ) / 68⟩⟩,
  ⟨6, 6, 77175, (1304257500 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (13 : ℚ) / 323], (74189 : ℚ) / 312, ⟨475, 18, (89 : ℚ) / 156⟩⟩,
  ⟨6, 6, 77175, (1304257500 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (11 : ℚ) / 493, (18 : ℚ) / 605], (22619 : ℚ) / 96, ⟨471, 18, (11 : ℚ) / 48⟩⟩,
  ⟨6, 6, 101871, (1721619900 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (8 : ℚ) / 549, (13 : ℚ) / 669, (32 : ℚ) / 1235], (161211 : ℚ) / 686, ⟨470, 18, (1 : ℚ) / 343⟩⟩,
  ⟨6, 6, 131769, (2226896100 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251], (12643 : ℚ) / 54, ⟨468, 18, (7 : ℚ) / 27⟩⟩,
  ⟨6, 6, 155727, (2631786300 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (4 : ℚ) / 543, (5 : ℚ) / 509, (20 : ℚ) / 1527, (23 : ℚ) / 1317, (9 : ℚ) / 380], (13838 : ℚ) / 59, ⟨469, 18, (5 : ℚ) / 59⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254], (31111 : ℚ) / 138, ⟨450, 18, (61 : ℚ) / 69⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254], (39251 : ℚ) / 168, ⟨467, 18, (23 : ℚ) / 84⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (4 : ℚ) / 141], (40475 : ℚ) / 178, ⟨454, 18, (69 : ℚ) / 89⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (7 : ℚ) / 451, (13 : ℚ) / 628], (16001 : ℚ) / 69, ⟨463, 18, (55 : ℚ) / 69⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111], (45775 : ℚ) / 198, ⟨462, 18, (37 : ℚ) / 99⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (4 : ℚ) / 543, (5 : ℚ) / 509, (20 : ℚ) / 1527, (23 : ℚ) / 1317], (6686 : ℚ) / 29, ⟨461, 18, (3 : ℚ) / 29⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358], (10746 : ℚ) / 49, ⟨438, 18, (30 : ℚ) / 49⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358], (12562 : ℚ) / 57, ⟨440, 18, (44 : ℚ) / 57⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (3 : ℚ) / 607, (4 : ℚ) / 607, (8 : ℚ) / 407], (19813 : ℚ) / 89, ⟨445, 18, (21 : ℚ) / 89⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 822, (12 : ℚ) / 1115, (16 : ℚ) / 1115], (20483 : ℚ) / 92, ⟨445, 18, (13 : ℚ) / 46⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 659, (6 : ℚ) / 593, (8 : ℚ) / 593], (30817 : ℚ) / 138, ⟨446, 18, (43 : ℚ) / 69⟩⟩
]

theorem cells_13_BG_baseLcm_i16_ok_p1 :
    (cells_13_BG_baseLcm_i16.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i16_ok_p2 :
    (cells_13_BG_baseLcm_i16.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i16_ok :
    cells_13_BG_baseLcm_i16.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i16 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i16_ok_p1 cells_13_BG_baseLcm_i16_ok_p2

def cells_13_BG_baseLcm_i17 : List CellRow := [
  ⟨3, 9, 57, (963300 : ℚ) / 24293, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (17 : ℚ) / 234, (25 : ℚ) / 258], (27885 : ℚ) / 116, ⟨480, 18, (45 : ℚ) / 58⟩⟩,
  ⟨3, 9, 63, (1064700 : ℚ) / 24293, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (21 : ℚ) / 457, (19 : ℚ) / 310, (4 : ℚ) / 47], (32427 : ℚ) / 136, ⟨476, 18, (59 : ℚ) / 68⟩⟩,
  ⟨3, 9, 81, (1368900 : ℚ) / 24293, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (11 : ℚ) / 367, (44 : ℚ) / 1101, (17 : ℚ) / 319, (4 : ℚ) / 47], (91791 : ℚ) / 386, ⟨475, 18, (116 : ℚ) / 193⟩⟩,
  ⟨3, 9, 81, (1368900 : ℚ) / 24293, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199, (19 : ℚ) / 371, (4 : ℚ) / 47], (129479 : ℚ) / 550, ⟨470, 18, (229 : ℚ) / 275⟩⟩,
  ⟨3, 9, 81, (1368900 : ℚ) / 24293, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (91769 : ℚ) / 394, ⟨465, 18, (164 : ℚ) / 197⟩⟩,
  ⟨3, 9, 81, (1368900 : ℚ) / 24293, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (44725 : ℚ) / 194, ⟨461, 18, (8 : ℚ) / 97⟩⟩,
  ⟨3, 9, 81, (1368900 : ℚ) / 24293, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929, (1923769 : ℚ) / 8037225], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371, (4 : ℚ) / 47], (37259 : ℚ) / 162, ⟨459, 18, (80 : ℚ) / 81⟩⟩,
  ⟨4, 8, 55, (286000 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (9 : ℚ) / 271], (10321 : ℚ) / 44, ⟨469, 18, (3 : ℚ) / 22⟩⟩,
  ⟨4, 8, 308, (1601600 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570, (13 : ℚ) / 154], (20135 : ℚ) / 84, ⟨479, 18, (17 : ℚ) / 42⟩⟩,
  ⟨4, 8, 441, (2293200 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (21 : ℚ) / 457, (19 : ℚ) / 310], (60849 : ℚ) / 254, ⟨479, 18, (16 : ℚ) / 127⟩⟩,
  ⟨4, 8, 567, (2948400 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (11 : ℚ) / 367, (44 : ℚ) / 1101, (17 : ℚ) / 319], (16964 : ℚ) / 71, ⟨477, 18, (61 : ℚ) / 71⟩⟩,
  ⟨4, 8, 729, (3790800 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199, (19 : ℚ) / 371], (15958 : ℚ) / 67, ⟨476, 18, (24 : ℚ) / 67⟩⟩,
  ⟨4, 8, 891, (4633200 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271, (19 : ℚ) / 371], (14219 : ℚ) / 60, ⟨473, 18, (29 : ℚ) / 30⟩⟩,
  ⟨4, 8, 1089, (5662800 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271, (19 : ℚ) / 371], (29725 : ℚ) / 126, ⟨471, 18, (52 : ℚ) / 63⟩⟩,
  ⟨4, 8, 1053, (5475600 : ℚ) / 3743, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289, (431649 : ℚ) / 2798929], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570, (9 : ℚ) / 271, (19 : ℚ) / 371], (17636 : ℚ) / 75, ⟨470, 18, (22 : ℚ) / 75⟩⟩,
  ⟨5, 7, 1875, (25350000 : ℚ) / 4873, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570], (7436 : ℚ) / 31, ⟨479, 18, (23 : ℚ) / 31⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 4873, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (13 : ℚ) / 570], (39995 : ℚ) / 166, ⟨481, 18, (72 : ℚ) / 83⟩⟩,
  ⟨5, 7, 4375, (59150000 : ℚ) / 4873, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938, (7 : ℚ) / 125], (18205 : ℚ) / 76, ⟨479, 18, (3 : ℚ) / 38⟩⟩,
  ⟨5, 7, 6125, (82810000 : ℚ) / 4873, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (5 : ℚ) / 162, (10 : ℚ) / 243], (32087 : ℚ) / 134, ⟨478, 18, (61 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 4873, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 347, (28 : ℚ) / 1041, (43 : ℚ) / 1199], (15209 : ℚ) / 64, ⟨475, 18, (9 : ℚ) / 32⟩⟩,
  ⟨5, 7, 8019, (9856080 : ℚ) / 443, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161, (9 : ℚ) / 271], (55801 : ℚ) / 236, ⟨472, 18, (105 : ℚ) / 118⟩⟩,
  ⟨5, 7, 11979, (14723280 : ℚ) / 443, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347, (9 : ℚ) / 271], (6627 : ℚ) / 28, ⟨473, 18, (5 : ℚ) / 14⟩⟩,
  ⟨5, 7, 14157, (17400240 : ℚ) / 443, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409, (24025 : ℚ) / 233289], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570, (9 : ℚ) / 271], (25145 : ℚ) / 106, ⟨474, 18, (23 : ℚ) / 53⟩⟩,
  ⟨6, 6, 21875, (295750000 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938], (8251 : ℚ) / 35, ⟨471, 18, (17 : ℚ) / 35⟩⟩,
  ⟨6, 6, 30625, (414050000 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (15 : ℚ) / 938], (23793 : ℚ) / 100, ⟨475, 18, (43 : ℚ) / 50⟩⟩,
  ⟨6, 6, 77175, (1043406000 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987, (9 : ℚ) / 232], (14767 : ℚ) / 62, ⟨476, 18, (11 : ℚ) / 31⟩⟩,
  ⟨6, 6, 77175, (1043406000 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (14 : ℚ) / 657, (51 : ℚ) / 1795], (10375 : ℚ) / 44, ⟨471, 18, (13 : ℚ) / 22⟩⟩,
  ⟨6, 6, 101871, (1377295920 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (9 : ℚ) / 644, (3 : ℚ) / 161, (4 : ℚ) / 161], (34591 : ℚ) / 147, ⟨470, 18, (92 : ℚ) / 147⟩⟩,
  ⟨6, 6, 131769, (1781516880 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (1 : ℚ) / 103, (4 : ℚ) / 309, (16 : ℚ) / 927, (31 : ℚ) / 1347], (40353 : ℚ) / 172, ⟨469, 18, (19 : ℚ) / 86⟩⟩,
  ⟨6, 6, 155727, (2105429040 : ℚ) / 2447, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129, (1352569 : ℚ) / 19386409], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651, (13 : ℚ) / 570], (11052 : ℚ) / 47, ⟨470, 18, (14 : ℚ) / 47⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987], (28947 : ℚ) / 128, ⟨452, 18, (19 : ℚ) / 64⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (5 : ℚ) / 1073, (12 : ℚ) / 1931, (16 : ℚ) / 1931, (33 : ℚ) / 2987], (23903 : ℚ) / 102, ⟨468, 18, (35 : ℚ) / 51⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (6 : ℚ) / 223], (15495 : ℚ) / 68, ⟨455, 18, (25 : ℚ) / 34⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (3 : ℚ) / 202, (2 : ℚ) / 101], (21857 : ℚ) / 94, ⟨465, 18, (2 : ℚ) / 47⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807], (9279 : ℚ) / 40, ⟨463, 18, (19 : ℚ) / 20⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641, (18225 : ℚ) / 388129], [(2 : ℚ) / 2673, (3 : ℚ) / 421, (4 : ℚ) / 421, (11 : ℚ) / 868, (11 : ℚ) / 651], (3472 : ℚ) / 15, ⟨462, 18, (14 : ℚ) / 15⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (30283 : ℚ) / 138, ⟨438, 18, (61 : ℚ) / 69⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (29991 : ℚ) / 136, ⟨441, 18, (3 : ℚ) / 68⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (7 : ℚ) / 375], (189551 : ℚ) / 850, ⟨446, 18, (1 : ℚ) / 425⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (4 : ℚ) / 657, (4 : ℚ) / 387, (16 : ℚ) / 1161], (27009 : ℚ) / 121, ⟨446, 18, (52 : ℚ) / 121⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (978121 : ℚ) / 31595641], [(2 : ℚ) / 2673, (7 : ℚ) / 953, (10 : ℚ) / 1021, (7 : ℚ) / 536], (143359 : ℚ) / 640, ⟨447, 18, (319 : ℚ) / 320⟩⟩
]

theorem cells_13_BG_baseLcm_i17_ok_p1 :
    (cells_13_BG_baseLcm_i17.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i17_ok_p2 :
    (cells_13_BG_baseLcm_i17.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i17_ok :
    cells_13_BG_baseLcm_i17.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i17 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i17_ok_p1 cells_13_BG_baseLcm_i17_ok_p2

def cells_13_BG_baseLcm_i18 : List CellRow := [
  ⟨3, 9, 57, (96330 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 160, (11 : ℚ) / 120], (32541 : ℚ) / 136, ⟨478, 18, (37 : ℚ) / 68⟩⟩,
  ⟨3, 9, 63, (106470 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (11 : ℚ) / 255, (13 : ℚ) / 226, (17 : ℚ) / 210], (6881 : ℚ) / 29, ⟨474, 18, (16 : ℚ) / 29⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (13 : ℚ) / 462, (17 : ℚ) / 453, (58 : ℚ) / 1159, (17 : ℚ) / 210], (32185 : ℚ) / 136, ⟨473, 18, (21 : ℚ) / 68⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207, (7 : ℚ) / 145, (17 : ℚ) / 210], (19225 : ℚ) / 82, ⟨468, 18, (37 : ℚ) / 41⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986, (7 : ℚ) / 145, (17 : ℚ) / 210], (21825 : ℚ) / 94, ⟨464, 18, (17 : ℚ) / 47⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312, (11 : ℚ) / 353, (7 : ℚ) / 145, (17 : ℚ) / 210], (1154 : ℚ) / 5, ⟨461, 18, (3 : ℚ) / 5⟩⟩,
  ⟨3, 9, 81, (136890 : ℚ) / 3749, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281, (38809 : ℚ) / 170569], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353, (7 : ℚ) / 145, (17 : ℚ) / 210], (11017 : ℚ) / 48, ⟨459, 18, (1 : ℚ) / 24⟩⟩,
  ⟨4, 8, 55, (929500 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (17486 : ℚ) / 75, ⟨466, 18, (22 : ℚ) / 75⟩⟩,
  ⟨4, 8, 308, (5205200 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (17 : ℚ) / 214], (10007 : ℚ) / 42, ⟨476, 18, (11 : ℚ) / 21⟩⟩,
  ⟨4, 8, 441, (7452900 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (11 : ℚ) / 255, (13 : ℚ) / 226], (32855 : ℚ) / 138, ⟨476, 18, (11 : ℚ) / 69⟩⟩,
  ⟨4, 8, 567, (9582300 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (13 : ℚ) / 462, (17 : ℚ) / 453, (58 : ℚ) / 1159], (5699 : ℚ) / 24, ⟨474, 18, (11 : ℚ) / 12⟩⟩,
  ⟨4, 8, 729, (12320100 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207, (7 : ℚ) / 145], (70119 : ℚ) / 296, ⟨473, 18, (115 : ℚ) / 148⟩⟩,
  ⟨4, 8, 891, (15057900 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986, (7 : ℚ) / 145], (27367 : ℚ) / 116, ⟨471, 18, (49 : ℚ) / 58⟩⟩,
  ⟨4, 8, 1089, (18404100 : ℚ) / 18773, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312, (11 : ℚ) / 353, (7 : ℚ) / 145], (3066 : ℚ) / 13, ⟨471, 18, (9 : ℚ) / 13⟩⟩,
  ⟨4, 8, 1053, (17795700 : ℚ) / 18773, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353, (7 : ℚ) / 145], (15467 : ℚ) / 66, ⟨468, 18, (23 : ℚ) / 33⟩⟩,
  ⟨5, 7, 1875, (21125000 : ℚ) / 6267, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (26898 : ℚ) / 113, ⟨476, 18, (8 : ℚ) / 113⟩⟩,
  ⟨5, 7, 2208, (24876800 : ℚ) / 6267, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (12194 : ℚ) / 51, ⟨478, 18, (10 : ℚ) / 51⟩⟩,
  ⟨5, 7, 4375, (147875000 : ℚ) / 18801, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (11 : ℚ) / 210], (132143 : ℚ) / 556, ⟨475, 18, (93 : ℚ) / 278⟩⟩,
  ⟨5, 7, 6125, (207025000 : ℚ) / 18801, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 173, (19 : ℚ) / 493], (26137 : ℚ) / 110, ⟨475, 18, (12 : ℚ) / 55⟩⟩,
  ⟨5, 7, 6561, (24640200 : ℚ) / 2089, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207], (20765 : ℚ) / 88, ⟨471, 18, (41 : ℚ) / 44⟩⟩,
  ⟨5, 7, 8019, (30115800 : ℚ) / 2089, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (5 : ℚ) / 377, (11 : ℚ) / 622, (22 : ℚ) / 933, (31 : ℚ) / 986], (235 : ℚ), ⟨469, 18, (1 : ℚ)⟩⟩,
  ⟨5, 7, 11979, (44987800 : ℚ) / 2089, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312, (11 : ℚ) / 353], (32127 : ℚ) / 136, ⟨472, 18, (31 : ℚ) / 68⟩⟩,
  ⟨5, 7, 14157, (53167400 : ℚ) / 2089, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667, (11 : ℚ) / 353], (33989 : ℚ) / 144, ⟨472, 18, (5 : ℚ) / 72⟩⟩,
  ⟨6, 6, 21875, (1478750000 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (81709 : ℚ) / 350, ⟨466, 18, (159 : ℚ) / 175⟩⟩,
  ⟨6, 6, 30625, (2070250000 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (12489 : ℚ) / 53, ⟨471, 18, (15 : ℚ) / 53⟩⟩,
  ⟨6, 6, 77175, (5217030000 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 193], (3539 : ℚ) / 15, ⟨471, 18, (13 : ℚ) / 15⟩⟩,
  ⟨6, 6, 77175, (5217030000 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (5 : ℚ) / 248, (5 : ℚ) / 186], (28513 : ℚ) / 122, ⟨467, 18, (26 : ℚ) / 61⟩⟩,
  ⟨6, 6, 101871, (6886479600 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (31981 : ℚ) / 137, ⟨466, 18, (120 : ℚ) / 137⟩⟩,
  ⟨6, 6, 131769, (8907584400 : ℚ) / 18829, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (3 : ℚ) / 317, (4 : ℚ) / 317, (7 : ℚ) / 416, (7 : ℚ) / 312], (24779 : ℚ) / 106, ⟨467, 18, (28 : ℚ) / 53⟩⟩,
  ⟨6, 6, 155727, (10527145200 : ℚ) / 18829, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (3 : ℚ) / 436, (1 : ℚ) / 109, (4 : ℚ) / 327, (16 : ℚ) / 981, (58 : ℚ) / 2667], (62597 : ℚ) / 268, ⟨467, 18, (19 : ℚ) / 134⟩⟩,
  ⟨7, 5, 214375, (3622937500 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (10148 : ℚ) / 45, ⟨451, 18, (1 : ℚ) / 45⟩⟩,
  ⟨7, 5, 756315, (12781723500 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (3973 : ℚ) / 17, ⟨467, 18, (7 : ℚ) / 17⟩⟩,
  ⟨7, 5, 694575, (11738317500 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719, (11 : ℚ) / 426], (29559 : ℚ) / 130, ⟨454, 18, (49 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2066715, (34927483500 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (2 : ℚ) / 139, (8 : ℚ) / 417], (38541 : ℚ) / 166, ⟨464, 18, (29 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (44906764500 : ℚ) / 2357, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (9 : ℚ) / 922, (6 : ℚ) / 461, (8 : ℚ) / 461], (49058 : ℚ) / 211, ⟨465, 18, (1 : ℚ) / 211⟩⟩,
  ⟨7, 5, 2657205, (44906764500 : ℚ) / 2357, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (3 : ℚ) / 431, (4 : ℚ) / 431, (5 : ℚ) / 404, (5 : ℚ) / 303], (6477 : ℚ) / 28, ⟨462, 18, (9 : ℚ) / 14⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (30283 : ℚ) / 138, ⟨438, 18, (61 : ℚ) / 69⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (29991 : ℚ) / 136, ⟨441, 18, (3 : ℚ) / 68⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 809, (3 : ℚ) / 455, (36 : ℚ) / 1943], (18067 : ℚ) / 81, ⟨446, 18, (8 : ℚ) / 81⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (385641 : ℚ) / 67190809, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1002, (12 : ℚ) / 1117, (5 : ℚ) / 349], (50177 : ℚ) / 224, ⟨448, 18, (1 : ℚ) / 112⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846], (10532 : ℚ) / 47, ⟨448, 18, (8 : ℚ) / 47⟩⟩
]

theorem cells_13_BG_baseLcm_i18_ok_p1 :
    (cells_13_BG_baseLcm_i18.take 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i18_ok_p2 :
    (cells_13_BG_baseLcm_i18.drop 20).all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  decide +kernel

theorem cells_13_BG_baseLcm_i18_ok :
    cells_13_BG_baseLcm_i18.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 20 cells_13_BG_baseLcm_i18 (checkCellRow 13 B_scen_13_BG_baseLcm) cells_13_BG_baseLcm_i18_ok_p1 cells_13_BG_baseLcm_i18_ok_p2

def tables_13_BG_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (21 : ℚ) / 16, cells_13_BG_baseLcm_i0⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_13_BG_baseLcm_i1⟩,
  ⟨(11 : ℚ) / 8, (23 : ℚ) / 16, cells_13_BG_baseLcm_i2⟩,
  ⟨(23 : ℚ) / 16, (3 : ℚ) / 2, cells_13_BG_baseLcm_i3⟩,
  ⟨(3 : ℚ) / 2, (25 : ℚ) / 16, cells_13_BG_baseLcm_i4⟩,
  ⟨(25 : ℚ) / 16, (13 : ℚ) / 8, cells_13_BG_baseLcm_i5⟩,
  ⟨(13 : ℚ) / 8, (27 : ℚ) / 16, cells_13_BG_baseLcm_i6⟩,
  ⟨(27 : ℚ) / 16, (7 : ℚ) / 4, cells_13_BG_baseLcm_i7⟩,
  ⟨(7 : ℚ) / 4, (29 : ℚ) / 16, cells_13_BG_baseLcm_i8⟩,
  ⟨(29 : ℚ) / 16, (15 : ℚ) / 8, cells_13_BG_baseLcm_i9⟩,
  ⟨(15 : ℚ) / 8, (31 : ℚ) / 16, cells_13_BG_baseLcm_i10⟩,
  ⟨(31 : ℚ) / 16, (33 : ℚ) / 16, cells_13_BG_baseLcm_i11⟩,
  ⟨(33 : ℚ) / 16, (9 : ℚ) / 4, cells_13_BG_baseLcm_i12⟩,
  ⟨(9 : ℚ) / 4, (39 : ℚ) / 16, cells_13_BG_baseLcm_i13⟩,
  ⟨(39 : ℚ) / 16, (43 : ℚ) / 16, cells_13_BG_baseLcm_i14⟩,
  ⟨(43 : ℚ) / 16, (45 : ℚ) / 16, cells_13_BG_baseLcm_i15⟩,
  ⟨(45 : ℚ) / 16, (49 : ℚ) / 16, cells_13_BG_baseLcm_i16⟩,
  ⟨(49 : ℚ) / 16, (15 : ℚ) / 4, cells_13_BG_baseLcm_i17⟩,
  ⟨(15 : ℚ) / 4, (13 : ℚ) / 2, cells_13_BG_baseLcm_i18⟩
]

theorem tables_13_BG_baseLcm_cover :
    checkWCover 13 (tables_13_BG_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_13_BG_baseLcm_all_ok :
    ∀ t ∈ tables_13_BG_baseLcm, t.rows.all (checkCellRow 13 B_scen_13_BG_baseLcm) = true := by
  intro t ht
  simp only [tables_13_BG_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_13_BG_baseLcm_i0_ok
  · exact cells_13_BG_baseLcm_i1_ok
  · exact cells_13_BG_baseLcm_i2_ok
  · exact cells_13_BG_baseLcm_i3_ok
  · exact cells_13_BG_baseLcm_i4_ok
  · exact cells_13_BG_baseLcm_i5_ok
  · exact cells_13_BG_baseLcm_i6_ok
  · exact cells_13_BG_baseLcm_i7_ok
  · exact cells_13_BG_baseLcm_i8_ok
  · exact cells_13_BG_baseLcm_i9_ok
  · exact cells_13_BG_baseLcm_i10_ok
  · exact cells_13_BG_baseLcm_i11_ok
  · exact cells_13_BG_baseLcm_i12_ok
  · exact cells_13_BG_baseLcm_i13_ok
  · exact cells_13_BG_baseLcm_i14_ok
  · exact cells_13_BG_baseLcm_i15_ok
  · exact cells_13_BG_baseLcm_i16_ok
  · exact cells_13_BG_baseLcm_i17_ok
  · exact cells_13_BG_baseLcm_i18_ok

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `BG/baseLcm/p_gt_14`
    (`D = 360360`, `B_scen = 240.9537`, `B_target = 240.9583`,
    `49` primes in `[17..263]`). -/
    theorem lonelyRunnerPosInt_W_13_BG_baseLcm_p_gt_14 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
(hD : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_13_BG_baseLcm_p_gt_14.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_13_BG_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_13 : ℝ) →
          (∀ q ∈ primes_13_BG_baseLcm_p_gt_14.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_13_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_13 tables_13_BG_baseLcm
        StagedCellsLow.B_allok_13 B_target_13_BG_baseLcm B_scen_13_BG_baseLcm 360360 B_target_13_BG_baseLcm primes_13_BG_baseLcm_p_gt_14
        241 1 4 100 modulus_13_BG_baseLcm_p_gt_14 primes_13_BG_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_BG_baseLcm
        StagedCellsLow.allokCells_ok_13 tables_13_BG_baseLcm_cover tables_13_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `BG/baseLcm/B191`
    (`D = 360360`, `B_scen = 240.9537`, `B_target = 240.9583`,
    `41` primes in `[191..431]`). -/
    theorem lonelyRunnerPosInt_W_13_BG_baseLcm_B191 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
(hD : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_13_BG_baseLcm_B191.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_13_BG_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_13 : ℝ) →
          (∀ q ∈ primes_13_BG_baseLcm_B191.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_13_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_13 tables_13_BG_baseLcm
        StagedCellsLow.B_allok_13 B_target_13_BG_baseLcm B_scen_13_BG_baseLcm 360360 B_target_13_BG_baseLcm primes_13_BG_baseLcm_B191
        241 1 4 100 modulus_13_BG_baseLcm_B191 primes_13_BG_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_BG_baseLcm
        StagedCellsLow.allokCells_ok_13 tables_13_BG_baseLcm_cover tables_13_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_BG_baseLcm

/-! ### `n = 14` (`k = 15`) Track `BG` / `baseLcm` (`D = 360360`, `B_scen = 294.1176`, `B_target = 294.1236`, `9` intervals) -/

section Track_14_BG_baseLcm

def B_scen_14_BG_baseLcm : ℚ := (5000 : ℚ) / 17
def B_target_14_BG_baseLcm : ℚ := (735309 : ℚ) / 2500
theorem B_scen_le_target_14_BG_baseLcm : B_scen_14_BG_baseLcm ≤ B_target_14_BG_baseLcm := by decide +kernel

/-- `BG/baseLcm` prime list `p_gt_15` (`59` primes, `[17..313]`). -/
def primes_14_BG_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313
]
def NQ_14_BG_baseLcm_p_gt_15 : ℕ := 2033863785079360509466498281351909928416788008266346036918597954539152999456551564008751220939279508042696680357407917034007
def modulus_14_BG_baseLcm_p_gt_15 : ℕ := 732923153591198353191347320667974261804273726658860457863985958897729174884162921606193589977678763518266175733595516982374762520

theorem primes_14_BG_baseLcm_p_gt_15_prod_eq : (primes_14_BG_baseLcm_p_gt_15.prod : ℕ) = NQ_14_BG_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_BG_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_BG_baseLcm primes_14_BG_baseLcm_p_gt_15 295 1 87 100 modulus_14_BG_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_BG_baseLcm_p_gt_15 :
    (B_target_14_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_BG_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_BG_baseLcm primes_14_BG_baseLcm_p_gt_15 295 1 87 100 modulus_14_BG_baseLcm_p_gt_15
    primes_14_BG_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `BG/baseLcm` prime list `B211` (`49` primes, `[211..499]`). -/
def primes_14_BG_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499
]
def NQ_14_BG_baseLcm_B211 : ℕ := 16006124734833987812847898611219010509505243630710716917888649760122127893181413598427915663451817162356659929017218771548569
def modulus_14_BG_baseLcm_B211 : ℕ := 5767967109444775848237868743538882627205309594762913948530353827557610007586854204329483688481496832626845972020644956515242324840

theorem primes_14_BG_baseLcm_B211_prod_eq : (primes_14_BG_baseLcm_B211.prod : ℕ) = NQ_14_BG_baseLcm_B211 := by decide +kernel

theorem primes_14_BG_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_BG_baseLcm primes_14_BG_baseLcm_B211 295 1 87 100 modulus_14_BG_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_BG_baseLcm_B211 :
    (B_target_14_BG_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_BG_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_BG_baseLcm primes_14_BG_baseLcm_B211 295 1 87 100 modulus_14_BG_baseLcm_B211
    primes_14_BG_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_BG_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225, (145924 : ℚ) / 540225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589, (3 : ℚ) / 59, (4 : ℚ) / 59, (15 : ℚ) / 163], (26746 : ℚ) / 91, ⟨587, 18, (75 : ℚ) / 91⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225, (145924 : ℚ) / 540225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (14 : ℚ) / 419, (56 : ℚ) / 1257, (115 : ℚ) / 1936, (15 : ℚ) / 163], (16043 : ℚ) / 55, ⟨583, 18, (21 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225, (145924 : ℚ) / 540225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316, (14 : ℚ) / 251, (15 : ℚ) / 163], (36479 : ℚ) / 126, ⟨579, 18, (2 : ℚ) / 63⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225, (145924 : ℚ) / 540225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (10 : ℚ) / 617, (11 : ℚ) / 509, (10 : ℚ) / 347, (40 : ℚ) / 1041, (14 : ℚ) / 251, (15 : ℚ) / 163], (38527 : ℚ) / 134, ⟨575, 18, (2 : ℚ) / 67⟩⟩,
  ⟨4, 9, 99, (70560 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589, (11 : ℚ) / 426, (22 : ℚ) / 237], (11191 : ℚ) / 39, ⟨573, 18, (35 : ℚ) / 39⟩⟩,
  ⟨4, 9, 315, (2469600 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589, (3 : ℚ) / 59, (4 : ℚ) / 59], (40951 : ℚ) / 140, ⟨585, 18, (1 : ℚ) / 70⟩⟩,
  ⟨4, 9, 366, (2869440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (14 : ℚ) / 419, (56 : ℚ) / 1257, (115 : ℚ) / 1936], (32047 : ℚ) / 110, ⟨582, 18, (37 : ℚ) / 55⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316, (14 : ℚ) / 251], (19543 : ℚ) / 67, ⟨583, 18, (25 : ℚ) / 67⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (10 : ℚ) / 617, (11 : ℚ) / 509, (10 : ℚ) / 347, (40 : ℚ) / 1041, (14 : ℚ) / 251], (24299 : ℚ) / 84, ⟨578, 18, (23 : ℚ) / 42⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (5 : ℚ) / 1222, (7 : ℚ) / 1283, (5 : ℚ) / 432, (5 : ℚ) / 324, (5 : ℚ) / 243, (9 : ℚ) / 328, (49 : ℚ) / 1322, (14 : ℚ) / 251], (40751 : ℚ) / 142, ⟨573, 18, (68 : ℚ) / 71⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (12 : ℚ) / 1453, (5 : ℚ) / 454, (10 : ℚ) / 681, (14 : ℚ) / 715, (10 : ℚ) / 383, (49 : ℚ) / 1322, (14 : ℚ) / 251], (31389 : ℚ) / 110, ⟨570, 18, (39 : ℚ) / 55⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025, (8514724 : ℚ) / 47817225], [(1 : ℚ) / 1590, (6 : ℚ) / 985, (8 : ℚ) / 985, (3 : ℚ) / 277, (4 : ℚ) / 277, (13 : ℚ) / 675, (11 : ℚ) / 426, (49 : ℚ) / 1322, (14 : ℚ) / 251], (43797 : ℚ) / 154, ⟨568, 18, (61 : ℚ) / 77⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589, (11 : ℚ) / 426], (55601 : ℚ) / 190, ⟨585, 18, (26 : ℚ) / 95⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589, (11 : ℚ) / 426], (26775 : ℚ) / 92, ⟨582, 18, (3 : ℚ) / 46⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589, (10 : ℚ) / 159], (47743 : ℚ) / 164, ⟨582, 18, (19 : ℚ) / 82⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (13 : ℚ) / 372, (11 : ℚ) / 236], (49501 : ℚ) / 170, ⟨582, 18, (31 : ℚ) / 85⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316], (7259 : ℚ) / 25, ⟨580, 18, (18 : ℚ) / 25⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (10 : ℚ) / 617, (11 : ℚ) / 509, (10 : ℚ) / 347, (40 : ℚ) / 1041], (58753 : ℚ) / 204, ⟨576, 18, (1 : ℚ) / 102⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (5 : ℚ) / 1222, (7 : ℚ) / 1283, (5 : ℚ) / 432, (5 : ℚ) / 324, (5 : ℚ) / 243, (9 : ℚ) / 328, (49 : ℚ) / 1322], (46285 : ℚ) / 162, ⟨571, 18, (34 : ℚ) / 81⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (12 : ℚ) / 1453, (5 : ℚ) / 454, (10 : ℚ) / 681, (14 : ℚ) / 715, (10 : ℚ) / 383, (49 : ℚ) / 1322], (40849 : ℚ) / 144, ⟨567, 18, (25 : ℚ) / 72⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225, (77284 : ℚ) / 632025], [(1 : ℚ) / 1590, (6 : ℚ) / 985, (8 : ℚ) / 985, (3 : ℚ) / 277, (4 : ℚ) / 277, (13 : ℚ) / 675, (11 : ℚ) / 426, (49 : ℚ) / 1322], (34350 : ℚ) / 121, ⟨567, 18, (93 : ℚ) / 121⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589], (20023 : ℚ) / 70, ⟨572, 18, (3 : ℚ) / 35⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (11 : ℚ) / 589], (12923 : ℚ) / 45, ⟨574, 18, (16 : ℚ) / 45⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221, (15 : ℚ) / 337], (3762 : ℚ) / 13, ⟨578, 18, (10 : ℚ) / 13⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (6 : ℚ) / 241, (8 : ℚ) / 241], (14903 : ℚ) / 52, ⟨573, 18, (5 : ℚ) / 26⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (9 : ℚ) / 544, (3 : ℚ) / 136, (1 : ℚ) / 34], (28181 : ℚ) / 99, ⟨569, 18, (31 : ℚ) / 99⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (5 : ℚ) / 1222, (7 : ℚ) / 1283, (5 : ℚ) / 432, (5 : ℚ) / 324, (5 : ℚ) / 243, (9 : ℚ) / 328], (17521 : ℚ) / 62, ⟨565, 18, (6 : ℚ) / 31⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (12 : ℚ) / 1453, (5 : ℚ) / 454, (10 : ℚ) / 681, (14 : ℚ) / 715, (10 : ℚ) / 383], (20731 : ℚ) / 74, ⟨560, 18, (11 : ℚ) / 37⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225, (1737124 : ℚ) / 20385225], [(1 : ℚ) / 1590, (6 : ℚ) / 985, (8 : ℚ) / 985, (3 : ℚ) / 277, (4 : ℚ) / 277, (13 : ℚ) / 675, (11 : ℚ) / 426], (23288 : ℚ) / 83, ⟨561, 18, (13 : ℚ) / 83⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221], (45619 : ℚ) / 166, ⟨549, 18, (52 : ℚ) / 83⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (3 : ℚ) / 221], (26207 : ℚ) / 92, ⟨569, 18, (33 : ℚ) / 46⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403, (1 : ℚ) / 31], (15023 : ℚ) / 54, ⟨556, 18, (11 : ℚ) / 27⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (13 : ℚ) / 719, (25 : ℚ) / 1037], (27141 : ℚ) / 97, ⟨559, 18, (59 : ℚ) / 97⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (5 : ℚ) / 1222, (7 : ℚ) / 1283, (7 : ℚ) / 585, (3 : ℚ) / 188, (1 : ℚ) / 47], (39995 : ℚ) / 144, ⟨555, 18, (35 : ℚ) / 72⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 602, (7 : ℚ) / 632, (7 : ℚ) / 474, (14 : ℚ) / 711], (38011 : ℚ) / 138, ⟨550, 18, (61 : ℚ) / 69⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225, (6160324 : ℚ) / 103734225], [(1 : ℚ) / 1590, (6 : ℚ) / 985, (8 : ℚ) / 985, (3 : ℚ) / 277, (4 : ℚ) / 277, (13 : ℚ) / 675], (11833 : ℚ) / 43, ⟨550, 18, (16 : ℚ) / 43⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403], (13517 : ℚ) / 50, ⟨540, 18, (17 : ℚ) / 25⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (4 : ℚ) / 403], (83623 : ℚ) / 308, ⟨543, 18, (1 : ℚ) / 154⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (334084 : ℚ) / 8208225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698, (9 : ℚ) / 383], (15985 : ℚ) / 59, ⟨541, 18, (51 : ℚ) / 59⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225], [(1 : ℚ) / 1590, (5 : ℚ) / 1222, (7 : ℚ) / 1283, (9 : ℚ) / 688, (3 : ℚ) / 172], (21165 : ℚ) / 77, ⟨549, 18, (57 : ℚ) / 77⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (16 : ℚ) / 1871, (37 : ℚ) / 3245, (85 : ℚ) / 5591], (36497 : ℚ) / 134, ⟨544, 18, (49 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225, (334084 : ℚ) / 8208225], [(1 : ℚ) / 1590, (4 : ℚ) / 647, (16 : ℚ) / 1941, (56 : ℚ) / 5095, (224 : ℚ) / 15285], (4616 : ℚ) / 17, ⟨543, 18, (1 : ℚ) / 17⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698], (5389 : ℚ) / 21, ⟨513, 18, (5 : ℚ) / 21⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225], [(1 : ℚ) / 1590, (4 : ℚ) / 993, (6 : ℚ) / 1117, (5 : ℚ) / 698], (35643 : ℚ) / 136, ⟨524, 18, (11 : ℚ) / 68⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2735716 : ℚ) / 268796025, (4502884 : ℚ) / 166023225], [(1 : ℚ) / 1590, (5 : ℚ) / 1222, (7 : ℚ) / 1283, (22 : ℚ) / 1299], (128441 : ℚ) / 490, ⟨524, 18, (61 : ℚ) / 245⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 649, (8 : ℚ) / 649], (25671 : ℚ) / 98, ⟨523, 18, (44 : ℚ) / 49⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2735716 : ℚ) / 268796025, (56644 : ℚ) / 3294225, (4502884 : ℚ) / 166023225], [(1 : ℚ) / 1590, (4 : ℚ) / 621, (5 : ℚ) / 582, (10 : ℚ) / 873], (8191 : ℚ) / 31, ⟨528, 18, (14 : ℚ) / 31⟩⟩
]

theorem cells_14_BG_baseLcm_i0_ok_p1 :
    (cells_14_BG_baseLcm_i0.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i0_ok_p2 :
    (cells_14_BG_baseLcm_i0.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i0_ok :
    cells_14_BG_baseLcm_i0.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i0 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i0_ok_p1 cells_14_BG_baseLcm_i0_ok_p2

def cells_14_BG_baseLcm_i1 : List CellRow := [
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225, (64516 : ℚ) / 245025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (13 : ℚ) / 261, (18 : ℚ) / 271, (19 : ℚ) / 213], (51449 : ℚ) / 176, ⟨584, 18, (57 : ℚ) / 88⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225, (64516 : ℚ) / 245025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (9 : ℚ) / 275, (12 : ℚ) / 275, (16 : ℚ) / 275, (19 : ℚ) / 213], (13345 : ℚ) / 46, ⟨580, 18, (5 : ℚ) / 23⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225, (64516 : ℚ) / 245025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (10 : ℚ) / 443, (40 : ℚ) / 1329, (49 : ℚ) / 1221, (14 : ℚ) / 255, (19 : ℚ) / 213], (61035 : ℚ) / 212, ⟨575, 18, (85 : ℚ) / 106⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225, (64516 : ℚ) / 245025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (3 : ℚ) / 190, (2 : ℚ) / 95, (8 : ℚ) / 285, (7 : ℚ) / 187, (14 : ℚ) / 255, (19 : ℚ) / 213], (25155 : ℚ) / 88, ⟨571, 18, (31 : ℚ) / 44⟩⟩,
  ⟨4, 9, 99, (2587200 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (37 : ℚ) / 1481, (23 : ℚ) / 252], (17227 : ℚ) / 60, ⟨574, 18, (7 : ℚ) / 30⟩⟩,
  ⟨4, 9, 315, (8232000 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (13 : ℚ) / 261, (18 : ℚ) / 271], (12875 : ℚ) / 44, ⟨585, 18, (5 : ℚ) / 22⟩⟩,
  ⟨4, 9, 366, (9564800 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (9 : ℚ) / 275, (12 : ℚ) / 275, (16 : ℚ) / 275], (14281 : ℚ) / 49, ⟨582, 18, (44 : ℚ) / 49⟩⟩,
  ⟨4, 9, 525, (13720000 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (10 : ℚ) / 443, (40 : ℚ) / 1329, (49 : ℚ) / 1221, (14 : ℚ) / 255], (53685 : ℚ) / 184, ⟨583, 18, (49 : ℚ) / 92⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (3 : ℚ) / 190, (2 : ℚ) / 95, (8 : ℚ) / 285, (7 : ℚ) / 187, (14 : ℚ) / 255], (38767 : ℚ) / 134, ⟨578, 18, (41 : ℚ) / 67⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (19 : ℚ) / 1692, (9 : ℚ) / 601, (12 : ℚ) / 601, (9 : ℚ) / 338, (33 : ℚ) / 908, (14 : ℚ) / 255], (18657 : ℚ) / 65, ⟨574, 18, (4 : ℚ) / 65⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 874, (11 : ℚ) / 1030, (9 : ℚ) / 632, (3 : ℚ) / 158, (2 : ℚ) / 79, (33 : ℚ) / 908, (14 : ℚ) / 255], (25679 : ℚ) / 90, ⟨570, 18, (29 : ℚ) / 45⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 10727, [(1444 : ℚ) / 2295225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025, (37636 : ℚ) / 216225], [(1 : ℚ) / 1590, (4 : ℚ) / 675, (9 : ℚ) / 1139, (9 : ℚ) / 854, (6 : ℚ) / 427, (8 : ℚ) / 427, (37 : ℚ) / 1481, (33 : ℚ) / 908, (14 : ℚ) / 255], (26741 : ℚ) / 94, ⟨568, 18, (45 : ℚ) / 47⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (37 : ℚ) / 1481], (34109 : ℚ) / 116, ⟨588, 18, (5 : ℚ) / 58⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (37 : ℚ) / 1481], (11990 : ℚ) / 41, ⟨584, 18, (36 : ℚ) / 41⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (10 : ℚ) / 163], (12576 : ℚ) / 43, ⟨584, 18, (40 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (10 : ℚ) / 293, (32 : ℚ) / 703], (54999 : ℚ) / 188, ⟨585, 18, (9 : ℚ) / 94⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (10 : ℚ) / 443, (40 : ℚ) / 1329, (49 : ℚ) / 1221], (25085 : ℚ) / 86, ⟨583, 18, (16 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (3 : ℚ) / 190, (2 : ℚ) / 95, (8 : ℚ) / 285, (7 : ℚ) / 187], (15332 : ℚ) / 53, ⟨578, 18, (30 : ℚ) / 53⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (19 : ℚ) / 1692, (9 : ℚ) / 601, (12 : ℚ) / 601, (9 : ℚ) / 338, (33 : ℚ) / 908], (36163 : ℚ) / 126, ⟨574, 18, (1 : ℚ) / 63⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 874, (11 : ℚ) / 1030, (9 : ℚ) / 632, (3 : ℚ) / 158, (2 : ℚ) / 79, (33 : ℚ) / 908], (22791 : ℚ) / 80, ⟨569, 18, (31 : ℚ) / 40⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (306916 : ℚ) / 2576025], [(1 : ℚ) / 1590, (4 : ℚ) / 675, (9 : ℚ) / 1139, (9 : ℚ) / 854, (6 : ℚ) / 427, (8 : ℚ) / 427, (37 : ℚ) / 1481, (33 : ℚ) / 908], (46775 : ℚ) / 164, ⟨570, 18, (35 : ℚ) / 82⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601], (15797 : ℚ) / 55, ⟨574, 18, (24 : ℚ) / 55⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601], (62861 : ℚ) / 218, ⟨576, 18, (77 : ℚ) / 109⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837, (10 : ℚ) / 231], (21796 : ℚ) / 75, ⟨581, 18, (17 : ℚ) / 75⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (17 : ℚ) / 703, (68 : ℚ) / 2109], (25903 : ℚ) / 90, ⟨575, 18, (28 : ℚ) / 45⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (7 : ℚ) / 436, (7 : ℚ) / 327, (28 : ℚ) / 981], (52593 : ℚ) / 184, ⟨571, 18, (61 : ℚ) / 92⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (19 : ℚ) / 1692, (9 : ℚ) / 601, (12 : ℚ) / 601, (9 : ℚ) / 338], (38591 : ℚ) / 136, ⟨567, 18, (35 : ℚ) / 68⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 874, (11 : ℚ) / 1030, (9 : ℚ) / 632, (3 : ℚ) / 158, (2 : ℚ) / 79], (11249 : ℚ) / 40, ⟨562, 18, (9 : ℚ) / 20⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (4 : ℚ) / 675, (9 : ℚ) / 1139, (9 : ℚ) / 854, (6 : ℚ) / 427, (8 : ℚ) / 427, (37 : ℚ) / 1481], (35503 : ℚ) / 126, ⟨563, 18, (34 : ℚ) / 63⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837], (16275 : ℚ) / 59, ⟨551, 18, (41 : ℚ) / 59⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (11 : ℚ) / 837], (82909 : ℚ) / 290, ⟨571, 18, (114 : ℚ) / 145⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523, (5 : ℚ) / 159], (16193 : ℚ) / 58, ⟨558, 18, (11 : ℚ) / 29⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (9 : ℚ) / 512, (3 : ℚ) / 128], (23021 : ℚ) / 82, ⟨561, 18, (20 : ℚ) / 41⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (1 : ℚ) / 86, (2 : ℚ) / 129, (8 : ℚ) / 387], (52389 : ℚ) / 188, ⟨557, 18, (31 : ℚ) / 94⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 993, (11 : ℚ) / 1024, (5 : ℚ) / 349, (20 : ℚ) / 1047], (59127 : ℚ) / 214, ⟨552, 18, (63 : ℚ) / 107⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(1 : ℚ) / 1590, (4 : ℚ) / 675, (9 : ℚ) / 1139, (9 : ℚ) / 854, (6 : ℚ) / 427, (8 : ℚ) / 427], (11322 : ℚ) / 41, ⟨552, 18, (12 : ℚ) / 41⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523], (16540 : ℚ) / 61, ⟨542, 18, (18 : ℚ) / 61⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (5 : ℚ) / 523], (20151 : ℚ) / 74, ⟨544, 18, (23 : ℚ) / 37⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003, (20 : ℚ) / 881], (8695 : ℚ) / 32, ⟨543, 18, (7 : ℚ) / 16⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (12 : ℚ) / 949, (7 : ℚ) / 415], (39695 : ℚ) / 144, ⟨551, 18, (23 : ℚ) / 72⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 727, (7 : ℚ) / 636, (7 : ℚ) / 477], (15021 : ℚ) / 55, ⟨546, 18, (12 : ℚ) / 55⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(1 : ℚ) / 1590, (6 : ℚ) / 1001, (8 : ℚ) / 1001, (19 : ℚ) / 1783, (21 : ℚ) / 1478], (13075 : ℚ) / 48, ⟨544, 18, (19 : ℚ) / 24⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003], (32917 : ℚ) / 128, ⟨514, 18, (21 : ℚ) / 64⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025], [(1 : ℚ) / 1590, (4 : ℚ) / 1019, (16 : ℚ) / 3057, (7 : ℚ) / 1003], (30202 : ℚ) / 115, ⟨525, 18, (29 : ℚ) / 115⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (9 : ℚ) / 550], (10770 : ℚ) / 41, ⟨525, 18, (15 : ℚ) / 41⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 449, (11 : ℚ) / 926], (32021 : ℚ) / 122, ⟨524, 18, (57 : ℚ) / 61⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(1 : ℚ) / 1590, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90], (44497 : ℚ) / 168, ⟨529, 18, (61 : ℚ) / 84⟩⟩
]

theorem cells_14_BG_baseLcm_i1_ok_p1 :
    (cells_14_BG_baseLcm_i1.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i1_ok_p2 :
    (cells_14_BG_baseLcm_i1.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i1_ok :
    cells_14_BG_baseLcm_i1.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i1 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i1_ok_p1 cells_14_BG_baseLcm_i1_ok_p2

def cells_14_BG_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 45, (504000 : ℚ) / 10609, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 308, (5 : ℚ) / 77, (26 : ℚ) / 295], (11073 : ℚ) / 38, ⟨582, 18, (15 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (504000 : ℚ) / 10609, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (15 : ℚ) / 469, (9 : ℚ) / 211, (12 : ℚ) / 211, (26 : ℚ) / 295], (67376 : ℚ) / 233, ⟨578, 18, (78 : ℚ) / 233⟩⟩,
  ⟨3, 10, 45, (504000 : ℚ) / 10609, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (9 : ℚ) / 407, (12 : ℚ) / 407, (16 : ℚ) / 407, (7 : ℚ) / 131, (26 : ℚ) / 295], (15208 : ℚ) / 53, ⟨573, 18, (47 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (504000 : ℚ) / 10609, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (11 : ℚ) / 711, (21 : ℚ) / 1018, (14 : ℚ) / 509, (56 : ℚ) / 1527, (7 : ℚ) / 131, (26 : ℚ) / 295], (42163 : ℚ) / 148, ⟨569, 18, (57 : ℚ) / 74⟩⟩,
  ⟨4, 9, 99, (7761600 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607, (29 : ℚ) / 326], (32139 : ℚ) / 112, ⟨573, 18, (51 : ℚ) / 56⟩⟩,
  ⟨4, 9, 315, (24696000 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 308, (5 : ℚ) / 77], (24571 : ℚ) / 84, ⟨585, 18, (1 : ℚ) / 42⟩⟩,
  ⟨4, 9, 366, (28694400 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (15 : ℚ) / 469, (9 : ℚ) / 211, (12 : ℚ) / 211], (67007 : ℚ) / 230, ⟨582, 18, (77 : ℚ) / 115⟩⟩,
  ⟨4, 9, 525, (41160000 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (9 : ℚ) / 407, (12 : ℚ) / 407, (16 : ℚ) / 407, (7 : ℚ) / 131], (79325 : ℚ) / 272, ⟨583, 18, (37 : ℚ) / 136⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (11 : ℚ) / 711, (21 : ℚ) / 1018, (14 : ℚ) / 509, (56 : ℚ) / 1527, (7 : ℚ) / 131], (59279 : ℚ) / 205, ⟨578, 18, (68 : ℚ) / 205⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (11 : ℚ) / 310, (7 : ℚ) / 131], (5447 : ℚ) / 19, ⟨573, 18, (7 : ℚ) / 19⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129, (11 : ℚ) / 310, (7 : ℚ) / 131], (19383 : ℚ) / 68, ⟨570, 18, (3 : ℚ) / 34⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 39059, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225, (8421604 : ℚ) / 49491225], [(1 : ℚ) / 1590, (3 : ℚ) / 518, (2 : ℚ) / 259, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (15 : ℚ) / 607, (11 : ℚ) / 310, (7 : ℚ) / 131], (14787 : ℚ) / 52, ⟨568, 18, (19 : ℚ) / 26⟩⟩,
  ⟨5, 8, 1875, (24500000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (42941 : ℚ) / 146, ⟨588, 18, (17 : ℚ) / 73⟩⟩,
  ⟨5, 8, 1491, (19482400 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (15 : ℚ) / 607], (11993 : ℚ) / 41, ⟨585, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 8, 3675, (48020000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681, (13 : ℚ) / 216], (42719 : ℚ) / 146, ⟨585, 18, (14 : ℚ) / 73⟩⟩,
  ⟨5, 8, 5145, (67228000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (9 : ℚ) / 269, (12 : ℚ) / 269], (37459 : ℚ) / 128, ⟨585, 18, (19 : ℚ) / 64⟩⟩,
  ⟨5, 8, 6075, (79380000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (9 : ℚ) / 407, (12 : ℚ) / 407, (16 : ℚ) / 407], (11963 : ℚ) / 41, ⟨583, 18, (23 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (75460000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (11 : ℚ) / 711, (21 : ℚ) / 1018, (14 : ℚ) / 509, (56 : ℚ) / 1527], (19677 : ℚ) / 68, ⟨578, 18, (25 : ℚ) / 34⟩⟩,
  ⟨5, 8, 5775, (75460000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033, (11 : ℚ) / 310], (32705 : ℚ) / 114, ⟨573, 18, (44 : ℚ) / 57⟩⟩,
  ⟨5, 8, 6435, (84084000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129, (11 : ℚ) / 310], (125327 : ℚ) / 440, ⟨569, 18, (147 : ℚ) / 220⟩⟩,
  ⟨5, 8, 7605, (99372000 : ℚ) / 3943, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225, (7628644 : ℚ) / 65367225], [(1 : ℚ) / 1590, (3 : ℚ) / 518, (2 : ℚ) / 259, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (15 : ℚ) / 607, (11 : ℚ) / 310], (32527 : ℚ) / 114, ⟨570, 18, (37 : ℚ) / 57⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (14696 : ℚ) / 51, ⟨576, 18, (16 : ℚ) / 51⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (30 : ℚ) / 1681], (6943 : ℚ) / 24, ⟨578, 18, (7 : ℚ) / 12⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467, (2 : ℚ) / 47], (30607 : ℚ) / 105, ⟨582, 18, (104 : ℚ) / 105⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (9 : ℚ) / 379, (12 : ℚ) / 379], (42723 : ℚ) / 148, ⟨577, 18, (25 : ℚ) / 74⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (13 : ℚ) / 825, (47 : ℚ) / 2237, (122 : ℚ) / 4355], (36695 : ℚ) / 128, ⟨573, 18, (23 : ℚ) / 64⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (14 : ℚ) / 1273, (31 : ℚ) / 2114, (62 : ℚ) / 3171, (53 : ℚ) / 2033], (40955 : ℚ) / 144, ⟨568, 18, (59 : ℚ) / 72⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (9 : ℚ) / 1147, (12 : ℚ) / 1147, (16 : ℚ) / 1147, (17 : ℚ) / 914, (28 : ℚ) / 1129], (25939 : ℚ) / 92, ⟨563, 18, (41 : ℚ) / 46⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025, (47524 : ℚ) / 585225], [(1 : ℚ) / 1590, (3 : ℚ) / 518, (2 : ℚ) / 259, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (15 : ℚ) / 607], (40137 : ℚ) / 142, ⟨565, 18, (22 : ℚ) / 71⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467], (30427 : ℚ) / 110, ⟨553, 18, (12 : ℚ) / 55⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (6 : ℚ) / 467], (24079 : ℚ) / 84, ⟨573, 18, (13 : ℚ) / 42⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641, (7 : ℚ) / 228], (14278 : ℚ) / 51, ⟨559, 18, (47 : ℚ) / 51⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (4 : ℚ) / 233, (16 : ℚ) / 699], (46171 : ℚ) / 164, ⟨563, 18, (5 : ℚ) / 82⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 618, (14 : ℚ) / 927, (32 : ℚ) / 1589], (32955 : ℚ) / 118, ⟨558, 18, (33 : ℚ) / 59⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (28 : ℚ) / 1503], (38225 : ℚ) / 138, ⟨553, 18, (68 : ℚ) / 69⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025, (6724 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 518, (2 : ℚ) / 259, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437], (18556 : ℚ) / 67, ⟨553, 18, (61 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641], (67666 : ℚ) / 249, ⟨543, 18, (125 : ℚ) / 249⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (6 : ℚ) / 641], (34933 : ℚ) / 128, ⟨545, 18, (53 : ℚ) / 64⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025, (24 : ℚ) / 1081], (27233 : ℚ) / 100, ⟨544, 18, (33 : ℚ) / 50⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 569, (18 : ℚ) / 1097], (22641 : ℚ) / 82, ⟨552, 18, (9 : ℚ) / 41⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188], (12861 : ℚ) / 47, ⟨547, 18, (13 : ℚ) / 47⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225, (81796 : ℚ) / 2117025], [(1 : ℚ) / 1590, (5 : ℚ) / 853, (10 : ℚ) / 1279, (13 : ℚ) / 1247, (52 : ℚ) / 3741], (21295 : ℚ) / 78, ⟨546, 18, (1 : ℚ) / 39⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025], (23701 : ℚ) / 92, ⟨515, 18, (11 : ℚ) / 46⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225], [(1 : ℚ) / 1590, (3 : ℚ) / 781, (4 : ℚ) / 781, (7 : ℚ) / 1025], (22625 : ℚ) / 86, ⟨526, 18, (7 : ℚ) / 43⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (16 : ℚ) / 1009], (40497 : ℚ) / 154, ⟨525, 18, (72 : ℚ) / 77⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 807, (11 : ℚ) / 951], (24707 : ℚ) / 94, ⟨525, 18, (32 : ℚ) / 47⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (3541924 : ℚ) / 215649225, (4401604 : ℚ) / 170694225], [(1 : ℚ) / 1590, (7 : ℚ) / 1144, (7 : ℚ) / 858, (13 : ℚ) / 1195], (52531 : ℚ) / 198, ⟨530, 18, (61 : ℚ) / 99⟩⟩
]

theorem cells_14_BG_baseLcm_i2_ok_p1 :
    (cells_14_BG_baseLcm_i2.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i2_ok_p2 :
    (cells_14_BG_baseLcm_i2.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i2_ok :
    cells_14_BG_baseLcm_i2.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i2 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i2_ok_p1 cells_14_BG_baseLcm_i2_ok_p2

def cells_14_BG_baseLcm_i3 : List CellRow := [
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394, (29 : ℚ) / 599, (57 : ℚ) / 883, (9 : ℚ) / 101], (14202 : ℚ) / 49, ⟨579, 18, (33 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (11 : ℚ) / 346, (17 : ℚ) / 401, (29 : ℚ) / 513, (9 : ℚ) / 101], (44869 : ℚ) / 156, ⟨575, 18, (19 : ℚ) / 78⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (15 : ℚ) / 682, (10 : ℚ) / 341, (40 : ℚ) / 1023, (6 : ℚ) / 113, (9 : ℚ) / 101], (38243 : ℚ) / 134, ⟨570, 18, (53 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (1764000 : ℚ) / 47693, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (114244 : ℚ) / 442225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (1 : ℚ) / 65, (4 : ℚ) / 195, (9 : ℚ) / 329, (12 : ℚ) / 329, (6 : ℚ) / 113, (9 : ℚ) / 101], (41369 : ℚ) / 146, ⟨566, 18, (51 : ℚ) / 73⟩⟩,
  ⟨4, 9, 99, (7761600 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394, (10 : ℚ) / 407, (19 : ℚ) / 215], (11719 : ℚ) / 41, ⟨571, 18, (27 : ℚ) / 41⟩⟩,
  ⟨4, 9, 315, (24696000 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394, (29 : ℚ) / 599, (57 : ℚ) / 883], (25933 : ℚ) / 89, ⟨582, 18, (68 : ℚ) / 89⟩⟩,
  ⟨4, 9, 366, (28694400 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (11 : ℚ) / 346, (17 : ℚ) / 401, (29 : ℚ) / 513], (35987 : ℚ) / 124, ⟨580, 18, (27 : ℚ) / 62⟩⟩,
  ⟨4, 9, 525, (41160000 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (15 : ℚ) / 682, (10 : ℚ) / 341, (40 : ℚ) / 1023, (6 : ℚ) / 113], (34281 : ℚ) / 118, ⟨581, 18, (2 : ℚ) / 59⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (1 : ℚ) / 65, (4 : ℚ) / 195, (9 : ℚ) / 329, (12 : ℚ) / 329, (6 : ℚ) / 113], (4897 : ℚ) / 17, ⟨576, 18, (2 : ℚ) / 17⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 640, (7 : ℚ) / 480, (7 : ℚ) / 360, (7 : ℚ) / 270, (17 : ℚ) / 482, (6 : ℚ) / 113], (11421 : ℚ) / 40, ⟨571, 18, (1 : ℚ) / 20⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 897, (10 : ℚ) / 961, (14 : ℚ) / 1009, (19 : ℚ) / 1027, (13 : ℚ) / 527, (17 : ℚ) / 482, (6 : ℚ) / 113], (24417 : ℚ) / 86, ⟨567, 18, (36 : ℚ) / 43⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 47711, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(1 : ℚ) / 1590, (5 : ℚ) / 867, (20 : ℚ) / 2601, (15 : ℚ) / 1463, (20 : ℚ) / 1463, (29 : ℚ) / 1591, (10 : ℚ) / 407, (17 : ℚ) / 482, (6 : ℚ) / 113], (31723 : ℚ) / 112, ⟨566, 18, (27 : ℚ) / 56⟩⟩,
  ⟨5, 8, 1875, (49000000 : ℚ) / 8163, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394, (10 : ℚ) / 407], (37057 : ℚ) / 126, ⟨588, 18, (13 : ℚ) / 63⟩⟩,
  ⟨5, 8, 1491, (38964800 : ℚ) / 8163, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394, (10 : ℚ) / 407], (260909 : ℚ) / 892, ⟨584, 18, (445 : ℚ) / 446⟩⟩,
  ⟨5, 8, 3675, (96040000 : ℚ) / 8163, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394, (17 : ℚ) / 284], (32769 : ℚ) / 112, ⟨585, 18, (9 : ℚ) / 56⟩⟩,
  ⟨5, 8, 5145, (134456000 : ℚ) / 8163, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (15 : ℚ) / 451, (11 : ℚ) / 248], (40385 : ℚ) / 138, ⟨585, 18, (20 : ℚ) / 69⟩⟩,
  ⟨5, 8, 6075, (17640000 : ℚ) / 907, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (15 : ℚ) / 682, (10 : ℚ) / 341, (40 : ℚ) / 1023], (16923 : ℚ) / 58, ⟨583, 18, (16 : ℚ) / 29⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 8163, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (1 : ℚ) / 65, (4 : ℚ) / 195, (9 : ℚ) / 329, (12 : ℚ) / 329], (273749 : ℚ) / 946, ⟨578, 18, (355 : ℚ) / 473⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 8163, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 640, (7 : ℚ) / 480, (7 : ℚ) / 360, (7 : ℚ) / 270, (17 : ℚ) / 482], (18071 : ℚ) / 63, ⟨573, 18, (43 : ℚ) / 63⟩⟩,
  ⟨5, 8, 6435, (56056000 : ℚ) / 2721, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 897, (10 : ℚ) / 961, (14 : ℚ) / 1009, (19 : ℚ) / 1027, (13 : ℚ) / 527, (17 : ℚ) / 482], (27343 : ℚ) / 96, ⟨569, 18, (31 : ℚ) / 48⟩⟩,
  ⟨5, 8, 7605, (66248000 : ℚ) / 2721, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025, (2116 : ℚ) / 18225], [(1 : ℚ) / 1590, (5 : ℚ) / 867, (20 : ℚ) / 2601, (15 : ℚ) / 1463, (20 : ℚ) / 1463, (29 : ℚ) / 1591, (10 : ℚ) / 407, (17 : ℚ) / 482], (15407 : ℚ) / 54, ⟨570, 18, (17 : ℚ) / 27⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394], (8362 : ℚ) / 29, ⟨576, 18, (20 : ℚ) / 29⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (7 : ℚ) / 394], (42843 : ℚ) / 148, ⟨578, 18, (71 : ℚ) / 74⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391, (8 : ℚ) / 189], (21585 : ℚ) / 74, ⟨583, 18, (14 : ℚ) / 37⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (3 : ℚ) / 127, (4 : ℚ) / 127], (41019 : ℚ) / 142, ⟨577, 18, (52 : ℚ) / 71⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (5 : ℚ) / 319, (6 : ℚ) / 287, (8 : ℚ) / 287], (50491 : ℚ) / 176, ⟨573, 18, (67 : ℚ) / 88⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (7 : ℚ) / 640, (7 : ℚ) / 480, (7 : ℚ) / 360, (7 : ℚ) / 270], (11098 : ℚ) / 39, ⟨569, 18, (5 : ℚ) / 39⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 897, (10 : ℚ) / 961, (14 : ℚ) / 1009, (19 : ℚ) / 1027, (13 : ℚ) / 527], (31599 : ℚ) / 112, ⟨564, 18, (15 : ℚ) / 56⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225, (6832996 : ℚ) / 84548025], [(1 : ℚ) / 1590, (5 : ℚ) / 867, (20 : ℚ) / 2601, (15 : ℚ) / 1463, (20 : ℚ) / 1463, (29 : ℚ) / 1591, (10 : ℚ) / 407], (41861 : ℚ) / 148, ⟨565, 18, (51 : ℚ) / 74⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391], (13008 : ℚ) / 47, ⟨553, 18, (25 : ℚ) / 47⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (5 : ℚ) / 391], (34991 : ℚ) / 122, ⟨573, 18, (38 : ℚ) / 61⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751, (11 : ℚ) / 360], (49861 : ℚ) / 178, ⟨560, 18, (21 : ℚ) / 89⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (15 : ℚ) / 878, (9 : ℚ) / 395], (15493 : ℚ) / 55, ⟨563, 18, (21 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (5 : ℚ) / 444, (5 : ℚ) / 333, (15 : ℚ) / 749], (1397 : ℚ) / 5, ⟨558, 18, (4 : ℚ) / 5⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 895, (28 : ℚ) / 2685, (87 : ℚ) / 6257, (116 : ℚ) / 6257], (23833 : ℚ) / 86, ⟨554, 18, (11 : ℚ) / 43⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025, (6041764 : ℚ) / 107433225], [(1 : ℚ) / 1590, (5 : ℚ) / 867, (20 : ℚ) / 2601, (15 : ℚ) / 1463, (20 : ℚ) / 1463, (29 : ℚ) / 1591], (23831 : ℚ) / 86, ⟨554, 18, (9 : ℚ) / 43⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751], (145181 : ℚ) / 534, ⟨543, 18, (200 : ℚ) / 267⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (7 : ℚ) / 751], (14471 : ℚ) / 53, ⟨546, 18, (4 : ℚ) / 53⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (64516 : ℚ) / 1677025], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618, (9 : ℚ) / 407], (51221 : ℚ) / 188, ⟨544, 18, (85 : ℚ) / 94⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (4 : ℚ) / 327, (10 : ℚ) / 613], (5800 : ℚ) / 21, ⟨552, 18, (8 : ℚ) / 21⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 999, (17 : ℚ) / 1592, (17 : ℚ) / 1194], (10676 : ℚ) / 39, ⟨547, 18, (19 : ℚ) / 39⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225, (64516 : ℚ) / 1677025], [(1 : ℚ) / 1590, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795], (17481 : ℚ) / 64, ⟨546, 18, (9 : ℚ) / 32⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618], (56697 : ℚ) / 220, ⟨515, 18, (47 : ℚ) / 110⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 523, (8 : ℚ) / 1569, (11 : ℚ) / 1618], (19475 : ℚ) / 74, ⟨526, 18, (13 : ℚ) / 37⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (68644 : ℚ) / 2673225], [(1 : ℚ) / 1590, (5 : ℚ) / 1256, (3 : ℚ) / 565, (15 : ℚ) / 952], (21304 : ℚ) / 81, ⟨526, 18, (2 : ℚ) / 81⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (10 : ℚ) / 1159, (13 : ℚ) / 1130], (34179 : ℚ) / 130, ⟨525, 18, (54 : ℚ) / 65⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (2696164 : ℚ) / 271755225, (8836 : ℚ) / 540225, (68644 : ℚ) / 2673225], [(1 : ℚ) / 1590, (5 : ℚ) / 821, (7 : ℚ) / 862, (3 : ℚ) / 277], (11147 : ℚ) / 42, ⟨530, 18, (17 : ℚ) / 21⟩⟩
]

theorem cells_14_BG_baseLcm_i3_ok_p1 :
    (cells_14_BG_baseLcm_i3.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i3_ok_p2 :
    (cells_14_BG_baseLcm_i3.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i3_ok :
    cells_14_BG_baseLcm_i3.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i3 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i3_ok_p1 cells_14_BG_baseLcm_i3_ok_p2

def cells_14_BG_baseLcm_i4 : List CellRow := [
  ⟨3, 10, 45, (705600 : ℚ) / 20021, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (1444 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457, (13 : ℚ) / 268, (13 : ℚ) / 201, (7 : ℚ) / 80], (47513 : ℚ) / 164, ⟨579, 18, (35 : ℚ) / 82⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 20021, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (1444 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (11 : ℚ) / 346, (17 : ℚ) / 401, (29 : ℚ) / 513, (7 : ℚ) / 80], (18395 : ℚ) / 64, ⟨574, 18, (27 : ℚ) / 32⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 20021, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (1444 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (7 : ℚ) / 318, (14 : ℚ) / 477, (11 : ℚ) / 281, (6 : ℚ) / 113, (7 : ℚ) / 80], (35369 : ℚ) / 124, ⟨570, 18, (29 : ℚ) / 62⟩⟩,
  ⟨3, 10, 45, (705600 : ℚ) / 20021, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881, (1444 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (16 : ℚ) / 1039, (37 : ℚ) / 1802, (19 : ℚ) / 694, (38 : ℚ) / 1041, (6 : ℚ) / 113, (7 : ℚ) / 80], (16706 : ℚ) / 59, ⟨566, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 9, 99, (2587200 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457, (11 : ℚ) / 450, (15 : ℚ) / 169], (32274 : ℚ) / 113, ⟨571, 18, (25 : ℚ) / 113⟩⟩,
  ⟨4, 9, 315, (8232000 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457, (13 : ℚ) / 268, (13 : ℚ) / 201], (17759 : ℚ) / 61, ⟨582, 18, (16 : ℚ) / 61⟩⟩,
  ⟨4, 9, 366, (9564800 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (11 : ℚ) / 346, (17 : ℚ) / 401, (29 : ℚ) / 513], (28989 : ℚ) / 100, ⟨579, 18, (39 : ℚ) / 50⟩⟩,
  ⟨4, 9, 525, (13720000 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (7 : ℚ) / 318, (14 : ℚ) / 477, (11 : ℚ) / 281, (6 : ℚ) / 113], (103321 : ℚ) / 356, ⟨580, 18, (81 : ℚ) / 178⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (16 : ℚ) / 1039, (37 : ℚ) / 1802, (19 : ℚ) / 694, (38 : ℚ) / 1041, (6 : ℚ) / 113], (22731 : ℚ) / 79, ⟨575, 18, (37 : ℚ) / 79⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (13 : ℚ) / 1195, (52 : ℚ) / 3585, (75 : ℚ) / 3878, (50 : ℚ) / 1939, (22 : ℚ) / 617, (6 : ℚ) / 113], (46205 : ℚ) / 162, ⟨570, 18, (35 : ℚ) / 81⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 644, (5 : ℚ) / 483, (7 : ℚ) / 507, (22 : ℚ) / 1195, (65 : ℚ) / 2648, (22 : ℚ) / 617, (6 : ℚ) / 113], (28363 : ℚ) / 100, ⟨567, 18, (13 : ℚ) / 50⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 16691, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225, (3364 : ℚ) / 19881], [(2 : ℚ) / 3155, (4 : ℚ) / 697, (3 : ℚ) / 392, (1 : ℚ) / 98, (2 : ℚ) / 147, (8 : ℚ) / 441, (11 : ℚ) / 450, (22 : ℚ) / 617, (6 : ℚ) / 113], (22355 : ℚ) / 79, ⟨565, 18, (75 : ℚ) / 79⟩⟩,
  ⟨5, 8, 1875, (73500000 : ℚ) / 12529, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457, (11 : ℚ) / 450], (15881 : ℚ) / 54, ⟨588, 18, (5 : ℚ) / 27⟩⟩,
  ⟨5, 8, 1491, (58447200 : ℚ) / 12529, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457, (11 : ℚ) / 450], (12577 : ℚ) / 43, ⟨584, 18, (42 : ℚ) / 43⟩⟩,
  ⟨5, 8, 3675, (144060000 : ℚ) / 12529, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457, (11 : ℚ) / 183], (59671 : ℚ) / 204, ⟨585, 18, (1 : ℚ) / 102⟩⟩,
  ⟨5, 8, 5145, (201684000 : ℚ) / 12529, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (15 : ℚ) / 451, (11 : ℚ) / 248], (56159 : ℚ) / 192, ⟨584, 18, (95 : ℚ) / 96⟩⟩,
  ⟨5, 8, 6075, (238140000 : ℚ) / 12529, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (7 : ℚ) / 318, (14 : ℚ) / 477, (11 : ℚ) / 281], (33833 : ℚ) / 116, ⟨583, 18, (19 : ℚ) / 58⟩⟩,
  ⟨5, 8, 5775, (20580000 : ℚ) / 1139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (16 : ℚ) / 1039, (37 : ℚ) / 1802, (19 : ℚ) / 694, (38 : ℚ) / 1041], (16486 : ℚ) / 57, ⟨578, 18, (26 : ℚ) / 57⟩⟩,
  ⟨5, 8, 5775, (20580000 : ℚ) / 1139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (13 : ℚ) / 1195, (52 : ℚ) / 3585, (75 : ℚ) / 3878, (50 : ℚ) / 1939, (22 : ℚ) / 617], (46447 : ℚ) / 162, ⟨573, 18, (34 : ℚ) / 81⟩⟩,
  ⟨5, 8, 6435, (22932000 : ℚ) / 1139, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 644, (5 : ℚ) / 483, (7 : ℚ) / 507, (22 : ℚ) / 1195, (65 : ℚ) / 2648, (22 : ℚ) / 617], (16798 : ℚ) / 59, ⟨569, 18, (25 : ℚ) / 59⟩⟩,
  ⟨5, 8, 7605, (298116000 : ℚ) / 12529, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025, (2116 : ℚ) / 18225], [(2 : ℚ) / 3155, (4 : ℚ) / 697, (3 : ℚ) / 392, (1 : ℚ) / 98, (2 : ℚ) / 147, (8 : ℚ) / 441, (11 : ℚ) / 450, (22 : ℚ) / 617], (41643 : ℚ) / 146, ⟨570, 18, (33 : ℚ) / 73⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457], (28269 : ℚ) / 98, ⟨576, 18, (45 : ℚ) / 49⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (8 : ℚ) / 457], (49231 : ℚ) / 170, ⟨579, 18, (16 : ℚ) / 85⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698, (6 : ℚ) / 143], (25675 : ℚ) / 88, ⟨583, 18, (23 : ℚ) / 44⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (11 : ℚ) / 468, (10 : ℚ) / 319], (96527 : ℚ) / 334, ⟨578, 18, (1 : ℚ) / 167⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (9 : ℚ) / 577, (12 : ℚ) / 577, (16 : ℚ) / 577], (10907 : ℚ) / 38, ⟨574, 18, (1 : ℚ) / 19⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (13 : ℚ) / 1195, (52 : ℚ) / 3585, (75 : ℚ) / 3878, (50 : ℚ) / 1939], (30175 : ℚ) / 106, ⟨569, 18, (18 : ℚ) / 53⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 644, (5 : ℚ) / 483, (7 : ℚ) / 507, (22 : ℚ) / 1195, (65 : ℚ) / 2648], (14113 : ℚ) / 50, ⟨564, 18, (13 : ℚ) / 25⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (4 : ℚ) / 697, (3 : ℚ) / 392, (1 : ℚ) / 98, (2 : ℚ) / 147, (8 : ℚ) / 441, (11 : ℚ) / 450], (39053 : ℚ) / 138, ⟨565, 18, (68 : ℚ) / 69⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698], (26017 : ℚ) / 94, ⟨553, 18, (26 : ℚ) / 47⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 698], (12907 : ℚ) / 45, ⟨573, 18, (29 : ℚ) / 45⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431, (9 : ℚ) / 296], (24099 : ℚ) / 86, ⟨560, 18, (19 : ℚ) / 43⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (5 : ℚ) / 294, (10 : ℚ) / 441], (31561 : ℚ) / 112, ⟨563, 18, (33 : ℚ) / 56⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (7 : ℚ) / 625, (17 : ℚ) / 1138, (34 : ℚ) / 1707], (4192 : ℚ) / 15, ⟨558, 18, (14 : ℚ) / 15⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (2 : ℚ) / 257, (8 : ℚ) / 771, (32 : ℚ) / 2313, (128 : ℚ) / 6939], (29108 : ℚ) / 105, ⟨554, 18, (46 : ℚ) / 105⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025, (376996 : ℚ) / 6734025], [(2 : ℚ) / 3155, (4 : ℚ) / 697, (3 : ℚ) / 392, (1 : ℚ) / 98, (2 : ℚ) / 147, (8 : ℚ) / 441], (29385 : ℚ) / 106, ⟨554, 18, (23 : ℚ) / 53⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431], (23931 : ℚ) / 88, ⟨543, 18, (39 : ℚ) / 44⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (4 : ℚ) / 431], (12836 : ℚ) / 47, ⟨546, 18, (10 : ℚ) / 47⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (64516 : ℚ) / 1677025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591, (10 : ℚ) / 451], (14441 : ℚ) / 53, ⟨544, 18, (50 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (4 : ℚ) / 327, (10 : ℚ) / 613], (17121 : ℚ) / 62, ⟨552, 18, (9 : ℚ) / 31⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (8 : ℚ) / 999, (17 : ℚ) / 1592, (17 : ℚ) / 1194], (36675 : ℚ) / 134, ⟨547, 18, (26 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225, (64516 : ℚ) / 1677025], [(2 : ℚ) / 3155, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795], (22393 : ℚ) / 82, ⟨546, 18, (7 : ℚ) / 41⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591], (29126 : ℚ) / 113, ⟨515, 18, (57 : ℚ) / 113⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025], [(2 : ℚ) / 3155, (3 : ℚ) / 788, (1 : ℚ) / 197, (4 : ℚ) / 591], (80017 : ℚ) / 304, ⟨526, 18, (65 : ℚ) / 152⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (487204 : ℚ) / 19053225], [(2 : ℚ) / 3155, (3 : ℚ) / 754, (2 : ℚ) / 377, (11 : ℚ) / 703], (16833 : ℚ) / 64, ⟨526, 18, (1 : ℚ) / 32⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (9 : ℚ) / 1049, (5 : ℚ) / 437], (18669 : ℚ) / 71, ⟨525, 18, (63 : ℚ) / 71⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (2696164 : ℚ) / 271755225, (391876 : ℚ) / 24059025, (487204 : ℚ) / 19053225], [(2 : ℚ) / 3155, (8 : ℚ) / 1319, (17 : ℚ) / 2102, (34 : ℚ) / 3153], (75915 : ℚ) / 286, ⟨530, 18, (125 : ℚ) / 143⟩⟩
]

theorem cells_14_BG_baseLcm_i4_ok_p1 :
    (cells_14_BG_baseLcm_i4.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i4_ok_p2 :
    (cells_14_BG_baseLcm_i4.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i4_ok :
    cells_14_BG_baseLcm_i4.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i4 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i4_ok_p1 cells_14_BG_baseLcm_i4_ok_p2

def cells_14_BG_baseLcm_i5 : List CellRow := [
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225, (9229444 : ℚ) / 36180225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (19 : ℚ) / 394, (38 : ℚ) / 591, (25 : ℚ) / 288], (255053 : ℚ) / 880, ⟨579, 18, (293 : ℚ) / 440⟩⟩,
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225, (9229444 : ℚ) / 36180225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (5 : ℚ) / 158, (10 : ℚ) / 237, (22 : ℚ) / 391, (25 : ℚ) / 288], (41413 : ℚ) / 144, ⟨575, 18, (13 : ℚ) / 72⟩⟩,
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225, (9229444 : ℚ) / 36180225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (11 : ℚ) / 505, (7 : ℚ) / 241, (28 : ℚ) / 723, (4 : ℚ) / 75, (25 : ℚ) / 288], (29685 : ℚ) / 104, ⟨570, 18, (45 : ℚ) / 52⟩⟩,
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225, (9229444 : ℚ) / 36180225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (11 : ℚ) / 722, (9 : ℚ) / 443, (12 : ℚ) / 443, (16 : ℚ) / 443, (4 : ℚ) / 75, (25 : ℚ) / 288], (40805 : ℚ) / 144, ⟨566, 18, (53 : ℚ) / 72⟩⟩,
  ⟨4, 9, 99, (28224 : ℚ) / 191, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288, (38 : ℚ) / 431], (38281 : ℚ) / 134, ⟨571, 18, (24 : ℚ) / 67⟩⟩,
  ⟨4, 9, 315, (987840 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (19 : ℚ) / 394, (38 : ℚ) / 591], (11939 : ℚ) / 41, ⟨582, 18, (16 : ℚ) / 41⟩⟩,
  ⟨4, 9, 366, (1147776 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (5 : ℚ) / 158, (10 : ℚ) / 237, (22 : ℚ) / 391], (95121 : ℚ) / 328, ⟨580, 18, (1 : ℚ) / 164⟩⟩,
  ⟨4, 9, 525, (1646400 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (11 : ℚ) / 505, (7 : ℚ) / 241, (28 : ℚ) / 723, (4 : ℚ) / 75], (7840 : ℚ) / 27, ⟨580, 18, (20 : ℚ) / 27⟩⟩,
  ⟨4, 9, 495, (141120 : ℚ) / 191, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (11 : ℚ) / 722, (9 : ℚ) / 443, (12 : ℚ) / 443, (16 : ℚ) / 443, (4 : ℚ) / 75], (29941 : ℚ) / 104, ⟨575, 18, (41 : ℚ) / 52⟩⟩,
  ⟨4, 9, 495, (141120 : ℚ) / 191, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247, (13 : ℚ) / 373, (4 : ℚ) / 75], (21965 : ℚ) / 77, ⟨570, 18, (40 : ℚ) / 77⟩⟩,
  ⟨4, 9, 585, (1834560 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 906, (14 : ℚ) / 1359, (5 : ℚ) / 364, (5 : ℚ) / 273, (20 : ℚ) / 819, (13 : ℚ) / 373, (4 : ℚ) / 75], (5673 : ℚ) / 20, ⟨567, 18, (3 : ℚ) / 10⟩⟩,
  ⟨4, 9, 585, (1834560 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (103684 : ℚ) / 616225], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270, (7 : ℚ) / 288, (13 : ℚ) / 373, (4 : ℚ) / 75], (16981 : ℚ) / 60, ⟨566, 18, (1 : ℚ) / 30⟩⟩,
  ⟨5, 8, 1875, (4593750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288], (5000 : ℚ) / 17, ⟨588, 18, (4 : ℚ) / 17⟩⟩,
  ⟨5, 8, 1491, (3652950 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288], (10823 : ℚ) / 37, ⟨585, 18, (1 : ℚ) / 37⟩⟩,
  ⟨5, 8, 3675, (9003750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (10 : ℚ) / 169], (1463 : ℚ) / 5, ⟨585, 18, (1 : ℚ) / 5⟩⟩,
  ⟨5, 8, 5145, (12605250 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (5 : ℚ) / 152, (5 : ℚ) / 114], (43315 : ℚ) / 148, ⟨585, 18, (25 : ℚ) / 74⟩⟩,
  ⟨5, 8, 6075, (14883750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (11 : ℚ) / 505, (7 : ℚ) / 241, (28 : ℚ) / 723], (23931 : ℚ) / 82, ⟨583, 18, (28 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (14148750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (11 : ℚ) / 722, (9 : ℚ) / 443, (12 : ℚ) / 443, (16 : ℚ) / 443], (33573 : ℚ) / 116, ⟨578, 18, (49 : ℚ) / 58⟩⟩,
  ⟨5, 8, 5775, (14148750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247, (13 : ℚ) / 373], (33841 : ℚ) / 118, ⟨573, 18, (34 : ℚ) / 59⟩⟩,
  ⟨5, 8, 6435, (15765750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 906, (14 : ℚ) / 1359, (5 : ℚ) / 364, (5 : ℚ) / 273, (20 : ℚ) / 819, (13 : ℚ) / 373], (21927 : ℚ) / 77, ⟨569, 18, (41 : ℚ) / 77⟩⟩,
  ⟨5, 8, 7605, (18632250 : ℚ) / 821, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270, (7 : ℚ) / 288, (13 : ℚ) / 373], (12268 : ℚ) / 43, ⟨570, 18, (26 : ℚ) / 43⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (14150 : ℚ) / 49, ⟨577, 18, (27 : ℚ) / 49⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (19424 : ℚ) / 67, ⟨579, 18, (55 : ℚ) / 67⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (15 : ℚ) / 358], (31549 : ℚ) / 108, ⟨584, 18, (13 : ℚ) / 54⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (3 : ℚ) / 128, (1 : ℚ) / 32], (53237 : ℚ) / 184, ⟨578, 18, (61 : ℚ) / 92⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181], (43675 : ℚ) / 152, ⟨574, 18, (51 : ℚ) / 76⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247], (31911 : ℚ) / 112, ⟨569, 18, (47 : ℚ) / 56⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 906, (14 : ℚ) / 1359, (5 : ℚ) / 364, (5 : ℚ) / 273, (20 : ℚ) / 819], (40113 : ℚ) / 142, ⟨564, 18, (69 : ℚ) / 71⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270, (7 : ℚ) / 288], (15295 : ℚ) / 54, ⟨566, 18, (13 : ℚ) / 27⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313], (72607 : ℚ) / 262, ⟨554, 18, (33 : ℚ) / 131⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313], (10051 : ℚ) / 35, ⟨574, 18, (12 : ℚ) / 35⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (13 : ℚ) / 428], (9257 : ℚ) / 33, ⟨561, 18, (1 : ℚ) / 33⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (22 : ℚ) / 1297, (88 : ℚ) / 3891], (4795 : ℚ) / 17, ⟨564, 18, (2 : ℚ) / 17⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807], (17899 : ℚ) / 64, ⟨559, 18, (11 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689], (20806 : ℚ) / 75, ⟨554, 18, (62 : ℚ) / 75⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270], (11097 : ℚ) / 40, ⟨554, 18, (17 : ℚ) / 20⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326], (34301 : ℚ) / 126, ⟨544, 18, (29 : ℚ) / 63⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326], (41009 : ℚ) / 150, ⟨546, 18, (59 : ℚ) / 75⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (2 : ℚ) / 91], (18275 : ℚ) / 67, ⟨545, 18, (35 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 413, (14 : ℚ) / 867], (134883 : ℚ) / 488, ⟨552, 18, (195 : ℚ) / 244⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348], (19177 : ℚ) / 70, ⟨547, 18, (32 : ℚ) / 35⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (5 : ℚ) / 864, (5 : ℚ) / 648, (5 : ℚ) / 486, (10 : ℚ) / 729], (19410 : ℚ) / 71, ⟨546, 18, (54 : ℚ) / 71⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320], (12641 : ℚ) / 49, ⟨515, 18, (47 : ℚ) / 49⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320], (20285 : ℚ) / 77, ⟨526, 18, (68 : ℚ) / 77⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (8 : ℚ) / 517], (11581 : ℚ) / 44, ⟨526, 18, (9 : ℚ) / 22⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (5 : ℚ) / 589, (3 : ℚ) / 265], (38945 : ℚ) / 148, ⟨526, 18, (21 : ℚ) / 74⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (3 : ℚ) / 499, (4 : ℚ) / 499, (9 : ℚ) / 842], (23911 : ℚ) / 90, ⟨531, 18, (16 : ℚ) / 45⟩⟩
]

theorem cells_14_BG_baseLcm_i5_ok_p1 :
    (cells_14_BG_baseLcm_i5.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i5_ok_p2 :
    (cells_14_BG_baseLcm_i5.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i5_ok :
    cells_14_BG_baseLcm_i5.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i5 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i5_ok_p1 cells_14_BG_baseLcm_i5_ok_p2

def prevCells_14_BG_baseLcm_i5_s2 : List CellRow := [
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (10 : ℚ) / 271, (28 : ℚ) / 569, (23 : ℚ) / 333], (8265 : ℚ) / 28, ⟨590, 18, (5 : ℚ) / 14⟩⟩,
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (14 : ℚ) / 555, (41 : ℚ) / 1219, (57 : ℚ) / 1271, (23 : ℚ) / 333], (43505 : ℚ) / 148, ⟨587, 18, (67 : ℚ) / 74⟩⟩,
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (3 : ℚ) / 167, (4 : ℚ) / 167, (10 : ℚ) / 313, (19 : ℚ) / 446, (23 : ℚ) / 333], (31021 : ℚ) / 106, ⟨585, 18, (16 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (352800 : ℚ) / 10501, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (7 : ℚ) / 537, (15 : ℚ) / 863, (20 : ℚ) / 863, (58 : ℚ) / 1877, (70 : ℚ) / 1699, (23 : ℚ) / 333], (2038 : ℚ) / 7, ⟨582, 18, (2 : ℚ) / 7⟩⟩,
  ⟨4, 9, 99, (28224 : ℚ) / 191, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288, (11 : ℚ) / 178], (1729 : ℚ) / 6, ⟨576, 18, (1 : ℚ) / 3⟩⟩,
  ⟨4, 9, 315, (987840 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (10 : ℚ) / 271, (28 : ℚ) / 569], (34803 : ℚ) / 118, ⟨589, 18, (52 : ℚ) / 59⟩⟩,
  ⟨4, 9, 366, (1147776 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (14 : ℚ) / 555, (41 : ℚ) / 1219, (57 : ℚ) / 1271], (28887 : ℚ) / 98, ⟨589, 18, (26 : ℚ) / 49⟩⟩,
  ⟨4, 9, 525, (1646400 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (3 : ℚ) / 167, (4 : ℚ) / 167, (10 : ℚ) / 313, (19 : ℚ) / 446], (26639 : ℚ) / 90, ⟨591, 18, (44 : ℚ) / 45⟩⟩,
  ⟨4, 9, 495, (141120 : ℚ) / 191, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (7 : ℚ) / 537, (15 : ℚ) / 863, (20 : ℚ) / 863, (58 : ℚ) / 1877, (70 : ℚ) / 1699], (8528 : ℚ) / 29, ⟨588, 18, (4 : ℚ) / 29⟩⟩,
  ⟨4, 9, 495, (141120 : ℚ) / 191, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (1 : ℚ) / 105, (4 : ℚ) / 315, (16 : ℚ) / 945, (27 : ℚ) / 1196, (9 : ℚ) / 299, (12 : ℚ) / 299], (18971 : ℚ) / 65, ⟨583, 18, (47 : ℚ) / 65⟩⟩,
  ⟨4, 9, 585, (1834560 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (7 : ℚ) / 1597, (3 : ℚ) / 427, (4 : ℚ) / 427, (16 : ℚ) / 1281, (22 : ℚ) / 1321, (30 : ℚ) / 1351, (31 : ℚ) / 1047, (121 : ℚ) / 3065], (11932 : ℚ) / 41, ⟨582, 18, (2 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (1834560 : ℚ) / 2101, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1590, (1 : ℚ) / 191, (4 : ℚ) / 573, (7 : ℚ) / 752, (7 : ℚ) / 564, (7 : ℚ) / 423, (19 : ℚ) / 861, (70 : ℚ) / 2379, (139 : ℚ) / 3543], (22627 : ℚ) / 78, ⟨580, 18, (7 : ℚ) / 39⟩⟩,
  ⟨5, 8, 1875, (4593750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288], (5000 : ℚ) / 17, ⟨588, 18, (4 : ℚ) / 17⟩⟩,
  ⟨5, 8, 1491, (3652950 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288], (10823 : ℚ) / 37, ⟨585, 18, (1 : ℚ) / 37⟩⟩,
  ⟨5, 8, 3675, (9003750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (10 : ℚ) / 169], (1463 : ℚ) / 5, ⟨585, 18, (1 : ℚ) / 5⟩⟩,
  ⟨5, 8, 5145, (12605250 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (5 : ℚ) / 152, (5 : ℚ) / 114], (43315 : ℚ) / 148, ⟨585, 18, (25 : ℚ) / 74⟩⟩,
  ⟨5, 8, 6075, (14883750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (11 : ℚ) / 505, (7 : ℚ) / 241, (28 : ℚ) / 723], (23931 : ℚ) / 82, ⟨583, 18, (28 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (14148750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (11 : ℚ) / 722, (9 : ℚ) / 443, (12 : ℚ) / 443, (16 : ℚ) / 443], (33573 : ℚ) / 116, ⟨578, 18, (49 : ℚ) / 58⟩⟩,
  ⟨5, 8, 5775, (14148750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247, (13 : ℚ) / 373], (33841 : ℚ) / 118, ⟨573, 18, (34 : ℚ) / 59⟩⟩,
  ⟨5, 8, 6435, (15765750 : ℚ) / 821, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (7 : ℚ) / 1597, (9 : ℚ) / 1157, (5 : ℚ) / 482, (7 : ℚ) / 506, (14 : ℚ) / 759, (47 : ℚ) / 1911, (13 : ℚ) / 373], (7989 : ℚ) / 28, ⟨570, 18, (9 : ℚ) / 14⟩⟩,
  ⟨5, 8, 7605, (18632250 : ℚ) / 821, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (1898884 : ℚ) / 16524225], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270, (7 : ℚ) / 288, (13 : ℚ) / 373], (12268 : ℚ) / 43, ⟨570, 18, (26 : ℚ) / 43⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (14150 : ℚ) / 49, ⟨577, 18, (27 : ℚ) / 49⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (19424 : ℚ) / 67, ⟨579, 18, (55 : ℚ) / 67⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313, (15 : ℚ) / 358], (31549 : ℚ) / 108, ⟨584, 18, (13 : ℚ) / 54⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (3 : ℚ) / 128, (1 : ℚ) / 32], (53237 : ℚ) / 184, ⟨578, 18, (61 : ℚ) / 92⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181], (43675 : ℚ) / 152, ⟨574, 18, (51 : ℚ) / 76⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247], (31911 : ℚ) / 112, ⟨569, 18, (47 : ℚ) / 56⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (7 : ℚ) / 1597, (9 : ℚ) / 1157, (5 : ℚ) / 482, (7 : ℚ) / 506, (14 : ℚ) / 759, (47 : ℚ) / 1911], (34531 : ℚ) / 122, ⟨566, 18, (5 : ℚ) / 61⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270, (7 : ℚ) / 288], (15295 : ℚ) / 54, ⟨566, 18, (13 : ℚ) / 27⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313], (72607 : ℚ) / 262, ⟨554, 18, (33 : ℚ) / 131⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (4 : ℚ) / 313], (10051 : ℚ) / 35, ⟨574, 18, (12 : ℚ) / 35⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326, (13 : ℚ) / 428], (9257 : ℚ) / 33, ⟨561, 18, (1 : ℚ) / 33⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (22 : ℚ) / 1297, (88 : ℚ) / 3891], (4795 : ℚ) / 17, ⟨564, 18, (2 : ℚ) / 17⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807], (17899 : ℚ) / 64, ⟨559, 18, (11 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (7 : ℚ) / 1597, (5 : ℚ) / 639, (20 : ℚ) / 1917, (44 : ℚ) / 3163, (82 : ℚ) / 4421], (36129 : ℚ) / 130, ⟨555, 18, (54 : ℚ) / 65⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(1 : ℚ) / 1590, (1 : ℚ) / 175, (4 : ℚ) / 525, (7 : ℚ) / 689, (28 : ℚ) / 2067, (41 : ℚ) / 2270], (11097 : ℚ) / 40, ⟨554, 18, (17 : ℚ) / 20⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326], (34301 : ℚ) / 126, ⟨544, 18, (29 : ℚ) / 63⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (3 : ℚ) / 326], (41009 : ℚ) / 150, ⟨546, 18, (59 : ℚ) / 75⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320, (2 : ℚ) / 91], (18275 : ℚ) / 67, ⟨545, 18, (35 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 413, (14 : ℚ) / 867], (134883 : ℚ) / 488, ⟨552, 18, (195 : ℚ) / 244⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (7 : ℚ) / 1597, (6 : ℚ) / 745, (8 : ℚ) / 745, (6 : ℚ) / 419], (29089 : ℚ) / 106, ⟨548, 18, (45 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(1 : ℚ) / 1590, (5 : ℚ) / 864, (5 : ℚ) / 648, (5 : ℚ) / 486, (10 : ℚ) / 729], (19410 : ℚ) / 71, ⟨546, 18, (54 : ℚ) / 71⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320], (12641 : ℚ) / 49, ⟨515, 18, (47 : ℚ) / 49⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(1 : ℚ) / 1590, (6 : ℚ) / 1589, (8 : ℚ) / 1589, (29 : ℚ) / 4320], (20285 : ℚ) / 77, ⟨526, 18, (68 : ℚ) / 77⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (8 : ℚ) / 517], (11581 : ℚ) / 44, ⟨526, 18, (9 : ℚ) / 22⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (5476 : ℚ) / 1092025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (7 : ℚ) / 1597, (4 : ℚ) / 459, (16 : ℚ) / 1377], (24249 : ℚ) / 92, ⟨527, 18, (7 : ℚ) / 46⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(1 : ℚ) / 1590, (3 : ℚ) / 499, (4 : ℚ) / 499, (9 : ℚ) / 842], (23911 : ℚ) / 90, ⟨531, 18, (16 : ℚ) / 45⟩⟩
]

theorem prevCells_14_BG_baseLcm_i5_s2_ok_p1 :
    (prevCells_14_BG_baseLcm_i5_s2.take 23).all (checkCellRow 14 ((26639 : ℚ) / 90)) = true := by
  decide +kernel

theorem prevCells_14_BG_baseLcm_i5_s2_ok_p2 :
    (prevCells_14_BG_baseLcm_i5_s2.drop 23).all (checkCellRow 14 ((26639 : ℚ) / 90)) = true := by
  decide +kernel

theorem prevCells_14_BG_baseLcm_i5_s2_ok :
    prevCells_14_BG_baseLcm_i5_s2.all (checkCellRow 14 ((26639 : ℚ) / 90)) = true :=
  StagedCells.list_all_of_split 23 prevCells_14_BG_baseLcm_i5_s2 (checkCellRow 14 ((26639 : ℚ) / 90)) prevCells_14_BG_baseLcm_i5_s2_ok_p1 prevCells_14_BG_baseLcm_i5_s2_ok_p2

def lam_14_BG_baseLcm_i5_s2 : List (ℕ × ℚ) := [(3, (2161262863252690611628 : ℚ)), (4, (1213730793612483100167 : ℚ)), (5, (464676675657032482759 : ℚ)), (6, (212481974708762611976 : ℚ)), (7, (80125884317550146975 : ℚ)), (8, (13003921899091657501 : ℚ)), (9, (2105248623361985170 : ℚ))]

theorem lam_14_BG_baseLcm_i5_s2_ok_p1_p1 :
    ((prevCells_14_BG_baseLcm_i5_s2.take 23).take 11).all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true := by
  decide +kernel

theorem lam_14_BG_baseLcm_i5_s2_ok_p1_p2 :
    ((prevCells_14_BG_baseLcm_i5_s2.take 23).drop 11).all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true := by
  decide +kernel

theorem lam_14_BG_baseLcm_i5_s2_ok_p1 :
    (prevCells_14_BG_baseLcm_i5_s2.take 23).all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_BG_baseLcm_i5_s2.take 23) (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) lam_14_BG_baseLcm_i5_s2_ok_p1_p1 lam_14_BG_baseLcm_i5_s2_ok_p1_p2

theorem lam_14_BG_baseLcm_i5_s2_ok_p2_p1 :
    ((prevCells_14_BG_baseLcm_i5_s2.drop 23).take 12).all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true := by
  decide +kernel

theorem lam_14_BG_baseLcm_i5_s2_ok_p2_p2 :
    ((prevCells_14_BG_baseLcm_i5_s2.drop 23).drop 12).all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true := by
  decide +kernel

theorem lam_14_BG_baseLcm_i5_s2_ok_p2 :
    (prevCells_14_BG_baseLcm_i5_s2.drop 23).all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true :=
  StagedCells.list_all_of_split 12 (prevCells_14_BG_baseLcm_i5_s2.drop 23) (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) lam_14_BG_baseLcm_i5_s2_ok_p2_p1 lam_14_BG_baseLcm_i5_s2_ok_p2_p2

theorem lam_14_BG_baseLcm_i5_s2_ok :
    prevCells_14_BG_baseLcm_i5_s2.all (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) = true :=
  StagedCells.list_all_of_split 23 prevCells_14_BG_baseLcm_i5_s2 (checkCellLambdaRow lam_14_BG_baseLcm_i5_s2) lam_14_BG_baseLcm_i5_s2_ok_p1 lam_14_BG_baseLcm_i5_s2_ok_p2

def dmaxW_14_BG_baseLcm_i5_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 432, 6, (7396 : ℚ) / 1334025, (1 : ℚ), ⟨585, 18, (11 : ℚ) / 37⟩⟩,
  ⟨2, 12, 432, 2, (7396 : ℚ) / 1334025, (1 : ℚ), ⟨550, 18, (18 : ℚ) / 31⟩⟩
]

theorem dmaxW_14_BG_baseLcm_i5_s2_ok :
    dmaxW_14_BG_baseLcm_i5_s2.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_BG_baseLcm lam_14_BG_baseLcm_i5_s2) = true := by
  decide +kernel

def B_prior_14_BG_baseLcm_i5_s2 : ℚ := (26639 : ℚ) / 90

def pdW_14_BG_baseLcm_i5_s2 : List PddWitness := [
  ⟨2, 8, 432, (2 : ℚ), ⟨582, 18, (11 : ℚ) / 41⟩, 296, 1, 1, 100⟩,
  ⟨2, 9, 432, (2 : ℚ), ⟨576, 18, (25 : ℚ) / 59⟩, 296, 1, 1, 100⟩,
  ⟨2, 10, 432, (2 : ℚ), ⟨570, 18, (37 : ℚ) / 79⟩, 296, 1, 1, 100⟩,
  ⟨10, 2, 169, (114 : ℚ), ⟨582, 18, (82 : ℚ) / 95⟩, 296, 1, 1, 100⟩,
  ⟨10, 3, 169, (1476 : ℚ), ⟨578, 18, (13 : ℚ) / 75⟩, 296, 1, 1, 100⟩,
  ⟨10, 4, 169, (5595 : ℚ), ⟨573, 18, (37 : ℚ) / 66⟩, 296, 1, 1, 100⟩,
  ⟨11, 2, 111, (107 : ℚ), ⟨582, 18, (77 : ℚ) / 87⟩, 296, 1, 1, 100⟩,
  ⟨11, 3, 111, (1378 : ℚ), ⟨578, 18, (4 : ℚ) / 23⟩, 296, 1, 1, 100⟩,
  ⟨12, 2, 38, (93 : ℚ), ⟨582, 18, (15 : ℚ) / 17⟩, 296, 1, 1, 100⟩
]

theorem pdW_14_BG_baseLcm_i5_s2_ok :
    pdW_14_BG_baseLcm_i5_s2.all (checkPddWitnessRowQ 128 14 B_prior_14_BG_baseLcm_i5_s2 StagedCellsLow.sharpM_14 lam_14_BG_baseLcm_i5_s2 NQ_14_BG_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_BG_baseLcm_i6 : List CellRow := [
  ⟨3, 10, 45, (19600 : ℚ) / 641, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025, (256036 : ℚ) / 1010025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644, (11 : ℚ) / 230, (22 : ℚ) / 345, (25 : ℚ) / 287], (73621 : ℚ) / 254, ⟨579, 18, (88 : ℚ) / 127⟩⟩,
  ⟨3, 10, 45, (19600 : ℚ) / 641, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025, (256036 : ℚ) / 1010025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (16 : ℚ) / 511, (21 : ℚ) / 503, (28 : ℚ) / 503, (25 : ℚ) / 287], (21563 : ℚ) / 75, ⟨575, 18, (1 : ℚ) / 75⟩⟩,
  ⟨3, 10, 45, (19600 : ℚ) / 641, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025, (256036 : ℚ) / 1010025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (11 : ℚ) / 510, (13 : ℚ) / 452, (13 : ℚ) / 339, (1 : ℚ) / 19, (25 : ℚ) / 287], (19973 : ℚ) / 70, ⟨570, 18, (23 : ℚ) / 35⟩⟩,
  ⟨3, 10, 45, (19600 : ℚ) / 641, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025, (256036 : ℚ) / 1010025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (3 : ℚ) / 199, (4 : ℚ) / 199, (16 : ℚ) / 597, (53 : ℚ) / 1483, (1 : ℚ) / 19, (25 : ℚ) / 287], (88363 : ℚ) / 312, ⟨566, 18, (67 : ℚ) / 156⟩⟩,
  ⟨4, 9, 99, (485100 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644, (8 : ℚ) / 331, (16 : ℚ) / 183], (23713 : ℚ) / 83, ⟨571, 18, (33 : ℚ) / 83⟩⟩,
  ⟨4, 9, 315, (1543500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644, (11 : ℚ) / 230, (22 : ℚ) / 345], (33783 : ℚ) / 116, ⟨582, 18, (27 : ℚ) / 58⟩⟩,
  ⟨4, 9, 366, (1793400 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (16 : ℚ) / 511, (21 : ℚ) / 503, (28 : ℚ) / 503], (15367 : ℚ) / 53, ⟨579, 18, (47 : ℚ) / 53⟩⟩,
  ⟨4, 9, 525, (2572500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (11 : ℚ) / 510, (13 : ℚ) / 452, (13 : ℚ) / 339, (1 : ℚ) / 19], (24965 : ℚ) / 86, ⟨580, 18, (25 : ℚ) / 43⟩⟩,
  ⟨4, 9, 495, (2425500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (3 : ℚ) / 199, (4 : ℚ) / 199, (16 : ℚ) / 597, (53 : ℚ) / 1483, (1 : ℚ) / 19], (47769 : ℚ) / 166, ⟨575, 18, (44 : ℚ) / 83⟩⟩,
  ⟨4, 9, 495, (2425500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (10 : ℚ) / 939, (26 : ℚ) / 1831, (49 : ℚ) / 2588, (49 : ℚ) / 1941, (7 : ℚ) / 201, (1 : ℚ) / 19], (7983 : ℚ) / 28, ⟨570, 18, (3 : ℚ) / 14⟩⟩,
  ⟨4, 9, 585, (2866500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 659, (6 : ℚ) / 593, (8 : ℚ) / 593, (17 : ℚ) / 945, (8 : ℚ) / 331, (7 : ℚ) / 201, (1 : ℚ) / 19], (24391 : ℚ) / 86, ⟨567, 18, (10 : ℚ) / 43⟩⟩,
  ⟨4, 9, 585, (2866500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025, (8375236 : ℚ) / 50339025], [(2 : ℚ) / 3155, (4 : ℚ) / 713, (3 : ℚ) / 401, (4 : ℚ) / 401, (16 : ℚ) / 1203, (64 : ℚ) / 3609, (8 : ℚ) / 331, (7 : ℚ) / 201, (1 : ℚ) / 19], (45293 : ℚ) / 160, ⟨566, 18, (13 : ℚ) / 80⟩⟩,
  ⟨5, 8, 1875, (147000000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644, (8 : ℚ) / 331], (41171 : ℚ) / 140, ⟨588, 18, (11 : ℚ) / 70⟩⟩,
  ⟨5, 8, 1491, (116894400 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644, (8 : ℚ) / 331], (17256 : ℚ) / 59, ⟨584, 18, (56 : ℚ) / 59⟩⟩,
  ⟨5, 8, 3675, (288120000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644, (20 : ℚ) / 339], (27499 : ℚ) / 94, ⟨585, 18, (4 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5145, (403368000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (3 : ℚ) / 92, (1 : ℚ) / 23], (18428 : ℚ) / 63, ⟨585, 18, (1 : ℚ) / 63⟩⟩,
  ⟨5, 8, 6075, (476280000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (11 : ℚ) / 510, (13 : ℚ) / 452, (13 : ℚ) / 339], (43167 : ℚ) / 148, ⟨583, 18, (25 : ℚ) / 74⟩⟩,
  ⟨5, 8, 5775, (452760000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (3 : ℚ) / 199, (4 : ℚ) / 199, (16 : ℚ) / 597, (53 : ℚ) / 1483], (99485 : ℚ) / 344, ⟨578, 18, (69 : ℚ) / 172⟩⟩,
  ⟨5, 8, 5775, (452760000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (10 : ℚ) / 939, (26 : ℚ) / 1831, (49 : ℚ) / 2588, (49 : ℚ) / 1941, (7 : ℚ) / 201], (26935 : ℚ) / 94, ⟨573, 18, (4 : ℚ) / 47⟩⟩,
  ⟨5, 8, 6435, (504504000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 659, (6 : ℚ) / 593, (8 : ℚ) / 593, (17 : ℚ) / 945, (8 : ℚ) / 331, (7 : ℚ) / 201], (52943 : ℚ) / 186, ⟨569, 18, (26 : ℚ) / 93⟩⟩,
  ⟨5, 8, 7605, (596232000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025, (7396 : ℚ) / 65025], [(2 : ℚ) / 3155, (4 : ℚ) / 713, (3 : ℚ) / 401, (4 : ℚ) / 401, (16 : ℚ) / 1203, (64 : ℚ) / 3609, (8 : ℚ) / 331, (7 : ℚ) / 201], (17687 : ℚ) / 62, ⟨570, 18, (17 : ℚ) / 31⟩⟩,
  ⟨6, 7, 21875, (1715000000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644], (13595 : ℚ) / 47, ⟨578, 18, (24 : ℚ) / 47⟩⟩,
  ⟨6, 7, 25725, (2016840000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (11 : ℚ) / 644], (11906 : ℚ) / 41, ⟨580, 18, (32 : ℚ) / 41⟩⟩,
  ⟨6, 7, 84035, (6588344000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238, (21 : ℚ) / 509], (41828 : ℚ) / 143, ⟨585, 18, (1 : ℚ) / 143⟩⟩,
  ⟨6, 7, 77175, (6050520000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 130, (2 : ℚ) / 65], (3187 : ℚ) / 11, ⟨579, 18, (5 : ℚ) / 11⟩⟩,
  ⟨6, 7, 76545, (6001128000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (5 : ℚ) / 327, (20 : ℚ) / 981, (9 : ℚ) / 331], (38553 : ℚ) / 134, ⟨575, 18, (28 : ℚ) / 67⟩⟩,
  ⟨6, 7, 77175, (6050520000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (10 : ℚ) / 939, (26 : ℚ) / 1831, (49 : ℚ) / 2588, (49 : ℚ) / 1941], (21392 : ℚ) / 75, ⟨570, 18, (34 : ℚ) / 75⟩⟩,
  ⟨6, 7, 81081, (6356750400 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 659, (6 : ℚ) / 593, (8 : ℚ) / 593, (17 : ℚ) / 945, (8 : ℚ) / 331], (16126 : ℚ) / 57, ⟨565, 18, (47 : ℚ) / 57⟩⟩,
  ⟨6, 7, 98865, (7751016000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025, (188356 : ℚ) / 2387025], [(2 : ℚ) / 3155, (4 : ℚ) / 713, (3 : ℚ) / 401, (4 : ℚ) / 401, (16 : ℚ) / 1203, (64 : ℚ) / 3609, (8 : ℚ) / 331], (27809 : ℚ) / 98, ⟨567, 18, (26 : ℚ) / 49⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238], (127651 : ℚ) / 460, ⟨555, 18, (1 : ℚ) / 230⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (3 : ℚ) / 238], (12077 : ℚ) / 42, ⟨575, 18, (2 : ℚ) / 21⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776, (16 : ℚ) / 539], (19105 : ℚ) / 68, ⟨561, 18, (31 : ℚ) / 34⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 422, (14 : ℚ) / 633], (23731 : ℚ) / 84, ⟨565, 18, (1 : ℚ) / 42⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (3 : ℚ) / 275, (4 : ℚ) / 275, (9 : ℚ) / 464], (29129 : ℚ) / 104, ⟨560, 18, (9 : ℚ) / 52⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 659, (6 : ℚ) / 593, (8 : ℚ) / 593, (17 : ℚ) / 945], (40577 : ℚ) / 146, ⟨555, 18, (62 : ℚ) / 73⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225, (5982916 : ℚ) / 109307025], [(2 : ℚ) / 3155, (4 : ℚ) / 713, (3 : ℚ) / 401, (4 : ℚ) / 401, (16 : ℚ) / 1203, (64 : ℚ) / 3609], (24465 : ℚ) / 88, ⟨556, 18, (1 : ℚ) / 44⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776], (13353 : ℚ) / 49, ⟨545, 18, (1 : ℚ) / 49⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (7 : ℚ) / 776], (41051 : ℚ) / 150, ⟨547, 18, (26 : ℚ) / 75⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1295044 : ℚ) / 34398225], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451, (4 : ℚ) / 185], (17200 : ℚ) / 63, ⟨546, 18, (2 : ℚ) / 63⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (15 : ℚ) / 1261, (20 : ℚ) / 1261], (52001 : ℚ) / 188, ⟨553, 18, (19 : ℚ) / 94⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (9 : ℚ) / 1153, (12 : ℚ) / 1153, (16 : ℚ) / 1153], (31811 : ℚ) / 116, ⟨548, 18, (27 : ℚ) / 58⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225, (1295044 : ℚ) / 34398225], [(2 : ℚ) / 3155, (6 : ℚ) / 1051, (3 : ℚ) / 394, (2 : ℚ) / 197, (8 : ℚ) / 591], (28191 : ℚ) / 103, ⟨547, 18, (41 : ℚ) / 103⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451], (6453 : ℚ) / 25, ⟨516, 18, (6 : ℚ) / 25⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451], (14497 : ℚ) / 55, ⟨527, 18, (9 : ℚ) / 55⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1085764 : ℚ) / 43362225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (27 : ℚ) / 1781], (114799 : ℚ) / 436, ⟨526, 18, (131 : ℚ) / 218⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (7 : ℚ) / 838, (9 : ℚ) / 808], (18169 : ℚ) / 69, ⟨526, 18, (44 : ℚ) / 69⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (1085764 : ℚ) / 43362225], [(2 : ℚ) / 3155, (2 : ℚ) / 337, (8 : ℚ) / 1011, (9 : ℚ) / 853], (5052 : ℚ) / 19, ⟨531, 18, (15 : ℚ) / 19⟩⟩
]

theorem cells_14_BG_baseLcm_i6_ok_p1 :
    (cells_14_BG_baseLcm_i6.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i6_ok_p2 :
    (cells_14_BG_baseLcm_i6.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i6_ok :
    cells_14_BG_baseLcm_i6.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i6 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i6_ok_p1 cells_14_BG_baseLcm_i6_ok_p2

def cells_14_BG_baseLcm_i7 : List CellRow := [
  ⟨3, 10, 45, (78400 : ℚ) / 3079, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418, (37 : ℚ) / 796, (15 : ℚ) / 242, (24 : ℚ) / 281], (23795 : ℚ) / 82, ⟨580, 18, (15 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (78400 : ℚ) / 3079, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (6 : ℚ) / 197, (8 : ℚ) / 197, (15 : ℚ) / 277, (24 : ℚ) / 281], (17849 : ℚ) / 62, ⟨575, 18, (24 : ℚ) / 31⟩⟩,
  ⟨3, 10, 45, (78400 : ℚ) / 3079, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (8 : ℚ) / 383, (10 : ℚ) / 359, (40 : ℚ) / 1077, (7 : ℚ) / 136, (24 : ℚ) / 281], (27425 : ℚ) / 96, ⟨571, 18, (17 : ℚ) / 48⟩⟩,
  ⟨3, 10, 45, (78400 : ℚ) / 3079, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225, (2292196 : ℚ) / 9272025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (7 : ℚ) / 481, (15 : ℚ) / 773, (14 : ℚ) / 541, (52 : ℚ) / 1507, (7 : ℚ) / 136, (24 : ℚ) / 281], (12182 : ℚ) / 43, ⟨566, 18, (26 : ℚ) / 43⟩⟩,
  ⟨4, 9, 99, (1552320 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418, (11 : ℚ) / 470, (41 : ℚ) / 482], (3431 : ℚ) / 12, ⟨571, 18, (5 : ℚ) / 6⟩⟩,
  ⟨4, 9, 315, (4939200 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418, (37 : ℚ) / 796, (15 : ℚ) / 242], (14863 : ℚ) / 51, ⟨582, 18, (44 : ℚ) / 51⟩⟩,
  ⟨4, 9, 366, (5738880 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (6 : ℚ) / 197, (8 : ℚ) / 197, (15 : ℚ) / 277], (12478 : ℚ) / 43, ⟨580, 18, (16 : ℚ) / 43⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (8 : ℚ) / 383, (10 : ℚ) / 359, (40 : ℚ) / 1077, (7 : ℚ) / 136], (180111 : ℚ) / 620, ⟨581, 18, (1 : ℚ) / 310⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (7 : ℚ) / 481, (15 : ℚ) / 773, (14 : ℚ) / 541, (52 : ℚ) / 1507, (7 : ℚ) / 136], (93795 : ℚ) / 326, ⟨575, 18, (70 : ℚ) / 163⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (16 : ℚ) / 1553, (9 : ℚ) / 655, (12 : ℚ) / 655, (15 : ℚ) / 614, (4 : ℚ) / 119, (7 : ℚ) / 136], (23067727 : ℚ) / 80896, ⟨570, 20, (12367 : ℚ) / 40448⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 679, (13 : ℚ) / 1324, (13 : ℚ) / 993, (7 : ℚ) / 401, (11 : ℚ) / 470, (4 : ℚ) / 119, (7 : ℚ) / 136], (24691 : ℚ) / 87, ⟨567, 18, (53 : ℚ) / 87⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 13861, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625, (2079364 : ℚ) / 12852225], [(2 : ℚ) / 3155, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541, (21 : ℚ) / 1217, (11 : ℚ) / 470, (4 : ℚ) / 119, (7 : ℚ) / 136], (41375 : ℚ) / 146, ⟨566, 18, (57 : ℚ) / 73⟩⟩,
  ⟨5, 8, 1875, (9800000 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418, (11 : ℚ) / 470], (53527 : ℚ) / 182, ⟨588, 18, (19 : ℚ) / 91⟩⟩,
  ⟨5, 8, 1491, (7792960 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418, (11 : ℚ) / 470], (854101 : ℚ) / 2920, ⟨585, 18, (1 : ℚ) / 1460⟩⟩,
  ⟨5, 8, 3675, (19208000 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418, (13 : ℚ) / 228], (16092 : ℚ) / 55, ⟨585, 18, (9 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5145, (26891200 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (11 : ℚ) / 348, (11 : ℚ) / 261], (49743 : ℚ) / 170, ⟨585, 18, (18 : ℚ) / 85⟩⟩,
  ⟨5, 8, 6075, (31752000 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (8 : ℚ) / 383, (10 : ℚ) / 359, (40 : ℚ) / 1077], (49593 : ℚ) / 170, ⟨583, 18, (38 : ℚ) / 85⟩⟩,
  ⟨5, 8, 5775, (30184000 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (7 : ℚ) / 481, (15 : ℚ) / 773, (14 : ℚ) / 541, (52 : ℚ) / 1507], (47973 : ℚ) / 166, ⟨577, 18, (82 : ℚ) / 83⟩⟩,
  ⟨5, 8, 5775, (30184000 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (16 : ℚ) / 1553, (9 : ℚ) / 655, (12 : ℚ) / 655, (15 : ℚ) / 614, (4 : ℚ) / 119], (14608 : ℚ) / 51, ⟨572, 18, (44 : ℚ) / 51⟩⟩,
  ⟨5, 8, 6435, (33633600 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 679, (13 : ℚ) / 1324, (13 : ℚ) / 993, (7 : ℚ) / 401, (11 : ℚ) / 470, (4 : ℚ) / 119], (17365 : ℚ) / 61, ⟨569, 18, (21 : ℚ) / 61⟩⟩,
  ⟨5, 8, 7605, (39748800 : ℚ) / 2311, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225, (75076 : ℚ) / 680625], [(2 : ℚ) / 3155, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541, (21 : ℚ) / 1217, (11 : ℚ) / 470, (4 : ℚ) / 119], (35393 : ℚ) / 124, ⟨570, 18, (53 : ℚ) / 62⟩⟩,
  ⟨6, 7, 21875, (1715000000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418], (28397 : ℚ) / 98, ⟨579, 18, (26 : ℚ) / 49⟩⟩,
  ⟨6, 7, 25725, (2016840000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (7 : ℚ) / 418], (2909 : ℚ) / 10, ⟨581, 18, (4 : ℚ) / 5⟩⟩,
  ⟨6, 7, 84035, (6588344000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578, (11 : ℚ) / 274], (31065 : ℚ) / 106, ⟨586, 18, (7 : ℚ) / 53⟩⟩,
  ⟨6, 7, 77175, (6050520000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (14 : ℚ) / 625, (27 : ℚ) / 904], (50501 : ℚ) / 174, ⟨580, 18, (41 : ℚ) / 87⟩⟩,
  ⟨6, 7, 76545, (6001128000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (7 : ℚ) / 474, (9 : ℚ) / 457, (12 : ℚ) / 457], (13534 : ℚ) / 47, ⟨575, 18, (43 : ℚ) / 47⟩⟩,
  ⟨6, 7, 77175, (6050520000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (16 : ℚ) / 1553, (9 : ℚ) / 655, (12 : ℚ) / 655, (15 : ℚ) / 614], (7425 : ℚ) / 26, ⟨571, 18, (2 : ℚ) / 13⟩⟩,
  ⟨6, 7, 81081, (6356750400 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 679, (13 : ℚ) / 1324, (13 : ℚ) / 993, (7 : ℚ) / 401, (11 : ℚ) / 470], (30041 : ℚ) / 106, ⟨566, 18, (43 : ℚ) / 53⟩⟩,
  ⟨6, 7, 98865, (7751016000 : ℚ) / 17593, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025, (324 : ℚ) / 4225], [(2 : ℚ) / 3155, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541, (21 : ℚ) / 1217, (11 : ℚ) / 470], (59151 : ℚ) / 208, ⟨568, 18, (79 : ℚ) / 104⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578], (30629 : ℚ) / 110, ⟨556, 18, (49 : ℚ) / 55⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (7 : ℚ) / 578], (15867 : ℚ) / 55, ⟨576, 18, (54 : ℚ) / 55⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139, (20 : ℚ) / 693], (13809 : ℚ) / 49, ⟨563, 18, (31 : ℚ) / 49⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (13 : ℚ) / 813, (9 : ℚ) / 422], (12457 : ℚ) / 44, ⟨566, 18, (5 : ℚ) / 22⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (4 : ℚ) / 379, (16 : ℚ) / 1137, (7 : ℚ) / 373], (32009 : ℚ) / 114, ⟨561, 18, (32 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (5 : ℚ) / 679, (13 : ℚ) / 1324, (13 : ℚ) / 993, (7 : ℚ) / 401], (46275 : ℚ) / 166, ⟨557, 18, (44 : ℚ) / 83⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025, (5924356 : ℚ) / 111197025], [(2 : ℚ) / 3155, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541, (21 : ℚ) / 1217], (30687 : ℚ) / 110, ⟨557, 18, (52 : ℚ) / 55⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139], (26771 : ℚ) / 98, ⟨546, 18, (17 : ℚ) / 49⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(2 : ℚ) / 3155, (5 : ℚ) / 1363, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (36 : ℚ) / 4139], (28531 : ℚ) / 104, ⟨548, 18, (35 : ℚ) / 52⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (568516 : ℚ) / 15563025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151, (5 : ℚ) / 243], (17501 : ℚ) / 64, ⟨546, 18, (29 : ℚ) / 32⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (7 : ℚ) / 613, (3 : ℚ) / 197], (9933859 : ℚ) / 35840, ⟨554, 20, (6179 : ℚ) / 17920⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (7 : ℚ) / 929, (15 : ℚ) / 1493, (11 : ℚ) / 821], (50045 : ℚ) / 182, ⟨549, 18, (86 : ℚ) / 91⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225, (568516 : ℚ) / 15563025], [(2 : ℚ) / 3155, (5 : ℚ) / 903, (7 : ℚ) / 948, (7 : ℚ) / 711, (17 : ℚ) / 1295], (14277 : ℚ) / 52, ⟨549, 18, (3 : ℚ) / 26⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151], (4906 : ℚ) / 19, ⟨516, 18, (8 : ℚ) / 19⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151], (15293 : ℚ) / 58, ⟨527, 18, (10 : ℚ) / 29⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (268324 : ℚ) / 10989225], [(2 : ℚ) / 3155, (2 : ℚ) / 505, (3 : ℚ) / 568, (5 : ℚ) / 344], (52719 : ℚ) / 200, ⟨527, 18, (19 : ℚ) / 100⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(2 : ℚ) / 3155, (3 : ℚ) / 611, (3 : ℚ) / 371, (4 : ℚ) / 371], (8177 : ℚ) / 31, ⟨527, 18, (17 : ℚ) / 31⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (268324 : ℚ) / 10989225], [(2 : ℚ) / 3155, (8 : ℚ) / 1383, (17 : ℚ) / 2204, (17 : ℚ) / 1653], (31439 : ℚ) / 118, ⟨532, 18, (51 : ℚ) / 59⟩⟩
]

theorem cells_14_BG_baseLcm_i7_ok_p1 :
    (cells_14_BG_baseLcm_i7.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i7_ok_p2 :
    (cells_14_BG_baseLcm_i7.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i7_ok :
    cells_14_BG_baseLcm_i7.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i7 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i7_ok_p1 cells_14_BG_baseLcm_i7_ok_p2

def cells_14_BG_baseLcm_i8 : List CellRow := [
  ⟨3, 10, 45, (15680 : ℚ) / 949, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025, (357604 : ℚ) / 1625625], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (19 : ℚ) / 469, (39 : ℚ) / 722, (17 : ℚ) / 229], (25055 : ℚ) / 86, ⟨582, 18, (29 : ℚ) / 43⟩⟩,
  ⟨3, 10, 45, (15680 : ℚ) / 949, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025, (357604 : ℚ) / 1625625], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (3 : ℚ) / 112, (1 : ℚ) / 28, (1 : ℚ) / 21, (17 : ℚ) / 229], (37031 : ℚ) / 128, ⟨578, 18, (39 : ℚ) / 64⟩⟩,
  ⟨3, 10, 45, (15680 : ℚ) / 949, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025, (357604 : ℚ) / 1625625], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (5 : ℚ) / 267, (20 : ℚ) / 801, (27 : ℚ) / 811, (19 : ℚ) / 428, (17 : ℚ) / 229], (10911 : ℚ) / 38, ⟨574, 18, (5 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (15680 : ℚ) / 949, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025, (357604 : ℚ) / 1625625], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 743, (18 : ℚ) / 1003, (19 : ℚ) / 794, (38 : ℚ) / 1191, (77 : ℚ) / 1810, (17 : ℚ) / 229], (27628 : ℚ) / 97, ⟨569, 18, (63 : ℚ) / 97⟩⟩,
  ⟨4, 9, 99, (6468 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185, (7 : ℚ) / 96], (24007 : ℚ) / 84, ⟨571, 18, (25 : ℚ) / 42⟩⟩,
  ⟨4, 9, 315, (20580 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (19 : ℚ) / 469, (39 : ℚ) / 722], (12539 : ℚ) / 43, ⟨583, 18, (9 : ℚ) / 43⟩⟩,
  ⟨4, 9, 366, (23912 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (3 : ℚ) / 112, (1 : ℚ) / 28, (1 : ℚ) / 21], (28481 : ℚ) / 98, ⟨581, 18, (12 : ℚ) / 49⟩⟩,
  ⟨4, 9, 525, (34300 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (5 : ℚ) / 267, (20 : ℚ) / 801, (27 : ℚ) / 811, (19 : ℚ) / 428], (57613 : ℚ) / 198, ⟨581, 18, (94 : ℚ) / 99⟩⟩,
  ⟨4, 9, 495, (32340 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 743, (18 : ℚ) / 1003, (19 : ℚ) / 794, (38 : ℚ) / 1191, (77 : ℚ) / 1810], (23637 : ℚ) / 82, ⟨576, 18, (21 : ℚ) / 41⟩⟩,
  ⟨4, 9, 495, (32340 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (1 : ℚ) / 32, (1 : ℚ) / 24], (30299 : ℚ) / 106, ⟨571, 18, (36 : ℚ) / 53⟩⟩,
  ⟨4, 9, 585, (38220 : ℚ) / 89, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (5 : ℚ) / 1111, (2 : ℚ) / 285, (8 : ℚ) / 855, (13 : ℚ) / 1042, (9 : ℚ) / 541, (12 : ℚ) / 541, (1 : ℚ) / 32, (1 : ℚ) / 24], (9125 : ℚ) / 32, ⟨570, 18, (5 : ℚ) / 16⟩⟩,
  ⟨4, 9, 585, (38220 : ℚ) / 89, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225, (8099716 : ℚ) / 55577025], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (1 : ℚ) / 32, (1 : ℚ) / 24], (75962 : ℚ) / 267, ⟨569, 18, (1 : ℚ) / 267⟩⟩,
  ⟨5, 8, 1875, (49000000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185], (53309 : ℚ) / 182, ⟨585, 18, (74 : ℚ) / 91⟩⟩,
  ⟨5, 8, 1491, (38964800 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (4 : ℚ) / 185], (12526 : ℚ) / 43, ⟨582, 18, (26 : ℚ) / 43⟩⟩,
  ⟨5, 8, 3675, (96040000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578, (11 : ℚ) / 207], (44281 : ℚ) / 152, ⟨582, 18, (49 : ℚ) / 76⟩⟩,
  ⟨5, 8, 5145, (134456000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (21 : ℚ) / 713, (28 : ℚ) / 713], (373489 : ℚ) / 1282, ⟨582, 18, (427 : ℚ) / 641⟩⟩,
  ⟨5, 8, 6075, (158760000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (5 : ℚ) / 257, (11 : ℚ) / 424, (11 : ℚ) / 318], (23519 : ℚ) / 81, ⟨580, 18, (58 : ℚ) / 81⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (8 : ℚ) / 587, (32 : ℚ) / 1761, (11 : ℚ) / 454, (17 : ℚ) / 526], (21013 : ℚ) / 73, ⟨575, 18, (51 : ℚ) / 73⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (11 : ℚ) / 349], (19705 : ℚ) / 69, ⟨571, 18, (11 : ℚ) / 69⟩⟩,
  ⟨5, 8, 6435, (168168000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (5 : ℚ) / 1111, (2 : ℚ) / 285, (8 : ℚ) / 855, (13 : ℚ) / 1042, (9 : ℚ) / 541, (12 : ℚ) / 541, (11 : ℚ) / 349], (18207 : ℚ) / 64, ⟨568, 18, (31 : ℚ) / 32⟩⟩,
  ⟨5, 8, 7605, (198744000 : ℚ) / 17807, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (91204 : ℚ) / 874225], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729, (11 : ℚ) / 349], (383039 : ℚ) / 1344, ⟨569, 18, (671 : ℚ) / 672⟩⟩,
  ⟨6, 7, 21875, (10718750 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578], (17575 : ℚ) / 61, ⟨576, 18, (14 : ℚ) / 61⟩⟩,
  ⟨6, 7, 25725, (12605250 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 578], (274787 : ℚ) / 950, ⟨578, 18, (237 : ℚ) / 475⟩⟩,
  ⟨6, 7, 84035, (41177150 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677, (9 : ℚ) / 242], (22441 : ℚ) / 77, ⟨582, 18, (68 : ℚ) / 77⟩⟩,
  ⟨6, 7, 77175, (37815750 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (7 : ℚ) / 337, (10 : ℚ) / 361], (16735 : ℚ) / 58, ⟨577, 18, (2 : ℚ) / 29⟩⟩,
  ⟨6, 7, 76545, (37507050 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (64741 : ℚ) / 226, ⟨572, 18, (105 : ℚ) / 113⟩⟩,
  ⟨6, 7, 77175, (37815750 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (19622 : ℚ) / 69, ⟨568, 18, (52 : ℚ) / 69⟩⟩,
  ⟨6, 7, 81081, (39729690 : ℚ) / 167, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (5 : ℚ) / 1111, (2 : ℚ) / 285, (8 : ℚ) / 855, (13 : ℚ) / 1042, (9 : ℚ) / 541, (12 : ℚ) / 541], (6506 : ℚ) / 23, ⟨565, 18, (17 : ℚ) / 23⟩⟩,
  ⟨6, 7, 98865, (48443850 : ℚ) / 167, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1590, (1 : ℚ) / 192, (1 : ℚ) / 144, (1 : ℚ) / 108, (1 : ℚ) / 81, (4 : ℚ) / 243, (16 : ℚ) / 729], (16449 : ℚ) / 58, ⟨567, 18, (6 : ℚ) / 29⟩⟩,
  ⟨7, 6, 180075, (941192000 : ℚ) / 891, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677], (66303 : ℚ) / 238, ⟨557, 18, (20 : ℚ) / 119⟩⟩,
  ⟨7, 6, 756315, (1317668800 : ℚ) / 297, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (4 : ℚ) / 1103, (5 : ℚ) / 1034, (10 : ℚ) / 1551, (22 : ℚ) / 2559, (88 : ℚ) / 7677], (7793 : ℚ) / 27, ⟨577, 18, (7 : ℚ) / 27⟩⟩,
  ⟨7, 6, 694575, (134456000 : ℚ) / 33, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039, (17 : ℚ) / 633], (8174 : ℚ) / 29, ⟨563, 18, (21 : ℚ) / 29⟩⟩,
  ⟨7, 6, 1188495, (188238400 : ℚ) / 27, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (4 : ℚ) / 265, (16 : ℚ) / 795], (13317 : ℚ) / 47, ⟨566, 18, (32 : ℚ) / 47⟩⟩,
  ⟨7, 6, 1188495, (188238400 : ℚ) / 27, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (13781 : ℚ) / 49, ⟨562, 18, (24 : ℚ) / 49⟩⟩,
  ⟨7, 6, 1240029, (80015040 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (5 : ℚ) / 1111, (5 : ℚ) / 704, (5 : ℚ) / 528, (5 : ℚ) / 396, (5 : ℚ) / 297], (13711 : ℚ) / 49, ⟨559, 18, (31 : ℚ) / 49⟩⟩,
  ⟨7, 6, 1355211, (7949760 : ℚ), [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1590, (5 : ℚ) / 954, (10 : ℚ) / 1431, (13 : ℚ) / 1395, (23 : ℚ) / 1851, (53 : ℚ) / 3199], (80029 : ℚ) / 286, ⟨559, 18, (92 : ℚ) / 143⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039], (19954 : ℚ) / 73, ⟨546, 18, (50 : ℚ) / 73⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (3 : ℚ) / 821, (4 : ℚ) / 821, (14 : ℚ) / 2155, (9 : ℚ) / 1039], (24431 : ℚ) / 89, ⟨549, 18, (1 : ℚ) / 89⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962, (10 : ℚ) / 509], (7667 : ℚ) / 28, ⟨547, 18, (9 : ℚ) / 14⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (4 : ℚ) / 363, (16 : ℚ) / 1089], (22773 : ℚ) / 82, ⟨555, 18, (18 : ℚ) / 41⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (5 : ℚ) / 1111, (14 : ℚ) / 1889, (51 : ℚ) / 5161, (68 : ℚ) / 5161], (20423 : ℚ) / 74, ⟨551, 18, (36 : ℚ) / 37⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1590, (5 : ℚ) / 927, (20 : ℚ) / 2781, (7 : ℚ) / 730, (5 : ℚ) / 391], (17347 : ℚ) / 63, ⟨550, 18, (44 : ℚ) / 63⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (13171 : ℚ) / 51, ⟨516, 18, (26 : ℚ) / 51⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1590, (3 : ℚ) / 805, (4 : ℚ) / 805, (13 : ℚ) / 1962], (15823 : ℚ) / 60, ⟨527, 18, (13 : ℚ) / 30⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (3 : ℚ) / 757, (4 : ℚ) / 757, (7 : ℚ) / 485], (38499 : ℚ) / 146, ⟨527, 18, (28 : ℚ) / 73⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1800964 : ℚ) / 351000225, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (5 : ℚ) / 1111, (3 : ℚ) / 365, (4 : ℚ) / 365], (33819 : ℚ) / 128, ⟨528, 18, (27 : ℚ) / 64⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1590, (5 : ℚ) / 868, (5 : ℚ) / 651, (11 : ℚ) / 1074], (28257 : ℚ) / 106, ⟨533, 18, (8 : ℚ) / 53⟩⟩
]

theorem cells_14_BG_baseLcm_i8_ok_p1 :
    (cells_14_BG_baseLcm_i8.take 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i8_ok_p2 :
    (cells_14_BG_baseLcm_i8.drop 23).all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  decide +kernel

theorem cells_14_BG_baseLcm_i8_ok :
    cells_14_BG_baseLcm_i8.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true :=
  StagedCells.list_all_of_split 23 cells_14_BG_baseLcm_i8 (checkCellRow 14 B_scen_14_BG_baseLcm) cells_14_BG_baseLcm_i8_ok_p1 cells_14_BG_baseLcm_i8_ok_p2

def tables_14_BG_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (2 : ℚ), cells_14_BG_baseLcm_i0⟩,
  ⟨(2 : ℚ), (19 : ℚ) / 8, cells_14_BG_baseLcm_i1⟩,
  ⟨(19 : ℚ) / 8, (43 : ℚ) / 16, cells_14_BG_baseLcm_i2⟩,
  ⟨(43 : ℚ) / 16, (11 : ℚ) / 4, cells_14_BG_baseLcm_i3⟩,
  ⟨(11 : ℚ) / 4, (45 : ℚ) / 16, cells_14_BG_baseLcm_i4⟩,
  ⟨(45 : ℚ) / 16, (47 : ℚ) / 16, cells_14_BG_baseLcm_i5⟩,
  ⟨(47 : ℚ) / 16, (51 : ℚ) / 16, cells_14_BG_baseLcm_i6⟩,
  ⟨(51 : ℚ) / 16, (61 : ℚ) / 16, cells_14_BG_baseLcm_i7⟩,
  ⟨(61 : ℚ) / 16, (7 : ℚ), cells_14_BG_baseLcm_i8⟩
]

theorem tables_14_BG_baseLcm_cover :
    checkWCover 14 (tables_14_BG_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_BG_baseLcm_all_ok :
    ∀ t ∈ tables_14_BG_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_BG_baseLcm) = true := by
  intro t ht
  simp only [tables_14_BG_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_14_BG_baseLcm_i0_ok
  · exact cells_14_BG_baseLcm_i1_ok
  · exact cells_14_BG_baseLcm_i2_ok
  · exact cells_14_BG_baseLcm_i3_ok
  · exact cells_14_BG_baseLcm_i4_ok
  · exact cells_14_BG_baseLcm_i5_ok
  · exact cells_14_BG_baseLcm_i6_ok
  · exact cells_14_BG_baseLcm_i7_ok
  · exact cells_14_BG_baseLcm_i8_ok

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `BG/baseLcm/p_gt_15`
    (`D = 360360`, `B_scen = 294.1176`, `B_target = 294.1236`,
    `59` primes in `[17..313]`). -/
    theorem lonelyRunnerPosInt_W_14_BG_baseLcm_p_gt_15 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
(hD : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_14_BG_baseLcm_p_gt_15.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_14_BG_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_14 : ℝ) →
          (∀ q ∈ primes_14_BG_baseLcm_p_gt_15.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_14_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_14 tables_14_BG_baseLcm
        StagedCellsLow.B_allok_14 B_target_14_BG_baseLcm B_scen_14_BG_baseLcm 360360 B_target_14_BG_baseLcm primes_14_BG_baseLcm_p_gt_15
        295 1 87 100 modulus_14_BG_baseLcm_p_gt_15 primes_14_BG_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_BG_baseLcm
        StagedCellsLow.allokCells_ok_14 tables_14_BG_baseLcm_cover tables_14_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `BG/baseLcm/B211`
    (`D = 360360`, `B_scen = 294.1176`, `B_target = 294.1236`,
    `49` primes in `[211..499]`). -/
    theorem lonelyRunnerPosInt_W_14_BG_baseLcm_B211 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
(hD : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_14_BG_baseLcm_B211.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_14_BG_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_14 : ℝ) →
          (∀ q ∈ primes_14_BG_baseLcm_B211.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_14_BG_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.allokCells_14 tables_14_BG_baseLcm
        StagedCellsLow.B_allok_14 B_target_14_BG_baseLcm B_scen_14_BG_baseLcm 360360 B_target_14_BG_baseLcm primes_14_BG_baseLcm_B211
        295 1 87 100 modulus_14_BG_baseLcm_B211 primes_14_BG_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_BG_baseLcm
        StagedCellsLow.allokCells_ok_14 tables_14_BG_baseLcm_cover tables_14_BG_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_BG_baseLcm

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n11`) -/

section OrbitAudits

theorem capAudit_11_r2_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 4 = some 0 := by
  decide +kernel

theorem capAudit_11_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 4 = some 0 := by
  decide +kernel

theorem capAudit_11_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 5 = some 0 := by
  decide +kernel

theorem capAudit_11_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 6 = some 0 := by
  decide +kernel

theorem capAudit_11_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 4 5 = some 55 := by
  decide +kernel

theorem capAudit_11_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 4 6 = some 0 := by
  decide +kernel

theorem capAudit_11_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 4 7 = some 600 := by
  decide +kernel

theorem capAudit_11_r2_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 5 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 7 = some 0 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 11`: `0`. -/
end OrbitAudits

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n12`) -/

section OrbitAudits

theorem capAudit_12_r2_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 4 = some 0 := by
  decide +kernel

theorem capAudit_12_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 4 = some 0 := by
  decide +kernel

theorem capAudit_12_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 5 = some 0 := by
  decide +kernel

theorem capAudit_12_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 6 = some 0 := by
  decide +kernel

theorem capAudit_12_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 4 5 = some 55 := by
  decide +kernel

theorem capAudit_12_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 4 6 = some 0 := by
  decide +kernel

theorem capAudit_12_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 4 7 = some 470 := by
  decide +kernel

theorem capAudit_12_r2_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 5 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 6 = some 0 := by
  decide +kernel

theorem capAudit_12_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 5 7 = some 2399 := by
  decide +kernel

theorem capAudit_12_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 4 8 = some 525 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 12`: `0`. -/
end OrbitAudits

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n13`) -/

section OrbitAudits

theorem capAudit_13_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 4 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 5 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 6 = some 0 := by
  decide +kernel

theorem capAudit_13_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 4 5 = some 55 := by
  decide +kernel

theorem capAudit_13_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 4 6 = some 0 := by
  decide +kernel

theorem capAudit_13_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 4 7 = some 308 := by
  decide +kernel

theorem capAudit_13_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 4 8 = some 441 := by
  decide +kernel

theorem capAudit_13_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 7 = some 57 := by
  decide +kernel

theorem capAudit_13_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 5 7 = some 2208 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 13`: `0`. -/
end OrbitAudits

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n14`) -/

section OrbitAudits

theorem capAudit_14_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 4 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 5 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 6 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 5 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 6 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 7 = some 99 := by
  decide +kernel

theorem capAudit_14_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 8 = some 315 := by
  decide +kernel

theorem capAudit_14_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 7 = some 0 := by
  decide +kernel

theorem capAudit_14_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 5 7 = some 1491 := by
  decide +kernel

theorem capAudit_14_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 9 = some 366 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 14`: `0`. -/
end OrbitAudits

end LonelyRunner.StagedCellsWLowBG
