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
# W-Sliced Track G (Sound ∀ s < j, Clean `genumCaps*_clean`) Staged Cell Certificates & PDD-Sharp PD Verification (`k = 12..15`, `n = 11..14`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Generated deterministically from `scripts/staged_cells_w_low_data.json` by
`scripts/emit_staged_cells_w_low_lean.py`.

Contains purely kernel-checked (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.StagedCellsWLowG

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

/-! ## §3  W-Sliced Track `G` (`GenumCapsLow`) Stage-2 Tables, Witnesses & `LonelyRunnerPosInt` Endpoints -/

/-! ### `n = 11` (`k = 12`) Track `G` / `baseLcm` (`D = 27720`, `B_scen = 180.0238`, `B_target = 180.0277`, `5` intervals) -/

section Track_11_G_baseLcm

def B_scen_11_G_baseLcm : ℚ := (7561 : ℚ) / 42
def B_target_11_G_baseLcm : ℚ := (1800277 : ℚ) / 10000
theorem B_scen_le_target_11_G_baseLcm : B_scen_11_G_baseLcm ≤ B_target_11_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_12` (`39` primes, `[13..199]`). -/
def primes_11_G_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 191, 197, 199
]
def NQ_11_G_baseLcm_p_gt_12 : ℕ := 96659022369518762797369796285726106446291767058642139629480360547562867547
def modulus_11_G_baseLcm_p_gt_12 : ℕ := 2679388100083060104743090753040327670691207782865560110529195594378442688402840

theorem primes_11_G_baseLcm_p_gt_12_prod_eq : (primes_11_G_baseLcm_p_gt_12.prod : ℕ) = NQ_11_G_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_G_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 181 1 97 100 modulus_11_G_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_p_gt_12 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 181 1 97 100 modulus_11_G_baseLcm_p_gt_12
    primes_11_G_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B47` (`36` primes, `[47..239]`). -/
def primes_11_G_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 239
]
def NQ_11_G_baseLcm_B47 : ℕ := 1521955378993872337377294619285190675154381907197686590066100681956137376043
def modulus_11_G_baseLcm_B47 : ℕ := 42188603105710141192098606846585485515279466467519872276632310903824128063911960

theorem primes_11_G_baseLcm_B47_prod_eq : (primes_11_G_baseLcm_B47.prod : ℕ) = NQ_11_G_baseLcm_B47 := by decide +kernel

theorem primes_11_G_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 181 1 97 100 modulus_11_G_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B47 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 181 1 97 100 modulus_11_G_baseLcm_B47
    primes_11_G_baseLcm_B47_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B137` (`32` primes, `[137..311]`). -/
def primes_11_G_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311
]
def NQ_11_G_baseLcm_B137 : ℕ := 371050135773072183173603421545293047846486740373564243612520331884726384859
def modulus_11_G_baseLcm_B137 : ℕ := 10285509763629560917572286845235523286304612443155200832939063599844615388291480

theorem primes_11_G_baseLcm_B137_prod_eq : (primes_11_G_baseLcm_B137.prod : ℕ) = NQ_11_G_baseLcm_B137 := by decide +kernel

theorem primes_11_G_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 181 1 97 100 modulus_11_G_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B137 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 181 1 97 100 modulus_11_G_baseLcm_B137
    primes_11_G_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_G_baseLcm_i0 : List CellRow := [
  ⟨2, 8, 9, (9680 : ℚ) / 421, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (15 : ℚ) / 259], (16009 : ℚ) / 89, ⟨359, 18, (67 : ℚ) / 89⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 133, (15 : ℚ) / 136], (18183 : ℚ) / 104, ⟨349, 18, (35 : ℚ) / 52⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291], (10117 : ℚ) / 58, ⟨348, 18, (25 : ℚ) / 29⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (9 : ℚ) / 94], (19943 : ℚ) / 114, ⟨349, 18, (50 : ℚ) / 57⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (31 : ℚ) / 599, (57 : ℚ) / 826], (17477 : ℚ) / 102, ⟨342, 18, (35 : ℚ) / 51⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (12 : ℚ) / 359, (16 : ℚ) / 359, (23 : ℚ) / 387], (28493 : ℚ) / 168, ⟨339, 18, (17 : ℚ) / 84⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409, (15 : ℚ) / 259], (9935 : ℚ) / 59, ⟨336, 18, (46 : ℚ) / 59⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291, (15 : ℚ) / 259], (7137 : ℚ) / 43, ⟨331, 18, (41 : ℚ) / 43⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (15 : ℚ) / 259], (6060 : ℚ) / 37, ⟨327, 18, (21 : ℚ) / 37⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40], (8031 : ℚ) / 49, ⟨327, 18, (39 : ℚ) / 49⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40], (8444 : ℚ) / 49, ⟨344, 18, (32 : ℚ) / 49⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (13 : ℚ) / 207], (32405 : ℚ) / 194, ⟨334, 18, (7 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (14 : ℚ) / 411, (56 : ℚ) / 1233], (8393 : ℚ) / 50, ⟨335, 18, (18 : ℚ) / 25⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409], (3341 : ℚ) / 20, ⟨334, 18, (1 : ℚ) / 10⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291], (9941 : ℚ) / 60, ⟨331, 18, (11 : ℚ) / 30⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291], (8133 : ℚ) / 50, ⟨325, 18, (8 : ℚ) / 25⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899], (13967 : ℚ) / 86, ⟨324, 18, (35 : ℚ) / 43⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899], (10841 : ℚ) / 66, ⟨328, 18, (17 : ℚ) / 33⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (59 : ℚ) / 1415], (22809 : ℚ) / 140, ⟨325, 18, (59 : ℚ) / 70⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (16 : ℚ) / 709, (30 : ℚ) / 997], (29271 : ℚ) / 178, ⟨328, 18, (79 : ℚ) / 89⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431], (11711 : ℚ) / 72, ⟨325, 18, (11 : ℚ) / 36⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40], (18517 : ℚ) / 116, ⟨319, 18, (15 : ℚ) / 58⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365], (8979 : ℚ) / 59, ⟨304, 18, (22 : ℚ) / 59⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365], (6625 : ℚ) / 42, ⟨315, 18, (10 : ℚ) / 21⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (11 : ℚ) / 398], (19559 : ℚ) / 124, ⟨315, 18, (29 : ℚ) / 62⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 343, (9 : ℚ) / 463], (8579 : ℚ) / 55, ⟨311, 18, (53 : ℚ) / 55⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899], (21881 : ℚ) / 140, ⟨312, 18, (41 : ℚ) / 70⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885], (5661 : ℚ) / 38, ⟨297, 18, (18 : ℚ) / 19⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885], (15637 : ℚ) / 104, ⟨300, 18, (37 : ℚ) / 52⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 404], (31241 : ℚ) / 204, ⟨306, 18, (29 : ℚ) / 102⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831], (11657 : ℚ) / 77, ⟨302, 18, (60 : ℚ) / 77⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/4]` (`B ≤ 179.8764`). -/
theorem cells_11_G_baseLcm_i0_ok :
            cells_11_G_baseLcm_i0.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i0_s4 : List CellRow := [
  ⟨2, 8, 9, (9680 : ℚ) / 421, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (15 : ℚ) / 259], (7754 : ℚ) / 43, ⟨360, 18, (28 : ℚ) / 43⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 133, (15 : ℚ) / 136], (1227 : ℚ) / 7, ⟨350, 18, (4 : ℚ) / 7⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291], (24833 : ℚ) / 142, ⟨349, 18, (54 : ℚ) / 71⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (9 : ℚ) / 94], (8594 : ℚ) / 49, ⟨350, 18, (38 : ℚ) / 49⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (31 : ℚ) / 599, (57 : ℚ) / 826], (22333 : ℚ) / 130, ⟨343, 18, (38 : ℚ) / 65⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (12 : ℚ) / 359, (16 : ℚ) / 359, (23 : ℚ) / 387], (37071 : ℚ) / 218, ⟨340, 18, (11 : ℚ) / 109⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409, (15 : ℚ) / 259], (19923 : ℚ) / 118, ⟨337, 18, (40 : ℚ) / 59⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291, (15 : ℚ) / 259], (8987 : ℚ) / 54, ⟨332, 18, (23 : ℚ) / 27⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(1 : ℚ) / 900, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 900, (11 : ℚ) / 1211, (9 : ℚ) / 743, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (15 : ℚ) / 259], (12985 : ℚ) / 79, ⟨328, 18, (58 : ℚ) / 79⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40], (11833 : ℚ) / 72, ⟨328, 18, (25 : ℚ) / 36⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40], (10021 : ℚ) / 58, ⟨345, 18, (16 : ℚ) / 29⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (13 : ℚ) / 207], (11389 : ℚ) / 68, ⟨334, 18, (33 : ℚ) / 34⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (14 : ℚ) / 411, (56 : ℚ) / 1233], (9257 : ℚ) / 55, ⟨336, 18, (34 : ℚ) / 55⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409], (185589 : ℚ) / 1108, ⟨334, 18, (553 : ℚ) / 554⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291], (16281 : ℚ) / 98, ⟨332, 18, (13 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 900, (11 : ℚ) / 1211, (9 : ℚ) / 743, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291], (6040 : ℚ) / 37, ⟨326, 18, (18 : ℚ) / 37⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899], (23777 : ℚ) / 146, ⟨325, 18, (52 : ℚ) / 73⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899], (9553 : ℚ) / 58, ⟨329, 18, (12 : ℚ) / 29⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365, (59 : ℚ) / 1415], (18951 : ℚ) / 116, ⟨326, 18, (43 : ℚ) / 58⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (16 : ℚ) / 709, (30 : ℚ) / 997], (16984 : ℚ) / 103, ⟨329, 18, (81 : ℚ) / 103⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431], (7992 : ℚ) / 49, ⟨326, 18, (10 : ℚ) / 49⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 900, (11 : ℚ) / 1211, (9 : ℚ) / 743, (15 : ℚ) / 899, (1 : ℚ) / 40], (820293 : ℚ) / 5120, ⟨320, 20, (1093 : ℚ) / 2560⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365], (18011 : ℚ) / 118, ⟨305, 18, (16 : ℚ) / 59⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (4 : ℚ) / 365], (2531 : ℚ) / 16, ⟨316, 18, (3 : ℚ) / 8⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885, (11 : ℚ) / 398], (11231 : ℚ) / 71, ⟨316, 18, (26 : ℚ) / 71⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 343, (9 : ℚ) / 463], (9073 : ℚ) / 58, ⟨312, 18, (25 : ℚ) / 29⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 900, (11 : ℚ) / 1211, (9 : ℚ) / 743, (15 : ℚ) / 899], (31689 : ℚ) / 202, ⟨313, 18, (76 : ℚ) / 101⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885], (32873 : ℚ) / 220, ⟨298, 18, (93 : ℚ) / 110⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884], [(1 : ℚ) / 900, (3 : ℚ) / 775, (12 : ℚ) / 1885], (17795 : ℚ) / 118, ⟨301, 18, (36 : ℚ) / 59⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 404], (10905 : ℚ) / 71, ⟨307, 18, (13 : ℚ) / 71⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 900, (11 : ℚ) / 1211, (9 : ℚ) / 743], (16717 : ℚ) / 110, ⟨303, 18, (52 : ℚ) / 55⟩⟩
]

theorem prevCells_11_G_baseLcm_i0_s4_ok :
    prevCells_11_G_baseLcm_i0_s4.all (checkCellRow 11 ((7754 : ℚ) / 43)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i0_s4 : List (ℕ × ℚ) := [(2, (32844728868966478 : ℚ)), (3, (10430610301793982 : ℚ)), (4, (4993377272135417 : ℚ)), (5, (903947945247767 : ℚ)), (6, (200040581152344 : ℚ)), (7, (64180611167143 : ℚ))]

theorem lam_11_G_baseLcm_i0_s4_ok_p1 :
    (prevCells_11_G_baseLcm_i0_s4.take 15).all (checkCellLambdaRow lam_11_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i0_s4_ok_p2 :
    (prevCells_11_G_baseLcm_i0_s4.drop 15).all (checkCellLambdaRow lam_11_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i0_s4_ok :
    prevCells_11_G_baseLcm_i0_s4.all (checkCellLambdaRow lam_11_G_baseLcm_i0_s4) = true :=
  StagedCells.list_all_of_split 15 prevCells_11_G_baseLcm_i0_s4 (checkCellLambdaRow lam_11_G_baseLcm_i0_s4) lam_11_G_baseLcm_i0_s4_ok_p1 lam_11_G_baseLcm_i0_s4_ok_p2

def dmaxW_11_G_baseLcm_i0_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 9, 141, 2, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨357, 18, (17 : ℚ) / 77⟩⟩,
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨336, 18, (47 : ℚ) / 57⟩⟩
]

theorem dmaxW_11_G_baseLcm_i0_s4_ok :
    dmaxW_11_G_baseLcm_i0_s4.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i0_s4) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i0_s4 : ℚ := (7754 : ℚ) / 43

def cells_11_G_baseLcm_i1 : List CellRow := [
  ⟨2, 8, 9, (145200 : ℚ) / 8237, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302], (43847 : ℚ) / 244, ⟨359, 18, (49 : ℚ) / 122⟩⟩,
  ⟨2, 8, 15, (242000 : ℚ) / 8237, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444, (1 : ℚ) / 4], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (12 : ℚ) / 491, (11 : ℚ) / 137, (44 : ℚ) / 411], (8560 : ℚ) / 49, ⟨349, 18, (19 : ℚ) / 49⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (20365 : ℚ) / 116, ⟨351, 18, (7 : ℚ) / 58⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (12 : ℚ) / 491, (15 : ℚ) / 161], (19721 : ℚ) / 112, ⟨352, 18, (9 : ℚ) / 56⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (13 : ℚ) / 258, (17 : ℚ) / 253], (44851 : ℚ) / 260, ⟨345, 18, (1 : ℚ) / 130⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259], (1537 : ℚ) / 9, ⟨341, 18, (5 : ℚ) / 9⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288, (17 : ℚ) / 302], (6443 : ℚ) / 38, ⟨339, 18, (2 : ℚ) / 19⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 214, (2 : ℚ) / 107, (8 : ℚ) / 321, (8 : ℚ) / 217, (17 : ℚ) / 302], (70855 : ℚ) / 424, ⟨334, 18, (47 : ℚ) / 212⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844, (225 : ℚ) / 1444], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217, (17 : ℚ) / 302], (19817 : ℚ) / 120, ⟨330, 18, (17 : ℚ) / 60⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (12 : ℚ) / 491], (19457 : ℚ) / 118, ⟨329, 18, (46 : ℚ) / 59⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (12 : ℚ) / 491], (58235 : ℚ) / 336, ⟨346, 18, (107 : ℚ) / 168⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (112225 : ℚ) / 1127844], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551, (16 : ℚ) / 261], (32599 : ℚ) / 194, ⟨336, 18, (7 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (16 : ℚ) / 481, (11 : ℚ) / 248], (19589 : ℚ) / 116, ⟨337, 18, (43 : ℚ) / 58⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (9 : ℚ) / 419, (11 : ℚ) / 384, (11 : ℚ) / 288], (20839 : ℚ) / 124, ⟨336, 18, (7 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 214, (2 : ℚ) / 107, (8 : ℚ) / 321, (8 : ℚ) / 217], (9833 : ℚ) / 59, ⟨333, 18, (19 : ℚ) / 59⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964, (112225 : ℚ) / 1127844], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (9 : ℚ) / 551, (12 : ℚ) / 491, (8 : ℚ) / 217], (10651 : ℚ) / 65, ⟨327, 18, (47 : ℚ) / 65⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551], (10123 : ℚ) / 62, ⟨326, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (9 : ℚ) / 551], (49042 : ℚ) / 297, ⟨330, 18, (74 : ℚ) / 297⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (212521 : ℚ) / 3392964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468, (17 : ℚ) / 417], (7207 : ℚ) / 44, ⟨327, 18, (13 : ℚ) / 22⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (14 : ℚ) / 635, (56 : ℚ) / 1905], (21821 : ℚ) / 132, ⟨330, 18, (41 : ℚ) / 66⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 214, (2 : ℚ) / 107, (8 : ℚ) / 321], (11281 : ℚ) / 69, ⟨326, 18, (68 : ℚ) / 69⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (212521 : ℚ) / 3392964], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (9 : ℚ) / 551, (12 : ℚ) / 491], (14141 : ℚ) / 88, ⟨321, 18, (17 : ℚ) / 44⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468], (9635 : ℚ) / 63, ⟨305, 18, (55 : ℚ) / 63⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (5 : ℚ) / 468], (6815 : ℚ) / 43, ⟨316, 18, (42 : ℚ) / 43⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647, (46 : ℚ) / 1703], (26623 : ℚ) / 168, ⟨316, 18, (79 : ℚ) / 84⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 492, (7 : ℚ) / 369], (21311 : ℚ) / 136, ⟨313, 18, (27 : ℚ) / 68⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (9 : ℚ) / 551], (8805 : ℚ) / 56, ⟨314, 18, (13 : ℚ) / 28⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647], (39191 : ℚ) / 262, ⟨299, 18, (22 : ℚ) / 131⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (22201 : ℚ) / 1988100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 647], (8907 : ℚ) / 59, ⟨301, 18, (55 : ℚ) / 59⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 415], (3536 : ℚ) / 23, ⟨307, 18, (11 : ℚ) / 23⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675], (12938 : ℚ) / 85, ⟨304, 18, (36 : ℚ) / 85⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 23/16]` (`B ≤ 179.7008`). -/
theorem cells_11_G_baseLcm_i1_ok :
            cells_11_G_baseLcm_i1.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i1_s2 : List CellRow := [
  ⟨2, 8, 9, (145200 : ℚ) / 8237, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (7 : ℚ) / 488, (7 : ℚ) / 366, (11 : ℚ) / 398, (11 : ℚ) / 266], (13433 : ℚ) / 72, ⟨373, 18, (5 : ℚ) / 36⟩⟩,
  ⟨2, 8, 15, (242000 : ℚ) / 8237, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (7 : ℚ) / 488, (7 : ℚ) / 366, (67 : ℚ) / 971, (24 : ℚ) / 191], (11407 : ℚ) / 64, ⟨356, 18, (15 : ℚ) / 32⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (7 : ℚ) / 488, (7 : ℚ) / 366, (11 : ℚ) / 398], (26387 : ℚ) / 146, ⟨361, 18, (34 : ℚ) / 73⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (7 : ℚ) / 488, (7 : ℚ) / 366, (67 : ℚ) / 971], (4533 : ℚ) / 25, ⟨362, 18, (16 : ℚ) / 25⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (946729 : ℚ) / 11410884, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (9 : ℚ) / 551, (10 : ℚ) / 271, (22 : ℚ) / 447], (1952 : ℚ) / 11, ⟨354, 18, (10 : ℚ) / 11⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (8 : ℚ) / 321, (11 : ℚ) / 331, (30 : ℚ) / 677], (23327 : ℚ) / 132, ⟨353, 18, (29 : ℚ) / 66⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (7 : ℚ) / 401, (24 : ℚ) / 1031, (32 : ℚ) / 1031, (55 : ℚ) / 1329], (14624 : ℚ) / 83, ⟨352, 18, (32 : ℚ) / 83⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 734, (6 : ℚ) / 367, (8 : ℚ) / 367, (5 : ℚ) / 172, (11 : ℚ) / 266], (22232 : ℚ) / 127, ⟨350, 18, (14 : ℚ) / 127⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (5 : ℚ) / 598, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807, (11 : ℚ) / 398, (11 : ℚ) / 266], (12124 : ℚ) / 71, ⟨341, 18, (37 : ℚ) / 71⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (7 : ℚ) / 488, (7 : ℚ) / 366], (15163 : ℚ) / 90, ⟨336, 18, (43 : ℚ) / 45⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (7 : ℚ) / 488, (7 : ℚ) / 366], (24590 : ℚ) / 139, ⟨353, 18, (113 : ℚ) / 139⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (946729 : ℚ) / 11410884], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (9 : ℚ) / 551, (32 : ℚ) / 715], (21754 : ℚ) / 127, ⟨342, 18, (74 : ℚ) / 127⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (11 : ℚ) / 420, (11 : ℚ) / 315], (33221 : ℚ) / 192, ⟨346, 18, (5 : ℚ) / 96⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (7 : ℚ) / 401, (18 : ℚ) / 773, (24 : ℚ) / 773], (154663 : ℚ) / 894, ⟨346, 18, (1 : ℚ) / 447⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 734, (6 : ℚ) / 367, (8 : ℚ) / 367, (5 : ℚ) / 172], (62939 : ℚ) / 364, ⟨345, 18, (149 : ℚ) / 182⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684, (946729 : ℚ) / 11410884], [(1 : ℚ) / 900, (5 : ℚ) / 598, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807, (11 : ℚ) / 398], (8557 : ℚ) / 51, ⟨335, 18, (29 : ℚ) / 51⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (9 : ℚ) / 551], (35267 : ℚ) / 214, ⟨329, 18, (64 : ℚ) / 107⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (9 : ℚ) / 551], (26164 : ℚ) / 157, ⟨333, 18, (47 : ℚ) / 157⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (808201 : ℚ) / 14607684], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468, (8 : ℚ) / 239], (6989 : ℚ) / 42, ⟨332, 18, (17 : ℚ) / 21⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (7 : ℚ) / 370, (11 : ℚ) / 436], (18537 : ℚ) / 110, ⟨337, 18, (2 : ℚ) / 55⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 555, (13 : ℚ) / 773, (27 : ℚ) / 1204], (15453 : ℚ) / 92, ⟨335, 18, (43 : ℚ) / 46⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564, (808201 : ℚ) / 14607684], [(1 : ℚ) / 900, (5 : ℚ) / 598, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807], (36193 : ℚ) / 222, ⟨326, 18, (7 : ℚ) / 111⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468], (2008 : ℚ) / 13, ⟨308, 18, (12 : ℚ) / 13⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (5 : ℚ) / 468], (12001 : ℚ) / 75, ⟨320, 18, (2 : ℚ) / 75⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169, (46 : ℚ) / 1703], (34239 : ℚ) / 214, ⟨319, 18, (106 : ℚ) / 107⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (2 : ℚ) / 849, (5 : ℚ) / 336, (5 : ℚ) / 252], (17483 : ℚ) / 110, ⟨317, 18, (48 : ℚ) / 55⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364, (687241 : ℚ) / 17994564], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (9 : ℚ) / 551], (8805 : ℚ) / 56, ⟨314, 18, (13 : ℚ) / 28⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169], (23573 : ℚ) / 156, ⟨302, 18, (17 : ℚ) / 78⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (22201 : ℚ) / 1988100], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 1169], (17079 : ℚ) / 112, ⟨304, 18, (55 : ℚ) / 56⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (2 : ℚ) / 849, (5 : ℚ) / 272], (67703 : ℚ) / 434, ⟨311, 18, (216 : ℚ) / 217⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (22201 : ℚ) / 1988100, (130321 : ℚ) / 5963364], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675], (12938 : ℚ) / 85, ⟨304, 18, (36 : ℚ) / 85⟩⟩
]

theorem prevCells_11_G_baseLcm_i1_s2_ok :
    prevCells_11_G_baseLcm_i1_s2.all (checkCellRow 11 ((13433 : ℚ) / 72)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i1_s2 : List (ℕ × ℚ) := [(2, (133319823390364499 : ℚ)), (3, (30670956643036760 : ℚ)), (4, (10581637976742858 : ℚ)), (5, (1747349958376910 : ℚ)), (6, (278804785077000 : ℚ)), (7, (99406931870880 : ℚ))]

theorem lam_11_G_baseLcm_i1_s2_ok_p1 :
    (prevCells_11_G_baseLcm_i1_s2.take 15).all (checkCellLambdaRow lam_11_G_baseLcm_i1_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i1_s2_ok_p2 :
    (prevCells_11_G_baseLcm_i1_s2.drop 15).all (checkCellLambdaRow lam_11_G_baseLcm_i1_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i1_s2_ok :
    prevCells_11_G_baseLcm_i1_s2.all (checkCellLambdaRow lam_11_G_baseLcm_i1_s2) = true :=
  StagedCells.list_all_of_split 15 prevCells_11_G_baseLcm_i1_s2 (checkCellLambdaRow lam_11_G_baseLcm_i1_s2) lam_11_G_baseLcm_i1_s2_ok_p1 lam_11_G_baseLcm_i1_s2_ok_p2

def dmaxW_11_G_baseLcm_i1_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 8, 201, 6, (208849 : ℚ) / 41912676, (1 : ℚ), ⟨356, 18, (35 : ℚ) / 62⟩⟩,
  ⟨2, 9, 201, 2, (208849 : ℚ) / 41912676, (1 : ℚ), ⟨331, 18, (1 : ℚ) / 54⟩⟩
]

theorem dmaxW_11_G_baseLcm_i1_s2_ok :
    dmaxW_11_G_baseLcm_i1_s2.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i1_s2) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i1_s2 : ℚ := (13433 : ℚ) / 72

def pdW_11_G_baseLcm_i1_s2 : List PddWitness := [
  ⟨2, 7, 201, (6 : ℚ), ⟨360, 18, (49 : ℚ) / 60⟩, 187, 1, 43, 100⟩,
  ⟨6, 3, 154, (263 : ℚ), ⟨360, 18, (49 : ℚ) / 52⟩, 187, 1, 43, 100⟩,
  ⟨6, 4, 154, (367 : ℚ), ⟨355, 18, (3 : ℚ) / 43⟩, 187, 1, 43, 100⟩,
  ⟨6, 5, 154, (511 : ℚ), ⟨350, 18, (12 : ℚ) / 47⟩, 187, 1, 43, 100⟩,
  ⟨7, 3, 109, (534 : ℚ), ⟨360, 18, (5 : ℚ) / 74⟩, 187, 1, 43, 100⟩,
  ⟨7, 4, 109, (840 : ℚ), ⟨354, 18, (56 : ℚ) / 65⟩, 187, 1, 43, 100⟩,
  ⟨8, 2, 56, (2423 : ℚ), ⟨372, 18, (31 : ℚ) / 59⟩, 187, 16, 269, 10000⟩,
  ⟨8, 3, 56, (856 : ℚ), ⟨359, 18, (59 : ℚ) / 76⟩, 187, 1, 43, 100⟩
]

theorem pdW_11_G_baseLcm_i1_s2_ok :
    pdW_11_G_baseLcm_i1_s2.all (checkPddWitnessRowQ 128 11 B_prior_11_G_baseLcm_i1_s2 StagedCellsLow.sharpM_11 lam_11_G_baseLcm_i1_s2 NQ_11_G_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_G_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 9, (27225 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314], (14921 : ℚ) / 83, ⟨359, 18, (45 : ℚ) / 83⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (1151329 : ℚ) / 7717284, (1371241 : ℚ) / 4796100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (14 : ℚ) / 157, (19 : ℚ) / 139], (16718 : ℚ) / 97, ⟨344, 18, (68 : ℚ) / 97⟩⟩,
  ⟨3, 7, 45, (544500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428], (5810 : ℚ) / 33, ⟨352, 18, (4 : ℚ) / 33⟩⟩,
  ⟨3, 7, 125, (1512500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (14 : ℚ) / 157], (8121 : ℚ) / 46, ⟨353, 18, (2 : ℚ) / 23⟩⟩,
  ⟨3, 7, 97, (1173700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (15 : ℚ) / 311, (20 : ℚ) / 311], (11761 : ℚ) / 68, ⟨345, 18, (31 : ℚ) / 34⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (14 : ℚ) / 449, (19 : ℚ) / 457, (26 : ℚ) / 469], (7877 : ℚ) / 46, ⟨342, 18, (11 : ℚ) / 23⟩⟩,
  ⟨3, 7, 127, (12100 : ℚ) / 31, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (11 : ℚ) / 538, (22 : ℚ) / 807, (88 : ℚ) / 2421, (17 : ℚ) / 314], (33309 : ℚ) / 196, ⟨339, 18, (87 : ℚ) / 98⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 428, (17 : ℚ) / 314], (10725 : ℚ) / 64, ⟨335, 18, (5 : ℚ) / 32⟩⟩,
  ⟨3, 7, 157, (1899700 : ℚ) / 3937, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314], (11597 : ℚ) / 70, ⟨331, 18, (12 : ℚ) / 35⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257], (19525 : ℚ) / 118, ⟨330, 18, (55 : ℚ) / 59⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257], (3304 : ℚ) / 19, ⟨347, 18, (15 : ℚ) / 19⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (8 : ℚ) / 137], (7251 : ℚ) / 43, ⟨337, 18, (11 : ℚ) / 43⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (2 : ℚ) / 63, (8 : ℚ) / 189], (4237 : ℚ) / 25, ⟨338, 18, (24 : ℚ) / 25⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (11 : ℚ) / 538, (22 : ℚ) / 807, (88 : ℚ) / 2421], (30683 : ℚ) / 182, ⟨337, 18, (16 : ℚ) / 91⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 428], (6858 : ℚ) / 41, ⟨334, 18, (22 : ℚ) / 41⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428], (41791 : ℚ) / 254, ⟨329, 18, (8 : ℚ) / 127⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383], (24867 : ℚ) / 152, ⟨327, 18, (15 : ℚ) / 76⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383], (11416 : ℚ) / 69, ⟨330, 18, (62 : ℚ) / 69⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (11 : ℚ) / 282], (30857 : ℚ) / 188, ⟨328, 18, (25 : ℚ) / 94⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (8 : ℚ) / 381, (32 : ℚ) / 1143], (52649 : ℚ) / 318, ⟨331, 18, (20 : ℚ) / 159⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673], (28505 : ℚ) / 174, ⟨327, 18, (56 : ℚ) / 87⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257], (9504 : ℚ) / 59, ⟨322, 18, (10 : ℚ) / 59⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702], (33973 : ℚ) / 222, ⟨306, 18, (7 : ℚ) / 111⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702], (1903 : ℚ) / 12, ⟨317, 18, (1 : ℚ) / 6⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (48 : ℚ) / 1873], (6339 : ℚ) / 40, ⟨316, 18, (19 : ℚ) / 20⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (4 : ℚ) / 295, (13 : ℚ) / 719], (41703 : ℚ) / 266, ⟨313, 18, (74 : ℚ) / 133⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383], (12275 : ℚ) / 78, ⟨314, 18, (29 : ℚ) / 39⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (18961 : ℚ) / 127, ⟨298, 18, (76 : ℚ) / 127⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (37369 : ℚ) / 248, ⟨301, 18, (45 : ℚ) / 124⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 313], (8601 : ℚ) / 56, ⟨307, 18, (5 : ℚ) / 28⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977], (23731 : ℚ) / 156, ⟨304, 18, (19 : ℚ) / 78⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 15/8]` (`B ≤ 179.7711`). -/
theorem cells_11_G_baseLcm_i2_ok :
            cells_11_G_baseLcm_i2.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i2_s4 : List CellRow := [
  ⟨2, 8, 9, (27225 : ℚ) / 1852, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314], (10633 : ℚ) / 59, ⟨360, 18, (26 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (45375 : ℚ) / 1852, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (1151329 : ℚ) / 7717284, (1371241 : ℚ) / 4796100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (14 : ℚ) / 157, (19 : ℚ) / 139], (69811 : ℚ) / 404, ⟨345, 18, (121 : ℚ) / 202⟩⟩,
  ⟨3, 7, 45, (544500 : ℚ) / 3937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428], (17651 : ℚ) / 100, ⟨353, 18, (1 : ℚ) / 50⟩⟩,
  ⟨3, 7, 125, (1512500 : ℚ) / 3937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (14 : ℚ) / 157], (23717 : ℚ) / 134, ⟨353, 18, (66 : ℚ) / 67⟩⟩,
  ⟨3, 7, 97, (1173700 : ℚ) / 3937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (15 : ℚ) / 311, (20 : ℚ) / 311], (13699 : ℚ) / 79, ⟨346, 18, (64 : ℚ) / 79⟩⟩,
  ⟨3, 7, 105, (1270500 : ℚ) / 3937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (14 : ℚ) / 449, (19 : ℚ) / 457, (26 : ℚ) / 469], (23693 : ℚ) / 138, ⟨343, 18, (26 : ℚ) / 69⟩⟩,
  ⟨3, 7, 127, (12100 : ℚ) / 31, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (11 : ℚ) / 538, (22 : ℚ) / 807, (88 : ℚ) / 2421, (17 : ℚ) / 314], (15165 : ℚ) / 89, ⟨340, 18, (70 : ℚ) / 89⟩⟩,
  ⟨3, 7, 135, (1633500 : ℚ) / 3937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (3 : ℚ) / 775, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 428, (17 : ℚ) / 314], (18483 : ℚ) / 110, ⟨336, 18, (3 : ℚ) / 55⟩⟩,
  ⟨3, 7, 157, (1899700 : ℚ) / 3937, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 900, (5 : ℚ) / 588, (5 : ℚ) / 441, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314], (40066 : ℚ) / 241, ⟨332, 18, (120 : ℚ) / 241⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257], (9789 : ℚ) / 59, ⟨331, 18, (49 : ℚ) / 59⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257], (16214 : ℚ) / 93, ⟨348, 18, (64 : ℚ) / 93⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (8 : ℚ) / 137], (32801 : ℚ) / 194, ⟨338, 18, (15 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (2 : ℚ) / 63, (8 : ℚ) / 189], (19202 : ℚ) / 113, ⟨339, 18, (97 : ℚ) / 113⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (11 : ℚ) / 538, (22 : ℚ) / 807, (88 : ℚ) / 2421], (22651 : ℚ) / 134, ⟨338, 18, (5 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 900, (3 : ℚ) / 775, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 428], (14256 : ℚ) / 85, ⟨335, 18, (37 : ℚ) / 85⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756], [(1 : ℚ) / 900, (5 : ℚ) / 588, (5 : ℚ) / 441, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428], (9081 : ℚ) / 55, ⟨330, 18, (12 : ℚ) / 55⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383], (17061 : ℚ) / 104, ⟨328, 18, (5 : ℚ) / 52⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383], (21235 : ℚ) / 128, ⟨331, 18, (51 : ℚ) / 64⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702, (11 : ℚ) / 282], (24029 : ℚ) / 146, ⟨329, 18, (12 : ℚ) / 73⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (8 : ℚ) / 381, (32 : ℚ) / 1143], (13945 : ℚ) / 84, ⟨332, 18, (1 : ℚ) / 42⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 900, (3 : ℚ) / 775, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673], (7885 : ℚ) / 48, ⟨328, 18, (13 : ℚ) / 24⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 900, (5 : ℚ) / 588, (5 : ℚ) / 441, (6 : ℚ) / 383, (6 : ℚ) / 257], (12933 : ℚ) / 80, ⟨323, 18, (13 : ℚ) / 40⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702], (7981 : ℚ) / 52, ⟨306, 18, (25 : ℚ) / 26⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 702], (24491 : ℚ) / 154, ⟨318, 18, (5 : ℚ) / 77⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (48 : ℚ) / 1873], (10489 : ℚ) / 66, ⟨317, 18, (28 : ℚ) / 33⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (4 : ℚ) / 295, (13 : ℚ) / 719], (3459 : ℚ) / 22, ⟨314, 18, (5 : ℚ) / 11⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100], [(1 : ℚ) / 900, (5 : ℚ) / 588, (5 : ℚ) / 441, (6 : ℚ) / 383], (28115 : ℚ) / 178, ⟨315, 18, (80 : ℚ) / 89⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500], (23810 : ℚ) / 159, ⟨299, 18, (79 : ℚ) / 159⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500], (19647 : ℚ) / 130, ⟨302, 18, (17 : ℚ) / 65⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 313], (4005 : ℚ) / 26, ⟨308, 18, (1 : ℚ) / 13⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684], [(1 : ℚ) / 900, (5 : ℚ) / 588, (5 : ℚ) / 441], (21836 : ℚ) / 143, ⟨305, 18, (57 : ℚ) / 143⟩⟩
]

theorem prevCells_11_G_baseLcm_i2_s4_ok :
    prevCells_11_G_baseLcm_i2_s4.all (checkCellRow 11 ((10633 : ℚ) / 59)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i2_s4 : List (ℕ × ℚ) := [(2, (50398303969436975 : ℚ)), (3, (14894358580197705 : ℚ)), (4, (6640796819196429 : ℚ)), (5, (1107881085014649 : ℚ)), (6, (233261437500000 : ℚ)), (7, (69613722310500 : ℚ))]

theorem lam_11_G_baseLcm_i2_s4_ok_p1 :
    (prevCells_11_G_baseLcm_i2_s4.take 15).all (checkCellLambdaRow lam_11_G_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i2_s4_ok_p2 :
    (prevCells_11_G_baseLcm_i2_s4.drop 15).all (checkCellLambdaRow lam_11_G_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i2_s4_ok :
    prevCells_11_G_baseLcm_i2_s4.all (checkCellLambdaRow lam_11_G_baseLcm_i2_s4) = true :=
  StagedCells.list_all_of_split 15 prevCells_11_G_baseLcm_i2_s4 (checkCellLambdaRow lam_11_G_baseLcm_i2_s4) lam_11_G_baseLcm_i2_s4_ok_p1 lam_11_G_baseLcm_i2_s4_ok_p2

def dmaxW_11_G_baseLcm_i2_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨341, 18, (39 : ℚ) / 73⟩⟩
]

theorem dmaxW_11_G_baseLcm_i2_s4_ok :
    dmaxW_11_G_baseLcm_i2_s4.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i2_s4) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i2_s4 : ℚ := (10633 : ℚ) / 59

def pdW_11_G_baseLcm_i2_s4 : List PddWitness := [
  ⟨1, 9, 141, (3 : ℚ) / 2, ⟨356, 18, (57 : ℚ) / 80⟩, 181, 1, 77, 100⟩
]

theorem pdW_11_G_baseLcm_i2_s4_ok :
    pdW_11_G_baseLcm_i2_s4.all (checkPddWitnessRowQ 128 11 B_prior_11_G_baseLcm_i2_s4 StagedCellsLow.sharpM_11 lam_11_G_baseLcm_i2_s4 NQ_11_G_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_G_baseLcm_i3 : List CellRow := [
  ⟨2, 8, 9, (19800 : ℚ) / 1937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (7561 : ℚ) / 42, ⟨360, 18, (1 : ℚ) / 21⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 1937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964, (337561 : ℚ) / 1258884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (15 : ℚ) / 179, (22 : ℚ) / 171], (15877 : ℚ) / 92, ⟨345, 18, (7 : ℚ) / 46⟩⟩,
  ⟨3, 7, 45, (1089000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (11 : ℚ) / 337], (20455 : ℚ) / 116, ⟨352, 18, (39 : ℚ) / 58⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (15 : ℚ) / 179], (31465 : ℚ) / 178, ⟨353, 18, (48 : ℚ) / 89⟩⟩,
  ⟨3, 7, 97, (2347400 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (7 : ℚ) / 155, (28 : ℚ) / 465], (6579 : ℚ) / 38, ⟨346, 18, (5 : ℚ) / 19⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737], (10957 : ℚ) / 64, ⟨342, 18, (13 : ℚ) / 32⟩⟩,
  ⟨3, 7, 127, (3073400 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215], (7649 : ℚ) / 45, ⟨339, 18, (43 : ℚ) / 45⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 406, (9 : ℚ) / 548, (3 : ℚ) / 137, (11 : ℚ) / 337, (11 : ℚ) / 215], (18813 : ℚ) / 112, ⟨335, 18, (53 : ℚ) / 56⟩⟩,
  ⟨3, 7, 157, (3799400 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (11975 : ℚ) / 72, ⟨332, 18, (23 : ℚ) / 36⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139], (28383 : ℚ) / 170, ⟨333, 18, (78 : ℚ) / 85⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139], (24905 : ℚ) / 142, ⟨350, 18, (55 : ℚ) / 71⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (9 : ℚ) / 166], (5273 : ℚ) / 31, ⟨340, 18, (6 : ℚ) / 31⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 240, (7 : ℚ) / 180], (12126 : ℚ) / 71, ⟨341, 18, (41 : ℚ) / 71⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389], (6287 : ℚ) / 37, ⟨339, 18, (31 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 406, (9 : ℚ) / 548, (3 : ℚ) / 137, (11 : ℚ) / 337], (8617 : ℚ) / 51, ⟨337, 18, (47 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139, (11 : ℚ) / 337], (21309 : ℚ) / 128, ⟨332, 18, (61 : ℚ) / 64⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506], (16801 : ℚ) / 102, ⟨329, 18, (22 : ℚ) / 51⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506], (22653 : ℚ) / 136, ⟨333, 18, (9 : ℚ) / 68⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (17 : ℚ) / 480], (11887 : ℚ) / 72, ⟨330, 18, (7 : ℚ) / 36⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 366, (14 : ℚ) / 549], (6497 : ℚ) / 39, ⟨333, 18, (7 : ℚ) / 39⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 406, (9 : ℚ) / 548, (3 : ℚ) / 137], (17509 : ℚ) / 106, ⟨330, 18, (19 : ℚ) / 53⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058, (3 : ℚ) / 139], (13341 : ℚ) / 82, ⟨325, 18, (16 : ℚ) / 41⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217], (43277 : ℚ) / 282, ⟨306, 18, (131 : ℚ) / 141⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217], (9859 : ℚ) / 62, ⟨318, 18, (1 : ℚ) / 31⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (8 : ℚ) / 347], (13997 : ℚ) / 88, ⟨318, 18, (5 : ℚ) / 44⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 241, (4 : ℚ) / 241], (23027 : ℚ) / 146, ⟨315, 18, (32 : ℚ) / 73⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 799, (5 : ℚ) / 627, (20 : ℚ) / 1881, (15 : ℚ) / 1058], (50419 : ℚ) / 318, ⟨317, 18, (16 : ℚ) / 159⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (18961 : ℚ) / 127, ⟨298, 18, (76 : ℚ) / 127⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (37369 : ℚ) / 248, ⟨301, 18, (45 : ℚ) / 124⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 460], (22463 : ℚ) / 146, ⟨307, 18, (52 : ℚ) / 73⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (8543 : ℚ) / 56, ⟨305, 18, (3 : ℚ) / 28⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 23/8]` (`B ≤ 180.0238`). -/
theorem cells_11_G_baseLcm_i3_ok :
            cells_11_G_baseLcm_i3.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i3_s3 : List CellRow := [
  ⟨2, 8, 9, (19800 : ℚ) / 1937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (13355 : ℚ) / 74, ⟨360, 18, (35 : ℚ) / 37⟩⟩,
  ⟨2, 8, 15, (33000 : ℚ) / 1937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964, (337561 : ℚ) / 1258884], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (15 : ℚ) / 179, (22 : ℚ) / 171], (13669 : ℚ) / 79, ⟨346, 18, (4 : ℚ) / 79⟩⟩,
  ⟨3, 7, 45, (1089000 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (11 : ℚ) / 337], (60107 : ℚ) / 340, ⟨353, 18, (97 : ℚ) / 170⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139, (15 : ℚ) / 179], (5671 : ℚ) / 32, ⟨354, 18, (7 : ℚ) / 16⟩⟩,
  ⟨3, 7, 97, (2347400 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (7 : ℚ) / 155, (28 : ℚ) / 465], (23607 : ℚ) / 136, ⟨347, 18, (11 : ℚ) / 68⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (25 : ℚ) / 862, (50 : ℚ) / 1293, (38 : ℚ) / 737], (3948 : ℚ) / 23, ⟨343, 18, (7 : ℚ) / 23⟩⟩,
  ⟨3, 7, 127, (3073400 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389, (11 : ℚ) / 215], (13975 : ℚ) / 82, ⟨340, 18, (35 : ℚ) / 41⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 406, (9 : ℚ) / 548, (3 : ℚ) / 137, (11 : ℚ) / 337, (11 : ℚ) / 215], (19537 : ℚ) / 116, ⟨336, 18, (49 : ℚ) / 58⟩⟩,
  ⟨3, 7, 157, (3799400 : ℚ) / 10657, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044, (3481 : ℚ) / 24964], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337, (11 : ℚ) / 215], (15355 : ℚ) / 92, ⟨333, 18, (37 : ℚ) / 46⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139], (12723 : ℚ) / 76, ⟨334, 18, (31 : ℚ) / 38⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (3 : ℚ) / 139], (18287 : ℚ) / 104, ⟨351, 18, (35 : ℚ) / 52⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506, (9 : ℚ) / 166], (25923 : ℚ) / 152, ⟨341, 18, (7 : ℚ) / 76⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 240, (7 : ℚ) / 180], (28083 : ℚ) / 164, ⟨342, 18, (39 : ℚ) / 82⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (5 : ℚ) / 266, (10 : ℚ) / 399, (13 : ℚ) / 389], (24533 : ℚ) / 144, ⟨340, 18, (53 : ℚ) / 72⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 406, (9 : ℚ) / 548, (3 : ℚ) / 137, (11 : ℚ) / 337], (16941 : ℚ) / 100, ⟨338, 18, (41 : ℚ) / 50⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236, (1681 : ℚ) / 19044], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139, (11 : ℚ) / 337], (25393 : ℚ) / 152, ⟨334, 18, (9 : ℚ) / 76⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506], (29069 : ℚ) / 176, ⟨330, 18, (29 : ℚ) / 88⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (7 : ℚ) / 506], (10856 : ℚ) / 65, ⟨334, 18, (2 : ℚ) / 65⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (17 : ℚ) / 480], (14237 : ℚ) / 86, ⟨331, 18, (4 : ℚ) / 43⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (7 : ℚ) / 366, (14 : ℚ) / 549], (21381 : ℚ) / 128, ⟨334, 18, (5 : ℚ) / 64⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 406, (9 : ℚ) / 548, (3 : ℚ) / 137], (5797 : ℚ) / 35, ⟨331, 18, (9 : ℚ) / 35⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764, (625 : ℚ) / 11236], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545, (3 : ℚ) / 139], (2939 : ℚ) / 18, ⟨326, 18, (5 : ℚ) / 9⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217], (12467 : ℚ) / 81, ⟨307, 18, (67 : ℚ) / 81⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217], (9249 : ℚ) / 58, ⟨318, 18, (27 : ℚ) / 29⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (8 : ℚ) / 347], (12920 : ℚ) / 81, ⟨319, 18, (1 : ℚ) / 81⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 241, (4 : ℚ) / 241], (15026 : ℚ) / 95, ⟨316, 18, (32 : ℚ) / 95⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (72361 : ℚ) / 2125764], [(1 : ℚ) / 900, (7 : ℚ) / 874, (11 : ℚ) / 1030, (22 : ℚ) / 1545], (20369 : ℚ) / 128, ⟨318, 18, (17 : ℚ) / 64⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500], (23810 : ℚ) / 159, ⟨299, 18, (79 : ℚ) / 159⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500], (19647 : ℚ) / 130, ⟨302, 18, (17 : ℚ) / 65⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 460], (34873 : ℚ) / 226, ⟨308, 18, (69 : ℚ) / 113⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (99531 : ℚ) / 650, ⟨306, 18, (81 : ℚ) / 325⟩⟩
]

theorem prevCells_11_G_baseLcm_i3_s3_ok :
    prevCells_11_G_baseLcm_i3_s3.all (checkCellRow 11 ((13355 : ℚ) / 74)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i3_s3 : List (ℕ × ℚ) := [(2, (75887975534659091 : ℚ)), (3, (21004833934027778 : ℚ)), (4, (8800908072916667 : ℚ)), (5, (1335332013750000 : ℚ)), (6, (254240014218750 : ℚ)), (7, (73076933507143 : ℚ))]

theorem lam_11_G_baseLcm_i3_s3_ok_p1 :
    (prevCells_11_G_baseLcm_i3_s3.take 15).all (checkCellLambdaRow lam_11_G_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i3_s3_ok_p2 :
    (prevCells_11_G_baseLcm_i3_s3.drop 15).all (checkCellLambdaRow lam_11_G_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i3_s3_ok :
    prevCells_11_G_baseLcm_i3_s3.all (checkCellLambdaRow lam_11_G_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 15 prevCells_11_G_baseLcm_i3_s3 (checkCellLambdaRow lam_11_G_baseLcm_i3_s3) lam_11_G_baseLcm_i3_s3_ok_p1 lam_11_G_baseLcm_i3_s3_ok_p2

def dmaxW_11_G_baseLcm_i3_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨346, 18, (2 : ℚ) / 55⟩⟩
]

theorem dmaxW_11_G_baseLcm_i3_s3_ok :
    dmaxW_11_G_baseLcm_i3_s3.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i3_s3) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i3_s3 : ℚ := (13355 : ℚ) / 74

def pdW_11_G_baseLcm_i3_s3 : List PddWitness := [
  ⟨1, 9, 141, (7 : ℚ) / 5, ⟨359, 18, (29 : ℚ) / 30⟩, 181, 1, 52, 100⟩
]

theorem pdW_11_G_baseLcm_i3_s3_ok :
    pdW_11_G_baseLcm_i3_s3.all (checkPddWitnessRowQ 128 11 B_prior_11_G_baseLcm_i3_s3 StagedCellsLow.sharpM_11 lam_11_G_baseLcm_i3_s3 NQ_11_G_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_G_baseLcm_i4 : List CellRow := [
  ⟨2, 8, 9, (435600 : ℚ) / 81679, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (13205 : ℚ) / 74, ⟨356, 18, (33 : ℚ) / 37⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (332929 : ℚ) / 1313316], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (62 : ℚ) / 807, (31 : ℚ) / 252], (22541 : ℚ) / 132, ⟨341, 18, (35 : ℚ) / 66⟩⟩,
  ⟨3, 7, 45, (33000 : ℚ) / 619, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (2 : ℚ) / 67], (18475 : ℚ) / 106, ⟨348, 18, (31 : ℚ) / 53⟩⟩,
  ⟨3, 7, 125, (275000 : ℚ) / 1857, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (62 : ℚ) / 807], (10308 : ℚ) / 59, ⟨349, 18, (25 : ℚ) / 59⟩⟩,
  ⟨3, 7, 97, (213400 : ℚ) / 1857, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (8 : ℚ) / 193, (11 : ℚ) / 199], (5817 : ℚ) / 34, ⟨342, 18, (3 : ℚ) / 17⟩⟩,
  ⟨3, 7, 105, (77000 : ℚ) / 619, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923], (20663 : ℚ) / 122, ⟨338, 18, (45 : ℚ) / 61⟩⟩,
  ⟨3, 7, 127, (279400 : ℚ) / 1857, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798, (11 : ℚ) / 234], (8419 : ℚ) / 50, ⟨336, 18, (19 : ℚ) / 25⟩⟩,
  ⟨3, 7, 135, (99000 : ℚ) / 619, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67, (11 : ℚ) / 234], (9323 : ℚ) / 56, ⟨332, 18, (27 : ℚ) / 28⟩⟩,
  ⟨3, 7, 157, (345400 : ℚ) / 1857, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (13193 : ℚ) / 80, ⟨329, 18, (33 : ℚ) / 40⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 10217, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352], (30329 : ℚ) / 184, ⟨329, 18, (61 : ℚ) / 92⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 10217, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352], (12648 : ℚ) / 73, ⟨346, 18, (38 : ℚ) / 73⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 10217, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (9 : ℚ) / 181], (34943 : ℚ) / 208, ⟨335, 18, (103 : ℚ) / 104⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 10217, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (11 : ℚ) / 406, (22 : ℚ) / 609], (23643 : ℚ) / 140, ⟨337, 18, (53 : ℚ) / 70⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 10217, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (18509 : ℚ) / 110, ⟨336, 18, (29 : ℚ) / 55⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 10217, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67], (30469 : ℚ) / 182, ⟨334, 18, (75 : ℚ) / 91⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (13861 : ℚ) / 84, ⟨330, 18, (1 : ℚ) / 42⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 511, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (79229 : ℚ) / 482, ⟨328, 18, (181 : ℚ) / 241⟩⟩,
  ⟨5, 5, 4375, (1512500 : ℚ) / 73, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (24269 : ℚ) / 146, ⟨332, 18, (33 : ℚ) / 73⟩⟩,
  ⟨5, 5, 8575, (2964500 : ℚ) / 73, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (28 : ℚ) / 839], (8247 : ℚ) / 50, ⟨329, 18, (22 : ℚ) / 25⟩⟩,
  ⟨5, 5, 16807, (5810420 : ℚ) / 73, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (5 : ℚ) / 274, (10 : ℚ) / 411], (16329 : ℚ) / 98, ⟨333, 18, (12 : ℚ) / 49⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 511, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809], (16703 : ℚ) / 101, ⟨330, 18, (76 : ℚ) / 101⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 511, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (6845 : ℚ) / 42, ⟨325, 18, (20 : ℚ) / 21⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217], (12467 : ℚ) / 81, ⟨307, 18, (67 : ℚ) / 81⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217], (9249 : ℚ) / 58, ⟨318, 18, (27 : ℚ) / 29⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (15 : ℚ) / 661], (13725 : ℚ) / 86, ⟨319, 18, (8 : ℚ) / 43⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (3 : ℚ) / 775, (10 : ℚ) / 813, (32 : ℚ) / 1951], (20104 : ℚ) / 127, ⟨316, 18, (76 : ℚ) / 127⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71], (5576 : ℚ) / 35, ⟨318, 18, (22 : ℚ) / 35⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500], (23810 : ℚ) / 159, ⟨299, 18, (79 : ℚ) / 159⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500], (19647 : ℚ) / 130, ⟨302, 18, (17 : ℚ) / 65⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 460], (34873 : ℚ) / 226, ⟨308, 18, (69 : ℚ) / 113⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (99531 : ℚ) / 650, ⟨306, 18, (81 : ℚ) / 325⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/8, 11/2]` (`B ≤ 178.4459`). -/
theorem cells_11_G_baseLcm_i4_ok :
            cells_11_G_baseLcm_i4.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i4_s2 : List CellRow := [
  ⟨2, 8, 9, (435600 : ℚ) / 81679, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 269], (4519 : ℚ) / 25, ⟨361, 18, (13 : ℚ) / 25⟩⟩,
  ⟨2, 8, 15, (726000 : ℚ) / 81679, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (7 : ℚ) / 352, (22 : ℚ) / 311, (24 : ℚ) / 191], (57665 : ℚ) / 334, ⟨345, 18, (50 : ℚ) / 167⟩⟩,
  ⟨3, 7, 45, (33000 : ℚ) / 619, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (7 : ℚ) / 352, (2 : ℚ) / 67], (18639 : ℚ) / 106, ⟨351, 18, (36 : ℚ) / 53⟩⟩,
  ⟨3, 7, 125, (275000 : ℚ) / 1857, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (7 : ℚ) / 352, (22 : ℚ) / 311], (26507 : ℚ) / 150, ⟨353, 18, (32 : ℚ) / 75⟩⟩,
  ⟨3, 7, 97, (213400 : ℚ) / 1857, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (4 : ℚ) / 103, (13 : ℚ) / 251], (15255 : ℚ) / 88, ⟨346, 18, (31 : ℚ) / 44⟩⟩,
  ⟨3, 7, 105, (77000 : ℚ) / 619, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (2 : ℚ) / 79, (8 : ℚ) / 237, (14 : ℚ) / 311], (8765 : ℚ) / 51, ⟨343, 18, (37 : ℚ) / 51⟩⟩,
  ⟨3, 7, 127, (279400 : ℚ) / 1857, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (11 : ℚ) / 1464, (5 : ℚ) / 286, (9 : ℚ) / 386, (6 : ℚ) / 193, (8 : ℚ) / 193], (14509 : ℚ) / 85, ⟨341, 18, (33 : ℚ) / 85⟩⟩,
  ⟨3, 7, 135, (99000 : ℚ) / 619, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 849, (13 : ℚ) / 1067, (9 : ℚ) / 554, (6 : ℚ) / 277, (2 : ℚ) / 67, (11 : ℚ) / 269], (3898 : ℚ) / 23, ⟨338, 18, (22 : ℚ) / 23⟩⟩,
  ⟨3, 7, 157, (345400 : ℚ) / 1857, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 269], (22201 : ℚ) / 134, ⟨331, 18, (24 : ℚ) / 67⟩⟩,
  ⟨4, 6, 135, (3267000 : ℚ) / 10217, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (7 : ℚ) / 352], (20631 : ℚ) / 124, ⟨332, 18, (47 : ℚ) / 62⟩⟩,
  ⟨4, 6, 625, (15125000 : ℚ) / 10217, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (7 : ℚ) / 352], (4545 : ℚ) / 26, ⟨349, 18, (8 : ℚ) / 13⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 10217, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371, (9 : ℚ) / 181], (15937 : ℚ) / 94, ⟨339, 18, (4 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 10217, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (11 : ℚ) / 406, (22 : ℚ) / 609], (9203 : ℚ) / 54, ⟨340, 18, (23 : ℚ) / 27⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 10217, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (2 : ℚ) / 849, (11 : ℚ) / 1464, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (10525 : ℚ) / 62, ⟨339, 18, (16 : ℚ) / 31⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 10217, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (2 : ℚ) / 849, (13 : ℚ) / 1067, (9 : ℚ) / 554, (6 : ℚ) / 277, (2 : ℚ) / 67], (8991 : ℚ) / 53, ⟨339, 18, (15 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 10217, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (13861 : ℚ) / 84, ⟨330, 18, (1 : ℚ) / 42⟩⟩,
  ⟨5, 5, 3125, (7562500 : ℚ) / 511, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371], (32189 : ℚ) / 194, ⟨331, 18, (82 : ℚ) / 97⟩⟩,
  ⟨5, 5, 4375, (1512500 : ℚ) / 73, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (5 : ℚ) / 371], (21475 : ℚ) / 128, ⟨335, 18, (35 : ℚ) / 64⟩⟩,
  ⟨5, 5, 8575, (2964500 : ℚ) / 73, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732, (28 : ℚ) / 839], (13319 : ℚ) / 80, ⟨332, 18, (39 : ℚ) / 40⟩⟩,
  ⟨5, 5, 16807, (5810420 : ℚ) / 73, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (2 : ℚ) / 849, (11 : ℚ) / 1464, (5 : ℚ) / 274, (10 : ℚ) / 411], (10087 : ℚ) / 60, ⟨336, 18, (7 : ℚ) / 30⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 511, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (2 : ℚ) / 849, (13 : ℚ) / 1067, (9 : ℚ) / 554, (6 : ℚ) / 277], (17431 : ℚ) / 104, ⟨335, 18, (11 : ℚ) / 52⟩⟩,
  ⟨5, 5, 19683, (47632860 : ℚ) / 511, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (6845 : ℚ) / 42, ⟨325, 18, (20 : ℚ) / 21⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732], (19899 : ℚ) / 128, ⟨310, 18, (59 : ℚ) / 64⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (2 : ℚ) / 849, (7 : ℚ) / 976, (7 : ℚ) / 732], (12559 : ℚ) / 78, ⟨322, 18, (1 : ℚ) / 39⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (2 : ℚ) / 849, (11 : ℚ) / 1464, (15 : ℚ) / 661], (12887 : ℚ) / 80, ⟨322, 18, (7 : ℚ) / 40⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (2 : ℚ) / 849, (4 : ℚ) / 309, (12 : ℚ) / 695], (14763 : ℚ) / 92, ⟨320, 18, (43 : ℚ) / 46⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71], (5576 : ℚ) / 35, ⟨318, 18, (22 : ℚ) / 35⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (2 : ℚ) / 849, (11 : ℚ) / 1464], (10587 : ℚ) / 70, ⟨302, 18, (17 : ℚ) / 35⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (351649 : ℚ) / 32012964], [(1 : ℚ) / 900, (2 : ℚ) / 849, (11 : ℚ) / 1464], (1221 : ℚ) / 8, ⟨305, 18, (1 : ℚ) / 4⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (160801 : ℚ) / 46376100, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (2 : ℚ) / 849, (9 : ℚ) / 538], (19095 : ℚ) / 122, ⟨313, 18, (2 : ℚ) / 61⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 900, (4 : ℚ) / 489, (3 : ℚ) / 275], (99531 : ℚ) / 650, ⟨306, 18, (81 : ℚ) / 325⟩⟩
]

theorem prevCells_11_G_baseLcm_i4_s2_ok :
    prevCells_11_G_baseLcm_i4_s2.all (checkCellRow 11 ((4519 : ℚ) / 25)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i4_s2 : List (ℕ × ℚ) := [(2, (153242935536952007 : ℚ)), (3, (36726646316120817 : ℚ)), (4, (12990132137534694 : ℚ)), (5, (1924780348628287 : ℚ)), (6, (338931165870131 : ℚ)), (7, (109233924318900 : ℚ))]

theorem lam_11_G_baseLcm_i4_s2_ok_p1 :
    (prevCells_11_G_baseLcm_i4_s2.take 15).all (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i4_s2_ok_p2 :
    (prevCells_11_G_baseLcm_i4_s2.drop 15).all (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i4_s2_ok :
    prevCells_11_G_baseLcm_i4_s2.all (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) = true :=
  StagedCells.list_all_of_split 15 prevCells_11_G_baseLcm_i4_s2 (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) lam_11_G_baseLcm_i4_s2_ok_p1 lam_11_G_baseLcm_i4_s2_ok_p2

def dmaxW_11_G_baseLcm_i4_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 8, 201, 6, (208849 : ℚ) / 41912676, (1 : ℚ), ⟨358, 18, (8 : ℚ) / 83⟩⟩,
  ⟨2, 9, 201, 2, (208849 : ℚ) / 41912676, (1 : ℚ), ⟨332, 18, (49 : ℚ) / 89⟩⟩
]

theorem dmaxW_11_G_baseLcm_i4_s2_ok :
    dmaxW_11_G_baseLcm_i4_s2.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i4_s2) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i4_s2 : ℚ := (4519 : ℚ) / 25

def pdW_11_G_baseLcm_i4_s2 : List PddWitness := [
  ⟨2, 7, 201, (2 : ℚ), ⟨346, 18, (77 : ℚ) / 80⟩, 181, 1, 24, 100⟩,
  ⟨8, 2, 27, (28 : ℚ), ⟨353, 18, (13 : ℚ) / 35⟩, 181, 1, 24, 100⟩,
  ⟨8, 3, 27, (184 : ℚ), ⟨347, 18, (131 : ℚ) / 160⟩, 181, 1, 24, 100⟩,
  ⟨9, 2, 2, (17 : ℚ), ⟨354, 18, (31 : ℚ) / 84⟩, 181, 1, 24, 100⟩
]

theorem pdW_11_G_baseLcm_i4_s2_ok :
    pdW_11_G_baseLcm_i4_s2.all (checkPddWitnessRowQ 128 11 B_prior_11_G_baseLcm_i4_s2 StagedCellsLow.sharpM_11 lam_11_G_baseLcm_i4_s2 NQ_11_G_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def tables_11_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 4, cells_11_G_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 4, (23 : ℚ) / 16, cells_11_G_baseLcm_i1⟩,
  ⟨(23 : ℚ) / 16, (15 : ℚ) / 8, cells_11_G_baseLcm_i2⟩,
  ⟨(15 : ℚ) / 8, (23 : ℚ) / 8, cells_11_G_baseLcm_i3⟩,
  ⟨(23 : ℚ) / 8, (11 : ℚ) / 2, cells_11_G_baseLcm_i4⟩
]

theorem tables_11_G_baseLcm_cover :
    checkWCover 11 (tables_11_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_G_baseLcm_all_ok :
    ∀ t ∈ tables_11_G_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
  intro t ht
  simp only [tables_11_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_11_G_baseLcm_i0_ok
  · exact cells_11_G_baseLcm_i1_ok
  · exact cells_11_G_baseLcm_i2_ok
  · exact cells_11_G_baseLcm_i3_ok
  · exact cells_11_G_baseLcm_i4_ok

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_12`
    (`D = 27720`, `B_scen = 180.0238`, `B_target = 180.0277`,
    `39` primes in `[13..199]`). -/
    theorem lonelyRunnerPosInt_W_11_G_baseLcm_p_gt_12 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean)
(hD : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
        (hq : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_11_G_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_11 : ℝ) →
          (∀ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_11_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_11 tables_11_G_baseLcm
        StagedCellsLow.strictDmaxBScen_11 B_target_11_G_baseLcm B_scen_11_G_baseLcm 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12
        181 1 97 100 modulus_11_G_baseLcm_p_gt_12 primes_11_G_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B47`
    (`D = 27720`, `B_scen = 180.0238`, `B_target = 180.0277`,
    `36` primes in `[47..239]`). -/
    theorem lonelyRunnerPosInt_W_11_G_baseLcm_B47 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean)
(hD : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
        (hq : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_11_G_baseLcm_B47.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_11_G_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_11 : ℝ) →
          (∀ q ∈ primes_11_G_baseLcm_B47.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_11_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_11 tables_11_G_baseLcm
        StagedCellsLow.strictDmaxBScen_11 B_target_11_G_baseLcm B_scen_11_G_baseLcm 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47
        181 1 97 100 modulus_11_G_baseLcm_B47 primes_11_G_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B137`
    (`D = 27720`, `B_scen = 180.0238`, `B_target = 180.0277`,
    `32` primes in `[137..311]`). -/
    theorem lonelyRunnerPosInt_W_11_G_baseLcm_B137 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11_clean)
(hD : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 27720 ∣ speedProd v)
        (hq : ∀ v : Fin 11 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_11_G_baseLcm_B137.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_11_G_baseLcm, ∀ v : Fin 11 → ℕ, ∀ k₀ : Fin 11, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_11 : ℝ) →
          (∀ q ∈ primes_11_G_baseLcm_B137.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_11_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_11 tables_11_G_baseLcm
        StagedCellsLow.strictDmaxBScen_11 B_target_11_G_baseLcm B_scen_11_G_baseLcm 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137
        181 1 97 100 modulus_11_G_baseLcm_B137 primes_11_G_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_G_baseLcm

/-! ### `n = 12` (`k = 13`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 221.7805`, `B_target = 221.784`, `5` intervals) -/

section Track_12_G_baseLcm

def B_scen_12_G_baseLcm : ℚ := (9093 : ℚ) / 41
def B_target_12_G_baseLcm : ℚ := (27723 : ℚ) / 125
theorem B_scen_le_target_12_G_baseLcm : B_scen_12_G_baseLcm ≤ B_target_12_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_13` (`46` primes, `[17..257]`). -/
def primes_12_G_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 241, 257
]
def NQ_12_G_baseLcm_p_gt_13 : ℕ := 41113534239632318277221771812047597524998107098072866383193984305532966932800537993599615471
def modulus_12_G_baseLcm_p_gt_13 : ℕ := 14815673198593902214379637690189472244108317873861538129847784184341859963904001871373557431129560

theorem primes_12_G_baseLcm_p_gt_13_prod_eq : (primes_12_G_baseLcm_p_gt_13.prod : ℕ) = NQ_12_G_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_G_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 222 1 21 100 modulus_12_G_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_p_gt_13 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 222 1 21 100 modulus_12_G_baseLcm_p_gt_13
    primes_12_G_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B157` (`38` primes, `[157..389]`). -/
def primes_12_G_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353, 359, 373, 389
]
def NQ_12_G_baseLcm_B157 : ℕ := 21344107274502003107674058808106841689706170066037790280020409093752116009975703315953530933
def modulus_12_G_baseLcm_B157 : ℕ := 7691562497439541839881423832089381471302515444997378105308154621024512525354844446937014407015880

theorem primes_12_G_baseLcm_B157_prod_eq : (primes_12_G_baseLcm_B157.prod : ℕ) = NQ_12_G_baseLcm_B157 := by decide +kernel

theorem primes_12_G_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 222 1 21 100 modulus_12_G_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B157 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 222 1 21 100 modulus_12_G_baseLcm_B157
    primes_12_G_baseLcm_B157_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B167` (`38` primes, `[167..401]`). -/
def primes_12_G_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 389, 401
]
def NQ_12_G_baseLcm_B167 : ℕ := 122744255217327821943146739580815895078308308784673654102604960536916011755699047708136973421
def modulus_12_G_baseLcm_B167 : ℕ := 44232119810116253915432359075342815950419182153644997992414723579083053996283708832104239741991560

theorem primes_12_G_baseLcm_B167_prod_eq : (primes_12_G_baseLcm_B167.prod : ℕ) = NQ_12_G_baseLcm_B167 := by decide +kernel

theorem primes_12_G_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167 222 1 21 100 modulus_12_G_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B167 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167 222 1 21 100 modulus_12_G_baseLcm_B167
    primes_12_G_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_G_baseLcm_i0 : List CellRow := [
  ⟨3, 8, 45, (259200 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379], (9093 : ℚ) / 41, ⟨443, 18, (23 : ℚ) / 41⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (34 : ℚ) / 363], (25873 : ℚ) / 118, ⟨438, 18, (31 : ℚ) / 59⟩⟩,
  ⟨3, 8, 60, (345600 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147], (16174 : ℚ) / 75, ⟨431, 18, (23 : ℚ) / 75⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271], (106893 : ℚ) / 500, ⟨427, 18, (143 : ℚ) / 250⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141], (19139 : ℚ) / 90, ⟨425, 18, (14 : ℚ) / 45⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141], (6533 : ℚ) / 31, ⟨421, 18, (15 : ℚ) / 31⟩⟩,
  ⟨3, 8, 93, (17280 : ℚ) / 61, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (16484 : ℚ) / 79, ⟨417, 18, (25 : ℚ) / 79⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (15032 : ℚ) / 73, ⟨411, 18, (61 : ℚ) / 73⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (13656 : ℚ) / 65, ⟨420, 18, (12 : ℚ) / 65⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (1946 : ℚ) / 9, ⟨432, 18, (4 : ℚ) / 9⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (21 : ℚ) / 337], (53047 : ℚ) / 250, ⟨424, 18, (47 : ℚ) / 125⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (7 : ℚ) / 179, (17 : ℚ) / 326], (18399 : ℚ) / 88, ⟨418, 18, (7 : ℚ) / 44⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 298, (12 : ℚ) / 383, (23 : ℚ) / 475], (13508 : ℚ) / 65, ⟨415, 18, (41 : ℚ) / 65⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379], (10935 : ℚ) / 52, ⟨420, 18, (15 : ℚ) / 26⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197, (23 : ℚ) / 475], (52261 : ℚ) / 254, ⟨411, 18, (64 : ℚ) / 127⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (23 : ℚ) / 475], (8525 : ℚ) / 42, ⟨405, 18, (20 : ℚ) / 21⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (67486 : ℚ) / 329, ⟨410, 18, (82 : ℚ) / 329⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (26483 : ℚ) / 128, ⟨413, 18, (51 : ℚ) / 64⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (20 : ℚ) / 467], (11446 : ℚ) / 55, ⟨416, 18, (12 : ℚ) / 55⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 298, (12 : ℚ) / 383], (27223 : ℚ) / 129, ⟨422, 18, (8 : ℚ) / 129⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221], (19631 : ℚ) / 94, ⟨417, 18, (32 : ℚ) / 47⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197], (31301 : ℚ) / 152, ⟨411, 18, (65 : ℚ) / 76⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (26974 : ℚ) / 133, ⟨405, 18, (83 : ℚ) / 133⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584], (50173 : ℚ) / 254, ⟨395, 18, (8 : ℚ) / 127⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584], (4861 : ℚ) / 24, ⟨405, 18, (1 : ℚ) / 12⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (29 : ℚ) / 985], (24449 : ℚ) / 120, ⟨407, 18, (29 : ℚ) / 60⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 312, (5 : ℚ) / 234], (5641 : ℚ) / 28, ⟨402, 18, (13 : ℚ) / 14⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604], (2999 : ℚ) / 15, ⟨399, 18, (13 : ℚ) / 15⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573], (37789 : ℚ) / 192, ⟨393, 18, (61 : ℚ) / 96⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377], (52653 : ℚ) / 278, ⟨378, 18, (111 : ℚ) / 139⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377], (21951 : ℚ) / 112, ⟨391, 18, (55 : ℚ) / 56⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (7 : ℚ) / 351], (14207 : ℚ) / 74, ⟨383, 18, (36 : ℚ) / 37⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 757, (22 : ℚ) / 1561], (49137 : ℚ) / 256, ⟨383, 18, (113 : ℚ) / 128⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584], (35848 : ℚ) / 185, ⟨387, 18, (101 : ℚ) / 185⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (15338 : ℚ) / 85, ⟨360, 18, (76 : ℚ) / 85⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (77165 : ℚ) / 404, ⟨382, 18, (1 : ℚ) / 202⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 710], (7451 : ℚ) / 40, ⟨372, 18, (11 : ℚ) / 20⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797], (9975 : ℚ) / 52, ⟨383, 18, (17 : ℚ) / 26⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 13/8]` (`B ≤ 221.7805`). -/
theorem cells_12_G_baseLcm_i0_ok :
            cells_12_G_baseLcm_i0.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i0_s4 : List CellRow := [
  ⟨3, 8, 45, (259200 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 421, (7 : ℚ) / 442, (14 : ℚ) / 663, (17 : ℚ) / 396], (9365 : ℚ) / 42, ⟨445, 18, (20 : ℚ) / 21⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 421, (7 : ℚ) / 442, (14 : ℚ) / 663, (21 : ℚ) / 319], (27711 : ℚ) / 124, ⟨446, 18, (59 : ℚ) / 62⟩⟩,
  ⟨3, 8, 60, (345600 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (8 : ℚ) / 219, (32 : ℚ) / 657], (36083 : ℚ) / 164, ⟨440, 18, (3 : ℚ) / 82⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (20 : ℚ) / 801, (27 : ℚ) / 811, (19 : ℚ) / 428], (15130 : ℚ) / 69, ⟨438, 18, (38 : ℚ) / 69⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (5 : ℚ) / 159, (13 : ℚ) / 310], (15988 : ℚ) / 73, ⟨438, 18, (2 : ℚ) / 73⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (8 : ℚ) / 629, (29 : ℚ) / 1710, (58 : ℚ) / 2565, (119 : ℚ) / 3947, (121 : ℚ) / 3010], (12625 : ℚ) / 58, ⟨435, 18, (10 : ℚ) / 29⟩⟩,
  ⟨3, 8, 93, (17280 : ℚ) / 61, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 544, (5 : ℚ) / 408, (5 : ℚ) / 306, (10 : ℚ) / 459, (33 : ℚ) / 1136, (11 : ℚ) / 284], (12290 : ℚ) / 57, ⟨431, 18, (13 : ℚ) / 57⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (2 : ℚ) / 299, (8 : ℚ) / 897, (11 : ℚ) / 925, (15 : ℚ) / 946, (10 : ℚ) / 473, (9 : ℚ) / 319, (12 : ℚ) / 319], (12521 : ℚ) / 59, ⟨424, 18, (26 : ℚ) / 59⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 421, (7 : ℚ) / 442, (14 : ℚ) / 663], (12307 : ℚ) / 58, ⟨424, 18, (11 : ℚ) / 29⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 421, (7 : ℚ) / 442, (14 : ℚ) / 663], (15719 : ℚ) / 72, ⟨436, 18, (23 : ℚ) / 36⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (21 : ℚ) / 337], (9777 : ℚ) / 46, ⟨425, 18, (2 : ℚ) / 23⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4318084 : ℚ) / 66015625, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (7 : ℚ) / 190, (13 : ℚ) / 239], (18230 : ℚ) / 87, ⟨419, 18, (7 : ℚ) / 87⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (9 : ℚ) / 430, (6 : ℚ) / 215, (13 : ℚ) / 239], (10443 : ℚ) / 50, ⟨417, 18, (18 : ℚ) / 25⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (5 : ℚ) / 362, (7 : ℚ) / 380, (7 : ℚ) / 285, (17 : ℚ) / 396], (12058 : ℚ) / 57, ⟨423, 18, (5 : ℚ) / 57⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 527, (20 : ℚ) / 1581, (7 : ℚ) / 415, (11 : ℚ) / 489, (13 : ℚ) / 239], (14941 : ℚ) / 72, ⟨415, 18, (1 : ℚ) / 36⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 299, (8 : ℚ) / 897, (11 : ℚ) / 925, (15 : ℚ) / 946, (10 : ℚ) / 473, (13 : ℚ) / 239], (107975 : ℚ) / 528, ⟨408, 18, (263 : ℚ) / 264⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (20959 : ℚ) / 102, ⟨410, 18, (49 : ℚ) / 51⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (12228 : ℚ) / 59, ⟨414, 18, (30 : ℚ) / 59⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (7 : ℚ) / 190], (22193 : ℚ) / 106, ⟨418, 18, (39 : ℚ) / 53⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (9 : ℚ) / 430, (6 : ℚ) / 215], (11277 : ℚ) / 53, ⟨425, 18, (29 : ℚ) / 53⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (5 : ℚ) / 362, (7 : ℚ) / 380, (7 : ℚ) / 285], (78913 : ℚ) / 374, ⟨421, 18, (186 : ℚ) / 187⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 527, (20 : ℚ) / 1581, (7 : ℚ) / 415, (11 : ℚ) / 489], (10211 : ℚ) / 49, ⟨416, 18, (38 : ℚ) / 49⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4318084 : ℚ) / 66015625], [(1 : ℚ) / 1107, (2 : ℚ) / 299, (8 : ℚ) / 897, (11 : ℚ) / 925, (15 : ℚ) / 946, (10 : ℚ) / 473], (19273 : ℚ) / 94, ⟨410, 18, (3 : ℚ) / 47⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584], (12269 : ℚ) / 62, ⟨395, 18, (24 : ℚ) / 31⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584], (7913 : ℚ) / 39, ⟨405, 18, (31 : ℚ) / 39⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377, (29 : ℚ) / 985], (14695 : ℚ) / 72, ⟨408, 18, (7 : ℚ) / 36⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (5 : ℚ) / 312, (5 : ℚ) / 234], (10091 : ℚ) / 50, ⟨403, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604], (25637 : ℚ) / 128, ⟨400, 18, (37 : ℚ) / 64⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 149, (4 : ℚ) / 447, (7 : ℚ) / 584, (10 : ℚ) / 573], (22687 : ℚ) / 115, ⟨394, 18, (64 : ℚ) / 115⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377], (9298 : ℚ) / 49, ⟨379, 18, (25 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 377], (24347 : ℚ) / 124, ⟨392, 18, (43 : ℚ) / 62⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (7 : ℚ) / 351], (7309 : ℚ) / 38, ⟨384, 18, (13 : ℚ) / 19⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (8 : ℚ) / 757, (22 : ℚ) / 1561], (26537 : ℚ) / 138, ⟨384, 18, (41 : ℚ) / 69⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (1 : ℚ) / 149, (4 : ℚ) / 447, (7 : ℚ) / 584], (25833 : ℚ) / 133, ⟨388, 18, (62 : ℚ) / 133⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (12837 : ℚ) / 71, ⟨361, 18, (43 : ℚ) / 71⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (28321 : ℚ) / 148, ⟨382, 18, (53 : ℚ) / 74⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (9 : ℚ) / 710], (12131 : ℚ) / 65, ⟨373, 18, (17 : ℚ) / 65⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (1 : ℚ) / 149, (4 : ℚ) / 447], (18075 : ℚ) / 94, ⟨384, 18, (27 : ℚ) / 47⟩⟩
]

theorem prevCells_12_G_baseLcm_i0_s4_ok :
    prevCells_12_G_baseLcm_i0_s4.all (checkCellRow 12 ((27711 : ℚ) / 124)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i0_s4 : List (ℕ × ℚ) := [(3, (2834019600757995671 : ℚ)), (4, (932827768274575378 : ℚ)), (5, (284283556548066834 : ℚ)), (6, (50759732699921700 : ℚ)), (7, (10461142881303660 : ℚ)), (8, (3951144404556501 : ℚ))]

theorem lam_12_G_baseLcm_i0_s4_ok_p1 :
    (prevCells_12_G_baseLcm_i0_s4.take 19).all (checkCellLambdaRow lam_12_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i0_s4_ok_p2 :
    (prevCells_12_G_baseLcm_i0_s4.drop 19).all (checkCellLambdaRow lam_12_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i0_s4_ok :
    prevCells_12_G_baseLcm_i0_s4.all (checkCellLambdaRow lam_12_G_baseLcm_i0_s4) = true :=
  StagedCells.list_all_of_split 19 prevCells_12_G_baseLcm_i0_s4 (checkCellLambdaRow lam_12_G_baseLcm_i0_s4) lam_12_G_baseLcm_i0_s4_ok_p1 lam_12_G_baseLcm_i0_s4_ok_p2

def dmaxW_12_G_baseLcm_i0_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 154, 2, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨439, 18, (22 : ℚ) / 125⟩⟩,
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨417, 18, (5 : ℚ) / 81⟩⟩
]

theorem dmaxW_12_G_baseLcm_i0_s4_ok :
    dmaxW_12_G_baseLcm_i0_s4.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i0_s4) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i0_s4 : ℚ := (27711 : ℚ) / 124

def pdW_12_G_baseLcm_i0_s4 : List PddWitness := [
  ⟨7, 3, 160, (1128 : ℚ), ⟨433, 18, (21 : ℚ) / 137⟩, 224, 1, 52, 100⟩,
  ⟨7, 4, 160, (2065 : ℚ), ⟨428, 18, (41 : ℚ) / 76⟩, 224, 1, 52, 100⟩,
  ⟨7, 5, 160, (3044 : ℚ), ⟨423, 18, (37 : ℚ) / 40⟩, 224, 1, 52, 100⟩,
  ⟨9, 2, 55, (1276 : ℚ), ⟨437, 18, (37 : ℚ) / 49⟩, 224, 1, 52, 100⟩,
  ⟨9, 3, 55, (3932 : ℚ), ⟨433, 18, (8 : ℚ) / 57⟩, 224, 1, 52, 100⟩,
  ⟨10, 2, 21, (536 : ℚ), ⟨437, 18, (67 : ℚ) / 86⟩, 224, 1, 52, 100⟩
]

theorem pdW_12_G_baseLcm_i0_s4_ok :
    pdW_12_G_baseLcm_i0_s4.all (checkPddWitnessRowQ 128 12 B_prior_12_G_baseLcm_i0_s4 StagedCellsLow.sharpM_12 lam_12_G_baseLcm_i0_s4 NQ_12_G_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_G_baseLcm_i1 : List CellRow := [
  ⟨3, 8, 45, (2592000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (11 : ℚ) / 309], (31443 : ℚ) / 142, ⟨442, 18, (61 : ℚ) / 71⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (96 : ℚ) / 1055], (35237 : ℚ) / 161, ⟨437, 18, (117 : ℚ) / 161⟩⟩,
  ⟨3, 8, 60, (3456000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (5 : ℚ) / 101, (20 : ℚ) / 303], (22385 : ℚ) / 104, ⟨430, 18, (25 : ℚ) / 52⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (21 : ℚ) / 652, (7 : ℚ) / 163, (13 : ℚ) / 227], (31793 : ℚ) / 149, ⟨426, 18, (112 : ℚ) / 149⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (3 : ℚ) / 139, (4 : ℚ) / 139, (16 : ℚ) / 417, (16 : ℚ) / 289], (6156 : ℚ) / 29, ⟨424, 18, (16 : ℚ) / 29⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309, (16 : ℚ) / 289], (20183 : ℚ) / 96, ⟨420, 18, (23 : ℚ) / 48⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (4 : ℚ) / 163, (11 : ℚ) / 309, (16 : ℚ) / 289], (14165 : ℚ) / 68, ⟨416, 18, (21 : ℚ) / 34⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (11 : ℚ) / 309, (16 : ℚ) / 289], (9463 : ℚ) / 46, ⟨411, 18, (10 : ℚ) / 23⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (18781 : ℚ) / 89, ⟨422, 18, (4 : ℚ) / 89⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (12812 : ℚ) / 59, ⟨434, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (8 : ℚ) / 133], (18329 : ℚ) / 86, ⟨426, 18, (11 : ℚ) / 43⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (20 : ℚ) / 507, (80 : ℚ) / 1521], (5657 : ℚ) / 27, ⟨419, 18, (1 : ℚ) / 27⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (13 : ℚ) / 571, (17 : ℚ) / 560, (13 : ℚ) / 257], (49159 : ℚ) / 236, ⟨416, 18, (71 : ℚ) / 118⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309], (31249 : ℚ) / 148, ⟨422, 18, (21 : ℚ) / 74⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (4 : ℚ) / 163, (13 : ℚ) / 257], (12789 : ℚ) / 62, ⟨412, 18, (17 : ℚ) / 31⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (13 : ℚ) / 257], (17921 : ℚ) / 88, ⟨407, 18, (13 : ℚ) / 44⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591], (46111 : ℚ) / 224, ⟨411, 18, (79 : ℚ) / 112⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591], (15572 : ℚ) / 75, ⟨415, 18, (19 : ℚ) / 75⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (9 : ℚ) / 217], (52211 : ℚ) / 250, ⟨417, 18, (86 : ℚ) / 125⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (13 : ℚ) / 571, (17 : ℚ) / 560], (29649 : ℚ) / 140, ⟨423, 18, (39 : ℚ) / 70⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221], (7541 : ℚ) / 36, ⟨418, 18, (17 : ℚ) / 18⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (4 : ℚ) / 163], (15090 : ℚ) / 73, ⟨413, 18, (31 : ℚ) / 73⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (12021 : ℚ) / 59, ⟨407, 18, (29 : ℚ) / 59⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601], (24165 : ℚ) / 122, ⟨396, 18, (9 : ℚ) / 61⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601], (16856 : ℚ) / 83, ⟨406, 18, (14 : ℚ) / 83⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (1 : ℚ) / 35], (51073 : ℚ) / 250, ⟨408, 18, (73 : ℚ) / 125⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (7 : ℚ) / 453, (15 : ℚ) / 728], (34727 : ℚ) / 172, ⟨403, 18, (69 : ℚ) / 86⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397], (25265 : ℚ) / 126, ⟨401, 18, (2 : ℚ) / 63⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591], (14026 : ℚ) / 71, ⟨395, 18, (7 : ℚ) / 71⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401], (28845 : ℚ) / 152, ⟨379, 18, (41 : ℚ) / 76⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401], (16298 : ℚ) / 83, ⟨392, 18, (60 : ℚ) / 83⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (7 : ℚ) / 366], (15379 : ℚ) / 80, ⟨384, 18, (19 : ℚ) / 40⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 587, (8 : ℚ) / 587], (20773 : ℚ) / 108, ⟨384, 18, (37 : ℚ) / 54⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601], (13408 : ℚ) / 69, ⟨388, 18, (44 : ℚ) / 69⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (15338 : ℚ) / 85, ⟨360, 18, (76 : ℚ) / 85⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (77165 : ℚ) / 404, ⟨382, 18, (1 : ℚ) / 202⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (21 : ℚ) / 1721], (24432 : ℚ) / 131, ⟨373, 18, (1 : ℚ) / 131⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811], (48819 : ℚ) / 254, ⟨384, 18, (51 : ℚ) / 127⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 31/16]` (`B ≤ 221.4296`). -/
theorem cells_12_G_baseLcm_i1_ok :
            cells_12_G_baseLcm_i1.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i1_s4 : List CellRow := [
  ⟨3, 8, 45, (2592000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (11 : ℚ) / 309], (26836 : ℚ) / 121, ⟨443, 18, (69 : ℚ) / 121⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (8 : ℚ) / 129], (22595 : ℚ) / 102, ⟨443, 18, (2 : ℚ) / 51⟩⟩,
  ⟨3, 8, 60, (3456000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (20 : ℚ) / 539, (80 : ℚ) / 1617], (3943 : ℚ) / 18, ⟨438, 18, (1 : ℚ) / 9⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (11 : ℚ) / 437, (19 : ℚ) / 566, (38 : ℚ) / 849], (102975 : ℚ) / 472, ⟨436, 18, (79 : ℚ) / 236⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 394, (14 : ℚ) / 591, (50 : ℚ) / 1583, (98 : ℚ) / 2327], (8711 : ℚ) / 40, ⟨435, 18, (11 : ℚ) / 20⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (8 : ℚ) / 629, (29 : ℚ) / 1710, (58 : ℚ) / 2565, (119 : ℚ) / 3947, (121 : ℚ) / 3010], (12754 : ℚ) / 59, ⟨432, 18, (20 : ℚ) / 59⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 544, (5 : ℚ) / 408, (5 : ℚ) / 306, (10 : ℚ) / 459, (33 : ℚ) / 1136, (11 : ℚ) / 284], (1927 : ℚ) / 9, ⟨428, 18, (2 : ℚ) / 9⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 601, (8 : ℚ) / 501, (28 : ℚ) / 1315, (112 : ℚ) / 3945, (115 : ℚ) / 3038], (17725 : ℚ) / 84, ⟨422, 18, (1 : ℚ) / 42⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (7821 : ℚ) / 37, ⟨422, 18, (28 : ℚ) / 37⟩⟩,
  ⟨4, 7, 375, (72000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (13268 : ℚ) / 61, ⟨435, 18, (1 : ℚ) / 61⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (8 : ℚ) / 133], (26045 : ℚ) / 122, ⟨426, 18, (59 : ℚ) / 61⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (20 : ℚ) / 507, (80 : ℚ) / 1521], (26654 : ℚ) / 127, ⟨419, 18, (95 : ℚ) / 127⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (13 : ℚ) / 571, (17 : ℚ) / 560, (13 : ℚ) / 257], (47991 : ℚ) / 230, ⟨417, 18, (36 : ℚ) / 115⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309], (43780 : ℚ) / 207, ⟨422, 18, (206 : ℚ) / 207⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (4 : ℚ) / 163, (13 : ℚ) / 257], (20663 : ℚ) / 100, ⟨413, 18, (13 : ℚ) / 50⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (13 : ℚ) / 257], (13675 : ℚ) / 67, ⟨408, 18, (14 : ℚ) / 67⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591], (62275 : ℚ) / 302, ⟨412, 18, (63 : ℚ) / 151⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591], (35357 : ℚ) / 170, ⟨415, 18, (82 : ℚ) / 85⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (9 : ℚ) / 217], (84935 : ℚ) / 406, ⟨418, 18, (81 : ℚ) / 203⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (13 : ℚ) / 571, (17 : ℚ) / 560], (17395 : ℚ) / 82, ⟨424, 18, (11 : ℚ) / 41⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221], (25599 : ℚ) / 122, ⟨419, 18, (40 : ℚ) / 61⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (4 : ℚ) / 163], (9111 : ℚ) / 44, ⟨414, 18, (3 : ℚ) / 22⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (17153 : ℚ) / 84, ⟨408, 18, (17 : ℚ) / 42⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601], (25399 : ℚ) / 128, ⟨396, 18, (55 : ℚ) / 64⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601], (5086 : ℚ) / 25, ⟨406, 18, (22 : ℚ) / 25⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401, (1 : ℚ) / 35], (18009 : ℚ) / 88, ⟨409, 18, (13 : ℚ) / 44⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (7 : ℚ) / 453, (15 : ℚ) / 728], (14967 : ℚ) / 74, ⟨404, 18, (19 : ℚ) / 37⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397], (29729 : ℚ) / 148, ⟨401, 18, (55 : ℚ) / 74⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 601, (10 : ℚ) / 591], (32473 : ℚ) / 164, ⟨396, 18, (1 : ℚ) / 82⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401], (92401 : ℚ) / 486, ⟨380, 18, (61 : ℚ) / 243⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 401], (10426 : ℚ) / 53, ⟨393, 18, (23 : ℚ) / 53⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (7 : ℚ) / 366], (11363 : ℚ) / 59, ⟨385, 18, (11 : ℚ) / 59⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (6 : ℚ) / 587, (8 : ℚ) / 587], (22353 : ℚ) / 116, ⟨385, 18, (23 : ℚ) / 58⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 601], (9544 : ℚ) / 49, ⟨389, 18, (27 : ℚ) / 49⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (12837 : ℚ) / 71, ⟨361, 18, (43 : ℚ) / 71⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (28321 : ℚ) / 148, ⟨382, 18, (53 : ℚ) / 74⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (21 : ℚ) / 1721], (11959 : ℚ) / 64, ⟨373, 18, (23 : ℚ) / 32⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (20807 : ℚ) / 108, ⟨385, 18, (17 : ℚ) / 54⟩⟩
]

theorem prevCells_12_G_baseLcm_i1_s4_ok :
    prevCells_12_G_baseLcm_i1_s4.all (checkCellRow 12 ((26836 : ℚ) / 121)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i1_s4 : List (ℕ × ℚ) := [(3, (2746763329463524620 : ℚ)), (4, (814843490401800724 : ℚ)), (5, (255548577833253220 : ℚ)), (6, (55635521159187900 : ℚ)), (7, (11127104231837580 : ℚ)), (8, (4202519205845343 : ℚ))]

theorem lam_12_G_baseLcm_i1_s4_ok_p1 :
    (prevCells_12_G_baseLcm_i1_s4.take 19).all (checkCellLambdaRow lam_12_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i1_s4_ok_p2 :
    (prevCells_12_G_baseLcm_i1_s4.drop 19).all (checkCellLambdaRow lam_12_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i1_s4_ok :
    prevCells_12_G_baseLcm_i1_s4.all (checkCellLambdaRow lam_12_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 19 prevCells_12_G_baseLcm_i1_s4 (checkCellLambdaRow lam_12_G_baseLcm_i1_s4) lam_12_G_baseLcm_i1_s4_ok_p1 lam_12_G_baseLcm_i1_s4_ok_p2

def dmaxW_12_G_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 154, 2, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨438, 18, (137 : ℚ) / 171⟩⟩,
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨416, 18, (46 : ℚ) / 67⟩⟩
]

theorem dmaxW_12_G_baseLcm_i1_s4_ok :
    dmaxW_12_G_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i1_s4 : ℚ := (26836 : ℚ) / 121

def pdW_12_G_baseLcm_i1_s4 : List PddWitness := [
  ⟨9, 2, 50, (688 : ℚ), ⟨434, 18, (25 : ℚ) / 68⟩, 222, 1, 21, 100⟩,
  ⟨9, 3, 50, (2727 : ℚ), ⟨429, 18, (25 : ℚ) / 33⟩, 222, 1, 21, 100⟩,
  ⟨10, 2, 17, (289 : ℚ), ⟨434, 18, (13 : ℚ) / 35⟩, 222, 1, 21, 100⟩
]

theorem pdW_12_G_baseLcm_i1_s4_ok :
    pdW_12_G_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 12 B_prior_12_G_baseLcm_i1_s4 StagedCellsLow.sharpM_12 lam_12_G_baseLcm_i1_s4 NQ_12_G_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_G_baseLcm_i2 : List CellRow := [
  ⟨3, 8, 45, (518400 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 726], (8202 : ℚ) / 37, ⟨443, 18, (13 : ℚ) / 37⟩⟩,
  ⟨3, 8, 75, (864000 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213, (15 : ℚ) / 172], (22574 : ℚ) / 103, ⟨438, 18, (34 : ℚ) / 103⟩⟩,
  ⟨3, 8, 60, (691200 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (12 : ℚ) / 253, (16 : ℚ) / 253], (18967 : ℚ) / 88, ⟨431, 18, (3 : ℚ) / 44⟩⟩,
  ⟨3, 8, 63, (725760 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (13 : ℚ) / 421, (7 : ℚ) / 170, (14 : ℚ) / 255], (20085 : ℚ) / 94, ⟨427, 18, (16 : ℚ) / 47⟩⟩,
  ⟨3, 8, 75, (864000 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (4 : ℚ) / 193, (11 : ℚ) / 398, (15 : ℚ) / 407, (19 : ℚ) / 360], (12751 : ℚ) / 60, ⟨425, 18, (1 : ℚ) / 30⟩⟩,
  ⟨3, 8, 81, (933120 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726, (19 : ℚ) / 360], (11785 : ℚ) / 56, ⟨420, 18, (25 : ℚ) / 28⟩⟩,
  ⟨3, 8, 93, (1071360 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213, (25 : ℚ) / 726, (19 : ℚ) / 360], (24205 : ℚ) / 116, ⟨417, 18, (19 : ℚ) / 58⟩⟩,
  ⟨3, 8, 99, (1140480 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 726, (19 : ℚ) / 360], (7631 : ℚ) / 37, ⟨412, 18, (18 : ℚ) / 37⟩⟩,
  ⟨4, 7, 135, (72000 : ℚ) / 157, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213], (35513 : ℚ) / 168, ⟨422, 18, (65 : ℚ) / 84⟩⟩,
  ⟨4, 7, 375, (200000 : ℚ) / 157, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213], (25667 : ℚ) / 118, ⟨435, 18, (2 : ℚ) / 59⟩⟩,
  ⟨4, 7, 470, (752000 : ℚ) / 471, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (15 : ℚ) / 259], (16009 : ℚ) / 75, ⟨426, 18, (68 : ℚ) / 75⟩⟩,
  ⟨4, 7, 525, (280000 : ℚ) / 157, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (17 : ℚ) / 428, (15 : ℚ) / 281], (26783 : ℚ) / 128, ⟨418, 18, (31 : ℚ) / 64⟩⟩,
  ⟨4, 7, 620, (992000 : ℚ) / 471, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (16 : ℚ) / 735, (53 : ℚ) / 1826, (15 : ℚ) / 281], (37867 : ℚ) / 182, ⟨416, 18, (11 : ℚ) / 91⟩⟩,
  ⟨4, 7, 1029, (548800 : ℚ) / 157, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726], (22829 : ℚ) / 108, ⟨422, 18, (41 : ℚ) / 54⟩⟩,
  ⟨4, 7, 1029, (548800 : ℚ) / 157, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213, (15 : ℚ) / 281], (5978 : ℚ) / 29, ⟨412, 18, (8 : ℚ) / 29⟩⟩,
  ⟨4, 7, 1089, (580800 : ℚ) / 157, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213, (15 : ℚ) / 281], (17313 : ℚ) / 85, ⟨407, 18, (31 : ℚ) / 85⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554], (50461 : ℚ) / 244, ⟨413, 18, (75 : ℚ) / 122⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554], (33373 : ℚ) / 160, ⟨417, 18, (13 : ℚ) / 80⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (17 : ℚ) / 428], (21401 : ℚ) / 102, ⟨419, 18, (32 : ℚ) / 51⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (16 : ℚ) / 735, (53 : ℚ) / 1826], (8296 : ℚ) / 39, ⟨425, 18, (17 : ℚ) / 39⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239], (16619 : ℚ) / 79, ⟨420, 18, (58 : ℚ) / 79⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213], (9349 : ℚ) / 45, ⟨415, 18, (23 : ℚ) / 45⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213], (5124 : ℚ) / 25, ⟨409, 18, (23 : ℚ) / 25⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452], (10138 : ℚ) / 51, ⟨397, 18, (29 : ℚ) / 51⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452], (22825 : ℚ) / 112, ⟨407, 18, (33 : ℚ) / 56⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (8 : ℚ) / 293], (29515 : ℚ) / 144, ⟨409, 18, (67 : ℚ) / 72⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 543, (21 : ℚ) / 1069], (27139 : ℚ) / 134, ⟨405, 18, (4 : ℚ) / 67⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020], (8253 : ℚ) / 41, ⟨402, 18, (24 : ℚ) / 41⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554], (32355 : ℚ) / 163, ⟨396, 18, (162 : ℚ) / 163⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991], (7797 : ℚ) / 41, ⟨380, 18, (14 : ℚ) / 41⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991], (15741 : ℚ) / 80, ⟨393, 18, (21 : ℚ) / 40⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (6 : ℚ) / 331], (41605 : ℚ) / 216, ⟨385, 18, (25 : ℚ) / 108⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 307, (4 : ℚ) / 307], (3279 : ℚ) / 17, ⟨385, 18, (13 : ℚ) / 17⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90], (8776 : ℚ) / 45, ⟨390, 18, (2 : ℚ) / 45⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (25090 : ℚ) / 139, ⟨361, 18, (1 : ℚ) / 139⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (48911 : ℚ) / 256, ⟨382, 18, (15 : ℚ) / 128⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 426], (3548 : ℚ) / 19, ⟨373, 18, (9 : ℚ) / 19⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 478, (2 : ℚ) / 239], (94745 : ℚ) / 492, ⟨385, 18, (35 : ℚ) / 246⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[31/16, 39/16]` (`B ≤ 221.6757`). -/
theorem cells_12_G_baseLcm_i2_ok :
            cells_12_G_baseLcm_i2.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i2_s4 : List CellRow := [
  ⟨3, 8, 45, (518400 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 726], (7105 : ℚ) / 32, ⟨444, 18, (1 : ℚ) / 16⟩⟩,
  ⟨3, 8, 75, (864000 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213, (15 : ℚ) / 172], (10537 : ℚ) / 48, ⟨439, 18, (1 : ℚ) / 24⟩⟩,
  ⟨3, 8, 60, (691200 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (12 : ℚ) / 253, (16 : ℚ) / 253], (21589 : ℚ) / 100, ⟨431, 18, (39 : ℚ) / 50⟩⟩,
  ⟨3, 8, 63, (725760 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (13 : ℚ) / 421, (7 : ℚ) / 170, (14 : ℚ) / 255], (16480 : ℚ) / 77, ⟨428, 18, (4 : ℚ) / 77⟩⟩,
  ⟨3, 8, 75, (864000 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (4 : ℚ) / 193, (11 : ℚ) / 398, (15 : ℚ) / 407, (19 : ℚ) / 360], (10005 : ℚ) / 47, ⟨425, 18, (35 : ℚ) / 47⟩⟩,
  ⟨3, 8, 81, (933120 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726, (19 : ℚ) / 360], (20237 : ℚ) / 96, ⟨421, 18, (29 : ℚ) / 48⟩⟩,
  ⟨3, 8, 93, (1071360 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213, (25 : ℚ) / 726, (19 : ℚ) / 360], (10660 : ℚ) / 51, ⟨418, 18, (2 : ℚ) / 51⟩⟩,
  ⟨3, 8, 99, (1140480 : ℚ) / 5909, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1107, (7 : ℚ) / 1116, (7 : ℚ) / 837, (28 : ℚ) / 2511, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 726, (19 : ℚ) / 360], (73585 : ℚ) / 356, ⟨413, 18, (71 : ℚ) / 178⟩⟩,
  ⟨4, 7, 135, (72000 : ℚ) / 157, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213], (28797 : ℚ) / 136, ⟨423, 18, (33 : ℚ) / 68⟩⟩,
  ⟨4, 7, 375, (200000 : ℚ) / 157, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213], (22223 : ℚ) / 102, ⟨435, 18, (38 : ℚ) / 51⟩⟩,
  ⟨4, 7, 470, (752000 : ℚ) / 471, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (15 : ℚ) / 259], (23519 : ℚ) / 110, ⟨427, 18, (34 : ℚ) / 55⟩⟩,
  ⟨4, 7, 525, (280000 : ℚ) / 157, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (17 : ℚ) / 428, (15 : ℚ) / 281], (19283 : ℚ) / 92, ⟨419, 18, (9 : ℚ) / 46⟩⟩,
  ⟨4, 7, 620, (992000 : ℚ) / 471, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (16 : ℚ) / 735, (53 : ℚ) / 1826, (15 : ℚ) / 281], (59607 : ℚ) / 286, ⟨416, 18, (119 : ℚ) / 143⟩⟩,
  ⟨4, 7, 1029, (548800 : ℚ) / 157, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726], (7199 : ℚ) / 34, ⟨423, 18, (8 : ℚ) / 17⟩⟩,
  ⟨4, 7, 1029, (548800 : ℚ) / 157, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213, (15 : ℚ) / 281], (15900 : ℚ) / 77, ⟨412, 18, (76 : ℚ) / 77⟩⟩,
  ⟨4, 7, 1089, (580800 : ℚ) / 157, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (7 : ℚ) / 1116, (7 : ℚ) / 837, (28 : ℚ) / 2511, (9 : ℚ) / 554, (5 : ℚ) / 213, (15 : ℚ) / 281], (13269 : ℚ) / 65, ⟨408, 18, (18 : ℚ) / 65⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554], (10151 : ℚ) / 49, ⟨414, 18, (16 : ℚ) / 49⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554], (43041 : ℚ) / 206, ⟨417, 18, (90 : ℚ) / 103⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (17 : ℚ) / 428], (12400 : ℚ) / 59, ⟨420, 18, (20 : ℚ) / 59⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (16 : ℚ) / 735, (53 : ℚ) / 1826], (14489 : ℚ) / 68, ⟨426, 18, (5 : ℚ) / 34⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239], (21283 : ℚ) / 101, ⟨421, 18, (45 : ℚ) / 101⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213], (1873 : ℚ) / 9, ⟨416, 18, (2 : ℚ) / 9⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1107, (7 : ℚ) / 1116, (7 : ℚ) / 837, (28 : ℚ) / 2511, (9 : ℚ) / 554, (5 : ℚ) / 213], (48889 : ℚ) / 238, ⟨410, 18, (99 : ℚ) / 119⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452], (9957 : ℚ) / 50, ⟨398, 18, (7 : ℚ) / 25⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452], (42055 : ℚ) / 206, ⟨408, 18, (31 : ℚ) / 103⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991, (8 : ℚ) / 293], (27513 : ℚ) / 134, ⟨410, 18, (43 : ℚ) / 67⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 543, (21 : ℚ) / 1069], (19477 : ℚ) / 96, ⟨405, 18, (37 : ℚ) / 48⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020], (25811 : ℚ) / 128, ⟨403, 18, (19 : ℚ) / 64⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089], [(1 : ℚ) / 1107, (7 : ℚ) / 1116, (7 : ℚ) / 837, (28 : ℚ) / 2511, (9 : ℚ) / 554], (12733 : ℚ) / 64, ⟨397, 18, (29 : ℚ) / 32⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991], (43059 : ℚ) / 226, ⟨381, 18, (6 : ℚ) / 113⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 991], (21683 : ℚ) / 110, ⟨394, 18, (13 : ℚ) / 55⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (6 : ℚ) / 331], (6754 : ℚ) / 35, ⟨385, 18, (33 : ℚ) / 35⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 307, (4 : ℚ) / 307], (4058 : ℚ) / 21, ⟨386, 18, (10 : ℚ) / 21⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081], [(1 : ℚ) / 1107, (7 : ℚ) / 1116, (7 : ℚ) / 837, (28 : ℚ) / 2511], (36359 : ℚ) / 186, ⟨390, 18, (89 : ℚ) / 93⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214], (12841 : ℚ) / 71, ⟨361, 18, (51 : ℚ) / 71⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214], (13399 : ℚ) / 70, ⟨382, 18, (29 : ℚ) / 35⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 426], (10103 : ℚ) / 54, ⟨374, 18, (5 : ℚ) / 27⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089], [(1 : ℚ) / 1107, (2 : ℚ) / 317, (6 : ℚ) / 713], (21619 : ℚ) / 112, ⟨386, 18, (3 : ℚ) / 56⟩⟩
]

theorem prevCells_12_G_baseLcm_i2_s4_ok :
    prevCells_12_G_baseLcm_i2_s4.all (checkCellRow 12 ((7105 : ℚ) / 32)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i2_s4 : List (ℕ × ℚ) := [(3, (3480456630185232971 : ℚ)), (4, (998753624364449315 : ℚ)), (5, (298857580277466107 : ℚ)), (6, (62243235319249452 : ℚ)), (7, (11896318013235390 : ℚ)), (8, (4469476397270718 : ℚ))]

theorem lam_12_G_baseLcm_i2_s4_ok_p1 :
    (prevCells_12_G_baseLcm_i2_s4.take 19).all (checkCellLambdaRow lam_12_G_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i2_s4_ok_p2 :
    (prevCells_12_G_baseLcm_i2_s4.drop 19).all (checkCellLambdaRow lam_12_G_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i2_s4_ok :
    prevCells_12_G_baseLcm_i2_s4.all (checkCellLambdaRow lam_12_G_baseLcm_i2_s4) = true :=
  StagedCells.list_all_of_split 19 prevCells_12_G_baseLcm_i2_s4 (checkCellLambdaRow lam_12_G_baseLcm_i2_s4) lam_12_G_baseLcm_i2_s4_ok_p1 lam_12_G_baseLcm_i2_s4_ok_p2

def dmaxW_12_G_baseLcm_i2_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 154, 2, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨441, 18, (43 : ℚ) / 67⟩⟩,
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨419, 18, (29 : ℚ) / 55⟩⟩
]

theorem dmaxW_12_G_baseLcm_i2_s4_ok :
    dmaxW_12_G_baseLcm_i2_s4.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i2_s4) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i2_s4 : ℚ := (7105 : ℚ) / 32

def cells_12_G_baseLcm_i3 : List CellRow := [
  ⟨3, 8, 45, (2592000 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (5 : ℚ) / 223, (11 : ℚ) / 334], (37141 : ℚ) / 168, ⟨442, 18, (13 : ℚ) / 84⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (5 : ℚ) / 223, (56 : ℚ) / 671], (34533 : ℚ) / 158, ⟨437, 18, (10 : ℚ) / 79⟩⟩,
  ⟨3, 8, 60, (3456000 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (21 : ℚ) / 463, (15 : ℚ) / 248], (57601 : ℚ) / 268, ⟨429, 18, (115 : ℚ) / 134⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (39 : ℚ) / 1327, (27 : ℚ) / 689, (15 : ℚ) / 287], (24701 : ℚ) / 116, ⟨425, 18, (51 : ℚ) / 58⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (11 : ℚ) / 562, (13 : ℚ) / 498, (26 : ℚ) / 747, (5 : ℚ) / 99], (10583 : ℚ) / 50, ⟨423, 18, (8 : ℚ) / 25⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (11 : ℚ) / 334, (5 : ℚ) / 99], (18045 : ℚ) / 86, ⟨419, 18, (28 : ℚ) / 43⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 447, (5 : ℚ) / 419, (13 : ℚ) / 817, (5 : ℚ) / 223, (11 : ℚ) / 334, (5 : ℚ) / 99], (11458 : ℚ) / 55, ⟨416, 18, (36 : ℚ) / 55⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223, (11 : ℚ) / 334, (5 : ℚ) / 99], (21839 : ℚ) / 106, ⟨412, 18, (3 : ℚ) / 53⟩⟩,
  ⟨4, 7, 135, (972000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (5 : ℚ) / 223], (12882 : ℚ) / 61, ⟨422, 18, (22 : ℚ) / 61⟩⟩,
  ⟨4, 7, 375, (2700000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (5 : ℚ) / 223], (6302 : ℚ) / 29, ⟨434, 18, (18 : ℚ) / 29⟩⟩,
  ⟨4, 7, 470, (3384000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (15 : ℚ) / 271], (7890 : ℚ) / 37, ⟨426, 18, (18 : ℚ) / 37⟩⟩,
  ⟨4, 7, 525, (3780000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (11 : ℚ) / 294, (11 : ℚ) / 194], (16454 : ℚ) / 79, ⟨416, 18, (44 : ℚ) / 79⟩⟩,
  ⟨4, 7, 620, (4464000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (12 : ℚ) / 589, (5 : ℚ) / 184, (11 : ℚ) / 194], (224389 : ℚ) / 1084, ⟨414, 18, (1 : ℚ) / 542⟩⟩,
  ⟨4, 7, 1029, (7408800 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (11 : ℚ) / 334], (2745 : ℚ) / 13, ⟨422, 18, (4 : ℚ) / 13⟩⟩,
  ⟨4, 7, 1029, (7408800 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 447, (5 : ℚ) / 419, (13 : ℚ) / 817, (5 : ℚ) / 223, (11 : ℚ) / 194], (33713 : ℚ) / 164, ⟨411, 18, (11 : ℚ) / 82⟩⟩,
  ⟨4, 7, 1089, (7840800 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223, (11 : ℚ) / 194], (23575 : ℚ) / 116, ⟨406, 18, (27 : ℚ) / 58⟩⟩,
  ⟨5, 6, 1785, (102816000 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200], (12433 : ℚ) / 60, ⟨414, 18, (13 : ℚ) / 30⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200], (22153 : ℚ) / 106, ⟨417, 18, (52 : ℚ) / 53⟩⟩,
  ⟨5, 6, 7203, (414892800 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (11 : ℚ) / 294], (26473 : ℚ) / 126, ⟨420, 18, (13 : ℚ) / 63⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (12 : ℚ) / 589, (5 : ℚ) / 184], (26401 : ℚ) / 124, ⟨425, 18, (51 : ℚ) / 62⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212], (42153 : ℚ) / 200, ⟨421, 18, (53 : ℚ) / 100⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 447, (5 : ℚ) / 419, (13 : ℚ) / 817, (5 : ℚ) / 223], (31891 : ℚ) / 153, ⟨416, 18, (134 : ℚ) / 153⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223], (11317 : ℚ) / 55, ⟨411, 18, (29 : ℚ) / 55⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (15751 : ℚ) / 79, ⟨398, 18, (60 : ℚ) / 79⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (8380 : ℚ) / 41, ⟨408, 18, (32 : ℚ) / 41⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 199], (48505 : ℚ) / 236, ⟨411, 18, (7 : ℚ) / 118⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (3 : ℚ) / 218, (2 : ℚ) / 109], (13421 : ℚ) / 66, ⟨406, 18, (23 : ℚ) / 33⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 447, (5 : ℚ) / 419, (13 : ℚ) / 817], (19427 : ℚ) / 96, ⟨404, 18, (35 : ℚ) / 48⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200], (36743 : ℚ) / 184, ⟨399, 18, (35 : ℚ) / 92⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145], (13697 : ℚ) / 72, ⟨380, 18, (17 : ℚ) / 36⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145], (24013 : ℚ) / 122, ⟨393, 18, (40 : ℚ) / 61⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 409], (24313 : ℚ) / 126, ⟨385, 18, (58 : ℚ) / 63⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 964, (3 : ℚ) / 241], (22051 : ℚ) / 114, ⟨386, 18, (49 : ℚ) / 57⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030], (3719 : ℚ) / 19, ⟨391, 18, (9 : ℚ) / 19⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (25090 : ℚ) / 139, ⟨361, 18, (1 : ℚ) / 139⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (48911 : ℚ) / 256, ⟨382, 18, (15 : ℚ) / 128⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 343], (9152 : ℚ) / 49, ⟨373, 18, (27 : ℚ) / 49⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (39683 : ℚ) / 206, ⟨385, 18, (28 : ℚ) / 103⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[39/16, 27/8]` (`B ≤ 221.0774`). -/
theorem cells_12_G_baseLcm_i3_ok :
            cells_12_G_baseLcm_i3.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i3_s3 : List CellRow := [
  ⟨3, 8, 45, (2592000 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 206, (2 : ℚ) / 103, (13 : ℚ) / 415], (11892 : ℚ) / 53, ⟨448, 18, (40 : ℚ) / 53⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 206, (2 : ℚ) / 103, (36 : ℚ) / 503], (7342 : ℚ) / 33, ⟨444, 18, (32 : ℚ) / 33⟩⟩,
  ⟨3, 8, 60, (3456000 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (1214404 : ℚ) / 13344409, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 200, (9 : ℚ) / 232, (3 : ℚ) / 58], (3719 : ℚ) / 17, ⟨437, 18, (9 : ℚ) / 17⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (18 : ℚ) / 701, (24 : ℚ) / 701, (32 : ℚ) / 701], (34773 : ℚ) / 160, ⟨434, 18, (53 : ℚ) / 80⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (20 : ℚ) / 1121, (27 : ℚ) / 1135, (19 : ℚ) / 599, (11 : ℚ) / 260], (15361 : ℚ) / 71, ⟨432, 18, (50 : ℚ) / 71⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345, (9 : ℚ) / 724, (3 : ℚ) / 181, (4 : ℚ) / 181, (13 : ℚ) / 424, (11 : ℚ) / 269], (27037 : ℚ) / 126, ⟨429, 18, (10 : ℚ) / 63⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (10 : ℚ) / 1139, (19 : ℚ) / 1623, (31 : ℚ) / 1986, (62 : ℚ) / 2979, (13 : ℚ) / 424, (11 : ℚ) / 269], (98011 : ℚ) / 458, ⟨427, 18, (228 : ℚ) / 229⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 42739, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (3 : ℚ) / 206, (2 : ℚ) / 103, (13 : ℚ) / 424, (11 : ℚ) / 269], (83689 : ℚ) / 400, ⟨418, 18, (89 : ℚ) / 200⟩⟩,
  ⟨4, 7, 135, (972000 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 206, (2 : ℚ) / 103], (10709 : ℚ) / 50, ⟨428, 18, (9 : ℚ) / 25⟩⟩,
  ⟨4, 7, 375, (2700000 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 206, (2 : ℚ) / 103], (22031 : ℚ) / 100, ⟨440, 18, (31 : ℚ) / 50⟩⟩,
  ⟨4, 7, 470, (3384000 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (1214404 : ℚ) / 13344409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 200, (8 : ℚ) / 159], (15320 : ℚ) / 71, ⟨431, 18, (39 : ℚ) / 71⟩⟩,
  ⟨4, 7, 525, (3780000 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (7 : ℚ) / 206, (19 : ℚ) / 316], (8629 : ℚ) / 41, ⟨420, 18, (38 : ℚ) / 41⟩⟩,
  ⟨4, 7, 620, (4464000 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (9 : ℚ) / 476, (3 : ℚ) / 119, (19 : ℚ) / 316], (16970 : ℚ) / 81, ⟨419, 18, (1 : ℚ) / 81⟩⟩,
  ⟨4, 7, 1029, (7408800 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (1214404 : ℚ) / 13344409], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345, (9 : ℚ) / 724, (3 : ℚ) / 181, (4 : ℚ) / 181, (13 : ℚ) / 415], (18019 : ℚ) / 84, ⟨429, 18, (1 : ℚ) / 42⟩⟩,
  ⟨4, 7, 1029, (7408800 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (10 : ℚ) / 1139, (19 : ℚ) / 1623, (31 : ℚ) / 1986, (62 : ℚ) / 2979, (19 : ℚ) / 316], (12133 : ℚ) / 58, ⟨418, 18, (11 : ℚ) / 29⟩⟩,
  ⟨4, 7, 1089, (7840800 : ℚ) / 2747, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (3 : ℚ) / 206, (2 : ℚ) / 103, (19 : ℚ) / 316], (25343 : ℚ) / 124, ⟨408, 18, (47 : ℚ) / 62⟩⟩,
  ⟨5, 6, 1785, (102816000 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 200], (22591 : ℚ) / 108, ⟨418, 18, (19 : ℚ) / 54⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (3 : ℚ) / 200], (54425 : ℚ) / 258, ⟨421, 18, (116 : ℚ) / 129⟩⟩,
  ⟨5, 6, 7203, (414892800 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395, (7 : ℚ) / 206], (5316 : ℚ) / 25, ⟨425, 18, (7 : ℚ) / 25⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (9 : ℚ) / 476, (3 : ℚ) / 119], (23303 : ℚ) / 108, ⟨431, 18, (29 : ℚ) / 54⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345, (9 : ℚ) / 724, (3 : ℚ) / 181, (4 : ℚ) / 181], (13257 : ℚ) / 62, ⟨427, 18, (20 : ℚ) / 31⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (10 : ℚ) / 1139, (19 : ℚ) / 1623, (31 : ℚ) / 1986, (62 : ℚ) / 2979], (24215 : ℚ) / 114, ⟨424, 18, (47 : ℚ) / 57⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (3 : ℚ) / 206, (2 : ℚ) / 103], (13472 : ℚ) / 65, ⟨414, 18, (34 : ℚ) / 65⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395], (11879 : ℚ) / 59, ⟨402, 18, (40 : ℚ) / 59⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (4 : ℚ) / 395], (30127 : ℚ) / 146, ⟨412, 18, (51 : ℚ) / 73⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958, (5 : ℚ) / 199], (18259 : ℚ) / 88, ⟨414, 18, (43 : ℚ) / 44⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345, (3 : ℚ) / 218, (2 : ℚ) / 109], (35301 : ℚ) / 172, ⟨410, 18, (41 : ℚ) / 86⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (7 : ℚ) / 759, (19 : ℚ) / 1545, (66 : ℚ) / 4025], (35261 : ℚ) / 172, ⟨410, 18, (1 : ℚ) / 86⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (3 : ℚ) / 200], (28421 : ℚ) / 142, ⟨400, 18, (21 : ℚ) / 71⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958], (24601 : ℚ) / 128, ⟨384, 18, (25 : ℚ) / 64⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 365, (7 : ℚ) / 958], (21469 : ℚ) / 108, ⟨397, 18, (31 : ℚ) / 54⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345, (7 : ℚ) / 409], (3897 : ℚ) / 20, ⟨389, 18, (7 : ℚ) / 10⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (6 : ℚ) / 611, (8 : ℚ) / 611], (29009 : ℚ) / 148, ⟨392, 18, (1 : ℚ) / 74⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (22170 : ℚ) / 113, ⟨392, 18, (44 : ℚ) / 113⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345], (27359 : ℚ) / 150, ⟨364, 18, (59 : ℚ) / 75⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (2 : ℚ) / 345], (26241 : ℚ) / 136, ⟨385, 18, (61 : ℚ) / 68⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (11236 : ℚ) / 4060225, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 1610, (9 : ℚ) / 704], (5114 : ℚ) / 27, ⟨378, 18, (22 : ℚ) / 27⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (18923 : ℚ) / 98, ⟨386, 18, (9 : ℚ) / 49⟩⟩
]

theorem prevCells_12_G_baseLcm_i3_s3_ok :
    prevCells_12_G_baseLcm_i3_s3.all (checkCellRow 12 ((11892 : ℚ) / 53)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i3_s3 : List (ℕ × ℚ) := [(3, (7443721863085412380 : ℚ)), (4, (1943140245383742188 : ℚ)), (5, (523194211095379134 : ℚ)), (6, (89330211376100730 : ℚ)), (7, (15711343709364450 : ℚ)), (8, (4518181253750769 : ℚ))]

theorem lam_12_G_baseLcm_i3_s3_ok_p1 :
    (prevCells_12_G_baseLcm_i3_s3.take 19).all (checkCellLambdaRow lam_12_G_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i3_s3_ok_p2 :
    (prevCells_12_G_baseLcm_i3_s3.drop 19).all (checkCellLambdaRow lam_12_G_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i3_s3_ok :
    prevCells_12_G_baseLcm_i3_s3.all (checkCellLambdaRow lam_12_G_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 19 prevCells_12_G_baseLcm_i3_s3 (checkCellLambdaRow lam_12_G_baseLcm_i3_s3) lam_12_G_baseLcm_i3_s3_ok_p1 lam_12_G_baseLcm_i3_s3_ok_p2

def dmaxW_12_G_baseLcm_i3_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨428, 18, (13 : ℚ) / 20⟩⟩,
  ⟨2, 9, 224, 6, (900 : ℚ) / 231361, (1 : ℚ), ⟨432, 18, (61 : ℚ) / 74⟩⟩,
  ⟨2, 10, 224, 2, (900 : ℚ) / 231361, (1 : ℚ), ⟨401, 18, (109 : ℚ) / 110⟩⟩
]

theorem dmaxW_12_G_baseLcm_i3_s3_ok :
    dmaxW_12_G_baseLcm_i3_s3.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i3_s3) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i3_s3 : ℚ := (11892 : ℚ) / 53

def pdW_12_G_baseLcm_i3_s3 : List PddWitness := [
  ⟨1, 10, 154, (3 : ℚ) / 2, ⟨444, 18, (41 : ℚ) / 42⟩, 225, 1, 62, 100⟩,
  ⟨2, 8, 224, (3 : ℚ), ⟨429, 18, (43 : ℚ) / 62⟩, 225, 1, 62, 100⟩,
  ⟨7, 3, 136, (344 : ℚ), ⟨435, 18, (2 : ℚ) / 81⟩, 225, 1, 62, 100⟩,
  ⟨7, 4, 136, (938 : ℚ), ⟨430, 18, (14 : ℚ) / 39⟩, 225, 1, 62, 100⟩,
  ⟨7, 5, 136, (1765 : ℚ), ⟨425, 18, (29 : ℚ) / 39⟩, 225, 1, 62, 100⟩,
  ⟨8, 3, 88, (808 : ℚ), ⟨434, 18, (42 : ℚ) / 43⟩, 225, 1, 62, 100⟩,
  ⟨8, 4, 88, (2217 : ℚ), ⟨430, 18, (10 : ℚ) / 29⟩, 225, 1, 62, 100⟩,
  ⟨9, 2, 35, (199 : ℚ), ⟨439, 18, (23 : ℚ) / 30⟩, 225, 1, 62, 100⟩,
  ⟨9, 3, 35, (1319 : ℚ), ⟨434, 18, (71 : ℚ) / 74⟩, 225, 1, 62, 100⟩,
  ⟨10, 2, 7, (86 : ℚ), ⟨440, 18, (7 : ℚ) / 69⟩, 225, 1, 62, 100⟩
]

theorem pdW_12_G_baseLcm_i3_s3_ok :
    pdW_12_G_baseLcm_i3_s3.all (checkPddWitnessRowQ 128 12 B_prior_12_G_baseLcm_i3_s3 StagedCellsLow.sharpM_12 lam_12_G_baseLcm_i3_s3 NQ_12_G_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_G_baseLcm_i4 : List CellRow := [
  ⟨3, 8, 45, (648000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356], (21239 : ℚ) / 97, ⟨437, 18, (89 : ℚ) / 97⟩⟩,
  ⟨3, 8, 75, (1080000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244, (13 : ℚ) / 184], (10636 : ℚ) / 49, ⟨434, 18, (6 : ℚ) / 49⟩⟩,
  ⟨3, 8, 60, (864000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 128, (5 : ℚ) / 96], (14744 : ℚ) / 69, ⟨427, 18, (25 : ℚ) / 69⟩⟩,
  ⟨3, 8, 63, (907200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (18 : ℚ) / 701, (24 : ℚ) / 701, (32 : ℚ) / 701], (26723 : ℚ) / 126, ⟨424, 18, (11 : ℚ) / 63⟩⟩,
  ⟨3, 8, 75, (1080000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (20 : ℚ) / 1121, (27 : ℚ) / 1135, (19 : ℚ) / 599, (11 : ℚ) / 260], (7811 : ℚ) / 37, ⟨422, 18, (8 : ℚ) / 37⟩⟩,
  ⟨3, 8, 81, (1166400 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (26 : ℚ) / 859, (9 : ℚ) / 223], (19669 : ℚ) / 94, ⟨418, 18, (23 : ℚ) / 47⟩⟩,
  ⟨3, 8, 93, (1339200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929, (26 : ℚ) / 859, (9 : ℚ) / 223], (12051 : ℚ) / 58, ⟨415, 18, (16 : ℚ) / 29⟩⟩,
  ⟨3, 8, 99, (1425600 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (26 : ℚ) / 859, (9 : ℚ) / 223], (21781 : ℚ) / 106, ⟨410, 18, (51 : ℚ) / 53⟩⟩,
  ⟨4, 7, 135, (864000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244], (17543 : ℚ) / 84, ⟨417, 18, (29 : ℚ) / 42⟩⟩,
  ⟨4, 7, 375, (2400000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244], (17413 : ℚ) / 81, ⟨429, 18, (77 : ℚ) / 81⟩⟩,
  ⟨4, 7, 470, (3008000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (13 : ℚ) / 253], (14757 : ℚ) / 70, ⟨421, 18, (22 : ℚ) / 35⟩⟩,
  ⟨4, 7, 525, (3360000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (20 : ℚ) / 573, (9 : ℚ) / 152], (12319 : ℚ) / 60, ⟨410, 18, (19 : ℚ) / 30⟩⟩,
  ⟨4, 7, 620, (3968000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (6 : ℚ) / 311, (7 : ℚ) / 272, (9 : ℚ) / 152], (5924 : ℚ) / 29, ⟨408, 18, (16 : ℚ) / 29⟩⟩,
  ⟨4, 7, 1029, (6585600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356], (13184 : ℚ) / 63, ⟨418, 18, (34 : ℚ) / 63⟩⟩,
  ⟨4, 7, 1029, (6585600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929, (9 : ℚ) / 152], (8732 : ℚ) / 43, ⟨406, 18, (6 : ℚ) / 43⟩⟩,
  ⟨4, 7, 1089, (6969600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (9 : ℚ) / 152], (14654 : ℚ) / 73, ⟨401, 18, (35 : ℚ) / 73⟩⟩,
  ⟨5, 6, 1785, (11424000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486], (52523 : ℚ) / 256, ⟨410, 18, (43 : ℚ) / 128⟩⟩,
  ⟨5, 6, 2399, (15353600 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486], (24833 : ℚ) / 120, ⟨413, 18, (53 : ℚ) / 60⟩⟩,
  ⟨5, 6, 7203, (46099200 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (20 : ℚ) / 573], (64967 : ℚ) / 312, ⟨416, 18, (71 : ℚ) / 156⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (6 : ℚ) / 311, (7 : ℚ) / 272], (38029 : ℚ) / 180, ⟨422, 18, (49 : ℚ) / 90⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489], (7745 : ℚ) / 37, ⟨418, 18, (24 : ℚ) / 37⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929], (15527 : ℚ) / 75, ⟨414, 18, (4 : ℚ) / 75⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (44141 : ℚ) / 216, ⟨408, 18, (77 : ℚ) / 108⟩⟩,
  ⟨6, 5, 21875, (78750000 : ℚ) / 613, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (7360 : ℚ) / 37, ⟨397, 18, (31 : ℚ) / 37⟩⟩,
  ⟨6, 5, 50421, (181515600 : ℚ) / 613, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (17334 : ℚ) / 85, ⟨407, 18, (73 : ℚ) / 85⟩⟩,
  ⟨6, 5, 151263, (544546800 : ℚ) / 613, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (13 : ℚ) / 530], (22163 : ℚ) / 108, ⟨410, 18, (23 : ℚ) / 54⟩⟩,
  ⟨6, 5, 151263, (544546800 : ℚ) / 613, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (24 : ℚ) / 1777, (17 : ℚ) / 944], (16249 : ℚ) / 80, ⟨406, 18, (9 : ℚ) / 40⟩⟩,
  ⟨6, 5, 184877, (665557200 : ℚ) / 613, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 568, (5 : ℚ) / 426, (8 : ℚ) / 511], (37609 : ℚ) / 186, ⟨404, 18, (37 : ℚ) / 93⟩⟩,
  ⟨6, 5, 184877, (665557200 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (7983 : ℚ) / 40, ⟨399, 18, (3 : ℚ) / 20⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145], (9339 : ℚ) / 49, ⟨381, 18, (9 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145], (9662 : ℚ) / 49, ⟨394, 18, (18 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 409], (33637 : ℚ) / 174, ⟨386, 18, (55 : ℚ) / 87⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (9 : ℚ) / 964, (3 : ℚ) / 241], (50578 : ℚ) / 261, ⟨387, 18, (149 : ℚ) / 261⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (22170 : ℚ) / 113, ⟨392, 18, (44 : ℚ) / 113⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214], (12841 : ℚ) / 71, ⟨361, 18, (51 : ℚ) / 71⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214], (13399 : ℚ) / 70, ⟨382, 18, (29 : ℚ) / 35⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (4 : ℚ) / 343], (11415 : ℚ) / 61, ⟨374, 18, (16 : ℚ) / 61⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (18923 : ℚ) / 98, ⟨386, 18, (9 : ℚ) / 49⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[27/8, 6/1]` (`B ≤ 218.9588`). -/
theorem cells_12_G_baseLcm_i4_ok :
            cells_12_G_baseLcm_i4.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i4_s2 : List CellRow := [
  ⟨3, 8, 45, (648000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (22 : ℚ) / 1473, (51 : ℚ) / 2561], (31435 : ℚ) / 136, ⟨462, 18, (19 : ℚ) / 68⟩⟩,
  ⟨3, 8, 75, (1080000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486, (12 : ℚ) / 613, (19 : ℚ) / 316], (31843 : ℚ) / 144, ⟨442, 18, (19 : ℚ) / 72⟩⟩,
  ⟨3, 8, 60, (864000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (1094116 : ℚ) / 16136289, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486, (10 : ℚ) / 361, (13 : ℚ) / 250], (9399 : ℚ) / 43, ⟨437, 18, (7 : ℚ) / 43⟩⟩,
  ⟨3, 8, 63, (907200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (5 : ℚ) / 277, (20 : ℚ) / 831, (13 : ℚ) / 250], (51097 : ℚ) / 234, ⟨436, 18, (85 : ℚ) / 117⟩⟩,
  ⟨3, 8, 75, (1080000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (7 : ℚ) / 551, (28 : ℚ) / 1653, (11 : ℚ) / 487, (13 : ℚ) / 250], (19693 : ℚ) / 90, ⟨437, 18, (28 : ℚ) / 45⟩⟩,
  ⟨3, 8, 81, (1166400 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641, (7 : ℚ) / 766, (14 : ℚ) / 1149, (11 : ℚ) / 677, (19 : ℚ) / 877, (13 : ℚ) / 250], (12007 : ℚ) / 55, ⟨436, 18, (34 : ℚ) / 55⟩⟩,
  ⟨3, 8, 93, (1339200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 589, (16 : ℚ) / 1767, (29 : ℚ) / 2402, (58 : ℚ) / 3603, (105 : ℚ) / 4892, (13 : ℚ) / 250], (19259 : ℚ) / 88, ⟨437, 18, (31 : ℚ) / 44⟩⟩,
  ⟨3, 8, 99, (1425600 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (5 : ℚ) / 1036, (5 : ℚ) / 777, (11 : ℚ) / 1282, (5 : ℚ) / 437, (11 : ℚ) / 721, (13 : ℚ) / 639, (13 : ℚ) / 250], (60633 : ℚ) / 284, ⟨426, 18, (141 : ℚ) / 142⟩⟩,
  ⟨4, 7, 135, (864000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486, (12 : ℚ) / 613], (20347 : ℚ) / 96, ⟨423, 18, (43 : ℚ) / 48⟩⟩,
  ⟨4, 7, 375, (2400000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486, (12 : ℚ) / 613], (19627 : ℚ) / 90, ⟨436, 18, (7 : ℚ) / 45⟩⟩,
  ⟨4, 7, 470, (3008000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486, (10 : ℚ) / 361], (31081 : ℚ) / 143, ⟨434, 18, (100 : ℚ) / 143⟩⟩,
  ⟨4, 7, 525, (3360000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 206, (19 : ℚ) / 316], (51637 : ℚ) / 248, ⟨416, 18, (53 : ℚ) / 124⟩⟩,
  ⟨4, 7, 620, (3968000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (9 : ℚ) / 476, (3 : ℚ) / 119, (19 : ℚ) / 316], (31503 : ℚ) / 152, ⟨414, 18, (39 : ℚ) / 76⟩⟩,
  ⟨4, 7, 1029, (6585600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (1094116 : ℚ) / 16136289], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641, (7 : ℚ) / 766, (14 : ℚ) / 1149, (11 : ℚ) / 677, (19 : ℚ) / 877], (10339 : ℚ) / 47, ⟨439, 18, (45 : ℚ) / 47⟩⟩,
  ⟨4, 7, 1029, (6585600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (15 : ℚ) / 1696, (5 : ℚ) / 424, (5 : ℚ) / 318, (10 : ℚ) / 477, (19 : ℚ) / 316], (22789 : ℚ) / 110, ⟨414, 18, (19 : ℚ) / 55⟩⟩,
  ⟨4, 7, 1089, (6969600 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 613, (19 : ℚ) / 316], (15471 : ℚ) / 77, ⟨401, 18, (65 : ℚ) / 77⟩⟩,
  ⟨5, 6, 1785, (11424000 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486], (52415 : ℚ) / 252, ⟨415, 18, (125 : ℚ) / 126⟩⟩,
  ⟨5, 6, 2399, (15353600 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 486], (20977 : ℚ) / 100, ⟨419, 18, (27 : ℚ) / 50⟩⟩,
  ⟨5, 6, 7203, (46099200 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395, (7 : ℚ) / 206], (12673 : ℚ) / 60, ⟨422, 18, (13 : ℚ) / 30⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (9 : ℚ) / 476, (3 : ℚ) / 119], (18005 : ℚ) / 84, ⟨428, 18, (29 : ℚ) / 42⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641, (9 : ℚ) / 724, (3 : ℚ) / 181, (4 : ℚ) / 181], (13379 : ℚ) / 63, ⟨424, 18, (46 : ℚ) / 63⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (15 : ℚ) / 1696, (5 : ℚ) / 424, (5 : ℚ) / 318, (10 : ℚ) / 477], (37175 : ℚ) / 176, ⟨422, 18, (39 : ℚ) / 88⟩⟩,
  ⟨5, 6, 16807, (107564800 : ℚ) / 2179, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (12 : ℚ) / 613], (17189 : ℚ) / 84, ⟨409, 18, (11 : ℚ) / 42⟩⟩,
  ⟨6, 5, 21875, (78750000 : ℚ) / 613, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395], (35911 : ℚ) / 178, ⟨403, 18, (44 : ℚ) / 89⟩⟩,
  ⟨6, 5, 50421, (181515600 : ℚ) / 613, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (4 : ℚ) / 395], (6823 : ℚ) / 33, ⟨413, 18, (17 : ℚ) / 33⟩⟩,
  ⟨6, 5, 151263, (544546800 : ℚ) / 613, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926, (13 : ℚ) / 530], (20180 : ℚ) / 97, ⟨416, 18, (8 : ℚ) / 97⟩⟩,
  ⟨6, 5, 151263, (544546800 : ℚ) / 613, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641, (24 : ℚ) / 1777, (17 : ℚ) / 944], (8851 : ℚ) / 43, ⟨411, 18, (29 : ℚ) / 43⟩⟩,
  ⟨6, 5, 184877, (665557200 : ℚ) / 613, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (7 : ℚ) / 762, (11 : ℚ) / 898, (22 : ℚ) / 1347], (5765 : ℚ) / 28, ⟨411, 18, (11 : ℚ) / 14⟩⟩,
  ⟨6, 5, 184877, (665557200 : ℚ) / 613, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (7983 : ℚ) / 40, ⟨399, 18, (3 : ℚ) / 20⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926], (13346 : ℚ) / 69, ⟨386, 18, (58 : ℚ) / 69⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 882, (7 : ℚ) / 926], (16801 : ℚ) / 84, ⟨400, 18, (1 : ℚ) / 42⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641, (7 : ℚ) / 409], (9606 : ℚ) / 49, ⟨392, 18, (4 : ℚ) / 49⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (9 : ℚ) / 899, (12 : ℚ) / 899], (15003 : ℚ) / 76, ⟨394, 18, (31 : ℚ) / 38⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (22170 : ℚ) / 113, ⟨392, 18, (44 : ℚ) / 113⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641], (22948 : ℚ) / 125, ⟨367, 18, (21 : ℚ) / 125⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (4 : ℚ) / 641], (37663 : ℚ) / 194, ⟨388, 18, (27 : ℚ) / 97⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (630436 : ℚ) / 271293841, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (2 : ℚ) / 1409, (5 : ℚ) / 378], (29007 : ℚ) / 152, ⟨381, 18, (51 : ℚ) / 76⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (18923 : ℚ) / 98, ⟨386, 18, (9 : ℚ) / 49⟩⟩
]

theorem prevCells_12_G_baseLcm_i4_s2_ok :
    prevCells_12_G_baseLcm_i4_s2.all (checkCellRow 12 ((31435 : ℚ) / 136)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i4_s2 : List (ℕ × ℚ) := [(3, (42148660749537566033 : ℚ)), (4, (3281003773312400700 : ℚ)), (5, (641682943942679756 : ℚ)), (6, (112229072195001611 : ℚ)), (7, (19269519942915371 : ℚ)), (8, (5379807450305731 : ℚ))]

theorem lam_12_G_baseLcm_i4_s2_ok_p1 :
    (prevCells_12_G_baseLcm_i4_s2.take 19).all (checkCellLambdaRow lam_12_G_baseLcm_i4_s2) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i4_s2_ok_p2 :
    (prevCells_12_G_baseLcm_i4_s2.drop 19).all (checkCellLambdaRow lam_12_G_baseLcm_i4_s2) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i4_s2_ok :
    prevCells_12_G_baseLcm_i4_s2.all (checkCellLambdaRow lam_12_G_baseLcm_i4_s2) = true :=
  StagedCells.list_all_of_split 19 prevCells_12_G_baseLcm_i4_s2 (checkCellLambdaRow lam_12_G_baseLcm_i4_s2) lam_12_G_baseLcm_i4_s2_ok_p1 lam_12_G_baseLcm_i4_s2_ok_p2

def dmaxW_12_G_baseLcm_i4_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 10, 224, 2, (900 : ℚ) / 231361, (1 : ℚ), ⟨422, 18, (51 : ℚ) / 64⟩⟩
]

theorem dmaxW_12_G_baseLcm_i4_s2_ok :
    dmaxW_12_G_baseLcm_i4_s2.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i4_s2) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i4_s2 : ℚ := (31435 : ℚ) / 136

def pdW_12_G_baseLcm_i4_s2 : List PddWitness := [
  ⟨2, 8, 224, (5 : ℚ), ⟨458, 18, (29 : ℚ) / 43⟩, 232, 1, 86, 100⟩,
  ⟨2, 9, 224, (5 : ℚ), ⟨450, 18, (17 : ℚ) / 49⟩, 232, 1, 86, 100⟩,
  ⟨7, 3, 128, (243 : ℚ), ⟨452, 18, (73 : ℚ) / 82⟩, 232, 1, 86, 100⟩,
  ⟨7, 4, 128, (459 : ℚ), ⟨444, 18, (31 : ℚ) / 101⟩, 232, 1, 86, 100⟩,
  ⟨7, 5, 128, (992 : ℚ), ⟨439, 18, (21 : ℚ) / 58⟩, 232, 1, 86, 100⟩,
  ⟨8, 3, 79, (416 : ℚ), ⟨450, 18, (50 : ℚ) / 79⟩, 232, 1, 86, 100⟩,
  ⟨8, 4, 79, (1107 : ℚ), ⟨444, 18, (3 : ℚ) / 76⟩, 232, 1, 86, 100⟩,
  ⟨9, 3, 16, (768 : ℚ), ⟨449, 18, (27 : ℚ) / 50⟩, 232, 1, 86, 100⟩
]

theorem pdW_12_G_baseLcm_i4_s2_ok :
    pdW_12_G_baseLcm_i4_s2.all (checkPddWitnessRowQ 128 12 B_prior_12_G_baseLcm_i4_s2 StagedCellsLow.sharpM_12 lam_12_G_baseLcm_i4_s2 NQ_12_G_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def tables_12_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (13 : ℚ) / 8, cells_12_G_baseLcm_i0⟩,
  ⟨(13 : ℚ) / 8, (31 : ℚ) / 16, cells_12_G_baseLcm_i1⟩,
  ⟨(31 : ℚ) / 16, (39 : ℚ) / 16, cells_12_G_baseLcm_i2⟩,
  ⟨(39 : ℚ) / 16, (27 : ℚ) / 8, cells_12_G_baseLcm_i3⟩,
  ⟨(27 : ℚ) / 8, (6 : ℚ), cells_12_G_baseLcm_i4⟩
]

theorem tables_12_G_baseLcm_cover :
    checkWCover 12 (tables_12_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_G_baseLcm_all_ok :
    ∀ t ∈ tables_12_G_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
  intro t ht
  simp only [tables_12_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_12_G_baseLcm_i0_ok
  · exact cells_12_G_baseLcm_i1_ok
  · exact cells_12_G_baseLcm_i2_ok
  · exact cells_12_G_baseLcm_i3_ok
  · exact cells_12_G_baseLcm_i4_ok

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_13`
    (`D = 360360`, `B_scen = 221.7805`, `B_target = 221.784`,
    `46` primes in `[17..257]`). -/
    theorem lonelyRunnerPosInt_W_12_G_baseLcm_p_gt_13 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12_clean)
(hD : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_12_G_baseLcm_p_gt_13.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_12_G_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_12 : ℝ) →
          (∀ q ∈ primes_12_G_baseLcm_p_gt_13.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_12_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_12 tables_12_G_baseLcm
        StagedCellsLow.strictDmaxBScen_12 B_target_12_G_baseLcm B_scen_12_G_baseLcm 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13
        222 1 21 100 modulus_12_G_baseLcm_p_gt_13 primes_12_G_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/B157`
    (`D = 360360`, `B_scen = 221.7805`, `B_target = 221.784`,
    `38` primes in `[157..389]`). -/
    theorem lonelyRunnerPosInt_W_12_G_baseLcm_B157 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12_clean)
(hD : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_12_G_baseLcm_B157.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_12_G_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_12 : ℝ) →
          (∀ q ∈ primes_12_G_baseLcm_B157.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_12_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_12 tables_12_G_baseLcm
        StagedCellsLow.strictDmaxBScen_12 B_target_12_G_baseLcm B_scen_12_G_baseLcm 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157
        222 1 21 100 modulus_12_G_baseLcm_B157 primes_12_G_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/B167`
    (`D = 360360`, `B_scen = 221.7805`, `B_target = 221.784`,
    `38` primes in `[167..401]`). -/
    theorem lonelyRunnerPosInt_W_12_G_baseLcm_B167 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12_clean)
(hD : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 12 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_12_G_baseLcm_B167.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_12_G_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_12 : ℝ) →
          (∀ q ∈ primes_12_G_baseLcm_B167.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_12_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_12 tables_12_G_baseLcm
        StagedCellsLow.strictDmaxBScen_12 B_target_12_G_baseLcm B_scen_12_G_baseLcm 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167
        222 1 21 100 modulus_12_G_baseLcm_B167 primes_12_G_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_G_baseLcm

/-! ### `n = 13` (`k = 14`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5307`, `4` intervals) -/

section Track_13_G_baseLcm

def B_scen_13_G_baseLcm : ℚ := (11804 : ℚ) / 43
def B_target_13_G_baseLcm : ℚ := (2745307 : ℚ) / 10000
theorem B_scen_le_target_13_G_baseLcm : B_scen_13_G_baseLcm ≤ B_target_13_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_14` (`55` primes, `[17..307]`). -/
def primes_13_G_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 283, 293, 307
]
def NQ_13_G_baseLcm_p_gt_14 : ℕ := 473599422849428398027928902163782712034644636156941595587277934773897834005071930541625011261291651497233387275397
def modulus_13_G_baseLcm_p_gt_14 : ℕ := 170666288018020017513344459183740738108804541085515473385831476575121823462067720889979989058119059533543023438562062920

theorem primes_13_G_baseLcm_p_gt_14_prod_eq : (primes_13_G_baseLcm_p_gt_14.prod : ℕ) = NQ_13_G_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_G_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 275 16 293 10000 modulus_13_G_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_p_gt_14 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 275 16 293 10000 modulus_13_G_baseLcm_p_gt_14
    primes_13_G_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B191` (`46` primes, `[191..461]`). -/
def primes_13_G_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 457, 461
]
def NQ_13_G_baseLcm_B191 : ℕ := 4168746156668220706044204517813956986024864226341434768654900347209238521560037909041242364188810431172128600076497
def modulus_13_G_baseLcm_B191 : ℕ := 1502249365016960013630089540039437539483920072604399433232479889120321193629375260902102098359079726977188262323566458920

theorem primes_13_G_baseLcm_B191_prod_eq : (primes_13_G_baseLcm_B191.prod : ℕ) = NQ_13_G_baseLcm_B191 := by decide +kernel

theorem primes_13_G_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 275 1 46 100 modulus_13_G_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_B191 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 275 1 46 100 modulus_13_G_baseLcm_B191
    primes_13_G_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_G_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541], (11804 : ℚ) / 43, ⟨549, 18, (1 : ℚ) / 43⟩⟩,
  ⟨3, 9, 57, (38532 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555], (35327 : ℚ) / 132, ⟨535, 18, (17 : ℚ) / 66⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385], (47367 : ℚ) / 178, ⟨532, 18, (19 : ℚ) / 89⟩⟩,
  ⟨3, 9, 60, (40560 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (7909 : ℚ) / 30, ⟨527, 18, (4 : ℚ) / 15⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (20221 : ℚ) / 78, ⟨518, 18, (19 : ℚ) / 39⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (37373 : ℚ) / 146, ⟨511, 18, (70 : ℚ) / 73⟩⟩,
  ⟨4, 8, 253, (1710280 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (39353 : ℚ) / 148, ⟨531, 18, (59 : ℚ) / 74⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (9673 : ℚ) / 37, ⟨522, 18, (32 : ℚ) / 37⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (14 : ℚ) / 353, (11 : ℚ) / 208], (28327 : ℚ) / 109, ⟨519, 18, (83 : ℚ) / 109⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458, (4 : ℚ) / 83], (12154 : ℚ) / 47, ⟨517, 18, (9 : ℚ) / 47⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557, (4 : ℚ) / 83], (11129 : ℚ) / 43, ⟨517, 18, (27 : ℚ) / 43⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (4 : ℚ) / 83], (36077 : ℚ) / 140, ⟨515, 18, (27 : ℚ) / 70⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (25797 : ℚ) / 101, ⟨510, 18, (84 : ℚ) / 101⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (29291 : ℚ) / 116, ⟨505, 18, (1 : ℚ) / 58⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (1783 : ℚ) / 7, ⟨509, 18, (3 : ℚ) / 7⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (12123 : ℚ) / 47, ⟨515, 18, (41 : ℚ) / 47⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/4]` (`B ≤ 274.5116`). -/
theorem cells_13_G_baseLcm_i0_ok :
            cells_13_G_baseLcm_i0.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def prevCells_13_G_baseLcm_i0_s13 : List CellRow := [
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (20 : ℚ) / 541], (32409 : ℚ) / 118, ⟨549, 18, (18 : ℚ) / 59⟩⟩,
  ⟨3, 9, 57, (38532 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555], (40701 : ℚ) / 152, ⟨535, 18, (41 : ℚ) / 76⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385], (27956 : ℚ) / 105, ⟨532, 18, (52 : ℚ) / 105⟩⟩,
  ⟨3, 9, 60, (40560 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (8177 : ℚ) / 31, ⟨527, 18, (17 : ℚ) / 31⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (56027 : ℚ) / 216, ⟨518, 18, (83 : ℚ) / 108⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (27661 : ℚ) / 108, ⟨512, 18, (13 : ℚ) / 54⟩⟩,
  ⟨4, 8, 253, (1710280 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (33521 : ℚ) / 126, ⟨532, 18, (5 : ℚ) / 63⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (21449 : ℚ) / 82, ⟨523, 18, (6 : ℚ) / 41⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (14 : ℚ) / 353, (11 : ℚ) / 208], (11961 : ℚ) / 46, ⟨520, 18, (1 : ℚ) / 23⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458, (4 : ℚ) / 83], (38293 : ℚ) / 148, ⟨517, 18, (35 : ℚ) / 74⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557, (4 : ℚ) / 83], (34441 : ℚ) / 133, ⟨517, 18, (121 : ℚ) / 133⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (4 : ℚ) / 83], (200079 : ℚ) / 776, ⟨515, 18, (259 : ℚ) / 388⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (22489 : ℚ) / 88, ⟨511, 18, (5 : ℚ) / 44⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (37399 : ℚ) / 148, ⟨505, 18, (29 : ℚ) / 74⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (17585 : ℚ) / 69, ⟨509, 18, (49 : ℚ) / 69⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (70197 : ℚ) / 272, ⟨516, 18, (21 : ℚ) / 136⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (11 : ℚ) / 248], (34321 : ℚ) / 134, ⟨512, 18, (17 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458], (38001 : ℚ) / 148, ⟨513, 18, (39 : ℚ) / 74⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557], (22457 : ℚ) / 88, ⟨510, 18, (17 : ℚ) / 44⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981], (28202 : ℚ) / 111, ⟨508, 18, (16 : ℚ) / 111⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192], (18729 : ℚ) / 74, ⟨506, 18, (7 : ℚ) / 37⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (51765 : ℚ) / 206, ⟨502, 18, (59 : ℚ) / 103⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (29153 : ℚ) / 118, ⟨494, 18, (7 : ℚ) / 59⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (78344 : ℚ) / 313, ⟨500, 18, (188 : ℚ) / 313⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (32 : ℚ) / 1023], (7275 : ℚ) / 29, ⟨501, 18, (21 : ℚ) / 29⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (5 : ℚ) / 289, (20 : ℚ) / 867], (42273 : ℚ) / 170, ⟨497, 18, (28 : ℚ) / 85⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (13917 : ℚ) / 56, ⟨497, 18, (1 : ℚ) / 28⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362], (30167 : ℚ) / 122, ⟨494, 18, (33 : ℚ) / 61⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437], (9313 : ℚ) / 38, ⟨490, 18, (3 : ℚ) / 19⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (11590 : ℚ) / 49, ⟨473, 18, (3 : ℚ) / 49⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (45463 : ℚ) / 186, ⟨488, 18, (79 : ℚ) / 93⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (3 : ℚ) / 136], (33891 : ℚ) / 142, ⟨477, 18, (24 : ℚ) / 71⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (1 : ℚ) / 83, (4 : ℚ) / 249], (14161 : ℚ) / 59, ⟨480, 18, (2 : ℚ) / 59⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (1 : ℚ) / 129, (4 : ℚ) / 387, (9 : ℚ) / 653], (14768 : ℚ) / 61, ⟨484, 18, (12 : ℚ) / 61⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540], (7406 : ℚ) / 31, ⟨477, 18, (25 : ℚ) / 31⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827], (26499 : ℚ) / 116, ⟨456, 18, (51 : ℚ) / 58⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827], (35885 : ℚ) / 156, ⟨460, 18, (5 : ℚ) / 78⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (18 : ℚ) / 1189], (8249 : ℚ) / 36, ⟨458, 18, (5 : ℚ) / 18⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 617, (11 : ℚ) / 1018], (22777 : ℚ) / 98, ⟨464, 18, (41 : ℚ) / 49⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979], (18439 : ℚ) / 80, ⟨460, 18, (39 : ℚ) / 40⟩⟩
]

theorem prevCells_13_G_baseLcm_i0_s13_ok :
    prevCells_13_G_baseLcm_i0_s13.all (checkCellRow 13 ((32409 : ℚ) / 118)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i0_s13 : List (ℕ × ℚ) := [(3, (536010516147843506534 : ℚ)), (4, (111407402411504955558 : ℚ)), (5, (25319864184432944445 : ℚ)), (6, (6388051402666079758 : ℚ)), (7, (1798395702803353833 : ℚ)), (8, (212598401487797030 : ℚ))]

theorem lam_13_G_baseLcm_i0_s13_ok_p1 :
    (prevCells_13_G_baseLcm_i0_s13.take 20).all (checkCellLambdaRow lam_13_G_baseLcm_i0_s13) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i0_s13_ok_p2 :
    (prevCells_13_G_baseLcm_i0_s13.drop 20).all (checkCellLambdaRow lam_13_G_baseLcm_i0_s13) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i0_s13_ok :
    prevCells_13_G_baseLcm_i0_s13.all (checkCellLambdaRow lam_13_G_baseLcm_i0_s13) = true :=
  StagedCells.list_all_of_split 20 prevCells_13_G_baseLcm_i0_s13 (checkCellLambdaRow lam_13_G_baseLcm_i0_s13) lam_13_G_baseLcm_i0_s13_ok_p1 lam_13_G_baseLcm_i0_s13_ok_p2

def dmaxW_13_G_baseLcm_i0_s13 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 165, 2, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨539, 18, (1 : ℚ) / 28⟩⟩,
  ⟨1, 12, 165, 1, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨515, 18, (5 : ℚ) / 23⟩⟩
]

theorem dmaxW_13_G_baseLcm_i0_s13_ok :
    dmaxW_13_G_baseLcm_i0_s13.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_G_baseLcm lam_13_G_baseLcm_i0_s13) = true := by
  decide +kernel

def B_prior_13_G_baseLcm_i0_s13 : ℚ := (32409 : ℚ) / 118

def pdW_13_G_baseLcm_i0_s13 : List PddWitness := [
  ⟨1, 10, 165, (2 : ℚ), ⟨545, 18, (40 : ℚ) / 73⟩, 275, 1, 34, 100⟩
]

theorem pdW_13_G_baseLcm_i0_s13_ok :
    pdW_13_G_baseLcm_i0_s13.all (checkPddWitnessRowQ 128 13 B_prior_13_G_baseLcm_i0_s13 StagedCellsLow.sharpM_13 lam_13_G_baseLcm_i0_s13 NQ_13_G_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_G_baseLcm_i1 : List CellRow := [
  ⟨3, 9, 45, (338000 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197], (14271 : ℚ) / 52, ⟨548, 18, (23 : ℚ) / 26⟩⟩,
  ⟨3, 9, 57, (1284400 : ℚ) / 11901, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (29 : ℚ) / 594, (58 : ℚ) / 891], (19797 : ℚ) / 74, ⟨535, 18, (2 : ℚ) / 37⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (14 : ℚ) / 439, (29 : ℚ) / 682, (11 : ℚ) / 194], (46811 : ℚ) / 176, ⟨531, 18, (83 : ℚ) / 88⟩⟩,
  ⟨3, 9, 60, (1352000 : ℚ) / 11901, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681, (19 : ℚ) / 352], (26875 : ℚ) / 102, ⟨526, 18, (49 : ℚ) / 51⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197, (19 : ℚ) / 352], (25379 : ℚ) / 98, ⟨517, 18, (46 : ℚ) / 49⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (14939 : ℚ) / 58, ⟨515, 18, (4 : ℚ) / 29⟩⟩,
  ⟨4, 8, 253, (17102800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (11502 : ℚ) / 43, ⟨534, 18, (42 : ℚ) / 43⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (13 : ℚ) / 217], (6573 : ℚ) / 25, ⟨525, 18, (21 : ℚ) / 25⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (7 : ℚ) / 173, (28 : ℚ) / 519], (31767 : ℚ) / 122, ⟨520, 18, (47 : ℚ) / 61⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812, (17 : ℚ) / 322], (10109 : ℚ) / 39, ⟨518, 18, (16 : ℚ) / 39⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593, (17 : ℚ) / 322], (32427 : ℚ) / 125, ⟨518, 18, (104 : ℚ) / 125⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (17 : ℚ) / 322], (11617 : ℚ) / 45, ⟨516, 18, (14 : ℚ) / 45⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (17 : ℚ) / 322], (2049 : ℚ) / 8, ⟨512, 18, (1 : ℚ) / 4⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 614, (2 : ℚ) / 307, (8 : ℚ) / 921, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (17 : ℚ) / 322], (40559 : ℚ) / 160, ⟨506, 18, (79 : ℚ) / 80⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (15907 : ℚ) / 62, ⟨513, 18, (4 : ℚ) / 31⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (42605 : ℚ) / 164, ⟨519, 18, (47 : ℚ) / 82⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[7/4, 39/16]` (`B ≤ 274.4423`). -/
theorem cells_13_G_baseLcm_i1_ok :
            cells_13_G_baseLcm_i1.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def prevCells_13_G_baseLcm_i1_s7 : List CellRow := [
  ⟨3, 9, 45, (338000 : ℚ) / 3967, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (7 : ℚ) / 197], (10161 : ℚ) / 37, ⟨549, 18, (9 : ℚ) / 37⟩⟩,
  ⟨3, 9, 57, (1284400 : ℚ) / 11901, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (14 : ℚ) / 377, (41 : ℚ) / 828], (32009 : ℚ) / 118, ⟨542, 18, (31 : ℚ) / 59⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (7 : ℚ) / 277, (28 : ℚ) / 831, (31 : ℚ) / 690], (16512 : ℚ) / 61, ⟨541, 18, (23 : ℚ) / 61⟩⟩,
  ⟨3, 9, 60, (1352000 : ℚ) / 11901, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 279, (20 : ℚ) / 837, (80 : ℚ) / 2511, (37 : ℚ) / 871], (37659 : ℚ) / 140, ⟨537, 18, (69 : ℚ) / 70⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 958, (6 : ℚ) / 479, (8 : ℚ) / 479, (21 : ℚ) / 943, (28 : ℚ) / 943, (31 : ℚ) / 783], (1591 : ℚ) / 6, ⟨530, 18, (1 : ℚ) / 3⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (66499 : ℚ) / 258, ⟨515, 18, (64 : ℚ) / 129⟩⟩,
  ⟨4, 8, 253, (17102800 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (89401 : ℚ) / 334, ⟨535, 18, (56 : ℚ) / 167⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (13 : ℚ) / 217], (61039 : ℚ) / 232, ⟨526, 18, (23 : ℚ) / 116⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (7 : ℚ) / 173, (28 : ℚ) / 519], (16155 : ℚ) / 62, ⟨521, 18, (4 : ℚ) / 31⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812, (17 : ℚ) / 322], (62771 : ℚ) / 242, ⟨518, 18, (93 : ℚ) / 121⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593, (17 : ℚ) / 322], (10903 : ℚ) / 42, ⟨519, 18, (4 : ℚ) / 21⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (17 : ℚ) / 322], (56317 : ℚ) / 218, ⟨516, 18, (73 : ℚ) / 109⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 20791, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (17 : ℚ) / 322], (5895 : ℚ) / 23, ⟨512, 18, (14 : ℚ) / 23⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 613, (4 : ℚ) / 613, (15 : ℚ) / 1724, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (17 : ℚ) / 322], (2791 : ℚ) / 11, ⟨507, 18, (5 : ℚ) / 11⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (41079 : ℚ) / 160, ⟨513, 18, (39 : ℚ) / 80⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (37955 : ℚ) / 146, ⟨519, 18, (68 : ℚ) / 73⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (26 : ℚ) / 625], (26578 : ℚ) / 103, ⟨516, 18, (8 : ℚ) / 103⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812], (31561 : ℚ) / 122, ⟨517, 18, (24 : ℚ) / 61⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593], (10799 : ℚ) / 42, ⟨514, 18, (5 : ℚ) / 21⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369], (27121 : ℚ) / 106, ⟨511, 18, (38 : ℚ) / 53⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108], (11991 : ℚ) / 47, ⟨510, 18, (12 : ℚ) / 47⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2673, (3 : ℚ) / 613, (4 : ℚ) / 613, (15 : ℚ) / 1724, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (15977 : ℚ) / 63, ⟨507, 18, (13 : ℚ) / 63⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (22867 : ℚ) / 92, ⟨497, 18, (5 : ℚ) / 46⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (52877 : ℚ) / 210, ⟨503, 18, (62 : ℚ) / 105⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (10 : ℚ) / 339], (35837 : ℚ) / 142, ⟨504, 18, (53 : ℚ) / 71⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 491, (32 : ℚ) / 1473], (48529 : ℚ) / 194, ⟨500, 18, (29 : ℚ) / 97⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 850, (6 : ℚ) / 425, (8 : ℚ) / 425], (20739 : ℚ) / 83, ⟨499, 18, (61 : ℚ) / 83⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405], (9706 : ℚ) / 39, ⟨497, 18, (29 : ℚ) / 39⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2673, (3 : ℚ) / 613, (4 : ℚ) / 613, (15 : ℚ) / 1724, (5 : ℚ) / 408, (29 : ℚ) / 1683], (20498 : ℚ) / 83, ⟨493, 18, (77 : ℚ) / 83⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (13309 : ℚ) / 56, ⟨475, 18, (9 : ℚ) / 28⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (35851 : ℚ) / 146, ⟨491, 18, (8 : ℚ) / 73⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 385], (5035 : ℚ) / 21, ⟨479, 18, (11 : ℚ) / 21⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (4 : ℚ) / 355, (16 : ℚ) / 1065], (16146 : ℚ) / 67, ⟨481, 18, (65 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (1 : ℚ) / 137, (4 : ℚ) / 411, (16 : ℚ) / 1233], (18005 : ℚ) / 74, ⟨486, 18, (23 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2673, (3 : ℚ) / 613, (4 : ℚ) / 613, (15 : ℚ) / 1724, (5 : ℚ) / 408], (9135 : ℚ) / 38, ⟨480, 18, (15 : ℚ) / 19⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908], (20623 : ℚ) / 90, ⟨458, 18, (13 : ℚ) / 45⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 908], (51685 : ℚ) / 224, ⟨461, 18, (53 : ℚ) / 112⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 499], (24811 : ℚ) / 108, ⟨459, 18, (25 : ℚ) / 54⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 657, (11 : ℚ) / 1084], (34991 : ℚ) / 150, ⟨466, 18, (41 : ℚ) / 75⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2673, (3 : ℚ) / 613, (4 : ℚ) / 613, (15 : ℚ) / 1724], (13202 : ℚ) / 57, ⟨463, 18, (13 : ℚ) / 57⟩⟩
]

theorem prevCells_13_G_baseLcm_i1_s7_ok :
    prevCells_13_G_baseLcm_i1_s7.all (checkCellRow 13 ((10161 : ℚ) / 37)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i1_s7 : List (ℕ × ℚ) := [(3, (796911032603982787969 : ℚ)), (4, (159202418357772534405 : ℚ)), (5, (33857291465650345355 : ℚ)), (6, (8060169564745444777 : ℚ)), (7, (2139868026038613658 : ℚ)), (8, (242486665838630266 : ℚ))]

theorem lam_13_G_baseLcm_i1_s7_ok_p1 :
    (prevCells_13_G_baseLcm_i1_s7.take 20).all (checkCellLambdaRow lam_13_G_baseLcm_i1_s7) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i1_s7_ok_p2 :
    (prevCells_13_G_baseLcm_i1_s7.drop 20).all (checkCellLambdaRow lam_13_G_baseLcm_i1_s7) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i1_s7_ok :
    prevCells_13_G_baseLcm_i1_s7.all (checkCellLambdaRow lam_13_G_baseLcm_i1_s7) = true :=
  StagedCells.list_all_of_split 20 prevCells_13_G_baseLcm_i1_s7 (checkCellLambdaRow lam_13_G_baseLcm_i1_s7) lam_13_G_baseLcm_i1_s7_ok_p1 lam_13_G_baseLcm_i1_s7_ok_p2

def dmaxW_13_G_baseLcm_i1_s7 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 165, 2, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨544, 18, (9 : ℚ) / 47⟩⟩,
  ⟨1, 12, 165, 1, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨520, 18, (22 : ℚ) / 59⟩⟩
]

theorem dmaxW_13_G_baseLcm_i1_s7_ok :
    dmaxW_13_G_baseLcm_i1_s7.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_G_baseLcm lam_13_G_baseLcm_i1_s7) = true := by
  decide +kernel

def B_prior_13_G_baseLcm_i1_s7 : ℚ := (10161 : ℚ) / 37

def pdW_13_G_baseLcm_i1_s7 : List PddWitness := [
  ⟨1, 10, 165, (3 : ℚ) / 2, ⟨544, 18, (119 : ℚ) / 129⟩, 275, 1, 37, 100⟩,
  ⟨10, 2, 45, (2560 : ℚ), ⟨540, 18, (1 : ℚ) / 23⟩, 275, 1, 37, 100⟩,
  ⟨10, 3, 45, (12644 : ℚ), ⟨535, 18, (52 : ℚ) / 121⟩, 275, 1, 37, 100⟩,
  ⟨11, 2, 12, (917 : ℚ), ⟨540, 18, (1 : ℚ) / 16⟩, 275, 1, 37, 100⟩
]

theorem pdW_13_G_baseLcm_i1_s7_ok :
    pdW_13_G_baseLcm_i1_s7.all (checkPddWitnessRowQ 128 13 B_prior_13_G_baseLcm_i1_s7 StagedCellsLow.sharpM_13 lam_13_G_baseLcm_i1_s7 NQ_13_G_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_G_baseLcm_i2 : List CellRow := [
  ⟨3, 9, 45, (121680 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (9 : ℚ) / 401, (6 : ℚ) / 181], (79234 : ℚ) / 289, ⟨548, 18, (96 : ℚ) / 289⟩⟩,
  ⟨3, 9, 57, (154128 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (11 : ℚ) / 283, (17 : ℚ) / 328], (36615 : ℚ) / 136, ⟨538, 18, (31 : ℚ) / 68⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (15283 : ℚ) / 57, ⟨536, 18, (14 : ℚ) / 57⟩⟩,
  ⟨3, 9, 60, (162240 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (6646 : ℚ) / 25, ⟨531, 18, (17 : ℚ) / 25⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (9 : ℚ) / 958, (6 : ℚ) / 479, (8 : ℚ) / 479, (21 : ℚ) / 943, (28 : ℚ) / 943, (31 : ℚ) / 783], (29289 : ℚ) / 112, ⟨523, 18, (1 : ℚ) / 56⟩⟩,
  ⟨4, 8, 55, (464750 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (9 : ℚ) / 401], (15985 : ℚ) / 62, ⟨515, 18, (20 : ℚ) / 31⟩⟩,
  ⟨4, 8, 253, (2137850 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (9 : ℚ) / 401], (8300 : ℚ) / 31, ⟨535, 18, (15 : ℚ) / 31⟩⟩,
  ⟨4, 8, 308, (2602600 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (60 : ℚ) / 1079], (17103 : ℚ) / 65, ⟨526, 18, (16 : ℚ) / 65⟩⟩,
  ⟨4, 8, 441, (3726450 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (11 : ℚ) / 290, (65 : ℚ) / 1106], (15297 : ℚ) / 59, ⟨518, 18, (32 : ℚ) / 59⟩⟩,
  ⟨4, 8, 516, (4360200 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 527, (29 : ℚ) / 1042, (65 : ℚ) / 1106], (77917 : ℚ) / 302, ⟨516, 18, (1 : ℚ) / 151⟩⟩,
  ⟨4, 8, 729, (6160050 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983, (65 : ℚ) / 1106], (16011 : ℚ) / 62, ⟨516, 18, (15 : ℚ) / 31⟩⟩,
  ⟨4, 8, 891, (7528950 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265, (65 : ℚ) / 1106], (4890 : ℚ) / 19, ⟨514, 18, (14 : ℚ) / 19⟩⟩,
  ⟨4, 8, 999, (8441550 : ℚ) / 3923, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (9 : ℚ) / 1351, (7 : ℚ) / 788, (7 : ℚ) / 591, (13 : ℚ) / 823, (9 : ℚ) / 401, (65 : ℚ) / 1106], (12023 : ℚ) / 47, ⟨511, 18, (29 : ℚ) / 47⟩⟩,
  ⟨4, 8, 1053, (8897850 : ℚ) / 3923, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401, (65 : ℚ) / 1106], (210267 : ℚ) / 830, ⟨506, 18, (277 : ℚ) / 415⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323], (13653 : ℚ) / 53, ⟨515, 18, (11 : ℚ) / 53⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323], (34429 : ℚ) / 132, ⟨521, 18, (43 : ℚ) / 66⟩⟩,
  ⟨5, 7, 3963, (53579760 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (11 : ℚ) / 290], (22257 : ℚ) / 86, ⟨517, 18, (26 : ℚ) / 43⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 527, (29 : ℚ) / 1042], (109957 : ℚ) / 424, ⟨518, 18, (141 : ℚ) / 212⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983], (5929 : ℚ) / 23, ⟨515, 18, (13 : ℚ) / 23⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265], (93515 : ℚ) / 364, ⟨513, 18, (149 : ℚ) / 182⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 3563, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (9 : ℚ) / 1351, (7 : ℚ) / 788, (7 : ℚ) / 591, (13 : ℚ) / 823, (9 : ℚ) / 401], (14629 : ℚ) / 57, ⟨513, 18, (17 : ℚ) / 57⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 3563, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323, (9 : ℚ) / 401], (32669 : ℚ) / 128, ⟨510, 18, (29 : ℚ) / 64⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (6752 : ℚ) / 27, ⟨500, 18, (4 : ℚ) / 27⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (18492 : ℚ) / 73, ⟨506, 18, (46 : ℚ) / 73⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (10 : ℚ) / 381], (63453 : ℚ) / 250, ⟨507, 18, (78 : ℚ) / 125⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 343, (20 : ℚ) / 1029], (30703 : ℚ) / 122, ⟨503, 18, (20 : ℚ) / 61⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 521, (7 : ℚ) / 547, (5 : ℚ) / 293], (31221 : ℚ) / 124, ⟨503, 18, (35 : ℚ) / 62⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (9 : ℚ) / 1351, (7 : ℚ) / 788, (7 : ℚ) / 591, (13 : ℚ) / 823], (64311 : ℚ) / 256, ⟨502, 18, (55 : ℚ) / 128⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323], (5487 : ℚ) / 22, ⟨498, 18, (9 : ℚ) / 11⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[39/16, 65/16]` (`B ≤ 274.1661`). -/
theorem cells_13_G_baseLcm_i2_ok :
            cells_13_G_baseLcm_i2.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def prevCells_13_G_baseLcm_i2_s4 : List CellRow := [
  ⟨3, 9, 45, (121680 : ℚ) / 2507, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1369, (20 : ℚ) / 4107, (80 : ℚ) / 12321, (55 : ℚ) / 6353, (19 : ℚ) / 1646, (37 : ℚ) / 2404, (37 : ℚ) / 1803], (26713 : ℚ) / 92, ⟨580, 18, (33 : ℚ) / 46⟩⟩,
  ⟨3, 9, 57, (154128 : ℚ) / 2507, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (5 : ℚ) / 323, (7 : ℚ) / 263, (13 : ℚ) / 238], (62665 : ℚ) / 228, ⟨549, 18, (79 : ℚ) / 114⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (7 : ℚ) / 388, (7 : ℚ) / 291, (13 : ℚ) / 238], (50079 : ℚ) / 182, ⟨550, 18, (29 : ℚ) / 91⟩⟩,
  ⟨3, 9, 60, (162240 : ℚ) / 2507, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (4 : ℚ) / 311, (16 : ℚ) / 933, (15 : ℚ) / 656, (13 : ℚ) / 238], (19753 : ℚ) / 72, ⟨548, 18, (25 : ℚ) / 36⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 992, (10 : ℚ) / 1459, (33 : ℚ) / 3611, (44 : ℚ) / 3611, (176 : ℚ) / 10833, (251 : ℚ) / 11587, (13 : ℚ) / 238], (13922 : ℚ) / 51, ⟨545, 18, (49 : ℚ) / 51⟩⟩,
  ⟨4, 8, 55, (464750 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531], (30527 : ℚ) / 116, ⟨526, 18, (19 : ℚ) / 58⟩⟩,
  ⟨4, 8, 253, (2137850 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531], (161119 : ℚ) / 590, ⟨546, 18, (49 : ℚ) / 295⟩⟩,
  ⟨4, 8, 308, (2602600 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (5 : ℚ) / 323, (7 : ℚ) / 263], (36369 : ℚ) / 134, ⟨542, 18, (55 : ℚ) / 67⟩⟩,
  ⟨4, 8, 441, (3726450 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (2 : ℚ) / 61, (14 : ℚ) / 219], (26317 : ℚ) / 100, ⟨526, 18, (17 : ℚ) / 50⟩⟩,
  ⟨4, 8, 516, (4360200 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 375, (17 : ℚ) / 683, (14 : ℚ) / 219], (39361 : ℚ) / 150, ⟨524, 18, (61 : ℚ) / 75⟩⟩,
  ⟨4, 8, 729, (6160050 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1112, (5 : ℚ) / 834, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (14 : ℚ) / 219], (103095 : ℚ) / 392, ⟨525, 18, (195 : ℚ) / 196⟩⟩,
  ⟨4, 8, 891, (7528950 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 992, (5 : ℚ) / 571, (11 : ℚ) / 942, (22 : ℚ) / 1413, (47 : ℚ) / 2264, (14 : ℚ) / 219], (13382 : ℚ) / 51, ⟨524, 18, (40 : ℚ) / 51⟩⟩,
  ⟨4, 8, 999, (8441550 : ℚ) / 3923, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (16 : ℚ) / 1053, (14 : ℚ) / 691, (14 : ℚ) / 219], (19141 : ℚ) / 73, ⟨524, 18, (30 : ℚ) / 73⟩⟩,
  ⟨4, 8, 1053, (8897850 : ℚ) / 3923, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837, (14 : ℚ) / 219], (37727 : ℚ) / 148, ⟨509, 18, (61 : ℚ) / 74⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (5 : ℚ) / 323], (28199 : ℚ) / 108, ⟨522, 18, (11 : ℚ) / 54⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (5 : ℚ) / 323], (18767 : ℚ) / 71, ⟨528, 18, (46 : ℚ) / 71⟩⟩,
  ⟨5, 7, 3963, (53579760 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650, (2 : ℚ) / 61], (26588 : ℚ) / 101, ⟨526, 18, (50 : ℚ) / 101⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 375, (17 : ℚ) / 683], (26164 : ℚ) / 99, ⟨528, 18, (56 : ℚ) / 99⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1112, (5 : ℚ) / 834, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631], (12365 : ℚ) / 47, ⟨526, 18, (8 : ℚ) / 47⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 992, (5 : ℚ) / 571, (11 : ℚ) / 942, (22 : ℚ) / 1413, (47 : ℚ) / 2264], (25723 : ℚ) / 98, ⟨524, 18, (47 : ℚ) / 49⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 3563, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (16 : ℚ) / 1053, (14 : ℚ) / 691], (51137 : ℚ) / 194, ⟨527, 18, (18 : ℚ) / 97⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 3563, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837], (13897 : ℚ) / 54, ⟨514, 18, (19 : ℚ) / 27⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650], (45643 : ℚ) / 180, ⟨507, 18, (13 : ℚ) / 90⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 650], (27479 : ℚ) / 107, ⟨513, 18, (67 : ℚ) / 107⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (10 : ℚ) / 381], (40655 : ℚ) / 158, ⟨514, 18, (49 : ℚ) / 79⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1112, (5 : ℚ) / 834, (5 : ℚ) / 343, (20 : ℚ) / 1029], (27551 : ℚ) / 108, ⟨510, 18, (11 : ℚ) / 54⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 992, (5 : ℚ) / 521, (7 : ℚ) / 547, (5 : ℚ) / 293], (28571 : ℚ) / 112, ⟨510, 18, (11 : ℚ) / 56⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 437, (4 : ℚ) / 437, (12 : ℚ) / 983, (16 : ℚ) / 983], (22758 : ℚ) / 89, ⟨511, 18, (37 : ℚ) / 89⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (5 : ℚ) / 323], (5487 : ℚ) / 22, ⟨498, 18, (9 : ℚ) / 11⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507], (31439 : ℚ) / 130, ⟨483, 18, (44 : ℚ) / 65⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507], (21477 : ℚ) / 86, ⟨499, 18, (20 : ℚ) / 43⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1112, (5 : ℚ) / 834, (36 : ℚ) / 1943], (19033 : ℚ) / 78, ⟨488, 18, (1 : ℚ) / 39⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 992, (3 : ℚ) / 292, (1 : ℚ) / 73], (226843 : ℚ) / 924, ⟨491, 18, (1 : ℚ) / 462⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (3 : ℚ) / 425, (4 : ℚ) / 425, (16 : ℚ) / 1275], (32401 : ℚ) / 130, ⟨498, 18, (31 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (99763 : ℚ) / 412, ⟨484, 18, (59 : ℚ) / 206⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1112, (5 : ℚ) / 834], (45832 : ℚ) / 197, ⟨465, 18, (59 : ℚ) / 197⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 1112, (5 : ℚ) / 834], (29983 : ℚ) / 128, ⟨468, 18, (31 : ℚ) / 64⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (5 : ℚ) / 992, (7 : ℚ) / 530], (34549 : ℚ) / 148, ⟨466, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (42025 : ℚ) / 23396569, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (2 : ℚ) / 1909, (7 : ℚ) / 895, (9 : ℚ) / 863], (38349 : ℚ) / 161, ⟨476, 18, (62 : ℚ) / 161⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (11854 : ℚ) / 51, ⟨464, 18, (44 : ℚ) / 51⟩⟩
]

theorem prevCells_13_G_baseLcm_i2_s4_ok :
    prevCells_13_G_baseLcm_i2_s4.all (checkCellRow 13 ((26713 : ℚ) / 92)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i2_s4 : List (ℕ × ℚ) := [(3, (15749278717716428237651 : ℚ)), (4, (552872901433802237423 : ℚ)), (5, (81555248121278067463 : ℚ)), (6, (17226521840766706536 : ℚ)), (7, (4069257127740166899 : ℚ)), (8, (516843736471141802 : ℚ))]

theorem lam_13_G_baseLcm_i2_s4_ok_p1 :
    (prevCells_13_G_baseLcm_i2_s4.take 20).all (checkCellLambdaRow lam_13_G_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i2_s4_ok_p2 :
    (prevCells_13_G_baseLcm_i2_s4.drop 20).all (checkCellLambdaRow lam_13_G_baseLcm_i2_s4) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i2_s4_ok :
    prevCells_13_G_baseLcm_i2_s4.all (checkCellLambdaRow lam_13_G_baseLcm_i2_s4) = true :=
  StagedCells.list_all_of_split 20 prevCells_13_G_baseLcm_i2_s4 (checkCellLambdaRow lam_13_G_baseLcm_i2_s4) lam_13_G_baseLcm_i2_s4_ok_p1 lam_13_G_baseLcm_i2_s4_ok_p2

def dmaxW_13_G_baseLcm_i2_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 247, 2, (253009 : ℚ) / 81414529, (1 : ℚ), ⟨526, 18, (64 : ℚ) / 65⟩⟩
]

theorem dmaxW_13_G_baseLcm_i2_s4_ok :
    dmaxW_13_G_baseLcm_i2_s4.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_G_baseLcm lam_13_G_baseLcm_i2_s4) = true := by
  decide +kernel

def B_prior_13_G_baseLcm_i2_s4 : ℚ := (26713 : ℚ) / 92

def pdW_13_G_baseLcm_i2_s4 : List PddWitness := [
  ⟨2, 9, 247, (11 : ℚ), ⟨579, 18, (149 : ℚ) / 182⟩, 291, 1, 64, 100⟩,
  ⟨2, 10, 247, (9 : ℚ), ⟨568, 18, (23 : ℚ) / 34⟩, 291, 1, 64, 100⟩,
  ⟨8, 3, 136, (10118 : ℚ), ⟨577, 18, (61 : ℚ) / 74⟩, 291, 4, 16, 100⟩,
  ⟨8, 4, 136, (5562 : ℚ), ⟨562, 18, (61 : ℚ) / 68⟩, 291, 1, 64, 100⟩,
  ⟨8, 5, 136, (10620 : ℚ), ⟨557, 18, (31 : ℚ) / 40⟩, 291, 1, 64, 100⟩,
  ⟨9, 3, 86, (12093 : ℚ), ⟨574, 18, (11 : ℚ) / 73⟩, 291, 1, 64, 100⟩,
  ⟨9, 4, 86, (11778 : ℚ), ⟨562, 18, (27 : ℚ) / 47⟩, 291, 1, 64, 100⟩,
  ⟨10, 3, 13, (17732 : ℚ), ⟨570, 18, (33 : ℚ) / 41⟩, 291, 1, 64, 100⟩
]

theorem pdW_13_G_baseLcm_i2_s4_ok :
    pdW_13_G_baseLcm_i2_s4.all (checkPddWitnessRowQ 128 13 B_prior_13_G_baseLcm_i2_s4 StagedCellsLow.sharpM_13 lam_13_G_baseLcm_i2_s4 NQ_13_G_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_G_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 45, (202800 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 353], (34335 : ℚ) / 128, ⟨536, 18, (31 : ℚ) / 64⟩⟩,
  ⟨3, 9, 57, (256880 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (105625 : ℚ) / 741321], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (13 : ℚ) / 314, (26 : ℚ) / 471], (37687 : ℚ) / 144, ⟨523, 18, (31 : ℚ) / 72⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (105625 : ℚ) / 741321], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (6 : ℚ) / 221, (8 : ℚ) / 221, (7 : ℚ) / 145], (29151 : ℚ) / 112, ⟨520, 18, (31 : ℚ) / 56⟩⟩,
  ⟨3, 9, 60, (270400 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (105625 : ℚ) / 741321], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (17 : ℚ) / 900, (17 : ℚ) / 675, (9 : ℚ) / 268, (3 : ℚ) / 67], (57741 : ℚ) / 224, ⟨515, 18, (61 : ℚ) / 112⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (105625 : ℚ) / 741321], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 353, (8 : ℚ) / 181], (6601 : ℚ) / 26, ⟨507, 18, (10 : ℚ) / 13⟩⟩,
  ⟨4, 8, 55, (232375 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330], (71425 : ℚ) / 284, ⟨502, 18, (141 : ℚ) / 142⟩⟩,
  ⟨4, 8, 253, (1068925 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330], (26403 : ℚ) / 101, ⟨522, 18, (84 : ℚ) / 101⟩⟩,
  ⟨4, 8, 308, (325325 : ℚ) / 1412, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (11 : ℚ) / 210], (35441 : ℚ) / 138, ⟨513, 18, (44 : ℚ) / 69⟩⟩,
  ⟨4, 8, 441, (1863225 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193, (11 : ℚ) / 182], (41411 : ℚ) / 164, ⟨505, 18, (1 : ℚ) / 82⟩⟩,
  ⟨4, 8, 516, (545025 : ℚ) / 1412, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186, (11 : ℚ) / 182], (24637 : ℚ) / 98, ⟨502, 18, (39 : ℚ) / 49⟩⟩,
  ⟨4, 8, 729, (3080025 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211, (11 : ℚ) / 182], (3273 : ℚ) / 13, ⟨503, 18, (7 : ℚ) / 13⟩⟩,
  ⟨4, 8, 891, (3764475 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 182], (12300 : ℚ) / 49, ⟨502, 18, (2 : ℚ) / 49⟩⟩,
  ⟨4, 8, 999, (4220775 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330, (11 : ℚ) / 182], (18703 : ℚ) / 75, ⟨498, 18, (56 : ℚ) / 75⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 5648, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 182], (21227 : ℚ) / 86, ⟨493, 18, (28 : ℚ) / 43⟩⟩,
  ⟨5, 7, 1345, (22730500 : ℚ) / 11313, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (15607 : ℚ) / 62, ⟨503, 18, (14 : ℚ) / 31⟩⟩,
  ⟨5, 7, 2208, (12438400 : ℚ) / 3771, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (24475 : ℚ) / 96, ⟨509, 18, (43 : ℚ) / 48⟩⟩,
  ⟨5, 7, 3963, (22324900 : ℚ) / 3771, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193], (22267 : ℚ) / 88, ⟨506, 18, (3 : ℚ) / 44⟩⟩,
  ⟨5, 7, 6115, (103343500 : ℚ) / 11313, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186], (24865 : ℚ) / 98, ⟨507, 18, (22 : ℚ) / 49⟩⟩,
  ⟨5, 7, 6561, (4106700 : ℚ) / 419, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (28763 : ℚ) / 114, ⟨504, 18, (35 : ℚ) / 57⟩⟩,
  ⟨5, 7, 8019, (5019300 : ℚ) / 419, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590], (30187 : ℚ) / 120, ⟨503, 18, (7 : ℚ) / 60⟩⟩,
  ⟨5, 7, 10981, (185578900 : ℚ) / 11313, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330], (22609 : ℚ) / 90, ⟨502, 18, (19 : ℚ) / 45⟩⟩,
  ⟨5, 7, 13609, (229992100 : ℚ) / 11313, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (25471 : ℚ) / 102, ⟨499, 18, (22 : ℚ) / 51⟩⟩,
  ⟨6, 6, 16952, (88150400 : ℚ) / 1743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (29941 : ℚ) / 122, ⟨490, 18, (51 : ℚ) / 61⟩⟩,
  ⟨6, 6, 27910, (145132000 : ℚ) / 1743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (21136 : ℚ) / 85, ⟨497, 18, (27 : ℚ) / 85⟩⟩,
  ⟨6, 6, 73429, (381830800 : ℚ) / 1743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 426], (15205 : ℚ) / 61, ⟨498, 18, (32 : ℚ) / 61⟩⟩,
  ⟨6, 6, 73429, (381830800 : ℚ) / 1743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 139, (8 : ℚ) / 417], (15325 : ℚ) / 62, ⟨494, 18, (11 : ℚ) / 31⟩⟩,
  ⟨6, 6, 101500, (75400000 : ℚ) / 249, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (13851 : ℚ) / 56, ⟨494, 18, (19 : ℚ) / 28⟩⟩,
  ⟨6, 6, 131769, (228399600 : ℚ) / 581, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023], (48869 : ℚ) / 198, ⟨493, 18, (62 : ℚ) / 99⟩⟩,
  ⟨6, 6, 153954, (266853600 : ℚ) / 581, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (14941 : ℚ) / 61, ⟨489, 18, (53 : ℚ) / 61⟩⟩,
  ⟨7, 5, 196186, (6631086800 : ℚ) / 5673, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (8746 : ℚ) / 37, ⟨472, 18, (28 : ℚ) / 37⟩⟩,
  ⟨7, 5, 660861, (7445700600 : ℚ) / 1891, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (92335 : ℚ) / 378, ⟨488, 18, (103 : ℚ) / 189⟩⟩,
  ⟨7, 5, 660861, (7445700600 : ℚ) / 1891, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (36 : ℚ) / 1943], (40087 : ℚ) / 168, ⟨477, 18, (19 : ℚ) / 84⟩⟩,
  ⟨7, 5, 1180090, (39887042000 : ℚ) / 5673, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 292, (1 : ℚ) / 73], (26905 : ℚ) / 112, ⟨480, 18, (25 : ℚ) / 56⟩⟩,
  ⟨7, 5, 2464727, (83307772600 : ℚ) / 5673, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 742, (7 : ℚ) / 779, (11 : ℚ) / 918], (28177 : ℚ) / 116, ⟨485, 18, (47 : ℚ) / 58⟩⟩,
  ⟨7, 5, 2464727, (83307772600 : ℚ) / 5673, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (33145 : ℚ) / 138, ⟨480, 18, (25 : ℚ) / 69⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (42175 : ℚ) / 184, ⟨458, 18, (39 : ℚ) / 92⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367], (10617 : ℚ) / 46, ⟨461, 18, (14 : ℚ) / 23⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (7 : ℚ) / 530], (16799 : ℚ) / 73, ⟨460, 18, (18 : ℚ) / 73⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (4 : ℚ) / 551, (16 : ℚ) / 1653], (14501 : ℚ) / 62, ⟨467, 18, (24 : ℚ) / 31⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (11854 : ℚ) / 51, ⟨464, 18, (44 : ℚ) / 51⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[65/16, 13/2]` (`B ≤ 268.2422`). -/
theorem cells_13_G_baseLcm_i3_ok :
            cells_13_G_baseLcm_i3.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def prevCells_13_G_baseLcm_i3_s3 : List CellRow := [
  ⟨3, 9, 45, (202800 : ℚ) / 12031, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29241 : ℚ) / 354025], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (4 : ℚ) / 963, (9 : ℚ) / 1625, (12 : ℚ) / 1625, (16 : ℚ) / 1625, (35 : ℚ) / 2666, (39 : ℚ) / 2228, (13 : ℚ) / 557], (13638 : ℚ) / 49, ⟨556, 18, (32 : ℚ) / 49⟩⟩,
  ⟨3, 9, 57, (256880 : ℚ) / 12031, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (29241 : ℚ) / 354025, (1671849 : ℚ) / 12201049], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (7 : ℚ) / 465, (17 : ℚ) / 463, (8 : ℚ) / 147], (24001 : ℚ) / 90, ⟨533, 18, (16 : ℚ) / 45⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (29241 : ℚ) / 354025, (1671849 : ℚ) / 12201049], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (12 : ℚ) / 541, (5 : ℚ) / 169, (8 : ℚ) / 147], (21297 : ℚ) / 80, ⟨532, 18, (17 : ℚ) / 40⟩⟩,
  ⟨3, 9, 60, (270400 : ℚ) / 12031, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29241 : ℚ) / 354025, (1671849 : ℚ) / 12201049], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (4 : ℚ) / 263, (10 : ℚ) / 493, (35 : ℚ) / 1294, (8 : ℚ) / 147], (10063 : ℚ) / 38, ⟨529, 18, (12 : ℚ) / 19⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (29241 : ℚ) / 354025, (1671849 : ℚ) / 12201049], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (2 : ℚ) / 389, (3 : ℚ) / 382, (2 : ℚ) / 191, (5 : ℚ) / 358, (10 : ℚ) / 537, (11 : ℚ) / 443, (8 : ℚ) / 147], (46159 : ℚ) / 176, ⟨524, 18, (47 : ℚ) / 88⟩⟩,
  ⟨4, 8, 55, (232375 : ℚ) / 5648, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531], (10789 : ℚ) / 42, ⟨513, 18, (16 : ℚ) / 21⟩⟩,
  ⟨4, 8, 253, (1068925 : ℚ) / 5648, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (5 : ℚ) / 472, (5 : ℚ) / 354, (10 : ℚ) / 531], (97649 : ℚ) / 366, ⟨533, 18, (110 : ℚ) / 183⟩⟩,
  ⟨4, 8, 308, (325325 : ℚ) / 1412, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (29241 : ℚ) / 354025], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (7 : ℚ) / 465, (17 : ℚ) / 463], (20531 : ℚ) / 78, ⟨526, 18, (17 : ℚ) / 39⟩⟩,
  ⟨4, 8, 441, (1863225 : ℚ) / 5648, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (2 : ℚ) / 61, (14 : ℚ) / 219], (15927 : ℚ) / 62, ⟨513, 18, (24 : ℚ) / 31⟩⟩,
  ⟨4, 8, 516, (545025 : ℚ) / 1412, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 375, (17 : ℚ) / 683, (14 : ℚ) / 219], (51737 : ℚ) / 202, ⟨512, 18, (25 : ℚ) / 101⟩⟩,
  ⟨4, 8, 729, (3080025 : ℚ) / 5648, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (3 : ℚ) / 661, (4 : ℚ) / 661, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631, (14 : ℚ) / 219], (34911 : ℚ) / 136, ⟨513, 18, (27 : ℚ) / 68⟩⟩,
  ⟨4, 8, 891, (3764475 : ℚ) / 5648, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (2 : ℚ) / 389, (5 : ℚ) / 571, (11 : ℚ) / 942, (22 : ℚ) / 1413, (47 : ℚ) / 2264, (14 : ℚ) / 219], (20999 : ℚ) / 82, ⟨512, 18, (7 : ℚ) / 41⟩⟩,
  ⟨4, 8, 999, (4220775 : ℚ) / 5648, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (4 : ℚ) / 623, (16 : ℚ) / 1869, (23 : ℚ) / 2015, (17 : ℚ) / 1117, (18 : ℚ) / 887, (14 : ℚ) / 219], (10495 : ℚ) / 41, ⟨511, 18, (39 : ℚ) / 41⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 5648, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837, (14 : ℚ) / 219], (13146 : ℚ) / 53, ⟨496, 18, (4 : ℚ) / 53⟩⟩,
  ⟨5, 7, 1345, (22730500 : ℚ) / 11313, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (7 : ℚ) / 465], (42977 : ℚ) / 168, ⟨511, 18, (53 : ℚ) / 84⟩⟩,
  ⟨5, 7, 2208, (12438400 : ℚ) / 3771, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (7 : ℚ) / 465], (20723 : ℚ) / 80, ⟨518, 18, (3 : ℚ) / 40⟩⟩,
  ⟨5, 7, 3963, (22324900 : ℚ) / 3771, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650, (2 : ℚ) / 61], (12889 : ℚ) / 50, ⟨515, 18, (14 : ℚ) / 25⟩⟩,
  ⟨5, 7, 6115, (103343500 : ℚ) / 11313, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 375, (17 : ℚ) / 683], (37787 : ℚ) / 146, ⟨517, 18, (46 : ℚ) / 73⟩⟩,
  ⟨5, 7, 6561, (4106700 : ℚ) / 419, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (3 : ℚ) / 661, (4 : ℚ) / 661, (7 : ℚ) / 561, (10 : ℚ) / 601, (14 : ℚ) / 631], (40701 : ℚ) / 158, ⟨515, 18, (16 : ℚ) / 79⟩⟩,
  ⟨5, 7, 8019, (5019300 : ℚ) / 419, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (2 : ℚ) / 389, (5 : ℚ) / 571, (11 : ℚ) / 942, (22 : ℚ) / 1413, (47 : ℚ) / 2264], (21330 : ℚ) / 83, ⟨513, 18, (81 : ℚ) / 83⟩⟩,
  ⟨5, 7, 10981, (185578900 : ℚ) / 11313, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (4 : ℚ) / 623, (16 : ℚ) / 1869, (23 : ℚ) / 2015, (17 : ℚ) / 1117, (18 : ℚ) / 887], (11618 : ℚ) / 45, ⟨516, 18, (16 : ℚ) / 45⟩⟩,
  ⟨5, 7, 13609, (229992100 : ℚ) / 11313, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (20449 : ℚ) / 321489], [(2 : ℚ) / 2673, (2 : ℚ) / 441, (3 : ℚ) / 496, (1 : ℚ) / 124, (1 : ℚ) / 93, (4 : ℚ) / 279, (16 : ℚ) / 837], (26637 : ℚ) / 106, ⟨502, 18, (31 : ℚ) / 53⟩⟩,
  ⟨6, 6, 16952, (88150400 : ℚ) / 1743, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650], (16218 : ℚ) / 65, ⟨499, 18, (1 : ℚ) / 65⟩⟩,
  ⟨6, 6, 27910, (145132000 : ℚ) / 1743, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (7 : ℚ) / 650], (79363 : ℚ) / 314, ⟨505, 18, (78 : ℚ) / 157⟩⟩,
  ⟨6, 6, 73429, (381830800 : ℚ) / 1743, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891, (11 : ℚ) / 426], (13681 : ℚ) / 54, ⟨506, 18, (19 : ℚ) / 27⟩⟩,
  ⟨6, 6, 73429, (381830800 : ℚ) / 1743, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (3 : ℚ) / 661, (4 : ℚ) / 661, (2 : ℚ) / 139, (8 : ℚ) / 417], (48731 : ℚ) / 194, ⟨502, 18, (37 : ℚ) / 97⟩⟩,
  ⟨6, 6, 101500, (75400000 : ℚ) / 249, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (2 : ℚ) / 389, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (41703 : ℚ) / 166, ⟨502, 18, (37 : ℚ) / 83⟩⟩,
  ⟨6, 6, 131769, (228399600 : ℚ) / 581, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (4 : ℚ) / 587, (16 : ℚ) / 1761, (11 : ℚ) / 908, (10 : ℚ) / 619], (13353 : ℚ) / 53, ⟨503, 18, (47 : ℚ) / 53⟩⟩,
  ⟨6, 6, 153954, (266853600 : ℚ) / 581, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (14941 : ℚ) / 61, ⟨489, 18, (53 : ℚ) / 61⟩⟩,
  ⟨7, 5, 196186, (6631086800 : ℚ) / 5673, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891], (11302 : ℚ) / 47, ⟨480, 18, (44 : ℚ) / 47⟩⟩,
  ⟨7, 5, 660861, (7445700600 : ℚ) / 1891, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (8 : ℚ) / 1793, (11 : ℚ) / 1849, (15 : ℚ) / 1891], (17137 : ℚ) / 69, ⟨496, 18, (50 : ℚ) / 69⟩⟩,
  ⟨7, 5, 660861, (7445700600 : ℚ) / 1891, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (3 : ℚ) / 661, (4 : ℚ) / 661, (36 : ℚ) / 1943], (42217 : ℚ) / 174, ⟨485, 18, (22 : ℚ) / 87⟩⟩,
  ⟨7, 5, 1180090, (39887042000 : ℚ) / 5673, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (2 : ℚ) / 389, (3 : ℚ) / 292, (1 : ℚ) / 73], (43451 : ℚ) / 178, ⟨488, 18, (19 : ℚ) / 89⟩⟩,
  ⟨7, 5, 2464727, (83307772600 : ℚ) / 5673, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (5 : ℚ) / 706, (9 : ℚ) / 953, (12 : ℚ) / 953], (16114 : ℚ) / 65, ⟨495, 18, (53 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2464727, (83307772600 : ℚ) / 5673, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455], (33145 : ℚ) / 138, ⟨480, 18, (25 : ℚ) / 69⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (3 : ℚ) / 661, (4 : ℚ) / 661], (16559 : ℚ) / 71, ⟨466, 18, (32 : ℚ) / 71⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (3 : ℚ) / 661, (4 : ℚ) / 661], (34753 : ℚ) / 148, ⟨469, 18, (47 : ℚ) / 74⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (2 : ℚ) / 389, (7 : ℚ) / 530], (33697 : ℚ) / 144, ⟨468, 18, (1 : ℚ) / 72⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(81 : ℚ) / 108241, (160801 : ℚ) / 94809169, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(1 : ℚ) / 1376, (1 : ℚ) / 1032, (5 : ℚ) / 636, (5 : ℚ) / 477], (14807 : ℚ) / 62, ⟨477, 18, (20 : ℚ) / 31⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2673, (8 : ℚ) / 1705, (5 : ℚ) / 799, (6 : ℚ) / 719], (11854 : ℚ) / 51, ⟨464, 18, (44 : ℚ) / 51⟩⟩
]

theorem prevCells_13_G_baseLcm_i3_s3_ok :
    prevCells_13_G_baseLcm_i3_s3.all (checkCellRow 13 ((13638 : ℚ) / 49)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i3_s3 : List (ℕ × ℚ) := [(3, (7122751972000466517858 : ℚ)), (4, (605554483249473057472 : ℚ)), (5, (91854878725280384523 : ℚ)), (6, (19178624549268869401 : ℚ)), (7, (4457004296661075284 : ℚ)), (8, (569448819955797443 : ℚ))]

theorem lam_13_G_baseLcm_i3_s3_ok_p1 :
    (prevCells_13_G_baseLcm_i3_s3.take 20).all (checkCellLambdaRow lam_13_G_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i3_s3_ok_p2 :
    (prevCells_13_G_baseLcm_i3_s3.drop 20).all (checkCellLambdaRow lam_13_G_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i3_s3_ok :
    prevCells_13_G_baseLcm_i3_s3.all (checkCellLambdaRow lam_13_G_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 20 prevCells_13_G_baseLcm_i3_s3 (checkCellLambdaRow lam_13_G_baseLcm_i3_s3) lam_13_G_baseLcm_i3_s3_ok_p1 lam_13_G_baseLcm_i3_s3_ok_p2

def dmaxW_13_G_baseLcm_i3_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 247, 2, (253009 : ℚ) / 81414529, (1 : ℚ), ⟨516, 18, (77 : ℚ) / 115⟩⟩
]

theorem dmaxW_13_G_baseLcm_i3_s3_ok :
    dmaxW_13_G_baseLcm_i3_s3.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_G_baseLcm lam_13_G_baseLcm_i3_s3) = true := by
  decide +kernel

def B_prior_13_G_baseLcm_i3_s3 : ℚ := (13638 : ℚ) / 49

def pdW_13_G_baseLcm_i3_s3 : List PddWitness := [
  ⟨2, 9, 247, (3 : ℚ), ⟨546, 18, (7 : ℚ) / 66⟩, 279, 1, 67, 100⟩,
  ⟨2, 10, 247, (3 : ℚ), ⟨536, 18, (21 : ℚ) / 55⟩, 279, 1, 67, 100⟩,
  ⟨8, 3, 131, (204 : ℚ), ⟨543, 18, (309 : ℚ) / 619⟩, 279, 1, 67, 100⟩,
  ⟨8, 4, 131, (1028 : ℚ), ⟨538, 18, (32 : ℚ) / 109⟩, 279, 1, 67, 100⟩,
  ⟨8, 5, 131, (2941 : ℚ), ⟨533, 18, (65 : ℚ) / 101⟩, 279, 1, 67, 100⟩,
  ⟨9, 3, 79, (452 : ℚ), ⟨543, 18, (11 : ℚ) / 84⟩, 279, 1, 67, 100⟩,
  ⟨9, 4, 79, (2411 : ℚ), ⟨538, 18, (9 : ℚ) / 35⟩, 279, 1, 67, 100⟩,
  ⟨10, 2, 20, (265 : ℚ), ⟨556, 18, (43 : ℚ) / 72⟩, 279, 64, 10522, 1000000⟩,
  ⟨10, 3, 20, (791 : ℚ), ⟨543, 18, (1 : ℚ) / 479⟩, 279, 1, 67, 100⟩
]

theorem pdW_13_G_baseLcm_i3_s3_ok :
    pdW_13_G_baseLcm_i3_s3.all (checkPddWitnessRowQ 128 13 B_prior_13_G_baseLcm_i3_s3 StagedCellsLow.sharpM_13 lam_13_G_baseLcm_i3_s3 NQ_13_G_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def tables_13_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 4, cells_13_G_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 4, (39 : ℚ) / 16, cells_13_G_baseLcm_i1⟩,
  ⟨(39 : ℚ) / 16, (65 : ℚ) / 16, cells_13_G_baseLcm_i2⟩,
  ⟨(65 : ℚ) / 16, (13 : ℚ) / 2, cells_13_G_baseLcm_i3⟩
]

theorem tables_13_G_baseLcm_cover :
    checkWCover 13 (tables_13_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_13_G_baseLcm_all_ok :
    ∀ t ∈ tables_13_G_baseLcm, t.rows.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
  intro t ht
  simp only [tables_13_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_13_G_baseLcm_i0_ok
  · exact cells_13_G_baseLcm_i1_ok
  · exact cells_13_G_baseLcm_i2_ok
  · exact cells_13_G_baseLcm_i3_ok

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_14`
    (`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5307`,
    `55` primes in `[17..307]`). -/
    theorem lonelyRunnerPosInt_W_13_G_baseLcm_p_gt_14 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13_clean)
(hD : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_13_G_baseLcm_p_gt_14.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_13_G_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_13 : ℝ) →
          (∀ q ∈ primes_13_G_baseLcm_p_gt_14.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_13_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_13 tables_13_G_baseLcm
        StagedCellsLow.strictDmaxBScen_13 B_target_13_G_baseLcm B_scen_13_G_baseLcm 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14
        275 16 293 10000 modulus_13_G_baseLcm_p_gt_14 primes_13_G_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `G/baseLcm/B191`
    (`D = 360360`, `B_scen = 274.5116`, `B_target = 274.5307`,
    `46` primes in `[191..461]`). -/
    theorem lonelyRunnerPosInt_W_13_G_baseLcm_B191 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13_clean)
(hD : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 13 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_13_G_baseLcm_B191.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_13_G_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_13 : ℝ) →
          (∀ q ∈ primes_13_G_baseLcm_B191.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_13_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_13 tables_13_G_baseLcm
        StagedCellsLow.strictDmaxBScen_13 B_target_13_G_baseLcm B_scen_13_G_baseLcm 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191
        275 1 46 100 modulus_13_G_baseLcm_B191 primes_13_G_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_G_baseLcm

/-! ### `n = 14` (`k = 15`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 326.4737`, `B_target = 326.4737`, `4` intervals) -/

section Track_14_G_baseLcm

def B_scen_14_G_baseLcm : ℚ := (6203 : ℚ) / 19
def B_target_14_G_baseLcm : ℚ := (3264737 : ℚ) / 10000
theorem B_scen_le_target_14_G_baseLcm : B_scen_14_G_baseLcm ≤ B_target_14_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_15` (`64` primes, `[17..389]`). -/
def primes_14_G_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 337, 353, 359, 373, 389
]
def NQ_14_G_baseLcm_p_gt_15 : ℕ := 17600003587861329319974683680859751667972591866122736496074607180704621123648045359958073395807106275710628689356813629411750952385988391
def modulus_14_G_baseLcm_p_gt_15 : ℕ := 6342337292921708633746077011234620111070603204875989323725445443638717268117809625914491328913048817515082154496621359494818573201814776580760

theorem primes_14_G_baseLcm_p_gt_15_prod_eq : (primes_14_G_baseLcm_p_gt_15.prod : ℕ) = NQ_14_G_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_G_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 327 4 13 100 modulus_14_G_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_p_gt_15 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 327 4 13 100 modulus_14_G_baseLcm_p_gt_15
    primes_14_G_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B211` (`54` primes, `[211..569]`). -/
def primes_14_G_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 569
]
def NQ_14_G_baseLcm_B211 : ℕ := 635365520160402921368843253251634646988568738910541580563816828230195482473979488178545966529467316709957751796664082205809965871778371201
def modulus_14_G_baseLcm_B211 : ℕ := 228960318845002796744476354741759061388800630753802763971977032221033244064323248360020824498558842249600375437445868663685679301554053845992360

theorem primes_14_G_baseLcm_B211_prod_eq : (primes_14_G_baseLcm_B211.prod : ℕ) = NQ_14_G_baseLcm_B211 := by decide +kernel

theorem primes_14_G_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 327 1 52 100 modulus_14_G_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_B211 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 327 1 52 100 modulus_14_G_baseLcm_B211
    primes_14_G_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_G_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (21316 : ℚ) / 119025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (4 : ℚ) / 43], (6203 : ℚ) / 19, ⟨652, 18, (18 : ℚ) / 19⟩⟩,
  ⟨4, 9, 225, (1764000 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (41317 : ℚ) / 128, ⟨645, 18, (37 : ℚ) / 64⟩⟩,
  ⟨4, 9, 381, (2987040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (41637 : ℚ) / 130, ⟨640, 18, (37 : ℚ) / 65⟩⟩,
  ⟨4, 9, 315, (2469600 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (17 : ℚ) / 424, (17 : ℚ) / 318], (71165 : ℚ) / 226, ⟨629, 18, (88 : ℚ) / 113⟩⟩,
  ⟨4, 9, 366, (2869440 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387, (3 : ℚ) / 62], (51427 : ℚ) / 164, ⟨627, 18, (13 : ℚ) / 82⟩⟩,
  ⟨4, 9, 405, (3175200 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269, (3 : ℚ) / 62], (36235 : ℚ) / 116, ⟨624, 18, (43 : ℚ) / 58⟩⟩,
  ⟨4, 9, 456, (3575040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 62], (49157 : ℚ) / 158, ⟨622, 18, (19 : ℚ) / 79⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 62], (12670 : ℚ) / 41, ⟨618, 18, (2 : ℚ) / 41⟩⟩,
  ⟨4, 9, 546, (4280640 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (57025 : ℚ) / 186, ⟨613, 18, (16 : ℚ) / 93⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (23981 : ℚ) / 79, ⟨607, 18, (9 : ℚ) / 79⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (21639 : ℚ) / 70, ⟨618, 18, (9 : ℚ) / 35⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (16553 : ℚ) / 53, ⟨624, 18, (34 : ℚ) / 53⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (43837 : ℚ) / 142, ⟨617, 18, (30 : ℚ) / 71⟩⟩,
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

theorem cells_14_G_baseLcm_i0_ok_p1 :
    (cells_14_G_baseLcm_i0.take 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i0_ok_p2 :
    (cells_14_G_baseLcm_i0.drop 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i0_ok :
    cells_14_G_baseLcm_i0.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_14_G_baseLcm_i0 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i0_ok_p1 cells_14_G_baseLcm_i0_ok_p2

def prevCells_14_G_baseLcm_i0_s4 : List CellRow := [
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (13 : ℚ) / 233], (60189 : ℚ) / 182, ⟨661, 18, (38 : ℚ) / 91⟩⟩,
  ⟨4, 9, 225, (1764000 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (29757 : ℚ) / 92, ⟨646, 18, (41 : ℚ) / 46⟩⟩,
  ⟨4, 9, 381, (2987040 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (5456 : ℚ) / 17, ⟨641, 18, (15 : ℚ) / 17⟩⟩,
  ⟨4, 9, 315, (2469600 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (17 : ℚ) / 424, (17 : ℚ) / 318], (47963 : ℚ) / 152, ⟨631, 18, (7 : ℚ) / 76⟩⟩,
  ⟨4, 9, 366, (2869440 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387, (3 : ℚ) / 62], (33309 : ℚ) / 106, ⟨628, 18, (25 : ℚ) / 53⟩⟩,
  ⟨4, 9, 405, (3175200 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269, (3 : ℚ) / 62], (34433 : ℚ) / 110, ⟨626, 18, (3 : ℚ) / 55⟩⟩,
  ⟨4, 9, 456, (3575040 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 62], (34919 : ℚ) / 112, ⟨623, 18, (31 : ℚ) / 56⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 62], (14555 : ℚ) / 47, ⟨619, 18, (17 : ℚ) / 47⟩⟩,
  ⟨4, 9, 546, (4280640 : ℚ) / 2651, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (21507 : ℚ) / 70, ⟨614, 18, (17 : ℚ) / 35⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 246, (2 : ℚ) / 369, (8 : ℚ) / 1107, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (14307 : ℚ) / 47, ⟨608, 18, (38 : ℚ) / 47⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (70631 : ℚ) / 228, ⟨619, 18, (65 : ℚ) / 114⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (13771 : ℚ) / 44, ⟨625, 18, (21 : ℚ) / 22⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (32793 : ℚ) / 106, ⟨618, 18, (39 : ℚ) / 53⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387], (24748 : ℚ) / 79, ⟨626, 18, (42 : ℚ) / 79⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269], (29343 : ℚ) / 94, ⟨624, 18, (15 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541], (66977 : ℚ) / 216, ⟨620, 18, (17 : ℚ) / 108⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478], (36889 : ℚ) / 120, ⟨614, 18, (49 : ℚ) / 60⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379], (92125 : ℚ) / 302, ⟨610, 18, (15 : ℚ) / 151⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625], [(1 : ℚ) / 1807, (1 : ℚ) / 246, (2 : ℚ) / 369, (8 : ℚ) / 1107, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379], (26655 : ℚ) / 88, ⟨605, 18, (35 : ℚ) / 44⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220], (10335 : ℚ) / 34, ⟨607, 18, (16 : ℚ) / 17⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220], (32401 : ℚ) / 106, ⟨611, 18, (18 : ℚ) / 53⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (7 : ℚ) / 216], (31855 : ℚ) / 104, ⟨612, 18, (31 : ℚ) / 52⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (14 : ℚ) / 771, (7 : ℚ) / 289], (26317 : ℚ) / 86, ⟨612, 18, (1 : ℚ) / 43⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (13985 : ℚ) / 46, ⟨608, 18, (1 : ℚ) / 23⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617], (11171 : ℚ) / 37, ⟨603, 18, (31 : ℚ) / 37⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586], (11666 : ℚ) / 39, ⟨598, 18, (10 : ℚ) / 39⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(1 : ℚ) / 1807, (1 : ℚ) / 246, (2 : ℚ) / 369, (8 : ℚ) / 1107, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (23777 : ℚ) / 80, ⟨594, 18, (17 : ℚ) / 40⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301], (5544 : ℚ) / 19, ⟨583, 18, (11 : ℚ) / 19⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301], (61141 : ℚ) / 204, ⟨599, 18, (43 : ℚ) / 102⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (11 : ℚ) / 466], (29539 : ℚ) / 100, ⟨590, 18, (39 : ℚ) / 50⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (7 : ℚ) / 533, (10 : ℚ) / 571], (64269 : ℚ) / 218, ⟨589, 18, (68 : ℚ) / 109⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 582, (7 : ℚ) / 611, (11 : ℚ) / 720], (17395 : ℚ) / 59, ⟨589, 18, (39 : ℚ) / 59⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209], (27744 : ℚ) / 95, ⟨584, 18, (8 : ℚ) / 95⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025], [(1 : ℚ) / 1807, (1 : ℚ) / 246, (2 : ℚ) / 369, (8 : ℚ) / 1107, (3 : ℚ) / 301, (3 : ℚ) / 220], (30657 : ℚ) / 106, ⟨578, 18, (23 : ℚ) / 53⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142], (14809 : ℚ) / 52, ⟨569, 18, (15 : ℚ) / 26⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142], (82513 : ℚ) / 288, ⟨573, 18, (1 : ℚ) / 144⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (9 : ℚ) / 529], (162121 : ℚ) / 572, ⟨566, 18, (245 : ℚ) / 286⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 538, (10 : ℚ) / 807], (27107 : ℚ) / 94, ⟨576, 18, (35 : ℚ) / 47⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (4 : ℚ) / 665, (16 : ℚ) / 1995, (33 : ℚ) / 3086], (23138 : ℚ) / 81, ⟨571, 18, (25 : ℚ) / 81⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225], [(1 : ℚ) / 1807, (1 : ℚ) / 246, (2 : ℚ) / 369, (8 : ℚ) / 1107, (3 : ℚ) / 301], (12205 : ℚ) / 43, ⟨567, 18, (29 : ℚ) / 43⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283], (28537 : ℚ) / 106, ⟨538, 18, (23 : ℚ) / 53⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283], (16339 : ℚ) / 60, ⟨544, 18, (19 : ℚ) / 30⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 256], (45071 : ℚ) / 164, ⟨549, 18, (53 : ℚ) / 82⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (7 : ℚ) / 1107, (5 : ℚ) / 593], (5194 : ℚ) / 19, ⟨546, 18, (14 : ℚ) / 19⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025], [(1 : ℚ) / 1807, (1 : ℚ) / 246, (2 : ℚ) / 369, (8 : ℚ) / 1107], (37529 : ℚ) / 138, ⟨543, 18, (62 : ℚ) / 69⟩⟩
]

theorem prevCells_14_G_baseLcm_i0_s4_ok_p1 :
    (prevCells_14_G_baseLcm_i0_s4.take 22).all (checkCellRow 14 ((60189 : ℚ) / 182)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i0_s4_ok_p2 :
    (prevCells_14_G_baseLcm_i0_s4.drop 22).all (checkCellRow 14 ((60189 : ℚ) / 182)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i0_s4_ok :
    prevCells_14_G_baseLcm_i0_s4.all (checkCellRow 14 ((60189 : ℚ) / 182)) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i0_s4 (checkCellRow 14 ((60189 : ℚ) / 182)) prevCells_14_G_baseLcm_i0_s4_ok_p1 prevCells_14_G_baseLcm_i0_s4_ok_p2

def lam_14_G_baseLcm_i0_s4 : List (ℕ × ℚ) := [(3, (110940143566458999341241 : ℚ)), (4, (30948967089355514837686 : ℚ)), (5, (5638993602682288391542 : ℚ)), (6, (1610423350556824923600 : ℚ)), (7, (480546441486065274467 : ℚ)), (8, (71924501327655256302 : ℚ)), (9, (7775036675026498608 : ℚ))]

theorem lam_14_G_baseLcm_i0_s4_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i0_s4.take 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s4_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i0_s4.take 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s4_ok_p1 :
    (prevCells_14_G_baseLcm_i0_s4.take 22).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i0_s4.take 22) (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) lam_14_G_baseLcm_i0_s4_ok_p1_p1 lam_14_G_baseLcm_i0_s4_ok_p1_p2

theorem lam_14_G_baseLcm_i0_s4_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i0_s4.drop 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s4_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i0_s4.drop 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s4_ok_p2 :
    (prevCells_14_G_baseLcm_i0_s4.drop 22).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i0_s4.drop 22) (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) lam_14_G_baseLcm_i0_s4_ok_p2_p1 lam_14_G_baseLcm_i0_s4_ok_p2_p2

theorem lam_14_G_baseLcm_i0_s4_ok :
    prevCells_14_G_baseLcm_i0_s4.all (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i0_s4 (checkCellLambdaRow lam_14_G_baseLcm_i0_s4) lam_14_G_baseLcm_i0_s4_ok_p1 lam_14_G_baseLcm_i0_s4_ok_p2

def dmaxW_14_G_baseLcm_i0_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨650, 18, (29 : ℚ) / 70⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨624, 18, (37 : ℚ) / 40⟩⟩
]

theorem dmaxW_14_G_baseLcm_i0_s4_ok :
    dmaxW_14_G_baseLcm_i0_s4.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i0_s4) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i0_s4 : ℚ := (60189 : ℚ) / 182

def pdW_14_G_baseLcm_i0_s4 : List PddWitness := [
  ⟨1, 11, 177, (2 : ℚ), ⟨657, 18, (7 : ℚ) / 31⟩, 331, 1, 29, 100⟩,
  ⟨11, 2, 52, (29039 : ℚ), ⟨652, 18, (9 : ℚ) / 35⟩, 331, 1, 29, 100⟩,
  ⟨11, 3, 52, (110735 : ℚ), ⟨647, 18, (32 : ℚ) / 53⟩, 331, 1, 29, 100⟩,
  ⟨12, 2, 16, (9202 : ℚ), ⟨652, 18, (29 : ℚ) / 79⟩, 331, 1, 29, 100⟩
]

theorem pdW_14_G_baseLcm_i0_s4_ok :
    pdW_14_G_baseLcm_i0_s4.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i0_s4 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i0_s4 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_G_baseLcm_i1 : List CellRow := [
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (58564 : ℚ) / 342225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (23 : ℚ) / 257], (35239 : ℚ) / 108, ⟨652, 18, (31 : ℚ) / 54⟩⟩,
  ⟨4, 9, 225, (280000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (106327 : ℚ) / 328, ⟨648, 18, (55 : ℚ) / 164⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (25 : ℚ) / 413], (9327 : ℚ) / 29, ⟨643, 18, (7 : ℚ) / 29⟩⟩,
  ⟨4, 9, 315, (392000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (5 : ℚ) / 122, (10 : ℚ) / 183], (38457 : ℚ) / 122, ⟨630, 18, (27 : ℚ) / 61⟩⟩,
  ⟨4, 9, 366, (1366400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (10 : ℚ) / 419, (19 : ℚ) / 597, (13 : ℚ) / 246], (10989 : ℚ) / 35, ⟨627, 18, (33 : ℚ) / 35⟩⟩,
  ⟨4, 9, 405, (504000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604, (13 : ℚ) / 246], (1251 : ℚ) / 4, ⟨625, 18, (1 : ℚ) / 2⟩⟩,
  ⟨4, 9, 456, (1702400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556, (13 : ℚ) / 246], (57303 : ℚ) / 184, ⟨622, 18, (79 : ℚ) / 92⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404, (13 : ℚ) / 246], (43919 : ℚ) / 142, ⟨618, 18, (41 : ℚ) / 71⟩⟩,
  ⟨4, 9, 546, (2038400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143, (4 : ℚ) / 223, (4 : ℚ) / 161, (13 : ℚ) / 246], (41159 : ℚ) / 134, ⟨614, 18, (21 : ℚ) / 67⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (13 : ℚ) / 246], (10653 : ℚ) / 35, ⟨608, 18, (26 : ℚ) / 35⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (11203 : ℚ) / 36, ⟨622, 18, (7 : ℚ) / 18⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (23579 : ℚ) / 75, ⟨628, 18, (58 : ℚ) / 75⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (8 : ℚ) / 187], (21137 : ℚ) / 68, ⟨621, 18, (23 : ℚ) / 34⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (10 : ℚ) / 419, (19 : ℚ) / 597], (67981 : ℚ) / 216, ⟨629, 18, (49 : ℚ) / 108⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604], (15994 : ℚ) / 51, ⟨627, 18, (11 : ℚ) / 51⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556], (25228 : ℚ) / 81, ⟨622, 18, (74 : ℚ) / 81⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404], (37049 : ℚ) / 120, ⟨617, 18, (29 : ℚ) / 60⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143, (4 : ℚ) / 223, (4 : ℚ) / 161], (22695 : ℚ) / 74, ⟨613, 18, (14 : ℚ) / 37⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (43861 : ℚ) / 144, ⟨609, 18, (13 : ℚ) / 72⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155], (24710 : ℚ) / 81, ⟨610, 18, (10 : ℚ) / 81⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155], (14111 : ℚ) / 46, ⟨613, 18, (12 : ℚ) / 23⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (12 : ℚ) / 389], (36267 : ℚ) / 118, ⟨614, 18, (41 : ℚ) / 59⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (28 : ℚ) / 1623, (55 : ℚ) / 2391], (37457 : ℚ) / 122, ⟨614, 18, (3 : ℚ) / 61⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 439, (13 : ℚ) / 856, (13 : ℚ) / 642], (51843 : ℚ) / 170, ⟨609, 18, (78 : ℚ) / 85⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 633, (16 : ℚ) / 1519, (64 : ℚ) / 4557, (87 : ℚ) / 4646], (46027 : ℚ) / 152, ⟨605, 18, (47 : ℚ) / 76⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143, (4 : ℚ) / 223], (52861 : ℚ) / 176, ⟨600, 18, (61 : ℚ) / 88⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (37609 : ℚ) / 126, ⟨596, 18, (61 : ℚ) / 63⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532], (22522 : ℚ) / 77, ⟨584, 18, (76 : ℚ) / 77⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532], (28239 : ℚ) / 94, ⟨600, 18, (39 : ℚ) / 47⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (6 : ℚ) / 269], (7402 : ℚ) / 25, ⟨592, 18, (4 : ℚ) / 25⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 404, (5 : ℚ) / 303], (9159 : ℚ) / 31, ⟨590, 18, (28 : ℚ) / 31⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 989, (7 : ℚ) / 649, (15 : ℚ) / 1043], (27476 : ℚ) / 93, ⟨590, 18, (82 : ℚ) / 93⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143], (55659 : ℚ) / 190, ⟨585, 18, (84 : ℚ) / 95⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532, (2 : ℚ) / 155], (25535 : ℚ) / 88, ⟨580, 18, (15 : ℚ) / 44⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761], (31359 : ℚ) / 110, ⟨570, 18, (9 : ℚ) / 55⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761], (16921 : ℚ) / 59, ⟨573, 18, (35 : ℚ) / 59⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (8 : ℚ) / 501], (7092 : ℚ) / 25, ⟨567, 18, (9 : ℚ) / 25⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 344, (1 : ℚ) / 86], (9524 : ℚ) / 33, ⟨577, 18, (7 : ℚ) / 33⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 879, (6 : ℚ) / 791, (8 : ℚ) / 791], (22035 : ℚ) / 77, ⟨572, 18, (26 : ℚ) / 77⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875, (5 : ℚ) / 532], (14789 : ℚ) / 52, ⟨568, 18, (21 : ℚ) / 26⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (21791 : ℚ) / 81, ⟨538, 18, (4 : ℚ) / 81⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (39458 : ℚ) / 145, ⟨544, 18, (36 : ℚ) / 145⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 274], (56027 : ℚ) / 204, ⟨549, 18, (29 : ℚ) / 102⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1001, (8 : ℚ) / 1001], (42113 : ℚ) / 154, ⟨546, 18, (71 : ℚ) / 77⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(2 : ℚ) / 3155, (3 : ℚ) / 778, (2 : ℚ) / 389, (6 : ℚ) / 875], (44081 : ℚ) / 162, ⟨544, 18, (17 : ℚ) / 81⟩⟩
]

theorem cells_14_G_baseLcm_i1_ok_p1 :
    (cells_14_G_baseLcm_i1.take 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i1_ok_p2 :
    (cells_14_G_baseLcm_i1.drop 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i1_ok :
    cells_14_G_baseLcm_i1.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_14_G_baseLcm_i1 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i1_ok_p1 cells_14_G_baseLcm_i1_ok_p2

def prevCells_14_G_baseLcm_i1_s4 : List CellRow := [
  ⟨3, 10, 45, (3528000 : ℚ) / 51277, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (58564 : ℚ) / 342225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (23 : ℚ) / 257], (23213 : ℚ) / 71, ⟨653, 18, (63 : ℚ) / 71⟩⟩,
  ⟨4, 9, 225, (280000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (24037 : ℚ) / 74, ⟨649, 18, (24 : ℚ) / 37⟩⟩,
  ⟨4, 9, 381, (1422400 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (1909924 : ℚ) / 16281225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (25 : ℚ) / 413], (32550 : ℚ) / 101, ⟨644, 18, (56 : ℚ) / 101⟩⟩,
  ⟨4, 9, 315, (392000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (5 : ℚ) / 122, (10 : ℚ) / 183], (12951 : ℚ) / 41, ⟨631, 18, (31 : ℚ) / 41⟩⟩,
  ⟨4, 9, 366, (1366400 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (10 : ℚ) / 419, (19 : ℚ) / 597, (13 : ℚ) / 246], (24541 : ℚ) / 78, ⟨629, 18, (10 : ℚ) / 39⟩⟩,
  ⟨4, 9, 405, (504000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604, (13 : ℚ) / 246], (18491 : ℚ) / 59, ⟨626, 18, (48 : ℚ) / 59⟩⟩,
  ⟨4, 9, 456, (1702400 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556, (13 : ℚ) / 246], (39947 : ℚ) / 128, ⟨624, 18, (11 : ℚ) / 64⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404, (13 : ℚ) / 246], (39673 : ℚ) / 128, ⟨619, 18, (57 : ℚ) / 64⟩⟩,
  ⟨4, 9, 546, (2038400 : ℚ) / 1479, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143, (4 : ℚ) / 223, (4 : ℚ) / 161, (13 : ℚ) / 246], (23086 : ℚ) / 75, ⟨615, 18, (47 : ℚ) / 75⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 258, (2 : ℚ) / 387, (8 : ℚ) / 1161, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161, (13 : ℚ) / 246], (26859 : ℚ) / 88, ⟨610, 18, (19 : ℚ) / 44⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (14657 : ℚ) / 47, ⟨623, 18, (33 : ℚ) / 47⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (36545 : ℚ) / 116, ⟨630, 18, (5 : ℚ) / 58⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155, (8 : ℚ) / 187], (58561 : ℚ) / 188, ⟨622, 18, (93 : ℚ) / 94⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (10 : ℚ) / 419, (19 : ℚ) / 597], (27123 : ℚ) / 86, ⟨630, 18, (33 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604], (27341 : ℚ) / 87, ⟨628, 18, (46 : ℚ) / 87⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 633, (28 : ℚ) / 1899, (67 : ℚ) / 3408, (67 : ℚ) / 2556], (46817 : ℚ) / 150, ⟨624, 18, (17 : ℚ) / 75⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 634, (10 : ℚ) / 951, (19 : ℚ) / 1355, (35 : ℚ) / 1872, (35 : ℚ) / 1404], (36509 : ℚ) / 118, ⟨618, 18, (47 : ℚ) / 59⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143, (4 : ℚ) / 223, (4 : ℚ) / 161], (32886 : ℚ) / 107, ⟨614, 18, (74 : ℚ) / 107⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225, (6853924 : ℚ) / 83997225], [(1 : ℚ) / 1807, (1 : ℚ) / 258, (2 : ℚ) / 387, (8 : ℚ) / 1161, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223, (4 : ℚ) / 161], (7025 : ℚ) / 23, ⟨610, 18, (20 : ℚ) / 23⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155], (53195 : ℚ) / 174, ⟨611, 18, (38 : ℚ) / 87⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (2 : ℚ) / 155], (27975 : ℚ) / 91, ⟨614, 18, (76 : ℚ) / 91⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532, (12 : ℚ) / 389], (71457 : ℚ) / 232, ⟨616, 18, (1 : ℚ) / 116⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (28 : ℚ) / 1623, (55 : ℚ) / 2391], (49229 : ℚ) / 160, ⟨615, 18, (29 : ℚ) / 80⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 439, (13 : ℚ) / 856, (13 : ℚ) / 642], (3973 : ℚ) / 13, ⟨611, 18, (3 : ℚ) / 13⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 633, (16 : ℚ) / 1519, (64 : ℚ) / 4557, (87 : ℚ) / 4646], (26705 : ℚ) / 88, ⟨606, 18, (41 : ℚ) / 44⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143, (4 : ℚ) / 223], (92107 : ℚ) / 306, ⟨602, 18, (1 : ℚ) / 153⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625, (6061444 : ℚ) / 106812225], [(1 : ℚ) / 1807, (1 : ℚ) / 258, (2 : ℚ) / 387, (8 : ℚ) / 1161, (5 : ℚ) / 532, (2 : ℚ) / 155, (4 : ℚ) / 223], (20953 : ℚ) / 70, ⟨598, 18, (23 : ℚ) / 35⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532], (38989 : ℚ) / 133, ⟨586, 18, (40 : ℚ) / 133⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (5 : ℚ) / 532], (71354 : ℚ) / 237, ⟨602, 18, (34 : ℚ) / 237⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761, (6 : ℚ) / 269], (55193 : ℚ) / 186, ⟨593, 18, (44 : ℚ) / 93⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 404, (5 : ℚ) / 303], (35533 : ℚ) / 120, ⟨592, 18, (13 : ℚ) / 60⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (8 : ℚ) / 989, (7 : ℚ) / 649, (15 : ℚ) / 1043], (12140 : ℚ) / 41, ⟨592, 18, (8 : ℚ) / 41⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 893, (12 : ℚ) / 1607, (16 : ℚ) / 1607, (55 : ℚ) / 4143], (47563 : ℚ) / 162, ⟨587, 18, (16 : ℚ) / 81⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569, (209764 : ℚ) / 5405625], [(1 : ℚ) / 1807, (1 : ℚ) / 258, (2 : ℚ) / 387, (8 : ℚ) / 1161, (5 : ℚ) / 532, (2 : ℚ) / 155], (19498 : ℚ) / 67, ⟨582, 18, (2 : ℚ) / 67⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761], (18573 : ℚ) / 65, ⟨571, 18, (31 : ℚ) / 65⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (5 : ℚ) / 761], (21559 : ℚ) / 75, ⟨574, 18, (68 : ℚ) / 75⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (196 : ℚ) / 7569], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457, (8 : ℚ) / 501], (27865 : ℚ) / 98, ⟨568, 18, (33 : ℚ) / 49⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 344, (1 : ℚ) / 86], (34133 : ℚ) / 118, ⟨578, 18, (31 : ℚ) / 59⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 879, (6 : ℚ) / 791, (8 : ℚ) / 791], (18070 : ℚ) / 63, ⟨573, 18, (41 : ℚ) / 63⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025, (196 : ℚ) / 7569], [(1 : ℚ) / 1807, (1 : ℚ) / 258, (2 : ℚ) / 387, (8 : ℚ) / 1161, (5 : ℚ) / 532], (41361 : ℚ) / 145, ⟨570, 18, (72 : ℚ) / 145⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457], (24541 : ℚ) / 91, ⟨539, 18, (33 : ℚ) / 91⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 457], (19913 : ℚ) / 73, ⟨545, 18, (41 : ℚ) / 73⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 274], (23951 : ℚ) / 87, ⟨550, 18, (52 : ℚ) / 87⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1001, (8 : ℚ) / 1001], (58113 : ℚ) / 212, ⟨548, 18, (25 : ℚ) / 106⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (98596 : ℚ) / 5978025], [(1 : ℚ) / 1807, (1 : ℚ) / 258, (2 : ℚ) / 387, (8 : ℚ) / 1161], (48585 : ℚ) / 178, ⟨545, 18, (80 : ℚ) / 89⟩⟩
]

theorem prevCells_14_G_baseLcm_i1_s4_ok_p1 :
    (prevCells_14_G_baseLcm_i1_s4.take 22).all (checkCellRow 14 ((23213 : ℚ) / 71)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i1_s4_ok_p2 :
    (prevCells_14_G_baseLcm_i1_s4.drop 22).all (checkCellRow 14 ((23213 : ℚ) / 71)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i1_s4_ok :
    prevCells_14_G_baseLcm_i1_s4.all (checkCellRow 14 ((23213 : ℚ) / 71)) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i1_s4 (checkCellRow 14 ((23213 : ℚ) / 71)) prevCells_14_G_baseLcm_i1_s4_ok_p1 prevCells_14_G_baseLcm_i1_s4_ok_p2

def lam_14_G_baseLcm_i1_s4 : List (ℕ × ℚ) := [(3, (98669250142692243504405 : ℚ)), (4, (44151609986029603124540 : ℚ)), (5, (7631253606803935076703 : ℚ)), (6, (2054878729686083291385 : ℚ)), (7, (583671999150361472665 : ℚ)), (8, (81682061979264194741 : ℚ)), (9, (8321718941239299291 : ℚ))]

theorem lam_14_G_baseLcm_i1_s4_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i1_s4.take 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i1_s4.take 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p1 :
    (prevCells_14_G_baseLcm_i1_s4.take 22).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i1_s4.take 22) (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) lam_14_G_baseLcm_i1_s4_ok_p1_p1 lam_14_G_baseLcm_i1_s4_ok_p1_p2

theorem lam_14_G_baseLcm_i1_s4_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i1_s4.drop 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i1_s4.drop 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p2 :
    (prevCells_14_G_baseLcm_i1_s4.drop 22).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i1_s4.drop 22) (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) lam_14_G_baseLcm_i1_s4_ok_p2_p1 lam_14_G_baseLcm_i1_s4_ok_p2_p2

theorem lam_14_G_baseLcm_i1_s4_ok :
    prevCells_14_G_baseLcm_i1_s4.all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i1_s4 (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) lam_14_G_baseLcm_i1_s4_ok_p1 lam_14_G_baseLcm_i1_s4_ok_p2

def dmaxW_14_G_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨648, 18, (58 : ℚ) / 75⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨623, 18, (21 : ℚ) / 74⟩⟩
]

theorem dmaxW_14_G_baseLcm_i1_s4_ok :
    dmaxW_14_G_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i1_s4 : ℚ := (23213 : ℚ) / 71

def pdW_14_G_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 11, 177, (3 : ℚ) / 2, ⟨649, 18, (31 : ℚ) / 134⟩, 327, 1, 5, 100⟩,
  ⟨12, 2, 10, (2589 : ℚ), ⟨644, 18, (38 : ℚ) / 55⟩, 327, 1, 5, 100⟩
]

theorem pdW_14_G_baseLcm_i1_s4_ok :
    pdW_14_G_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i1_s4 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i1_s4 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_G_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (8305924 : ℚ) / 51624225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (23 : ℚ) / 272], (68186 : ℚ) / 209, ⟨652, 18, (104 : ℚ) / 209⟩⟩,
  ⟨4, 9, 225, (8820000 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859], (49411 : ℚ) / 152, ⟨650, 18, (11 : ℚ) / 76⟩⟩,
  ⟨4, 9, 381, (14935200 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (7496644 : ℚ) / 68310225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535, (11 : ℚ) / 194], (22577 : ℚ) / 70, ⟨645, 18, (2 : ℚ) / 35⟩⟩,
  ⟨4, 9, 315, (12348000 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (16 : ℚ) / 399, (19 : ℚ) / 327], (40313 : ℚ) / 128, ⟨629, 18, (57 : ℚ) / 64⟩⟩,
  ⟨4, 9, 366, (14347200 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 359, (20 : ℚ) / 673, (19 : ℚ) / 327], (155595 : ℚ) / 496, ⟨627, 18, (99 : ℚ) / 248⟩⟩,
  ⟨4, 9, 405, (15876000 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (8 : ℚ) / 545, (11 : ℚ) / 562, (13 : ℚ) / 498, (19 : ℚ) / 327], (31853 : ℚ) / 102, ⟨624, 18, (29 : ℚ) / 51⟩⟩,
  ⟨4, 9, 456, (17875200 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535, (19 : ℚ) / 327], (32961 : ℚ) / 106, ⟨621, 18, (48 : ℚ) / 53⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859, (19 : ℚ) / 327], (17313 : ℚ) / 56, ⟨618, 18, (9 : ℚ) / 28⟩⟩,
  ⟨4, 9, 546, (21403200 : ℚ) / 22717, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649, (9 : ℚ) / 535, (20 : ℚ) / 859, (19 : ℚ) / 327], (37511 : ℚ) / 122, ⟨614, 18, (57 : ℚ) / 61⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 22717, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (19 : ℚ) / 327], (33559 : ℚ) / 110, ⟨610, 18, (9 : ℚ) / 55⟩⟩,
  ⟨5, 8, 945, (14817600 : ℚ) / 4873, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535], (21608 : ℚ) / 69, ⟨626, 18, (22 : ℚ) / 69⟩⟩,
  ⟨5, 8, 1491, (23378880 : ℚ) / 4873, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535], (40493 : ℚ) / 128, ⟨632, 18, (45 : ℚ) / 64⟩⟩,
  ⟨5, 8, 2142, (33586560 : ℚ) / 4873, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (16 : ℚ) / 399], (27527 : ℚ) / 88, ⟨625, 18, (27 : ℚ) / 44⟩⟩,
  ⟨5, 8, 5137, (7322560 : ℚ) / 443, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 359, (20 : ℚ) / 673], (35463 : ℚ) / 112, ⟨633, 18, (15 : ℚ) / 56⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (8 : ℚ) / 545, (11 : ℚ) / 562, (13 : ℚ) / 498], (16712 : ℚ) / 53, ⟨630, 18, (34 : ℚ) / 53⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535], (13779 : ℚ) / 44, ⟨626, 18, (7 : ℚ) / 22⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859], (16472 : ℚ) / 53, ⟨621, 18, (31 : ℚ) / 53⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649, (9 : ℚ) / 535, (20 : ℚ) / 859], (8657 : ℚ) / 28, ⟨618, 18, (5 : ℚ) / 14⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859], (30133 : ℚ) / 98, ⟨614, 18, (47 : ℚ) / 49⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429], (15694 : ℚ) / 51, ⟨615, 18, (23 : ℚ) / 51⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429], (32799 : ℚ) / 106, ⟨618, 18, (45 : ℚ) / 53⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (11 : ℚ) / 383], (10848 : ℚ) / 35, ⟨619, 18, (31 : ℚ) / 35⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (12 : ℚ) / 755, (16 : ℚ) / 755], (15163 : ℚ) / 49, ⟨618, 18, (44 : ℚ) / 49⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643], (60865 : ℚ) / 198, ⟨614, 18, (79 : ℚ) / 99⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403], (26585 : ℚ) / 87, ⟨611, 18, (13 : ℚ) / 87⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649, (9 : ℚ) / 535], (52207 : ℚ) / 172, ⟨607, 18, (5 : ℚ) / 86⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (17 : ℚ) / 1429, (9 : ℚ) / 535], (4531 : ℚ) / 15, ⟨604, 18, (2 : ℚ) / 15⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (36529 : ℚ) / 124, ⟨589, 18, (11 : ℚ) / 62⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (30251 : ℚ) / 100, ⟨605, 18, (1 : ℚ) / 50⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (11 : ℚ) / 543], (9835 : ℚ) / 33, ⟨596, 18, (2 : ℚ) / 33⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 443, (9 : ℚ) / 598], (4462 : ℚ) / 15, ⟨594, 18, (14 : ℚ) / 15⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (11 : ℚ) / 1475, (9 : ℚ) / 905, (5 : ℚ) / 377], (31567 : ℚ) / 106, ⟨595, 18, (32 : ℚ) / 53⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649], (10940 : ℚ) / 37, ⟨591, 18, (13 : ℚ) / 37⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (17 : ℚ) / 1429], (29917 : ℚ) / 102, ⟨586, 18, (31 : ℚ) / 51⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (19186 : ℚ) / 67, ⟨572, 18, (48 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (27655 : ℚ) / 96, ⟨576, 18, (7 : ℚ) / 48⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (20243 : ℚ) / 71, ⟨570, 18, (16 : ℚ) / 71⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (13939 : ℚ) / 48, ⟨580, 18, (19 : ℚ) / 24⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (32577 : ℚ) / 113, ⟨576, 18, (66 : ℚ) / 113⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381], (9183 : ℚ) / 32, ⟨573, 18, (15 : ℚ) / 16⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923], (1079 : ℚ) / 4, ⟨539, 18, (1 : ℚ) / 2⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923], (45293 : ℚ) / 166, ⟨545, 18, (58 : ℚ) / 83⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (8 : ℚ) / 769], (28117 : ℚ) / 102, ⟨551, 18, (16 : ℚ) / 51⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 868, (5 : ℚ) / 651], (11811 : ℚ) / 43, ⟨549, 18, (15 : ℚ) / 43⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 267, (4 : ℚ) / 801, (11 : ℚ) / 1652], (33935 : ℚ) / 124, ⟨547, 18, (21 : ℚ) / 62⟩⟩
]

theorem cells_14_G_baseLcm_i2_ok_p1 :
    (cells_14_G_baseLcm_i2.take 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i2_ok_p2 :
    (cells_14_G_baseLcm_i2.drop 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i2_ok :
    cells_14_G_baseLcm_i2.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_14_G_baseLcm_i2 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i2_ok_p1 cells_14_G_baseLcm_i2_ok_p2

def prevCells_14_G_baseLcm_i2_s3 : List CellRow := [
  ⟨3, 10, 45, (588000 : ℚ) / 15139, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (5 : ℚ) / 421, (20 : ℚ) / 1263, (25 : ℚ) / 1184, (9 : ℚ) / 131], (37543 : ℚ) / 114, ⟨658, 18, (37 : ℚ) / 57⟩⟩,
  ⟨4, 9, 225, (8820000 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (5 : ℚ) / 421, (20 : ℚ) / 1263, (25 : ℚ) / 1184], (11761 : ℚ) / 36, ⟨653, 18, (7 : ℚ) / 18⟩⟩,
  ⟨4, 9, 381, (14935200 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (7496644 : ℚ) / 68310225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535, (11 : ℚ) / 194], (30688 : ℚ) / 95, ⟨646, 18, (6 : ℚ) / 95⟩⟩,
  ⟨4, 9, 315, (12348000 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (11 : ℚ) / 298, (19 : ℚ) / 310], (59343 : ℚ) / 188, ⟨631, 18, (29 : ℚ) / 94⟩⟩,
  ⟨4, 9, 366, (14347200 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (5 : ℚ) / 239, (13 : ℚ) / 466, (19 : ℚ) / 310], (47207 : ℚ) / 150, ⟨629, 18, (32 : ℚ) / 75⟩⟩,
  ⟨4, 9, 405, (15876000 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (9 : ℚ) / 647, (12 : ℚ) / 647, (16 : ℚ) / 647, (19 : ℚ) / 310], (3449 : ℚ) / 11, ⟨627, 18, (1 : ℚ) / 11⟩⟩,
  ⟨4, 9, 456, (17875200 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (2 : ℚ) / 205, (7 : ℚ) / 538, (11 : ℚ) / 634, (9 : ℚ) / 389, (19 : ℚ) / 310], (7499 : ℚ) / 24, ⟨624, 18, (11 : ℚ) / 12⟩⟩,
  ⟨4, 9, 495, (19404000 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 601, (3 : ℚ) / 428, (1 : ℚ) / 107, (4 : ℚ) / 321, (11 : ℚ) / 662, (15 : ℚ) / 677, (19 : ℚ) / 310], (25801 : ℚ) / 83, ⟨621, 18, (59 : ℚ) / 83⟩⟩,
  ⟨4, 9, 546, (21403200 : ℚ) / 22717, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (5 : ℚ) / 977, (11 : ℚ) / 1612, (9 : ℚ) / 989, (12 : ℚ) / 989, (16 : ℚ) / 989, (39 : ℚ) / 1808, (19 : ℚ) / 310], (69939 : ℚ) / 226, ⟨618, 18, (105 : ℚ) / 113⟩⟩,
  ⟨4, 9, 585, (22932000 : ℚ) / 22717, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (5 : ℚ) / 421, (20 : ℚ) / 1263, (25 : ℚ) / 1184, (19 : ℚ) / 310], (33641 : ℚ) / 110, ⟨611, 18, (36 : ℚ) / 55⟩⟩,
  ⟨5, 8, 945, (14817600 : ℚ) / 4873, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535], (23211 : ℚ) / 74, ⟨627, 18, (12 : ℚ) / 37⟩⟩,
  ⟨5, 8, 1491, (23378880 : ℚ) / 4873, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535], (50063 : ℚ) / 158, ⟨633, 18, (56 : ℚ) / 79⟩⟩,
  ⟨5, 8, 2142, (33586560 : ℚ) / 4873, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (11 : ℚ) / 298], (48339 : ℚ) / 154, ⟨627, 18, (60 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5137, (7322560 : ℚ) / 443, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (5 : ℚ) / 239, (13 : ℚ) / 466], (44523 : ℚ) / 140, ⟨636, 18, (3 : ℚ) / 70⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (9 : ℚ) / 647, (12 : ℚ) / 647, (16 : ℚ) / 647], (21553 : ℚ) / 68, ⟨633, 18, (31 : ℚ) / 34⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (2 : ℚ) / 205, (7 : ℚ) / 538, (11 : ℚ) / 634, (9 : ℚ) / 389], (90731 : ℚ) / 288, ⟨630, 18, (11 : ℚ) / 144⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 601, (3 : ℚ) / 428, (1 : ℚ) / 107, (4 : ℚ) / 321, (11 : ℚ) / 662, (15 : ℚ) / 677], (60695 : ℚ) / 194, ⟨625, 18, (70 : ℚ) / 97⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (5 : ℚ) / 977, (11 : ℚ) / 1612, (9 : ℚ) / 989, (12 : ℚ) / 989, (16 : ℚ) / 989, (39 : ℚ) / 1808], (28351 : ℚ) / 91, ⟨623, 18, (9 : ℚ) / 91⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (1653796 : ℚ) / 22610025], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (5 : ℚ) / 421, (20 : ℚ) / 1263, (25 : ℚ) / 1184], (49993 : ℚ) / 162, ⟨617, 18, (16 : ℚ) / 81⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429], (28357 : ℚ) / 92, ⟨616, 18, (21 : ℚ) / 46⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429], (17046 : ℚ) / 55, ⟨619, 18, (47 : ℚ) / 55⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598, (11 : ℚ) / 383], (28561 : ℚ) / 92, ⟨620, 18, (41 : ℚ) / 46⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (12 : ℚ) / 755, (16 : ℚ) / 755], (19217 : ℚ) / 62, ⟨619, 18, (28 : ℚ) / 31⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643], (15703 : ℚ) / 51, ⟨615, 18, (41 : ℚ) / 51⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 601, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403], (26627 : ℚ) / 87, ⟨612, 18, (10 : ℚ) / 87⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (3 : ℚ) / 572, (1 : ℚ) / 143, (4 : ℚ) / 429, (7 : ℚ) / 563, (9 : ℚ) / 535], (23135 : ℚ) / 76, ⟨608, 18, (31 : ℚ) / 38⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (17 : ℚ) / 1429, (9 : ℚ) / 535], (4531 : ℚ) / 15, ⟨604, 18, (2 : ℚ) / 15⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598], (41903 : ℚ) / 142, ⟨590, 18, (13 : ℚ) / 71⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (5 : ℚ) / 598], (23635 : ℚ) / 78, ⟨606, 18, (1 : ℚ) / 39⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494, (11 : ℚ) / 543], (54333 : ℚ) / 182, ⟨597, 18, (6 : ℚ) / 91⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (5 : ℚ) / 443, (9 : ℚ) / 598], (29201 : ℚ) / 98, ⟨595, 18, (46 : ℚ) / 49⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 601, (11 : ℚ) / 1475, (9 : ℚ) / 905, (5 : ℚ) / 377], (34601 : ℚ) / 116, ⟨596, 18, (33 : ℚ) / 58⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (3 : ℚ) / 572, (1 : ℚ) / 143, (4 : ℚ) / 429, (7 : ℚ) / 563], (32621 : ℚ) / 110, ⟨593, 18, (6 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381, (17 : ℚ) / 1429], (29917 : ℚ) / 102, ⟨586, 18, (31 : ℚ) / 51⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494], (10327 : ℚ) / 36, ⟨573, 18, (13 : ℚ) / 18⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (3 : ℚ) / 494], (9523 : ℚ) / 33, ⟨577, 18, (5 : ℚ) / 33⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827, (7 : ℚ) / 485], (69119 : ℚ) / 242, ⟨571, 18, (28 : ℚ) / 121⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 601, (3 : ℚ) / 373, (4 : ℚ) / 373], (40723 : ℚ) / 140, ⟨581, 18, (53 : ℚ) / 70⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (8 : ℚ) / 1489, (7 : ℚ) / 977, (3 : ℚ) / 314], (94839 : ℚ) / 328, ⟨578, 18, (47 : ℚ) / 164⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381], (9183 : ℚ) / 32, ⟨573, 18, (15 : ℚ) / 16⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827], (45943 : ℚ) / 170, ⟨540, 18, (43 : ℚ) / 85⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 609, (8 : ℚ) / 1827], (24055 : ℚ) / 88, ⟨546, 18, (31 : ℚ) / 44⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (2 : ℚ) / 601, (8 : ℚ) / 769], (11874 : ℚ) / 43, ⟨552, 18, (12 : ℚ) / 43⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (111556 : ℚ) / 50339025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1805, (8 : ℚ) / 1359, (32 : ℚ) / 4077], (15703 : ℚ) / 57, ⟨550, 18, (56 : ℚ) / 57⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 267, (4 : ℚ) / 801, (11 : ℚ) / 1652], (33935 : ℚ) / 124, ⟨547, 18, (21 : ℚ) / 62⟩⟩
]

theorem prevCells_14_G_baseLcm_i2_s3_ok_p1 :
    (prevCells_14_G_baseLcm_i2_s3.take 22).all (checkCellRow 14 ((37543 : ℚ) / 114)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i2_s3_ok_p2 :
    (prevCells_14_G_baseLcm_i2_s3.drop 22).all (checkCellRow 14 ((37543 : ℚ) / 114)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i2_s3_ok :
    prevCells_14_G_baseLcm_i2_s3.all (checkCellRow 14 ((37543 : ℚ) / 114)) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i2_s3 (checkCellRow 14 ((37543 : ℚ) / 114)) prevCells_14_G_baseLcm_i2_s3_ok_p1 prevCells_14_G_baseLcm_i2_s3_ok_p2

def lam_14_G_baseLcm_i2_s3 : List (ℕ × ℚ) := [(3, (245598254203648701947981 : ℚ)), (4, (84365812512703752577551 : ℚ)), (5, (13105900364793374151114 : ℚ)), (6, (2912454825605541204870 : ℚ)), (7, (770201086124826899498 : ℚ)), (8, (102890900586168622882 : ℚ)), (9, (9383602148717994388 : ℚ))]

theorem lam_14_G_baseLcm_i2_s3_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i2_s3.take 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i2_s3_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i2_s3.take 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i2_s3_ok_p1 :
    (prevCells_14_G_baseLcm_i2_s3.take 22).all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i2_s3.take 22) (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) lam_14_G_baseLcm_i2_s3_ok_p1_p1 lam_14_G_baseLcm_i2_s3_ok_p1_p2

theorem lam_14_G_baseLcm_i2_s3_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i2_s3.drop 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i2_s3_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i2_s3.drop 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i2_s3_ok_p2 :
    (prevCells_14_G_baseLcm_i2_s3.drop 22).all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i2_s3.drop 22) (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) lam_14_G_baseLcm_i2_s3_ok_p2_p1 lam_14_G_baseLcm_i2_s3_ok_p2_p2

theorem lam_14_G_baseLcm_i2_s3_ok :
    prevCells_14_G_baseLcm_i2_s3.all (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i2_s3 (checkCellLambdaRow lam_14_G_baseLcm_i2_s3) lam_14_G_baseLcm_i2_s3_ok_p1 lam_14_G_baseLcm_i2_s3_ok_p2

def dmaxW_14_G_baseLcm_i2_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 268, 6, (68644 : ℚ) / 27405225, (1 : ℚ), ⟨634, 18, (3 : ℚ) / 43⟩⟩,
  ⟨2, 12, 268, 2, (68644 : ℚ) / 27405225, (1 : ℚ), ⟨597, 18, (17 : ℚ) / 22⟩⟩
]

theorem dmaxW_14_G_baseLcm_i2_s3_ok :
    dmaxW_14_G_baseLcm_i2_s3.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i2_s3) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i2_s3 : ℚ := (37543 : ℚ) / 114

def pdW_14_G_baseLcm_i2_s3 : List PddWitness := [
  ⟨2, 9, 268, (3 : ℚ), ⟨635, 18, (41 : ℚ) / 69⟩, 330, 1, 67, 100⟩,
  ⟨2, 10, 268, (3 : ℚ), ⟨628, 18, (85 : ℚ) / 94⟩, 330, 1, 67, 100⟩,
  ⟨9, 3, 143, (6710 : ℚ), ⟨644, 18, (104 : ℚ) / 123⟩, 330, 1, 67, 100⟩,
  ⟨9, 4, 143, (24499 : ℚ), ⟨640, 18, (3 : ℚ) / 13⟩, 330, 1, 67, 100⟩,
  ⟨9, 5, 143, (54696 : ℚ), ⟨635, 18, (68 : ℚ) / 109⟩, 330, 1, 67, 100⟩,
  ⟨11, 2, 33, (1693 : ℚ), ⟨649, 18, (48 : ℚ) / 73⟩, 330, 1, 67, 100⟩,
  ⟨11, 3, 33, (19711 : ℚ), ⟨644, 18, (31 : ℚ) / 37⟩, 330, 1, 67, 100⟩,
  ⟨12, 2, 3, (550 : ℚ), ⟨650, 18, (2 : ℚ) / 13⟩, 330, 1, 67, 100⟩
]

theorem pdW_14_G_baseLcm_i2_s3_ok :
    pdW_14_G_baseLcm_i2_s3.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i2_s3 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i2_s3 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_G_baseLcm_i3 : List CellRow := [
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (2010724 : ℚ) / 14175225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185, (31 : ℚ) / 449], (28383 : ℚ) / 88, ⟨645, 18, (3 : ℚ) / 44⟩⟩,
  ⟨4, 9, 225, (3528000 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (4 : ℚ) / 185], (20796 : ℚ) / 65, ⟨639, 18, (57 : ℚ) / 65⟩⟩,
  ⟨4, 9, 381, (5974080 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (11 : ℚ) / 207], (39349 : ℚ) / 124, ⟨634, 18, (41 : ℚ) / 62⟩⟩,
  ⟨4, 9, 315, (4939200 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242, (22 : ℚ) / 357], (21003 : ℚ) / 68, ⟨617, 18, (25 : ℚ) / 34⟩⟩,
  ⟨4, 9, 366, (5738880 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361, (22 : ℚ) / 357], (46464 : ℚ) / 151, ⟨615, 18, (63 : ℚ) / 151⟩⟩,
  ⟨4, 9, 405, (6350400 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (22 : ℚ) / 357], (47825 : ℚ) / 156, ⟨613, 18, (11 : ℚ) / 78⟩⟩,
  ⟨4, 9, 456, (7150080 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (22 : ℚ) / 357], (23524 : ℚ) / 77, ⟨611, 18, (1 : ℚ) / 77⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633, (22 : ℚ) / 357], (28571 : ℚ) / 94, ⟨607, 18, (42 : ℚ) / 47⟩⟩,
  ⟨4, 9, 546, (8561280 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185, (22 : ℚ) / 357], (16622 : ℚ) / 55, ⟨604, 18, (24 : ℚ) / 55⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 23207, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578, (4 : ℚ) / 185, (22 : ℚ) / 357], (41353 : ℚ) / 138, ⟨599, 18, (22 : ℚ) / 69⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (59135 : ℚ) / 192, ⟨615, 18, (95 : ℚ) / 96⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (33297 : ℚ) / 107, ⟨622, 18, (40 : ℚ) / 107⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242], (10767 : ℚ) / 35, ⟨615, 18, (9 : ℚ) / 35⟩⟩,
  ⟨5, 8, 5137, (10068520 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361], (25858 : ℚ) / 83, ⟨623, 18, (7 : ℚ) / 83⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (23909 : ℚ) / 77, ⟨621, 18, (1 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (35799 : ℚ) / 116, ⟨617, 18, (13 : ℚ) / 58⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633], (41681 : ℚ) / 136, ⟨612, 18, (65 : ℚ) / 68⟩⟩,
  ⟨5, 8, 6435, (12612600 : ℚ) / 1451, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185], (23167 : ℚ) / 76, ⟨609, 18, (25 : ℚ) / 38⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 1451, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578, (4 : ℚ) / 185], (6968 : ℚ) / 23, ⟨605, 18, (21 : ℚ) / 23⟩⟩,
  ⟨6, 7, 16952, (1329036800 : ℚ) / 29031, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (199977 : ℚ) / 658, ⟨607, 18, (274 : ℚ) / 329⟩⟩,
  ⟨6, 7, 21609, (564715200 : ℚ) / 9677, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (73959 : ℚ) / 242, ⟨611, 18, (28 : ℚ) / 121⟩⟩,
  ⟨6, 7, 56178, (1468118400 : ℚ) / 9677, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 633], (9187 : ℚ) / 30, ⟨612, 18, (7 : ℚ) / 15⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 29031, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (4 : ℚ) / 265, (16 : ℚ) / 795], (39779 : ℚ) / 130, ⟨611, 18, (64 : ℚ) / 65⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 29031, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (18553 : ℚ) / 61, ⟨608, 18, (18 : ℚ) / 61⟩⟩,
  ⟨6, 7, 77105, (6045032000 : ℚ) / 29031, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1279, (7 : ℚ) / 746, (10 : ℚ) / 799, (40 : ℚ) / 2397], (33277 : ℚ) / 110, ⟨605, 18, (2 : ℚ) / 55⟩⟩,
  ⟨6, 7, 80877, (2113585600 : ℚ) / 9677, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003], (12924 : ℚ) / 43, ⟨601, 18, (5 : ℚ) / 43⟩⟩,
  ⟨6, 7, 98865, (2583672000 : ℚ) / 9677, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578], (26903 : ℚ) / 90, ⟨597, 18, (38 : ℚ) / 45⟩⟩,
  ⟨7, 6, 166825, (13079080000 : ℚ) / 14521, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (6161 : ℚ) / 21, ⟨586, 18, (16 : ℚ) / 21⟩⟩,
  ⟨7, 6, 517270, (3119536000 : ℚ) / 1117, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (12956 : ℚ) / 43, ⟨602, 18, (26 : ℚ) / 43⟩⟩,
  ⟨7, 6, 660861, (51811502400 : ℚ) / 14521, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (10 : ℚ) / 509], (8020 : ℚ) / 27, ⟨594, 18, (2 : ℚ) / 27⟩⟩,
  ⟨7, 6, 841901, (66005038400 : ℚ) / 14521, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 363, (16 : ℚ) / 1089], (12457 : ℚ) / 42, ⟨593, 18, (4 : ℚ) / 21⟩⟩,
  ⟨7, 6, 1180090, (92519056000 : ℚ) / 14521, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (17821 : ℚ) / 60, ⟨594, 18, (1 : ℚ) / 30⟩⟩,
  ⟨7, 6, 1197248, (7220326400 : ℚ) / 1117, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661], (41297 : ℚ) / 140, ⟨589, 18, (67 : ℚ) / 70⟩⟩,
  ⟨7, 6, 1285245, (7751016000 : ℚ) / 1117, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219], (11411 : ℚ) / 39, ⟨585, 18, (7 : ℚ) / 39⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (19186 : ℚ) / 67, ⟨572, 18, (48 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (27655 : ℚ) / 96, ⟨576, 18, (7 : ℚ) / 48⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (20243 : ℚ) / 71, ⟨570, 18, (16 : ℚ) / 71⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (13939 : ℚ) / 48, ⟨580, 18, (19 : ℚ) / 24⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (32577 : ℚ) / 113, ⟨576, 18, (66 : ℚ) / 113⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (5 : ℚ) / 1364, (5 : ℚ) / 1023, (9 : ℚ) / 1381, (12 : ℚ) / 1381], (9183 : ℚ) / 32, ⟨573, 18, (15 : ℚ) / 16⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923], (1079 : ℚ) / 4, ⟨539, 18, (1 : ℚ) / 2⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923], (45293 : ℚ) / 166, ⟨545, 18, (58 : ℚ) / 83⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (8 : ℚ) / 769], (28117 : ℚ) / 102, ⟨551, 18, (16 : ℚ) / 51⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 868, (5 : ℚ) / 651], (11811 : ℚ) / 43, ⟨549, 18, (15 : ℚ) / 43⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 267, (4 : ℚ) / 801, (11 : ℚ) / 1652], (33935 : ℚ) / 124, ⟨547, 18, (21 : ℚ) / 62⟩⟩
]

theorem cells_14_G_baseLcm_i3_ok_p1 :
    (cells_14_G_baseLcm_i3.take 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i3_ok_p2 :
    (cells_14_G_baseLcm_i3.drop 22).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i3_ok :
    cells_14_G_baseLcm_i3.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 22 cells_14_G_baseLcm_i3 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i3_ok_p1 cells_14_G_baseLcm_i3_ok_p2

def prevCells_14_G_baseLcm_i3_s2 : List CellRow := [
  ⟨3, 10, 45, (705600 : ℚ) / 46397, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (8 : ℚ) / 2001, (7 : ℚ) / 1313, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (26 : ℚ) / 1065, (11 : ℚ) / 163], (29431 : ℚ) / 88, ⟨668, 18, (39 : ℚ) / 44⟩⟩,
  ⟨4, 9, 225, (3528000 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (8 : ℚ) / 2001, (7 : ℚ) / 1313, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (26 : ℚ) / 1065], (151913 : ℚ) / 458, ⟨663, 18, (86 : ℚ) / 229⟩⟩,
  ⟨4, 9, 381, (5974080 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (16 : ℚ) / 225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (8 : ℚ) / 2001, (7 : ℚ) / 1313, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1119], (38775 : ℚ) / 116, ⟨668, 18, (31 : ℚ) / 58⟩⟩,
  ⟨4, 9, 315, (4939200 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 1029, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (9 : ℚ) / 286, (11 : ℚ) / 163], (27727 : ℚ) / 88, ⟨630, 18, (7 : ℚ) / 44⟩⟩,
  ⟨4, 9, 366, (5738880 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1413, (28 : ℚ) / 4239, (57 : ℚ) / 6472, (20 : ℚ) / 1099, (26 : ℚ) / 1065, (11 : ℚ) / 163], (29230 : ℚ) / 93, ⟨628, 18, (56 : ℚ) / 93⟩⟩,
  ⟨4, 9, 405, (6350400 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 972, (5 : ℚ) / 729, (7 : ℚ) / 615, (9 : ℚ) / 593, (26 : ℚ) / 1065, (11 : ℚ) / 163], (7535 : ℚ) / 24, ⟨627, 18, (11 : ℚ) / 12⟩⟩,
  ⟨4, 9, 456, (7150080 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506, (1 : ℚ) / 126, (2 : ℚ) / 189, (8 : ℚ) / 567, (26 : ℚ) / 1065, (11 : ℚ) / 163], (19769 : ℚ) / 63, ⟨627, 18, (37 : ℚ) / 63⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1177, (10 : ℚ) / 1261, (7 : ℚ) / 662, (11 : ℚ) / 780, (26 : ℚ) / 1065, (11 : ℚ) / 163], (27035 : ℚ) / 86, ⟨628, 18, (31 : ℚ) / 43⟩⟩,
  ⟨4, 9, 546, (8561280 : ℚ) / 23207, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (13 : ℚ) / 1285, (15 : ℚ) / 1112, (26 : ℚ) / 1065, (11 : ℚ) / 163], (15952 : ℚ) / 51, ⟨625, 18, (29 : ℚ) / 51⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 23207, [(4 : ℚ) / 7225, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (29 : ℚ) / 3030, (58 : ℚ) / 4545, (26 : ℚ) / 1065, (11 : ℚ) / 163], (52011 : ℚ) / 170, ⟨611, 18, (76 : ℚ) / 85⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (8 : ℚ) / 2001, (7 : ℚ) / 1313, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633], (22121 : ℚ) / 69, ⟨641, 18, (13 : ℚ) / 69⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (8 : ℚ) / 2001, (7 : ℚ) / 1313, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633], (71233 : ℚ) / 220, ⟨647, 18, (63 : ℚ) / 110⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 1029, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389, (9 : ℚ) / 286], (6604 : ℚ) / 21, ⟨628, 18, (20 : ℚ) / 21⟩⟩,
  ⟨5, 8, 5137, (10068520 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1413, (28 : ℚ) / 4239, (57 : ℚ) / 6472, (20 : ℚ) / 1099, (26 : ℚ) / 1065], (19445 : ℚ) / 61, ⟨637, 18, (33 : ℚ) / 61⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 972, (5 : ℚ) / 729, (7 : ℚ) / 615, (9 : ℚ) / 593, (26 : ℚ) / 1065], (31853 : ℚ) / 100, ⟨637, 18, (3 : ℚ) / 50⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506, (1 : ℚ) / 126, (2 : ℚ) / 189, (8 : ℚ) / 567, (26 : ℚ) / 1065], (36199 : ℚ) / 114, ⟨635, 18, (4 : ℚ) / 57⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1177, (10 : ℚ) / 1261, (7 : ℚ) / 662, (11 : ℚ) / 780, (26 : ℚ) / 1065], (28895 : ℚ) / 91, ⟨635, 18, (5 : ℚ) / 91⟩⟩,
  ⟨5, 8, 6435, (12612600 : ℚ) / 1451, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (13 : ℚ) / 1285, (15 : ℚ) / 1112, (26 : ℚ) / 1065], (20542 : ℚ) / 65, ⟨632, 18, (4 : ℚ) / 65⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 1451, [(4 : ℚ) / 7225, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025, (6421156 : ℚ) / 95942025], [(1 : ℚ) / 1807, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (29 : ℚ) / 3030, (58 : ℚ) / 4545, (26 : ℚ) / 1065], (7747 : ℚ) / 25, ⟨619, 18, (19 : ℚ) / 25⟩⟩,
  ⟨6, 7, 16952, (1329036800 : ℚ) / 29031, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 1029, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389], (35913 : ℚ) / 116, ⟨619, 18, (11 : ℚ) / 58⟩⟩,
  ⟨6, 7, 21609, (564715200 : ℚ) / 9677, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 1029, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389], (60391 : ℚ) / 194, ⟨622, 18, (57 : ℚ) / 97⟩⟩,
  ⟨6, 7, 56178, (1468118400 : ℚ) / 9677, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1413, (28 : ℚ) / 4239, (57 : ℚ) / 6472, (20 : ℚ) / 1099], (91169 : ℚ) / 290, ⟨628, 18, (109 : ℚ) / 145⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 29031, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 972, (5 : ℚ) / 729, (7 : ℚ) / 615, (9 : ℚ) / 593], (49171 : ℚ) / 156, ⟨630, 18, (31 : ℚ) / 78⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 29031, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506, (1 : ℚ) / 126, (2 : ℚ) / 189, (8 : ℚ) / 567], (15396 : ℚ) / 49, ⟨628, 18, (20 : ℚ) / 49⟩⟩,
  ⟨6, 7, 77105, (6045032000 : ℚ) / 29031, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1177, (10 : ℚ) / 1261, (7 : ℚ) / 662, (11 : ℚ) / 780], (4089 : ℚ) / 13, ⟨629, 18, (1 : ℚ) / 13⟩⟩,
  ⟨6, 7, 80877, (2113585600 : ℚ) / 9677, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (13 : ℚ) / 1285, (15 : ℚ) / 1112], (31261 : ℚ) / 100, ⟨625, 18, (11 : ℚ) / 50⟩⟩,
  ⟨6, 7, 98865, (2583672000 : ℚ) / 9677, [(4 : ℚ) / 7225, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225, (1359556 : ℚ) / 31979025], [(1 : ℚ) / 1807, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (29 : ℚ) / 3030, (58 : ℚ) / 4545], (7054 : ℚ) / 23, ⟨613, 18, (9 : ℚ) / 23⟩⟩,
  ⟨7, 6, 166825, (13079080000 : ℚ) / 14521, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1413, (28 : ℚ) / 4239, (57 : ℚ) / 6472], (60955 : ℚ) / 204, ⟨597, 18, (61 : ℚ) / 102⟩⟩,
  ⟨7, 6, 517270, (3119536000 : ℚ) / 1117, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 1413, (28 : ℚ) / 4239, (57 : ℚ) / 6472], (36193 : ℚ) / 118, ⟨613, 18, (26 : ℚ) / 59⟩⟩,
  ⟨7, 6, 660861, (51811502400 : ℚ) / 14521, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 972, (5 : ℚ) / 729, (10 : ℚ) / 513], (14815 : ℚ) / 49, ⟨604, 18, (34 : ℚ) / 49⟩⟩,
  ⟨7, 6, 841901, (66005038400 : ℚ) / 14521, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506, (7 : ℚ) / 639, (9 : ℚ) / 616], (25652 : ℚ) / 85, ⟨603, 18, (49 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1180090, (92519056000 : ℚ) / 14521, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (7 : ℚ) / 914, (9 : ℚ) / 881, (12 : ℚ) / 881], (47321 : ℚ) / 156, ⟨606, 18, (53 : ℚ) / 78⟩⟩,
  ⟨7, 6, 1197248, (7220326400 : ℚ) / 1117, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (5 : ℚ) / 951, (8 : ℚ) / 1141, (23 : ℚ) / 2460, (23 : ℚ) / 1845], (38443 : ℚ) / 128, ⟨600, 18, (43 : ℚ) / 64⟩⟩,
  ⟨7, 6, 1285245, (7751016000 : ℚ) / 1117, [(4 : ℚ) / 7225, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (315844 : ℚ) / 8910225], [(1 : ℚ) / 1807, (3 : ℚ) / 884, (5 : ℚ) / 1029, (3 : ℚ) / 463, (4 : ℚ) / 463, (16 : ℚ) / 1389], (17579 : ℚ) / 60, ⟨585, 18, (29 : ℚ) / 30⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 972, (5 : ℚ) / 729], (48991 : ℚ) / 168, ⟨583, 18, (19 : ℚ) / 84⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 972, (5 : ℚ) / 729], (17893 : ℚ) / 61, ⟨586, 18, (40 : ℚ) / 61⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506, (7 : ℚ) / 485], (29603 : ℚ) / 102, ⟨580, 18, (23 : ℚ) / 51⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (5 : ℚ) / 573, (14 : ℚ) / 1203], (24911 : ℚ) / 84, ⟨593, 18, (5 : ℚ) / 42⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (6 : ℚ) / 1075, (3 : ℚ) / 403, (4 : ℚ) / 403], (15257 : ℚ) / 52, ⟨586, 18, (21 : ℚ) / 26⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 884, (7 : ℚ) / 1413, (28 : ℚ) / 4239, (57 : ℚ) / 6472], (29297 : ℚ) / 102, ⟨574, 18, (23 : ℚ) / 51⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506], (14018 : ℚ) / 51, ⟨549, 18, (37 : ℚ) / 51⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 506], (14732 : ℚ) / 53, ⟨555, 18, (49 : ℚ) / 53⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 1703025, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (2 : ℚ) / 773, (3 : ℚ) / 250], (23403 : ℚ) / 83, ⟨563, 18, (77 : ℚ) / 83⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (676 : ℚ) / 497025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (1 : ℚ) / 1240, (11 : ℚ) / 1759, (29 : ℚ) / 3478], (16223 : ℚ) / 58, ⟨559, 18, (12 : ℚ) / 29⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (6724 : ℚ) / 1703025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(1 : ℚ) / 1807, (3 : ℚ) / 884, (5 : ℚ) / 972, (5 : ℚ) / 729], (44653 : ℚ) / 163, ⟨547, 18, (145 : ℚ) / 163⟩⟩
]

theorem prevCells_14_G_baseLcm_i3_s2_ok_p1 :
    (prevCells_14_G_baseLcm_i3_s2.take 22).all (checkCellRow 14 ((29431 : ℚ) / 88)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i3_s2_ok_p2 :
    (prevCells_14_G_baseLcm_i3_s2.drop 22).all (checkCellRow 14 ((29431 : ℚ) / 88)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i3_s2_ok :
    prevCells_14_G_baseLcm_i3_s2.all (checkCellRow 14 ((29431 : ℚ) / 88)) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i3_s2 (checkCellRow 14 ((29431 : ℚ) / 88)) prevCells_14_G_baseLcm_i3_s2_ok_p1 prevCells_14_G_baseLcm_i3_s2_ok_p2

def lam_14_G_baseLcm_i3_s2 : List (ℕ × ℚ) := [(3, (1303149361051254341905984 : ℚ)), (4, (635646392369979883388869 : ℚ)), (5, (71135787888878287457281 : ℚ)), (6, (10433739609194830538956 : ℚ)), (7, (1554389262017544683458 : ℚ)), (8, (231650646091840004696 : ℚ)), (9, (21563673265061221667 : ℚ))]

theorem lam_14_G_baseLcm_i3_s2_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i3_s2.take 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i3_s2_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i3_s2.take 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i3_s2_ok_p1 :
    (prevCells_14_G_baseLcm_i3_s2.take 22).all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i3_s2.take 22) (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) lam_14_G_baseLcm_i3_s2_ok_p1_p1 lam_14_G_baseLcm_i3_s2_ok_p1_p2

theorem lam_14_G_baseLcm_i3_s2_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i3_s2.drop 22).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i3_s2_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i3_s2.drop 22).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i3_s2_ok_p2 :
    (prevCells_14_G_baseLcm_i3_s2.drop 22).all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i3_s2.drop 22) (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) lam_14_G_baseLcm_i3_s2_ok_p2_p1 lam_14_G_baseLcm_i3_s2_ok_p2_p2

theorem lam_14_G_baseLcm_i3_s2_ok :
    prevCells_14_G_baseLcm_i3_s2.all (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) = true :=
  StagedCells.list_all_of_split 22 prevCells_14_G_baseLcm_i3_s2 (checkCellLambdaRow lam_14_G_baseLcm_i3_s2) lam_14_G_baseLcm_i3_s2_ok_p1 lam_14_G_baseLcm_i3_s2_ok_p2

def dmaxW_14_G_baseLcm_i3_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 12, 268, 2, (68644 : ℚ) / 27405225, (1 : ℚ), ⟨621, 18, (3 : ℚ) / 22⟩⟩,
  ⟨3, 11, 304, 6, (7396 : ℚ) / 1334025, (1 : ℚ), ⟨604, 18, (32 : ℚ) / 83⟩⟩
]

theorem dmaxW_14_G_baseLcm_i3_s2_ok :
    dmaxW_14_G_baseLcm_i3_s2.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i3_s2) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i3_s2 : ℚ := (29431 : ℚ) / 88

def pdW_14_G_baseLcm_i3_s2 : List PddWitness := [
  ⟨2, 9, 268, (4 : ℚ), ⟨664, 18, (13 : ℚ) / 95⟩, 335, 1, 55, 100⟩,
  ⟨2, 10, 268, (4 : ℚ), ⟨658, 18, (1 : ℚ) / 45⟩, 335, 1, 55, 100⟩,
  ⟨2, 11, 268, (4 : ℚ), ⟨648, 18, (43 : ℚ) / 84⟩, 335, 1, 55, 100⟩,
  ⟨3, 8, 304, (9 : ℚ), ⟨644, 18, (38 : ℚ) / 71⟩, 335, 1, 55, 100⟩,
  ⟨3, 9, 304, (10 : ℚ), ⟨637, 18, (13 : ℚ) / 57⟩, 335, 1, 55, 100⟩,
  ⟨3, 10, 304, (11 : ℚ), ⟨630, 18, (2 : ℚ) / 67⟩, 335, 1, 55, 100⟩,
  ⟨7, 4, 229, (512 : ℚ), ⟨650, 18, (109 : ℚ) / 115⟩, 335, 1, 55, 100⟩,
  ⟨7, 5, 229, (1507 : ℚ), ⟨645, 18, (50 : ℚ) / 53⟩, 335, 1, 55, 100⟩,
  ⟨7, 6, 229, (3239 : ℚ), ⟨641, 18, (15 : ℚ) / 53⟩, 335, 1, 55, 100⟩,
  ⟨7, 7, 229, (5679 : ℚ), ⟨636, 18, (129 : ℚ) / 194⟩, 335, 1, 55, 100⟩,
  ⟨8, 4, 184, (1939 : ℚ), ⟨650, 18, (37 : ℚ) / 63⟩, 335, 1, 55, 100⟩,
  ⟨8, 5, 184, (5934 : ℚ), ⟨645, 18, (83 : ℚ) / 94⟩, 335, 1, 55, 100⟩,
  ⟨8, 6, 184, (12810 : ℚ), ⟨641, 18, (5 : ℚ) / 19⟩, 335, 1, 55, 100⟩,
  ⟨9, 3, 133, (1094 : ℚ), ⟨656, 18, (2 : ℚ) / 39⟩, 335, 1, 55, 100⟩,
  ⟨9, 4, 133, (5902 : ℚ), ⟨650, 18, (38 : ℚ) / 75⟩, 335, 1, 55, 100⟩,
  ⟨9, 5, 133, (18218 : ℚ), ⟨645, 18, (46 : ℚ) / 53⟩, 335, 1, 55, 100⟩,
  ⟨10, 3, 79, (2212 : ℚ), ⟨655, 18, (37 : ℚ) / 69⟩, 335, 1, 55, 100⟩,
  ⟨10, 4, 79, (12967 : ℚ), ⟨650, 18, (31 : ℚ) / 64⟩, 335, 1, 55, 100⟩,
  ⟨11, 3, 10, (4583 : ℚ), ⟨655, 18, (30 : ℚ) / 103⟩, 335, 1, 55, 100⟩
]

theorem pdW_14_G_baseLcm_i3_s2_ok_p1 :
    (pdW_14_G_baseLcm_i3_s2.take 9).all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i3_s2 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i3_s2 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

theorem pdW_14_G_baseLcm_i3_s2_ok_p2 :
    (pdW_14_G_baseLcm_i3_s2.drop 9).all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i3_s2 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i3_s2 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

theorem pdW_14_G_baseLcm_i3_s2_ok :
    pdW_14_G_baseLcm_i3_s2.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i3_s2 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i3_s2 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true :=
  StagedCells.list_all_of_split 9 pdW_14_G_baseLcm_i3_s2 (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i3_s2 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i3_s2 NQ_14_G_baseLcm_p_gt_15 facsBase_14) pdW_14_G_baseLcm_i3_s2_ok_p1 pdW_14_G_baseLcm_i3_s2_ok_p2

def tables_14_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (31 : ℚ) / 16, cells_14_G_baseLcm_i0⟩,
  ⟨(31 : ℚ) / 16, (21 : ℚ) / 8, cells_14_G_baseLcm_i1⟩,
  ⟨(21 : ℚ) / 8, (63 : ℚ) / 16, cells_14_G_baseLcm_i2⟩,
  ⟨(63 : ℚ) / 16, (7 : ℚ), cells_14_G_baseLcm_i3⟩
]

theorem tables_14_G_baseLcm_cover :
    checkWCover 14 (tables_14_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_G_baseLcm_all_ok :
    ∀ t ∈ tables_14_G_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  intro t ht
  simp only [tables_14_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cells_14_G_baseLcm_i0_ok
  · exact cells_14_G_baseLcm_i1_ok
  · exact cells_14_G_baseLcm_i2_ok
  · exact cells_14_G_baseLcm_i3_ok

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_15`
    (`D = 360360`, `B_scen = 326.4737`, `B_target = 326.4737`,
    `64` primes in `[17..389]`). -/
    theorem lonelyRunnerPosInt_W_14_G_baseLcm_p_gt_15 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14_clean)
(hD : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_14_G_baseLcm_p_gt_15.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_14_G_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_14 : ℝ) →
          (∀ q ∈ primes_14_G_baseLcm_p_gt_15.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_14_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_14 tables_14_G_baseLcm
        StagedCellsLow.strictDmaxBScen_14 B_target_14_G_baseLcm B_scen_14_G_baseLcm 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15
        327 4 13 100 modulus_14_G_baseLcm_p_gt_15 primes_14_G_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/B211`
    (`D = 360360`, `B_scen = 326.4737`, `B_target = 326.4737`,
    `54` primes in `[211..569]`). -/
    theorem lonelyRunnerPosInt_W_14_G_baseLcm_B211 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14_clean)
(hD : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 360360 ∣ speedProd v)
        (hq : ∀ v : Fin 14 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_14_G_baseLcm_B211.toFinset, q ∣ speedProd v)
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
        (hcell₂ : ∀ t ∈ tables_14_G_baseLcm, ∀ v : Fin 14 → ℕ, ∀ k₀ : Fin 14, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxBScen_14 : ℝ) →
          (∀ q ∈ primes_14_G_baseLcm_B211.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_14_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) StagedCellsLow.strictDmaxCells_14 tables_14_G_baseLcm
        StagedCellsLow.strictDmaxBScen_14 B_target_14_G_baseLcm B_scen_14_G_baseLcm 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211
        327 1 52 100 modulus_14_G_baseLcm_B211 primes_14_G_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_G_baseLcm

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n11`) -/

section OrbitAudits

theorem capAudit_11_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 4 = some 0 := by
  decide +kernel

theorem capAudit_11_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 7 = some 600 := by
  decide +kernel

theorem capAudit_11_r2_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 5 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 7 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 6 = some 15 := by
  decide +kernel

theorem capAudit_11_r2_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 8 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 9 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 10 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 11 = some 0 := by
  decide +kernel

theorem capAudit_11_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 7 = some 97 := by
  decide +kernel

theorem capAudit_11_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 8 = some 105 := by
  decide +kernel

theorem capAudit_11_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 9 = some 127 := by
  decide +kernel

theorem capAudit_11_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 10 = some 135 := by
  decide +kernel

theorem capAudit_11_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 11 = some 157 := by
  decide +kernel

theorem capAudit_11_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 8 = some 1029 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 11`: `0`. -/
end OrbitAudits

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n12`) -/

section OrbitAudits

theorem capAudit_12_r2_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 4 = some 0 := by
  decide +kernel

theorem capAudit_12_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 4 = some 0 := by
  decide +kernel

theorem capAudit_12_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 4 7 = some 470 := by
  decide +kernel

theorem capAudit_12_r2_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 5 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 6 = some 0 := by
  decide +kernel

theorem capAudit_12_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 5 7 = some 2399 := by
  decide +kernel

theorem capAudit_12_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 4 8 = some 525 := by
  decide +kernel

theorem capAudit_12_r2_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 7 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 8 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 9 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 10 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 11 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 2 12 = some 0 := by
  decide +kernel

theorem capAudit_12_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 7 = some 60 := by
  decide +kernel

theorem capAudit_12_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 8 = some 63 := by
  decide +kernel

theorem capAudit_12_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 9 = some 75 := by
  decide +kernel

theorem capAudit_12_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 10 = some 81 := by
  decide +kernel

theorem capAudit_12_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 11 = some 93 := by
  decide +kernel

theorem capAudit_12_r3_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 12 = some 99 := by
  decide +kernel

theorem capAudit_12_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 4 9 = some 620 := by
  decide +kernel

theorem capAudit_12_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 5 6 = some 1785 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 12`: `0`. -/
end OrbitAudits

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n13`) -/

section OrbitAudits

theorem capAudit_13_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 4 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 6 = some 0 := by
  decide +kernel

theorem capAudit_13_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 5 = some 55 := by
  decide +kernel

theorem capAudit_13_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 7 = some 308 := by
  decide +kernel

theorem capAudit_13_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 8 = some 441 := by
  decide +kernel

theorem capAudit_13_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 7 = some 57 := by
  decide +kernel

theorem capAudit_13_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 5 7 = some 2208 := by
  decide +kernel

theorem capAudit_13_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 8 = some 63 := by
  decide +kernel

theorem capAudit_13_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 9 = some 60 := by
  decide +kernel

theorem capAudit_13_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 10 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 11 = some 63 := by
  decide +kernel

theorem capAudit_13_r3_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 12 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 13 = some 0 := by
  decide +kernel

theorem capAudit_13_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 9 = some 516 := by
  decide +kernel

theorem capAudit_13_r4_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 10 = some 729 := by
  decide +kernel

theorem capAudit_13_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 5 6 = some 1345 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 13`: `0`. -/
end OrbitAudits

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n14`) -/

section OrbitAudits

theorem capAudit_14_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 4 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 5 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 5 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 8 = some 315 := by
  decide +kernel

theorem capAudit_14_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 7 = some 0 := by
  decide +kernel

theorem capAudit_14_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 5 7 = some 1491 := by
  decide +kernel

theorem capAudit_14_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 9 = some 366 := by
  decide +kernel

theorem capAudit_14_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 8 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 9 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 10 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 11 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 12 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 13 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a14 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 14 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 10 = some 405 := by
  decide +kernel

theorem capAudit_14_r4_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 11 = some 456 := by
  decide +kernel

theorem capAudit_14_r4_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 12 = some 495 := by
  decide +kernel

theorem capAudit_14_r4_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 13 = some 546 := by
  decide +kernel

theorem capAudit_14_r4_a14 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 14 = some 585 := by
  decide +kernel

theorem capAudit_14_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 5 6 = some 945 := by
  decide +kernel

theorem capAudit_14_r5_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 5 8 = some 2142 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 14`: `0`. -/
end OrbitAudits

end LonelyRunner.StagedCellsWLowG
