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
# W-Sliced Track G (Sound ∀ s < j, Sound `mOut > 0` `genumCaps*_clean`) Staged Cell Certificates & PDD-Sharp PD Verification (`k = 12..15`, `n = 11..14`)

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

/-! ### `n = 11` (`k = 12`) Track `G` / `baseLcm` (`D = 27720`, `B_scen = 174.2176`, `B_target = 174.2381`, `5` intervals) -/

section Track_11_G_baseLcm

def B_scen_11_G_baseLcm : ℚ := (29617 : ℚ) / 170
def B_target_11_G_baseLcm : ℚ := (1742381 : ℚ) / 10000
theorem B_scen_le_target_11_G_baseLcm : B_scen_11_G_baseLcm ≤ B_target_11_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_12` (`38` primes, `[13..199]`). -/
def primes_11_G_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 191, 199
]
def NQ_11_G_baseLcm_p_gt_12 : ℕ := 490654935885882044656699473531604601250212015526102231621727718515547551
def modulus_11_G_baseLcm_p_gt_12 : ℕ := 13600954822756650277883709406296079546655877070383553860554292357250978113720

theorem primes_11_G_baseLcm_p_gt_12_prod_eq : (primes_11_G_baseLcm_p_gt_12.prod : ℕ) = NQ_11_G_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_G_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 175 1 76 100 modulus_11_G_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_p_gt_12 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 175 1 76 100 modulus_11_G_baseLcm_p_gt_12
    primes_11_G_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B47` (`35` primes, `[47..239]`). -/
def primes_11_G_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 227, 239
]
def NQ_11_G_baseLcm_B47 : ℕ := 6824912013425436490481141790516550112799918866357338968906281085005100341
def modulus_11_G_baseLcm_B47 : ℕ := 189186561012153099516137250433118769126813750975425436218082111676341381452520

theorem primes_11_G_baseLcm_B47_prod_eq : (primes_11_G_baseLcm_B47.prod : ℕ) = NQ_11_G_baseLcm_B47 := by decide +kernel

theorem primes_11_G_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 175 1 76 100 modulus_11_G_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B47 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 175 1 76 100 modulus_11_G_baseLcm_B47
    primes_11_G_baseLcm_B47_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B137` (`31` primes, `[137..311]`). -/
def primes_11_G_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311
]
def NQ_11_G_baseLcm_B137 : ℕ := 1208632364081668349099685412199651621649793942584899816327427791155460537
def modulus_11_G_baseLcm_B137 : ℕ := 33503289132343846637043279626174342952132288088453422908596298370829366085640

theorem primes_11_G_baseLcm_B137_prod_eq : (primes_11_G_baseLcm_B137.prod : ℕ) = NQ_11_G_baseLcm_B137 := by decide +kernel

theorem primes_11_G_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 175 1 76 100 modulus_11_G_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B137 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 175 1 76 100 modulus_11_G_baseLcm_B137
    primes_11_G_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_G_baseLcm_i0 : List CellRow := [
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (7 : ℚ) / 272, (4 : ℚ) / 47, (16 : ℚ) / 141], (13907 : ℚ) / 80, ⟨347, 18, (27 : ℚ) / 40⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (7 : ℚ) / 132, (7 : ℚ) / 99], (20807 : ℚ) / 122, ⟨341, 18, (6 : ℚ) / 61⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (11 : ℚ) / 321, (17 : ℚ) / 372, (17 : ℚ) / 279], (7934 : ℚ) / 47, ⟨337, 18, (29 : ℚ) / 47⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874, (9 : ℚ) / 151], (8717 : ℚ) / 52, ⟨335, 18, (7 : ℚ) / 26⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 541, (32 : ℚ) / 1623, (26 : ℚ) / 989, (31 : ℚ) / 807, (9 : ℚ) / 151], (17185 : ℚ) / 104, ⟨330, 18, (25 : ℚ) / 52⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (31 : ℚ) / 807, (9 : ℚ) / 151], (16293 : ℚ) / 100, ⟨325, 18, (43 : ℚ) / 50⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (7 : ℚ) / 272], (11554 : ℚ) / 73, ⟨316, 18, (40 : ℚ) / 73⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (12 : ℚ) / 187], (27621 : ℚ) / 166, ⟨332, 18, (65 : ℚ) / 83⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (10 : ℚ) / 287, (21 : ℚ) / 452], (10201 : ℚ) / 61, ⟨334, 18, (28 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874], (8822 : ℚ) / 53, ⟨332, 18, (48 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 541, (32 : ℚ) / 1623, (26 : ℚ) / 989, (31 : ℚ) / 807], (14199 : ℚ) / 86, ⟨330, 18, (9 : ℚ) / 43⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (31 : ℚ) / 807], (17978 : ℚ) / 111, ⟨323, 18, (103 : ℚ) / 111⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467], (16350 : ℚ) / 101, ⟨323, 18, (77 : ℚ) / 101⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467], (6713 : ℚ) / 41, ⟨327, 18, (19 : ℚ) / 41⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (3 : ℚ) / 70], (15427 : ℚ) / 95, ⟨324, 18, (74 : ℚ) / 95⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (11 : ℚ) / 474, (13 : ℚ) / 420], (14753 : ℚ) / 90, ⟨327, 18, (38 : ℚ) / 45⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 541, (32 : ℚ) / 1623, (26 : ℚ) / 989], (6973 : ℚ) / 43, ⟨324, 18, (14 : ℚ) / 43⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272], (21627 : ℚ) / 136, ⟨318, 18, (3 : ℚ) / 68⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177], (5465 : ℚ) / 36, ⟨303, 18, (11 : ℚ) / 18⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177], (2203 : ℚ) / 14, ⟨314, 18, (5 : ℚ) / 7⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (11 : ℚ) / 387], (12432 : ℚ) / 79, ⟨314, 18, (58 : ℚ) / 79⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 466, (13 : ℚ) / 649], (10273 : ℚ) / 66, ⟨311, 18, (10 : ℚ) / 33⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467], (9039 : ℚ) / 58, ⟨311, 18, (20 : ℚ) / 29⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209], (6843 : ℚ) / 46, ⟨297, 18, (12 : ℚ) / 23⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209], (49247 : ℚ) / 328, ⟨300, 18, (47 : ℚ) / 164⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 279], (24779 : ℚ) / 162, ⟨305, 18, (74 : ℚ) / 81⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485], (15713 : ℚ) / 104, ⟨302, 18, (9 : ℚ) / 52⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 17/16]` (`B ≤ 173.8375`). -/
theorem cells_11_G_baseLcm_i0_ok :
            cells_11_G_baseLcm_i0.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i1 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2617, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (10 : ℚ) / 393, (14 : ℚ) / 167, (37 : ℚ) / 331], (29531 : ℚ) / 170, ⟨347, 18, (36 : ℚ) / 85⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (18 : ℚ) / 341, (24 : ℚ) / 341], (8369 : ℚ) / 49, ⟨341, 18, (29 : ℚ) / 49⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (20 : ℚ) / 587, (80 : ℚ) / 1761, (55 : ℚ) / 908], (19947 : ℚ) / 118, ⟨338, 18, (5 : ℚ) / 59⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201, (10 : ℚ) / 169], (16447 : ℚ) / 98, ⟨335, 18, (32 : ℚ) / 49⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732, (19 : ℚ) / 493, (10 : ℚ) / 169], (13402 : ℚ) / 81, ⟨330, 18, (74 : ℚ) / 81⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493, (10 : ℚ) / 169], (7507 : ℚ) / 46, ⟨326, 18, (9 : ℚ) / 23⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (10 : ℚ) / 393], (24731 : ℚ) / 156, ⟨317, 18, (5 : ℚ) / 78⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (19 : ℚ) / 297], (7997 : ℚ) / 48, ⟨333, 18, (5 : ℚ) / 24⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (6 : ℚ) / 173, (8 : ℚ) / 173], (20425 : ℚ) / 122, ⟨334, 18, (51 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201], (20659 : ℚ) / 124, ⟨333, 18, (13 : ℚ) / 62⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732, (19 : ℚ) / 493], (5289 : ℚ) / 32, ⟨330, 18, (9 : ℚ) / 16⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493], (16219 : ℚ) / 100, ⟨324, 18, (19 : ℚ) / 50⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (2107 : ℚ) / 13, ⟨324, 18, (2 : ℚ) / 13⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (20327 : ℚ) / 124, ⟨327, 18, (53 : ℚ) / 62⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (17 : ℚ) / 401], (4715 : ℚ) / 29, ⟨325, 18, (5 : ℚ) / 29⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (5 : ℚ) / 218, (10 : ℚ) / 327], (29539 : ℚ) / 180, ⟨328, 18, (19 : ℚ) / 90⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732], (2273 : ℚ) / 14, ⟨324, 18, (5 : ℚ) / 7⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393], (12582 : ℚ) / 79, ⟨318, 18, (42 : ℚ) / 79⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719], (18537 : ℚ) / 122, ⟨303, 18, (54 : ℚ) / 61⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719], (27719 : ℚ) / 176, ⟨314, 18, (87 : ℚ) / 88⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 285], (6772 : ℚ) / 43, ⟨314, 18, (42 : ℚ) / 43⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 539, (17 : ℚ) / 859], (5764 : ℚ) / 37, ⟨311, 18, (21 : ℚ) / 37⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59], (5929 : ℚ) / 38, ⟨312, 18, (1 : ℚ) / 19⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068], (19941 : ℚ) / 134, ⟨297, 18, (42 : ℚ) / 67⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068], (6909 : ℚ) / 46, ⟨300, 18, (9 : ℚ) / 23⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 396], (4744 : ℚ) / 31, ⟨306, 18, (2 : ℚ) / 31⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327], (6502 : ℚ) / 43, ⟨302, 18, (18 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[17/16, 9/8]` (`B ≤ 173.7118`). -/
theorem cells_11_G_baseLcm_i1_ok :
            cells_11_G_baseLcm_i1.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2771, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 133, (15 : ℚ) / 136], (31663 : ℚ) / 182, ⟨347, 18, (86 : ℚ) / 91⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (31 : ℚ) / 599, (57 : ℚ) / 826], (17477 : ℚ) / 102, ⟨342, 18, (35 : ℚ) / 51⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (12 : ℚ) / 359, (16 : ℚ) / 359, (23 : ℚ) / 387], (28493 : ℚ) / 168, ⟨339, 18, (17 : ℚ) / 84⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409, (15 : ℚ) / 259], (9935 : ℚ) / 59, ⟨336, 18, (46 : ℚ) / 59⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291, (15 : ℚ) / 259], (7137 : ℚ) / 43, ⟨331, 18, (41 : ℚ) / 43⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (15 : ℚ) / 259], (6060 : ℚ) / 37, ⟨327, 18, (21 : ℚ) / 37⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40], (27341 : ℚ) / 172, ⟨317, 18, (79 : ℚ) / 86⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[9/8, 5/4]` (`B ≤ 173.9725`). -/
theorem cells_11_G_baseLcm_i2_ok :
            cells_11_G_baseLcm_i2.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i3 : List CellRow := [
  ⟨2, 8, 15, (242000 : ℚ) / 8237, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (1151329 : ℚ) / 7717284, (1371241 : ℚ) / 4796100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257, (14 : ℚ) / 157, (19 : ℚ) / 139], (10921 : ℚ) / 63, ⟨346, 18, (44 : ℚ) / 63⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (15 : ℚ) / 311, (20 : ℚ) / 311], (5026 : ℚ) / 29, ⟨346, 18, (18 : ℚ) / 29⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (14 : ℚ) / 449, (19 : ℚ) / 457, (26 : ℚ) / 469], (5491 : ℚ) / 32, ⟨343, 18, (3 : ℚ) / 16⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (11 : ℚ) / 538, (22 : ℚ) / 807, (88 : ℚ) / 2421, (17 : ℚ) / 314], (21117 : ℚ) / 124, ⟨340, 18, (37 : ℚ) / 62⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 673, (12 : ℚ) / 673, (16 : ℚ) / 673, (15 : ℚ) / 428, (17 : ℚ) / 314], (12427 : ℚ) / 74, ⟨335, 18, (32 : ℚ) / 37⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956, (994009 : ℚ) / 10458756, (1151329 : ℚ) / 7717284], [(1 : ℚ) / 799, (7 : ℚ) / 829, (11 : ℚ) / 977, (6 : ℚ) / 383, (6 : ℚ) / 257, (15 : ℚ) / 428, (17 : ℚ) / 314], (19259 : ℚ) / 116, ⟨332, 18, (3 : ℚ) / 58⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (14161 : ℚ) / 675684, (674041 : ℚ) / 18404100, (208849 : ℚ) / 3481956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (7 : ℚ) / 702, (6 : ℚ) / 383, (6 : ℚ) / 257], (23437 : ℚ) / 146, ⟨321, 18, (4 : ℚ) / 73⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[5/4, 15/8]` (`B ≤ 173.3492`). -/
theorem cells_11_G_baseLcm_i3_ok :
            cells_11_G_baseLcm_i3.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i4 : List CellRow := [
  ⟨2, 8, 15, (33000 : ℚ) / 1937, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (332929 : ℚ) / 1313316], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (62 : ℚ) / 807, (31 : ℚ) / 252], (18085 : ℚ) / 104, ⟨347, 18, (41 : ℚ) / 52⟩⟩,
  ⟨3, 7, 97, (2347400 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (8 : ℚ) / 193, (11 : ℚ) / 199], (29617 : ℚ) / 170, ⟨348, 18, (37 : ℚ) / 85⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923], (44332 : ℚ) / 257, ⟨344, 18, (256 : ℚ) / 257⟩⟩,
  ⟨3, 7, 127, (3073400 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798, (11 : ℚ) / 234], (9090 : ℚ) / 53, ⟨343, 18, (1 : ℚ) / 53⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67, (11 : ℚ) / 234], (26629 : ℚ) / 157, ⟨339, 18, (35 : ℚ) / 157⟩⟩,
  ⟨3, 7, 157, (3799400 : ℚ) / 10657, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (20149 : ℚ) / 120, ⟨335, 18, (49 : ℚ) / 60⟩⟩,
  ⟨4, 6, 55, (1331000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352], (9269 : ℚ) / 57, ⟨325, 18, (13 : ℚ) / 57⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (9 : ℚ) / 181], (11438 : ℚ) / 67, ⟨341, 18, (29 : ℚ) / 67⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (11 : ℚ) / 406, (22 : ℚ) / 609], (86143 : ℚ) / 502, ⟨343, 18, (50 : ℚ) / 251⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (11285 : ℚ) / 66, ⟨341, 18, (32 : ℚ) / 33⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67], (31985 : ℚ) / 188, ⟨340, 18, (25 : ℚ) / 94⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352, (2 : ℚ) / 67], (105923 : ℚ) / 632, ⟨335, 18, (63 : ℚ) / 316⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (10551 : ℚ) / 64, ⟨329, 18, (23 : ℚ) / 32⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (16671 : ℚ) / 100, ⟨333, 18, (21 : ℚ) / 50⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (28 : ℚ) / 839], (26137 : ℚ) / 158, ⟨330, 18, (67 : ℚ) / 79⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (5 : ℚ) / 274, (10 : ℚ) / 411], (7854 : ℚ) / 47, ⟨334, 18, (10 : ℚ) / 47⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809], (15425 : ℚ) / 93, ⟨331, 18, (67 : ℚ) / 93⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352], (8493 : ℚ) / 52, ⟨326, 18, (17 : ℚ) / 26⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217], (43277 : ℚ) / 282, ⟨306, 18, (131 : ℚ) / 141⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217], (9859 : ℚ) / 62, ⟨318, 18, (1 : ℚ) / 31⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (15 : ℚ) / 661], (21007 : ℚ) / 132, ⟨318, 18, (19 : ℚ) / 66⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (10 : ℚ) / 813, (32 : ℚ) / 1951], (3157 : ℚ) / 20, ⟨315, 18, (7 : ℚ) / 10⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713], (6508 : ℚ) / 41, ⟨317, 18, (19 : ℚ) / 41⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (18961 : ℚ) / 127, ⟨298, 18, (76 : ℚ) / 127⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (37369 : ℚ) / 248, ⟨301, 18, (45 : ℚ) / 124⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 460], (22463 : ℚ) / 146, ⟨307, 18, (52 : ℚ) / 73⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (8543 : ℚ) / 56, ⟨305, 18, (3 : ℚ) / 28⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 11/2]` (`B ≤ 174.2176`). -/
theorem cells_11_G_baseLcm_i4_ok :
            cells_11_G_baseLcm_i4.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i4_s2 : List CellRow := [
  ⟨2, 8, 15, (33000 : ℚ) / 1937, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (22 : ℚ) / 311, (24 : ℚ) / 191], (8210 : ℚ) / 47, ⟨349, 18, (17 : ℚ) / 47⟩⟩,
  ⟨3, 7, 97, (2347400 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (4 : ℚ) / 103, (13 : ℚ) / 251], (10523 : ℚ) / 60, ⟨350, 18, (23 : ℚ) / 30⟩⟩,
  ⟨3, 7, 105, (2541000 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (2 : ℚ) / 79, (8 : ℚ) / 237, (14 : ℚ) / 311], (11477 : ℚ) / 66, ⟨347, 18, (26 : ℚ) / 33⟩⟩,
  ⟨3, 7, 127, (3073400 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (5 : ℚ) / 286, (9 : ℚ) / 386, (6 : ℚ) / 193, (8 : ℚ) / 193], (27299 : ℚ) / 158, ⟨345, 18, (44 : ℚ) / 79⟩⟩,
  ⟨3, 7, 135, (3267000 : ℚ) / 10657, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67, (11 : ℚ) / 269], (18791 : ℚ) / 110, ⟨341, 18, (36 : ℚ) / 55⟩⟩,
  ⟨3, 7, 157, (3799400 : ℚ) / 10657, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 269], (11171 : ℚ) / 66, ⟨338, 18, (17 : ℚ) / 33⟩⟩,
  ⟨4, 6, 55, (1331000 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352], (23155 : ℚ) / 142, ⟨326, 18, (9 : ℚ) / 71⟩⟩,
  ⟨4, 6, 600, (14520000 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (9 : ℚ) / 181], (23792 : ℚ) / 139, ⟨342, 18, (46 : ℚ) / 139⟩⟩,
  ⟨4, 6, 1029, (24901800 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (11 : ℚ) / 406, (22 : ℚ) / 609], (17549 : ℚ) / 102, ⟨344, 18, (5 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1323, (32016600 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (9086 : ℚ) / 53, ⟨342, 18, (46 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67], (24905 : ℚ) / 146, ⟨341, 18, (12 : ℚ) / 73⟩⟩,
  ⟨4, 6, 1701, (41164200 : ℚ) / 5741, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352, (2 : ℚ) / 67], (28591 : ℚ) / 170, ⟨336, 18, (31 : ℚ) / 85⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (13390 : ℚ) / 81, ⟨330, 18, (50 : ℚ) / 81⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (30423 : ℚ) / 182, ⟨334, 18, (29 : ℚ) / 91⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (2 : ℚ) / 217, (28 : ℚ) / 839], (11777 : ℚ) / 71, ⟨331, 18, (53 : ℚ) / 71⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (3 : ℚ) / 500, (5 : ℚ) / 274, (10 : ℚ) / 411], (1508 : ℚ) / 9, ⟨335, 18, (1 : ℚ) / 9⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809], (16132 : ℚ) / 97, ⟨332, 18, (60 : ℚ) / 97⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 900, (4 : ℚ) / 505, (3 : ℚ) / 284, (1 : ℚ) / 71, (7 : ℚ) / 352], (38027 : ℚ) / 232, ⟨327, 18, (95 : ℚ) / 116⟩⟩,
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

theorem prevCells_11_G_baseLcm_i4_s2_ok :
    prevCells_11_G_baseLcm_i4_s2.all (checkCellRow 11 ((10523 : ℚ) / 60)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i4_s2 : List (ℕ × ℚ) := [(2, (26472872413750000 : ℚ)), (3, (15044740012733174 : ℚ)), (4, (4420229106616736 : ℚ)), (5, (1466845210950000 : ℚ)), (6, (258294177750000 : ℚ)), (7, (73076933507143 : ℚ))]

theorem lam_11_G_baseLcm_i4_s2_ok_p1 :
    (prevCells_11_G_baseLcm_i4_s2.take 13).all (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i4_s2_ok_p2 :
    (prevCells_11_G_baseLcm_i4_s2.drop 13).all (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i4_s2_ok :
    prevCells_11_G_baseLcm_i4_s2.all (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) = true :=
  StagedCells.list_all_of_split 13 prevCells_11_G_baseLcm_i4_s2 (checkCellLambdaRow lam_11_G_baseLcm_i4_s2) lam_11_G_baseLcm_i4_s2_ok_p1 lam_11_G_baseLcm_i4_s2_ok_p2

def dmaxW_11_G_baseLcm_i4_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨334, 18, (33 : ℚ) / 73⟩⟩
]

theorem dmaxW_11_G_baseLcm_i4_s2_ok :
    dmaxW_11_G_baseLcm_i4_s2.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i4_s2) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i4_s2 : ℚ := (10523 : ℚ) / 60

def pdW_11_G_baseLcm_i4_s2 : List PddWitness := [
  ⟨1, 9, 141, (3 : ℚ) / 2, ⟨349, 18, (29 : ℚ) / 46⟩, 176, 1, 61, 100⟩,
  ⟨8, 2, 27, (178 : ℚ), ⟨341, 18, (57 : ℚ) / 80⟩, 176, 1, 61, 100⟩,
  ⟨8, 3, 27, (724 : ℚ), ⟨336, 18, (51 : ℚ) / 52⟩, 176, 1, 61, 100⟩,
  ⟨9, 2, 2, (87 : ℚ), ⟨341, 18, (59 : ℚ) / 70⟩, 176, 1, 61, 100⟩
]

theorem pdW_11_G_baseLcm_i4_s2_ok :
    pdW_11_G_baseLcm_i4_s2.all (checkPddWitnessRowQ 128 11 B_prior_11_G_baseLcm_i4_s2 StagedCellsLow.sharpM_11 lam_11_G_baseLcm_i4_s2 NQ_11_G_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def tables_11_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (17 : ℚ) / 16, cells_11_G_baseLcm_i0⟩,
  ⟨(17 : ℚ) / 16, (9 : ℚ) / 8, cells_11_G_baseLcm_i1⟩,
  ⟨(9 : ℚ) / 8, (5 : ℚ) / 4, cells_11_G_baseLcm_i2⟩,
  ⟨(5 : ℚ) / 4, (15 : ℚ) / 8, cells_11_G_baseLcm_i3⟩,
  ⟨(15 : ℚ) / 8, (11 : ℚ) / 2, cells_11_G_baseLcm_i4⟩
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
    (`D = 27720`, `B_scen = 174.2176`, `B_target = 174.2381`,
    `38` primes in `[13..199]`). -/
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
        175 1 76 100 modulus_11_G_baseLcm_p_gt_12 primes_11_G_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B47`
    (`D = 27720`, `B_scen = 174.2176`, `B_target = 174.2381`,
    `35` primes in `[47..239]`). -/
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
        175 1 76 100 modulus_11_G_baseLcm_B47 primes_11_G_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B137`
    (`D = 27720`, `B_scen = 174.2176`, `B_target = 174.2381`,
    `31` primes in `[137..311]`). -/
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
        175 1 76 100 modulus_11_G_baseLcm_B137 primes_11_G_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_G_baseLcm

/-! ### `n = 12` (`k = 13`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 215.6533`, `B_target = 215.6569`, `5` intervals) -/

section Track_12_G_baseLcm

def B_scen_12_G_baseLcm : ℚ := (16174 : ℚ) / 75
def B_target_12_G_baseLcm : ℚ := (2156569 : ℚ) / 10000
theorem B_scen_le_target_12_G_baseLcm : B_scen_12_G_baseLcm ≤ B_target_12_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_13` (`45` primes, `[17..241]`). -/
def primes_12_G_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 241
]
def NQ_12_G_baseLcm_p_gt_13 : ℕ := 159974841399347541934715065416527616828786408941917768027992156830867575614009875461477103
def modulus_12_G_baseLcm_p_gt_13 : ℕ := 57648533846668880211593920973499892000421470326309486886567253635571439548264598721297888837080

theorem primes_12_G_baseLcm_p_gt_13_prod_eq : (primes_12_G_baseLcm_p_gt_13.prod : ℕ) = NQ_12_G_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_G_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 216 1 34 100 modulus_12_G_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_p_gt_13 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 216 1 34 100 modulus_12_G_baseLcm_p_gt_13
    primes_12_G_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B157` (`37` primes, `[157..389]`). -/
def primes_12_G_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 359, 373, 389
]
def NQ_12_G_baseLcm_B157 : ℕ := 60464893128900858661966172260925897137977818883959745835751867121110810226560066050859861
def modulus_12_G_baseLcm_B157 : ℕ := 21789128887930713427426129835947256292641686813023734009371542835763491573243185402087859509960

theorem primes_12_G_baseLcm_B157_prod_eq : (primes_12_G_baseLcm_B157.prod : ℕ) = NQ_12_G_baseLcm_B157 := by decide +kernel

theorem primes_12_G_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 216 1 34 100 modulus_12_G_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B157 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 216 1 34 100 modulus_12_G_baseLcm_B157
    primes_12_G_baseLcm_B157_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B167` (`37` primes, `[167..401]`). -/
def primes_12_G_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 373, 389, 401
]
def NQ_12_G_baseLcm_B167 : ℕ := 334453011491356463060345339457264019286943620666685706001648393833558615138144544163860963
def modulus_12_G_baseLcm_B167 : ℕ := 120523487221025215028426046526819661990243003143446861014754015201861182551181767934888936626680

theorem primes_12_G_baseLcm_B167_prod_eq : (primes_12_G_baseLcm_B167.prod : ℕ) = NQ_12_G_baseLcm_B167 := by decide +kernel

theorem primes_12_G_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167 216 1 34 100 modulus_12_G_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B167 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167 216 1 34 100 modulus_12_G_baseLcm_B167
    primes_12_G_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_G_baseLcm_i0 : List CellRow := [
  ⟨3, 8, 60, (345600 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147], (16174 : ℚ) / 75, ⟨431, 18, (23 : ℚ) / 75⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271], (106893 : ℚ) / 500, ⟨427, 18, (143 : ℚ) / 250⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141], (19139 : ℚ) / 90, ⟨425, 18, (14 : ℚ) / 45⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141], (6533 : ℚ) / 31, ⟨421, 18, (15 : ℚ) / 31⟩⟩,
  ⟨3, 8, 93, (17280 : ℚ) / 61, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (16484 : ℚ) / 79, ⟨417, 18, (25 : ℚ) / 79⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (15032 : ℚ) / 73, ⟨411, 18, (61 : ℚ) / 73⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (33981 : ℚ) / 166, ⟨409, 18, (34 : ℚ) / 83⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[1/2, 13/8]` (`B ≤ 215.6533`). -/
theorem cells_12_G_baseLcm_i0_ok :
            cells_12_G_baseLcm_i0.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i0_s2 : List CellRow := [
  ⟨3, 8, 60, (345600 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (320356 : ℚ) / 2989441, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (8 : ℚ) / 219, (32 : ℚ) / 657], (20685 : ℚ) / 94, ⟨440, 18, (5 : ℚ) / 47⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4169764 : ℚ) / 69872881, (320356 : ℚ) / 2989441, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (20 : ℚ) / 801, (27 : ℚ) / 811, (19 : ℚ) / 428], (34651 : ℚ) / 158, ⟨438, 18, (49 : ℚ) / 79⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (320356 : ℚ) / 2989441, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (5 : ℚ) / 159, (13 : ℚ) / 310], (31543 : ℚ) / 144, ⟨438, 18, (7 : ℚ) / 72⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (320356 : ℚ) / 2989441, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (13 : ℚ) / 1047, (5 : ℚ) / 302, (7 : ℚ) / 317, (13 : ℚ) / 424, (11 : ℚ) / 269], (10025 : ℚ) / 46, ⟨435, 18, (20 : ℚ) / 23⟩⟩,
  ⟨3, 8, 93, (17280 : ℚ) / 61, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (320356 : ℚ) / 2989441, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (7 : ℚ) / 813, (10 : ℚ) / 871, (13 : ℚ) / 849, (41 : ℚ) / 2008, (13 : ℚ) / 424, (11 : ℚ) / 269], (25561 : ℚ) / 118, ⟨433, 18, (14 : ℚ) / 59⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (320356 : ℚ) / 2989441, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (8 : ℚ) / 1313, (11 : ℚ) / 1354, (7 : ℚ) / 646, (14 : ℚ) / 969, (11 : ℚ) / 571, (13 : ℚ) / 424, (11 : ℚ) / 269], (15195 : ℚ) / 71, ⟨428, 18, (2 : ℚ) / 71⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (13 : ℚ) / 1650, (21 : ℚ) / 1999, (28 : ℚ) / 1999, (68 : ℚ) / 3641], (33457 : ℚ) / 160, ⟨418, 18, (17 : ℚ) / 80⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (320356 : ℚ) / 2989441], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (14 : ℚ) / 229], (18717 : ℚ) / 88, ⟨425, 18, (17 : ℚ) / 44⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (7 : ℚ) / 225, (19 : ℚ) / 316], (18059 : ℚ) / 86, ⟨419, 18, (42 : ℚ) / 43⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 379, (5 : ℚ) / 203, (19 : ℚ) / 316], (19301 : ℚ) / 92, ⟨419, 18, (27 : ℚ) / 46⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (320356 : ℚ) / 2989441], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (13 : ℚ) / 1047, (5 : ℚ) / 302, (7 : ℚ) / 317, (15 : ℚ) / 316], (34063 : ℚ) / 160, ⟨425, 18, (63 : ℚ) / 80⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (7 : ℚ) / 813, (10 : ℚ) / 871, (13 : ℚ) / 849, (41 : ℚ) / 2008, (19 : ℚ) / 316], (23445 : ℚ) / 112, ⟨418, 18, (37 : ℚ) / 56⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (8 : ℚ) / 1313, (11 : ℚ) / 1354, (7 : ℚ) / 646, (14 : ℚ) / 969, (11 : ℚ) / 571, (19 : ℚ) / 316], (31417 : ℚ) / 152, ⟨413, 18, (29 : ℚ) / 76⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (26717 : ℚ) / 130, ⟨411, 18, (2 : ℚ) / 65⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (17205 : ℚ) / 83, ⟨414, 18, (48 : ℚ) / 83⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584, (7 : ℚ) / 225], (26723 : ℚ) / 127, ⟨420, 18, (106 : ℚ) / 127⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 379, (5 : ℚ) / 203], (25717 : ℚ) / 120, ⟨428, 18, (37 : ℚ) / 60⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (13 : ℚ) / 1047, (5 : ℚ) / 302, (7 : ℚ) / 317], (21508 : ℚ) / 101, ⟨425, 18, (91 : ℚ) / 101⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (7 : ℚ) / 813, (10 : ℚ) / 871, (13 : ℚ) / 849, (41 : ℚ) / 2008], (40053 : ℚ) / 190, ⟨421, 18, (58 : ℚ) / 95⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4169764 : ℚ) / 69872881], [(1 : ℚ) / 1107, (8 : ℚ) / 1313, (11 : ℚ) / 1354, (7 : ℚ) / 646, (14 : ℚ) / 969, (11 : ℚ) / 571], (27433 : ℚ) / 132, ⟨415, 18, (43 : ℚ) / 66⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584], (15240 : ℚ) / 77, ⟨395, 18, (65 : ℚ) / 77⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (7 : ℚ) / 584], (15017 : ℚ) / 74, ⟨405, 18, (32 : ℚ) / 37⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377, (29 : ℚ) / 985], (13881 : ℚ) / 68, ⟨408, 18, (9 : ℚ) / 34⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (5 : ℚ) / 312, (5 : ℚ) / 234], (13928 : ℚ) / 69, ⟨403, 18, (49 : ℚ) / 69⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (11 : ℚ) / 1073, (7 : ℚ) / 512, (7 : ℚ) / 384], (19235 : ℚ) / 96, ⟨400, 18, (35 : ℚ) / 48⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1107, (1 : ℚ) / 149, (4 : ℚ) / 447, (7 : ℚ) / 584, (10 : ℚ) / 573], (22687 : ℚ) / 115, ⟨394, 18, (64 : ℚ) / 115⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377], (18979 : ℚ) / 100, ⟨379, 18, (29 : ℚ) / 50⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (3 : ℚ) / 377], (10801 : ℚ) / 55, ⟨392, 18, (42 : ℚ) / 55⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210, (7 : ℚ) / 351], (21931 : ℚ) / 114, ⟨384, 18, (43 : ℚ) / 57⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (9 : ℚ) / 850, (6 : ℚ) / 425], (24623 : ℚ) / 128, ⟨384, 18, (47 : ℚ) / 64⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1107, (1 : ℚ) / 149, (4 : ℚ) / 447, (7 : ℚ) / 584], (25833 : ℚ) / 133, ⟨388, 18, (62 : ℚ) / 133⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210], (6691 : ℚ) / 37, ⟨361, 18, (25 : ℚ) / 37⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (1 : ℚ) / 210], (50145 : ℚ) / 262, ⟨382, 18, (103 : ℚ) / 131⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (228484 : ℚ) / 59428681, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (6 : ℚ) / 2041, (5 : ℚ) / 393], (49289 : ℚ) / 264, ⟨373, 18, (53 : ℚ) / 132⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1107, (1 : ℚ) / 149, (4 : ℚ) / 447], (18075 : ℚ) / 94, ⟨384, 18, (27 : ℚ) / 47⟩⟩
]

theorem prevCells_12_G_baseLcm_i0_s2_ok :
    prevCells_12_G_baseLcm_i0_s2.all (checkCellRow 12 ((20685 : ℚ) / 94)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i0_s2 : List (ℕ × ℚ) := [(3, (1602023800748075092 : ℚ)), (4, (377634234509669996 : ℚ)), (5, (367143774984451647 : ℚ)), (6, (51056343359883225 : ℚ)), (7, (10522271778737355 : ℚ)), (8, (3951144404556501 : ℚ))]

theorem lam_12_G_baseLcm_i0_s2_ok_p1 :
    (prevCells_12_G_baseLcm_i0_s2.take 17).all (checkCellLambdaRow lam_12_G_baseLcm_i0_s2) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i0_s2_ok_p2 :
    (prevCells_12_G_baseLcm_i0_s2.drop 17).all (checkCellLambdaRow lam_12_G_baseLcm_i0_s2) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i0_s2_ok :
    prevCells_12_G_baseLcm_i0_s2.all (checkCellLambdaRow lam_12_G_baseLcm_i0_s2) = true :=
  StagedCells.list_all_of_split 17 prevCells_12_G_baseLcm_i0_s2 (checkCellLambdaRow lam_12_G_baseLcm_i0_s2) lam_12_G_baseLcm_i0_s2_ok_p1 lam_12_G_baseLcm_i0_s2_ok_p2

def dmaxW_12_G_baseLcm_i0_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨410, 18, (13 : ℚ) / 60⟩⟩,
  ⟨2, 9, 224, 6, (900 : ℚ) / 231361, (1 : ℚ), ⟨414, 18, (34 : ℚ) / 87⟩⟩,
  ⟨2, 10, 224, 2, (900 : ℚ) / 231361, (1 : ℚ), ⟨383, 18, (24 : ℚ) / 43⟩⟩
]

theorem dmaxW_12_G_baseLcm_i0_s2_ok :
    dmaxW_12_G_baseLcm_i0_s2.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i0_s2) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i0_s2 : ℚ := (20685 : ℚ) / 94

def pdW_12_G_baseLcm_i0_s2 : List PddWitness := [
  ⟨1, 10, 154, (2 : ℚ), ⟨432, 18, (44 : ℚ) / 133⟩, 221, 1, 94, 100⟩,
  ⟨2, 8, 224, (4 : ℚ), ⟨415, 18, (70 : ℚ) / 81⟩, 221, 1, 94, 100⟩,
  ⟨7, 3, 160, (1133 : ℚ), ⟨426, 18, (62 : ℚ) / 185⟩, 221, 1, 94, 100⟩,
  ⟨7, 4, 160, (2067 : ℚ), ⟨421, 18, (33 : ℚ) / 47⟩, 221, 1, 94, 100⟩,
  ⟨7, 5, 160, (3045 : ℚ), ⟨417, 18, (13 : ℚ) / 157⟩, 221, 1, 94, 100⟩,
  ⟨8, 3, 110, (2541 : ℚ), ⟨426, 18, (9 : ℚ) / 29⟩, 221, 1, 94, 100⟩,
  ⟨8, 4, 110, (4648 : ℚ), ⟨421, 18, (29 : ℚ) / 42⟩, 221, 1, 94, 100⟩,
  ⟨9, 2, 55, (1307 : ℚ), ⟨431, 18, (1 : ℚ) / 164⟩, 221, 1, 94, 100⟩,
  ⟨9, 3, 55, (3937 : ℚ), ⟨426, 18, (10 : ℚ) / 33⟩, 221, 1, 94, 100⟩,
  ⟨10, 2, 21, (566 : ℚ), ⟨431, 18, (5 : ℚ) / 33⟩, 221, 1, 94, 100⟩
]

theorem pdW_12_G_baseLcm_i0_s2_ok :
    pdW_12_G_baseLcm_i0_s2.all (checkPddWitnessRowQ 128 12 B_prior_12_G_baseLcm_i0_s2 StagedCellsLow.sharpM_12 lam_12_G_baseLcm_i0_s2 NQ_12_G_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_G_baseLcm_i1 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (5 : ℚ) / 101, (20 : ℚ) / 303], (22385 : ℚ) / 104, ⟨430, 18, (25 : ℚ) / 52⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (21 : ℚ) / 652, (7 : ℚ) / 163, (13 : ℚ) / 227], (31793 : ℚ) / 149, ⟨426, 18, (112 : ℚ) / 149⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (3 : ℚ) / 139, (4 : ℚ) / 139, (16 : ℚ) / 417, (16 : ℚ) / 289], (6156 : ℚ) / 29, ⟨424, 18, (16 : ℚ) / 29⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (6 : ℚ) / 407, (8 : ℚ) / 407, (32 : ℚ) / 1221, (11 : ℚ) / 309, (16 : ℚ) / 289], (20183 : ℚ) / 96, ⟨420, 18, (23 : ℚ) / 48⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 605, (8 : ℚ) / 605, (7 : ℚ) / 397, (4 : ℚ) / 163, (11 : ℚ) / 309, (16 : ℚ) / 289], (14165 : ℚ) / 68, ⟨416, 18, (21 : ℚ) / 34⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081, (79524 : ℚ) / 758641, (1444804 : ℚ) / 9018009], [(1 : ℚ) / 1015, (2 : ℚ) / 309, (7 : ℚ) / 811, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163, (11 : ℚ) / 309, (16 : ℚ) / 289], (9463 : ℚ) / 46, ⟨411, 18, (10 : ℚ) / 23⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (8836 : ℚ) / 549081, (2992900 : ℚ) / 107889769, (3709476 : ℚ) / 83046769, (1102500 : ℚ) / 15928081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 401, (7 : ℚ) / 601, (10 : ℚ) / 591, (4 : ℚ) / 163], (12955 : ℚ) / 63, ⟨411, 18, (17 : ℚ) / 63⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[13/8, 31/16]` (`B ≤ 215.2404`). -/
theorem cells_12_G_baseLcm_i1_ok :
            cells_12_G_baseLcm_i1.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i2 : List CellRow := [
  ⟨3, 8, 60, (691200 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (12 : ℚ) / 253, (16 : ℚ) / 253], (18967 : ℚ) / 88, ⟨431, 18, (3 : ℚ) / 44⟩⟩,
  ⟨3, 8, 63, (725760 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (13 : ℚ) / 421, (7 : ℚ) / 170, (14 : ℚ) / 255], (20085 : ℚ) / 94, ⟨427, 18, (16 : ℚ) / 47⟩⟩,
  ⟨3, 8, 75, (864000 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (4 : ℚ) / 193, (11 : ℚ) / 398, (15 : ℚ) / 407, (19 : ℚ) / 360], (12751 : ℚ) / 60, ⟨425, 18, (1 : ℚ) / 30⟩⟩,
  ⟨3, 8, 81, (933120 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 853, (10 : ℚ) / 533, (31 : ℚ) / 1239, (25 : ℚ) / 726, (19 : ℚ) / 360], (11785 : ℚ) / 56, ⟨420, 18, (25 : ℚ) / 28⟩⟩,
  ⟨3, 8, 93, (1071360 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 737, (22 : ℚ) / 1737, (51 : ℚ) / 3020, (5 : ℚ) / 213, (25 : ℚ) / 726, (19 : ℚ) / 360], (24205 : ℚ) / 116, ⟨417, 18, (19 : ℚ) / 58⟩⟩,
  ⟨3, 8, 99, (1140480 : ℚ) / 5909, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849, (5026564 : ℚ) / 49829481, (5712100 : ℚ) / 37173409], [(1 : ℚ) / 1015, (1 : ℚ) / 160, (1 : ℚ) / 120, (1 : ℚ) / 90, (9 : ℚ) / 554, (5 : ℚ) / 213, (25 : ℚ) / 726, (19 : ℚ) / 360], (7631 : ℚ) / 37, ⟨412, 18, (18 : ℚ) / 37⟩⟩,
  ⟨4, 7, 55, (88000 : ℚ) / 471, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (556516 : ℚ) / 35605089, (2937796 : ℚ) / 110061081, (3648100 : ℚ) / 84953089, (1085764 : ℚ) / 16345849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 991, (5 : ℚ) / 452, (9 : ℚ) / 554, (5 : ℚ) / 213], (256675 : ℚ) / 1246, ⟨411, 18, (622 : ℚ) / 623⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[31/16, 39/16]` (`B ≤ 215.5341`). -/
theorem cells_12_G_baseLcm_i2_ok :
            cells_12_G_baseLcm_i2.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i3 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (21 : ℚ) / 463, (15 : ℚ) / 248], (57601 : ℚ) / 268, ⟨429, 18, (115 : ℚ) / 134⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (39 : ℚ) / 1327, (27 : ℚ) / 689, (15 : ℚ) / 287], (24701 : ℚ) / 116, ⟨425, 18, (51 : ℚ) / 58⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (11 : ℚ) / 562, (13 : ℚ) / 498, (26 : ℚ) / 747, (5 : ℚ) / 99], (10583 : ℚ) / 50, ⟨423, 18, (8 : ℚ) / 25⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 377, (11 : ℚ) / 622, (5 : ℚ) / 212, (11 : ℚ) / 334, (5 : ℚ) / 99], (18045 : ℚ) / 86, ⟨419, 18, (28 : ℚ) / 43⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 447, (5 : ℚ) / 419, (13 : ℚ) / 817, (5 : ℚ) / 223, (11 : ℚ) / 334, (5 : ℚ) / 99], (11458 : ℚ) / 55, ⟨416, 18, (36 : ℚ) / 55⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 42739, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729, (77284 : ℚ) / 804609, (5635876 : ℚ) / 38452401], [(1 : ℚ) / 1015, (2 : ℚ) / 333, (7 : ℚ) / 874, (11 : ℚ) / 1030, (3 : ℚ) / 200, (5 : ℚ) / 223, (11 : ℚ) / 334, (5 : ℚ) / 99], (21839 : ℚ) / 106, ⟨412, 18, (3 : ℚ) / 53⟩⟩,
  ⟨4, 7, 55, (396000 : ℚ) / 2747, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (13924 : ℚ) / 342225, (66564 : ℚ) / 1054729], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (3 : ℚ) / 200, (5 : ℚ) / 223], (16875 : ℚ) / 82, ⟨411, 18, (24 : ℚ) / 41⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[39/16, 27/8]` (`B ≤ 214.9291`). -/
theorem cells_12_G_baseLcm_i3_ok :
            cells_12_G_baseLcm_i3.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i4 : List CellRow := [
  ⟨3, 8, 60, (864000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 128, (5 : ℚ) / 96], (14744 : ℚ) / 69, ⟨427, 18, (25 : ℚ) / 69⟩⟩,
  ⟨3, 8, 63, (907200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (18 : ℚ) / 701, (24 : ℚ) / 701, (32 : ℚ) / 701], (26723 : ℚ) / 126, ⟨424, 18, (11 : ℚ) / 63⟩⟩,
  ⟨3, 8, 75, (1080000 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (20 : ℚ) / 1121, (27 : ℚ) / 1135, (19 : ℚ) / 599, (11 : ℚ) / 260], (7811 : ℚ) / 37, ⟨422, 18, (8 : ℚ) / 37⟩⟩,
  ⟨3, 8, 81, (1166400 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (26 : ℚ) / 859, (9 : ℚ) / 223], (19669 : ℚ) / 94, ⟨418, 18, (23 : ℚ) / 47⟩⟩,
  ⟨3, 8, 93, (1339200 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929, (26 : ℚ) / 859, (9 : ℚ) / 223], (12051 : ℚ) / 58, ⟨415, 18, (16 : ℚ) / 29⟩⟩,
  ⟨3, 8, 99, (1425600 : ℚ) / 19601, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (26 : ℚ) / 859, (9 : ℚ) / 223], (21781 : ℚ) / 106, ⟨410, 18, (51 : ℚ) / 53⟩⟩,
  ⟨4, 7, 55, (352000 : ℚ) / 4357, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244], (12004 : ℚ) / 59, ⟨406, 18, (54 : ℚ) / 59⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[27/8, 6/1]` (`B ≤ 213.6812`). -/
theorem cells_12_G_baseLcm_i4_ok :
            cells_12_G_baseLcm_i4.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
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
    (`D = 360360`, `B_scen = 215.6533`, `B_target = 215.6569`,
    `45` primes in `[17..241]`). -/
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
        216 1 34 100 modulus_12_G_baseLcm_p_gt_13 primes_12_G_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/B157`
    (`D = 360360`, `B_scen = 215.6533`, `B_target = 215.6569`,
    `37` primes in `[157..389]`). -/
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
        216 1 34 100 modulus_12_G_baseLcm_B157 primes_12_G_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/B167`
    (`D = 360360`, `B_scen = 215.6533`, `B_target = 215.6569`,
    `37` primes in `[167..401]`). -/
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
        216 1 34 100 modulus_12_G_baseLcm_B167 primes_12_G_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_G_baseLcm

/-! ### `n = 13` (`k = 14`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 265.429`, `B_target = 265.4321`, `16` intervals) -/

section Track_13_G_baseLcm

def B_scen_13_G_baseLcm : ℚ := (93431 : ℚ) / 352
def B_target_13_G_baseLcm : ℚ := (2654321 : ℚ) / 10000
theorem B_scen_le_target_13_G_baseLcm : B_scen_13_G_baseLcm ≤ B_target_13_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_14` (`53` primes, `[19..307]`). -/
def primes_13_G_baseLcm_p_gt_14 : List ℕ := [
  19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 271, 277, 293, 307
]
def NQ_13_G_baseLcm_p_gt_14 : ℕ := 57454384961477112542110233471863879005160268465188458687999415651015029790617917191809605131999073749875897631
def modulus_13_G_baseLcm_p_gt_14 : ℕ := 20704262164717892275674843733920867438299554344115312972807469423999776135347072639240509305367186216505278470307160

theorem primes_13_G_baseLcm_p_gt_14_prod_eq : (primes_13_G_baseLcm_p_gt_14.prod : ℕ) = NQ_13_G_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_G_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 266 4 14 100 modulus_13_G_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_p_gt_14 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 266 4 14 100 modulus_13_G_baseLcm_p_gt_14
    primes_13_G_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B191` (`45` primes, `[191..461]`). -/
def primes_13_G_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 431, 433, 439, 443, 457, 461
]
def NQ_13_G_baseLcm_B191 : ℕ := 9902009873321189325520675814284933458491363958055664533622091086007692450261372705561145758168195798508619002557
def modulus_13_G_baseLcm_B191 : ℕ := 3568288277950023785344630736435718621101947915924939271336056743753732051376188268176014485413491037950565943761440520

theorem primes_13_G_baseLcm_B191_prod_eq : (primes_13_G_baseLcm_B191.prod : ℕ) = NQ_13_G_baseLcm_B191 := by decide +kernel

theorem primes_13_G_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 266 1 56 100 modulus_13_G_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_B191 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 266 1 56 100 modulus_13_G_baseLcm_B191
    primes_13_G_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_G_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 57, (38532 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (12 : ℚ) / 223, (15 : ℚ) / 209], (93431 : ℚ) / 352, ⟨530, 18, (151 : ℚ) / 176⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (8 : ℚ) / 227, (32 : ℚ) / 681, (51 : ℚ) / 814], (36421 : ℚ) / 138, ⟨527, 18, (58 : ℚ) / 69⟩⟩,
  ⟨3, 9, 60, (40560 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (2 : ℚ) / 83, (8 : ℚ) / 249, (32 : ℚ) / 747, (13 : ℚ) / 219], (9673 : ℚ) / 37, ⟨522, 18, (32 : ℚ) / 37⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (12 : ℚ) / 307, (13 : ℚ) / 219], (34461 : ℚ) / 134, ⟨514, 18, (23 : ℚ) / 67⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (42185 : ℚ) / 166, ⟨508, 18, (21 : ℚ) / 83⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (10 : ℚ) / 151], (12457 : ℚ) / 48, ⟨519, 18, (1 : ℚ) / 24⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (3 : ℚ) / 77, (4 : ℚ) / 77], (113897 : ℚ) / 440, ⟨517, 18, (157 : ℚ) / 220⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (3 : ℚ) / 118, (2 : ℚ) / 59, (8 : ℚ) / 177], (24731 : ℚ) / 96, ⟨515, 18, (11 : ℚ) / 48⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133, (11 : ℚ) / 247], (34031 : ℚ) / 132, ⟨515, 18, (41 : ℚ) / 66⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (11 : ℚ) / 247], (27476 : ℚ) / 107, ⟨513, 18, (61 : ℚ) / 107⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (8 : ℚ) / 295, (11 : ℚ) / 247], (47311 : ℚ) / 186, ⟨508, 18, (67 : ℚ) / 93⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295, (11 : ℚ) / 247], (32155 : ℚ) / 128, ⟨502, 18, (27 : ℚ) / 64⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467], (65053 : ℚ) / 257, ⟨506, 18, (64 : ℚ) / 257⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467], (19226 : ℚ) / 75, ⟨512, 18, (52 : ℚ) / 75⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 194], (14503 : ℚ) / 57, ⟨508, 18, (50 : ℚ) / 57⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (10 : ℚ) / 389, (23 : ℚ) / 671], (28569 : ℚ) / 112, ⟨510, 18, (9 : ℚ) / 56⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133], (7099 : ℚ) / 28, ⟨507, 18, (1 : ℚ) / 14⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762], (24241 : ℚ) / 96, ⟨505, 18, (1 : ℚ) / 48⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (8 : ℚ) / 295], (43741 : ℚ) / 174, ⟨502, 18, (67 : ℚ) / 87⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (14708 : ℚ) / 59, ⟨498, 18, (34 : ℚ) / 59⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368], (21127 : ℚ) / 86, ⟨491, 18, (14 : ℚ) / 43⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368], (12943 : ℚ) / 52, ⟨497, 18, (21 : ℚ) / 26⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (9 : ℚ) / 274], (21453 : ℚ) / 86, ⟨498, 18, (39 : ℚ) / 43⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (1 : ℚ) / 55, (4 : ℚ) / 165], (10632 : ℚ) / 43, ⟨494, 18, (22 : ℚ) / 43⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (12 : ℚ) / 1009, (16 : ℚ) / 1009, (7 : ℚ) / 331], (11618 : ℚ) / 47, ⟨494, 18, (18 : ℚ) / 47⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570], (26549 : ℚ) / 108, ⟨491, 18, (35 : ℚ) / 54⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467], (14844 : ℚ) / 61, ⟨486, 18, (42 : ℚ) / 61⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209], (39083 : ℚ) / 166, ⟨470, 18, (73 : ℚ) / 83⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209], (105607 : ℚ) / 434, ⟨486, 18, (145 : ℚ) / 217⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (11 : ℚ) / 475], (31837 : ℚ) / 134, ⟨475, 18, (12 : ℚ) / 67⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 315, (16 : ℚ) / 945], (32029 : ℚ) / 134, ⟨478, 18, (3 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 491, (16 : ℚ) / 1473, (22 : ℚ) / 1519], (23135 : ℚ) / 96, ⟨481, 18, (47 : ℚ) / 48⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368], (90251 : ℚ) / 380, ⟨475, 18, (1 : ℚ) / 190⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080], (7741 : ℚ) / 34, ⟨455, 18, (6 : ℚ) / 17⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080], (15361 : ℚ) / 67, ⟨458, 18, (36 : ℚ) / 67⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (10 : ℚ) / 623], (8681 : ℚ) / 38, ⟨456, 18, (17 : ℚ) / 19⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 586, (8 : ℚ) / 703], (24087 : ℚ) / 104, ⟨463, 18, (11 : ℚ) / 52⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807], (42667 : ℚ) / 186, ⟨458, 18, (73 : ℚ) / 93⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 21/16]` (`B ≤ 265.429`). -/
theorem cells_13_G_baseLcm_i0_ok :
            cells_13_G_baseLcm_i0.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def prevCells_13_G_baseLcm_i0_s4 : List CellRow := [
  ⟨3, 9, 57, (38532 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (12 : ℚ) / 223, (15 : ℚ) / 209], (22839 : ℚ) / 86, ⟨531, 18, (6 : ℚ) / 43⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (8 : ℚ) / 227, (32 : ℚ) / 681, (51 : ℚ) / 814], (21653 : ℚ) / 82, ⟨528, 18, (5 : ℚ) / 41⟩⟩,
  ⟨3, 9, 60, (40560 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (2 : ℚ) / 83, (8 : ℚ) / 249, (32 : ℚ) / 747, (13 : ℚ) / 219], (21449 : ℚ) / 82, ⟨523, 18, (6 : ℚ) / 41⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (12 : ℚ) / 307, (13 : ℚ) / 219], (4117 : ℚ) / 16, ⟨514, 18, (5 : ℚ) / 8⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (29495 : ℚ) / 116, ⟨508, 18, (31 : ℚ) / 58⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (10 : ℚ) / 151], (17657 : ℚ) / 68, ⟨519, 18, (11 : ℚ) / 34⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (3 : ℚ) / 77, (4 : ℚ) / 77], (110851 : ℚ) / 428, ⟨517, 18, (213 : ℚ) / 214⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (3 : ℚ) / 118, (2 : ℚ) / 59, (8 : ℚ) / 177], (11599 : ℚ) / 45, ⟨515, 18, (23 : ℚ) / 45⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133, (11 : ℚ) / 247], (37145 : ℚ) / 144, ⟨515, 18, (65 : ℚ) / 72⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (11 : ℚ) / 247], (6937 : ℚ) / 27, ⟨513, 18, (23 : ℚ) / 27⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (8 : ℚ) / 295, (11 : ℚ) / 247], (225997 : ℚ) / 888, ⟨509, 18, (1 : ℚ) / 444⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (3 : ℚ) / 554, (2 : ℚ) / 277, (7 : ℚ) / 727, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295, (11 : ℚ) / 247], (34191 : ℚ) / 136, ⟨502, 18, (55 : ℚ) / 68⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467], (41029 : ℚ) / 162, ⟨506, 18, (43 : ℚ) / 81⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467], (20519 : ℚ) / 80, ⟨512, 18, (39 : ℚ) / 40⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 194], (32077 : ℚ) / 126, ⟨509, 18, (10 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (10 : ℚ) / 389, (23 : ℚ) / 671], (26543 : ℚ) / 104, ⟨510, 18, (23 : ℚ) / 52⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133], (25114 : ℚ) / 99, ⟨507, 18, (35 : ℚ) / 99⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762], (10864 : ℚ) / 43, ⟨505, 18, (13 : ℚ) / 43⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (8 : ℚ) / 295], (29177 : ℚ) / 116, ⟨503, 18, (3 : ℚ) / 58⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(2 : ℚ) / 2651, (3 : ℚ) / 554, (2 : ℚ) / 277, (7 : ℚ) / 727, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (27443 : ℚ) / 110, ⟨498, 18, (53 : ℚ) / 55⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368], (38837 : ℚ) / 158, ⟨491, 18, (48 : ℚ) / 79⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368], (27893 : ℚ) / 112, ⟨498, 18, (5 : ℚ) / 56⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (9 : ℚ) / 274], (26457 : ℚ) / 106, ⟨499, 18, (10 : ℚ) / 53⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (1 : ℚ) / 55, (4 : ℚ) / 165], (15586 : ℚ) / 63, ⟨494, 18, (50 : ℚ) / 63⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (12 : ℚ) / 1009, (16 : ℚ) / 1009, (7 : ℚ) / 331], (75189 : ℚ) / 304, ⟨494, 18, (101 : ℚ) / 152⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570], (21153 : ℚ) / 86, ⟨491, 18, (40 : ℚ) / 43⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(2 : ℚ) / 2651, (3 : ℚ) / 554, (2 : ℚ) / 277, (7 : ℚ) / 727, (5 : ℚ) / 368, (9 : ℚ) / 467], (25815 : ℚ) / 106, ⟨487, 18, (4 : ℚ) / 53⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209], (7303 : ℚ) / 31, ⟨471, 18, (5 : ℚ) / 31⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209], (24104 : ℚ) / 99, ⟨486, 18, (94 : ℚ) / 99⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (11 : ℚ) / 475], (36135 : ℚ) / 152, ⟨475, 18, (35 : ℚ) / 76⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (4 : ℚ) / 315, (16 : ℚ) / 945], (11719 : ℚ) / 49, ⟨478, 18, (16 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 491, (16 : ℚ) / 1473, (22 : ℚ) / 1519], (5546 : ℚ) / 23, ⟨482, 18, (6 : ℚ) / 23⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(2 : ℚ) / 2651, (3 : ℚ) / 554, (2 : ℚ) / 277, (7 : ℚ) / 727, (5 : ℚ) / 368], (24245 : ℚ) / 102, ⟨475, 18, (20 : ℚ) / 51⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080], (23693 : ℚ) / 104, ⟨455, 18, (33 : ℚ) / 52⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (7 : ℚ) / 1080], (19041 : ℚ) / 83, ⟨458, 18, (68 : ℚ) / 83⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 2071, (10 : ℚ) / 623], (3886 : ℚ) / 17, ⟨457, 18, (3 : ℚ) / 17⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 586, (8 : ℚ) / 703], (16454 : ℚ) / 71, ⟨463, 18, (35 : ℚ) / 71⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(2 : ℚ) / 2651, (3 : ℚ) / 554, (2 : ℚ) / 277, (7 : ℚ) / 727], (29387 : ℚ) / 128, ⟨459, 18, (11 : ℚ) / 64⟩⟩
]

theorem prevCells_13_G_baseLcm_i0_s4_ok :
    prevCells_13_G_baseLcm_i0_s4.all (checkCellRow 13 ((22839 : ℚ) / 86)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i0_s4 : List (ℕ × ℚ) := [(3, (132527640256560096421 : ℚ)), (4, (41761936549301473560 : ℚ)), (5, (19826773006978939886 : ℚ)), (6, (5256255252036070956 : ℚ)), (7, (1553856479616502728 : ℚ)), (8, (191726741800191524 : ℚ))]

theorem lam_13_G_baseLcm_i0_s4_ok_p1 :
    (prevCells_13_G_baseLcm_i0_s4.take 19).all (checkCellLambdaRow lam_13_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i0_s4_ok_p2 :
    (prevCells_13_G_baseLcm_i0_s4.drop 19).all (checkCellLambdaRow lam_13_G_baseLcm_i0_s4) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i0_s4_ok :
    prevCells_13_G_baseLcm_i0_s4.all (checkCellLambdaRow lam_13_G_baseLcm_i0_s4) = true :=
  StagedCells.list_all_of_split 19 prevCells_13_G_baseLcm_i0_s4 (checkCellLambdaRow lam_13_G_baseLcm_i0_s4) lam_13_G_baseLcm_i0_s4_ok_p1 lam_13_G_baseLcm_i0_s4_ok_p2

def dmaxW_13_G_baseLcm_i0_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 165, 2, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨520, 18, (67 : ℚ) / 77⟩⟩,
  ⟨1, 12, 165, 1, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨497, 18, (2 : ℚ) / 39⟩⟩
]

theorem dmaxW_13_G_baseLcm_i0_s4_ok :
    dmaxW_13_G_baseLcm_i0_s4.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_G_baseLcm lam_13_G_baseLcm_i0_s4) = true := by
  decide +kernel

def B_prior_13_G_baseLcm_i0_s4 : ℚ := (22839 : ℚ) / 86

def pdW_13_G_baseLcm_i0_s4 : List PddWitness := [
  ⟨1, 10, 165, (2 : ℚ), ⟨527, 18, (13 : ℚ) / 34⟩, 266, 1, 43, 100⟩
]

theorem pdW_13_G_baseLcm_i0_s4_ok :
    pdW_13_G_baseLcm_i0_s4.all (checkPddWitnessRowQ 128 13 B_prior_13_G_baseLcm_i0_s4 StagedCellsLow.sharpM_13 lam_13_G_baseLcm_i0_s4 NQ_13_G_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_G_baseLcm_i1 : List CellRow := [
  ⟨3, 9, 57, (385320 : ℚ) / 2581, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476, (32 : ℚ) / 597, (124 : ℚ) / 1735], (24949 : ℚ) / 94, ⟨530, 18, (39 : ℚ) / 47⟩⟩,
  ⟨3, 9, 63, (425880 : ℚ) / 2581, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 257, (12 : ℚ) / 257, (16 : ℚ) / 257], (28760 : ℚ) / 109, ⟨527, 18, (77 : ℚ) / 109⟩⟩,
  ⟨3, 9, 60, (405600 : ℚ) / 2581, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (13 : ℚ) / 542, (15 : ℚ) / 469, (9 : ℚ) / 211, (24 : ℚ) / 407], (15422 : ℚ) / 59, ⟨522, 18, (46 : ℚ) / 59⟩⟩,
  ⟨3, 9, 63, (425880 : ℚ) / 2581, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (15 : ℚ) / 386, (24 : ℚ) / 407], (31879 : ℚ) / 124, ⟨514, 18, (11 : ℚ) / 62⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (20617 : ℚ) / 81, ⟨509, 18, (5 : ℚ) / 81⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476, (15 : ℚ) / 227], (24437 : ℚ) / 94, ⟨519, 18, (44 : ℚ) / 47⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (13 : ℚ) / 333, (19 : ℚ) / 365], (11143 : ℚ) / 43, ⟨518, 18, (12 : ℚ) / 43⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (11 : ℚ) / 432, (9 : ℚ) / 265, (12 : ℚ) / 265], (30433 : ℚ) / 118, ⟨515, 18, (48 : ℚ) / 59⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 416, (7 : ℚ) / 312, (7 : ℚ) / 234, (4 : ℚ) / 89], (16259 : ℚ) / 63, ⟨516, 18, (10 : ℚ) / 63⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (4 : ℚ) / 89], (12596 : ℚ) / 49, ⟨514, 18, (6 : ℚ) / 49⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157, (7 : ℚ) / 257, (4 : ℚ) / 89], (16554 : ℚ) / 65, ⟨509, 18, (23 : ℚ) / 65⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (3 : ℚ) / 559, (4 : ℚ) / 559, (16 : ℚ) / 1677, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257, (4 : ℚ) / 89], (60887 : ℚ) / 242, ⟨503, 18, (24 : ℚ) / 121⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476], (13185 : ℚ) / 52, ⟨507, 18, (3 : ℚ) / 26⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476], (15150 : ℚ) / 59, ⟨513, 18, (33 : ℚ) / 59⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (28 : ℚ) / 607], (12994 : ℚ) / 51, ⟨509, 18, (29 : ℚ) / 51⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (19 : ℚ) / 742, (7 : ℚ) / 205], (8941 : ℚ) / 35, ⟨510, 18, (32 : ℚ) / 35⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 416, (7 : ℚ) / 312, (7 : ℚ) / 234], (31733 : ℚ) / 125, ⟨507, 18, (91 : ℚ) / 125⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253], (47535 : ℚ) / 188, ⟨505, 18, (65 : ℚ) / 94⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157, (7 : ℚ) / 257], (16868 : ℚ) / 67, ⟨503, 18, (35 : ℚ) / 67⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(2 : ℚ) / 2651, (3 : ℚ) / 559, (4 : ℚ) / 559, (16 : ℚ) / 1677, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (17981 : ℚ) / 72, ⟨499, 18, (17 : ℚ) / 36⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367], (26073 : ℚ) / 106, ⟨491, 18, (50 : ℚ) / 53⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367], (43363 : ℚ) / 174, ⟨498, 18, (37 : ℚ) / 87⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (15 : ℚ) / 461], (20487 : ℚ) / 82, ⟨499, 18, (28 : ℚ) / 41⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (8 : ℚ) / 445, (7 : ℚ) / 292], (27239 : ℚ) / 110, ⟨495, 18, (14 : ℚ) / 55⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 934, (22 : ℚ) / 1401, (25 : ℚ) / 1194], (19559 : ℚ) / 79, ⟨495, 18, (13 : ℚ) / 79⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157], (29055 : ℚ) / 118, ⟨492, 18, (27 : ℚ) / 59⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(2 : ℚ) / 2651, (3 : ℚ) / 559, (4 : ℚ) / 559, (16 : ℚ) / 1677, (5 : ℚ) / 367, (9 : ℚ) / 476], (9509 : ℚ) / 39, ⟨487, 18, (25 : ℚ) / 39⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743], (43381 : ℚ) / 184, ⟨471, 18, (49 : ℚ) / 92⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743], (39473 : ℚ) / 162, ⟨487, 18, (26 : ℚ) / 81⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (13 : ℚ) / 564], (19979 : ℚ) / 84, ⟨475, 18, (29 : ℚ) / 42⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (10 : ℚ) / 791, (13 : ℚ) / 771], (35413 : ℚ) / 148, ⟨478, 18, (41 : ℚ) / 74⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 370, (2 : ℚ) / 185, (8 : ℚ) / 555], (27017 : ℚ) / 112, ⟨482, 18, (25 : ℚ) / 56⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(2 : ℚ) / 2651, (3 : ℚ) / 559, (4 : ℚ) / 559, (16 : ℚ) / 1677, (5 : ℚ) / 367], (13082 : ℚ) / 55, ⟨475, 18, (39 : ℚ) / 55⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704], (13902 : ℚ) / 61, ⟨455, 18, (49 : ℚ) / 61⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (11 : ℚ) / 1704], (18589 : ℚ) / 81, ⟨458, 18, (80 : ℚ) / 81⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 1306, (32 : ℚ) / 2015], (23329 : ℚ) / 102, ⟨457, 18, (22 : ℚ) / 51⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 592, (5 : ℚ) / 444], (9739 : ℚ) / 42, ⟨463, 18, (16 : ℚ) / 21⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(2 : ℚ) / 2651, (3 : ℚ) / 559, (4 : ℚ) / 559, (16 : ℚ) / 1677], (28031 : ℚ) / 122, ⟨459, 18, (32 : ℚ) / 61⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 265.4149`). -/
theorem cells_13_G_baseLcm_i1_ok :
            cells_13_G_baseLcm_i1.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i2 : List CellRow := [
  ⟨3, 9, 57, (19760 : ℚ) / 139, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 169, (12 : ℚ) / 169], (15128 : ℚ) / 57, ⟨530, 18, (46 : ℚ) / 57⟩⟩,
  ⟨3, 9, 63, (21840 : ℚ) / 139, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (10 : ℚ) / 287, (40 : ℚ) / 861, (160 : ℚ) / 2583], (15041 : ℚ) / 57, ⟨527, 18, (43 : ℚ) / 57⟩⟩,
  ⟨3, 9, 60, (20800 : ℚ) / 139, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (12 : ℚ) / 503, (16 : ℚ) / 503, (26 : ℚ) / 613, (12 : ℚ) / 205], (10193 : ℚ) / 39, ⟨522, 18, (28 : ℚ) / 39⟩⟩,
  ⟨3, 9, 63, (21840 : ℚ) / 139, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (8 : ℚ) / 205, (12 : ℚ) / 205], (4371 : ℚ) / 17, ⟨514, 18, (4 : ℚ) / 17⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (14019 : ℚ) / 55, ⟨509, 18, (43 : ℚ) / 55⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 137], (9108 : ℚ) / 35, ⟨520, 18, (16 : ℚ) / 35⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (17 : ℚ) / 434, (7 : ℚ) / 134], (16079 : ℚ) / 62, ⟨518, 18, (21 : ℚ) / 31⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (17 : ℚ) / 672, (11 : ℚ) / 326, (13 : ℚ) / 284], (33547 : ℚ) / 130, ⟨516, 18, (7 : ℚ) / 65⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (21 : ℚ) / 1261, (28 : ℚ) / 1261, (13 : ℚ) / 439, (13 : ℚ) / 284], (14207 : ℚ) / 55, ⟨516, 18, (34 : ℚ) / 55⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (13 : ℚ) / 284], (54541 : ℚ) / 212, ⟨514, 18, (57 : ℚ) / 106⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263, (2 : ℚ) / 75, (13 : ℚ) / 284], (14525 : ℚ) / 57, ⟨509, 18, (37 : ℚ) / 57⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (4 : ℚ) / 749, (5 : ℚ) / 702, (10 : ℚ) / 1053, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75, (13 : ℚ) / 284], (149569 : ℚ) / 594, ⟨503, 18, (178 : ℚ) / 297⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369], (12689 : ℚ) / 50, ⟨507, 18, (14 : ℚ) / 25⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369], (120277 : ℚ) / 468, ⟨514, 18, (1 : ℚ) / 234⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (11 : ℚ) / 241], (34183 : ℚ) / 134, ⟨510, 18, (13 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (17 : ℚ) / 672, (11 : ℚ) / 326], (16112 : ℚ) / 63, ⟨511, 18, (31 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (21 : ℚ) / 1261, (28 : ℚ) / 1261, (13 : ℚ) / 439], (11948 : ℚ) / 47, ⟨508, 18, (20 : ℚ) / 47⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461], (27849 : ℚ) / 110, ⟨506, 18, (19 : ℚ) / 55⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263, (2 : ℚ) / 75], (44861 : ℚ) / 178, ⟨504, 18, (5 : ℚ) / 89⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(2 : ℚ) / 2651, (4 : ℚ) / 749, (5 : ℚ) / 702, (10 : ℚ) / 1053, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (4501 : ℚ) / 18, ⟨500, 18, (1 : ℚ) / 9⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224], (12557 : ℚ) / 51, ⟨492, 18, (22 : ℚ) / 51⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224], (11475 : ℚ) / 46, ⟨498, 18, (21 : ℚ) / 23⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (9 : ℚ) / 278], (35001 : ℚ) / 140, ⟨500, 18, (1 : ℚ) / 70⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (5 : ℚ) / 279, (13 : ℚ) / 544], (39155 : ℚ) / 158, ⟨495, 18, (50 : ℚ) / 79⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48], (4707 : ℚ) / 19, ⟨495, 18, (9 : ℚ) / 19⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263], (36461 : ℚ) / 148, ⟨492, 18, (53 : ℚ) / 74⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(2 : ℚ) / 2651, (4 : ℚ) / 749, (5 : ℚ) / 702, (10 : ℚ) / 1053, (3 : ℚ) / 224, (7 : ℚ) / 369], (98577 : ℚ) / 404, ⟨488, 18, (1 : ℚ) / 202⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953], (49067 : ℚ) / 208, ⟨471, 18, (83 : ℚ) / 104⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953], (36569 : ℚ) / 150, ⟨487, 18, (44 : ℚ) / 75⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 394], (22853 : ℚ) / 96, ⟨476, 18, (5 : ℚ) / 48⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (9 : ℚ) / 719, (11 : ℚ) / 659], (6705 : ℚ) / 28, ⟨478, 18, (13 : ℚ) / 14⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 623, (7 : ℚ) / 654, (14 : ℚ) / 981], (7484 : ℚ) / 31, ⟨482, 18, (26 : ℚ) / 31⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(2 : ℚ) / 2651, (4 : ℚ) / 749, (5 : ℚ) / 702, (10 : ℚ) / 1053, (3 : ℚ) / 224], (20473 : ℚ) / 86, ⟨476, 18, (5 : ℚ) / 43⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571], (77993 : ℚ) / 342, ⟨456, 18, (17 : ℚ) / 171⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (10 : ℚ) / 1571], (21816 : ℚ) / 95, ⟨459, 18, (27 : ℚ) / 95⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (4 : ℚ) / 253], (26541 : ℚ) / 116, ⟨457, 18, (35 : ℚ) / 58⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (1 : ℚ) / 119, (4 : ℚ) / 357], (17396 : ℚ) / 75, ⟨463, 18, (67 : ℚ) / 75⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(2 : ℚ) / 2651, (4 : ℚ) / 749, (5 : ℚ) / 702, (10 : ℚ) / 1053], (12642 : ℚ) / 55, ⟨459, 18, (39 : ℚ) / 55⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 23/16]` (`B ≤ 265.4035`). -/
theorem cells_13_G_baseLcm_i2_ok :
            cells_13_G_baseLcm_i2.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 28417, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324, (10 : ℚ) / 189, (23 : ℚ) / 326], (40861 : ℚ) / 154, ⟨530, 18, (51 : ℚ) / 77⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 28417, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (9 : ℚ) / 260, (3 : ℚ) / 65, (4 : ℚ) / 65], (42211 : ℚ) / 160, ⟨527, 18, (51 : ℚ) / 80⟩⟩,
  ⟨3, 9, 60, (4056000 : ℚ) / 28417, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (9 : ℚ) / 382, (6 : ℚ) / 191, (8 : ℚ) / 191, (71 : ℚ) / 1208], (33977 : ℚ) / 130, ⟨522, 18, (47 : ℚ) / 65⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 28417, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (100489 : ℚ) / 840889, (1792921 : ℚ) / 10055241], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469, (9 : ℚ) / 236, (71 : ℚ) / 1208], (19795 : ℚ) / 77, ⟨514, 18, (12 : ℚ) / 77⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264], (25763 : ℚ) / 101, ⟨510, 18, (16 : ℚ) / 101⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (100489 : ℚ) / 840889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324, (15 : ℚ) / 232], (15629 : ℚ) / 60, ⟨520, 18, (29 : ℚ) / 30⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (19 : ℚ) / 484, (19 : ℚ) / 363], (9599 : ℚ) / 37, ⟨518, 18, (32 : ℚ) / 37⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (11 : ℚ) / 437, (24 : ℚ) / 715, (20 : ℚ) / 433], (45435 : ℚ) / 176, ⟨516, 18, (27 : ℚ) / 88⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (3 : ℚ) / 181, (4 : ℚ) / 181, (16 : ℚ) / 543, (20 : ℚ) / 433], (29975 : ℚ) / 116, ⟨516, 18, (47 : ℚ) / 58⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469, (20 : ℚ) / 433], (28309 : ℚ) / 110, ⟨514, 18, (39 : ℚ) / 55⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 264, (20 : ℚ) / 433], (15551 : ℚ) / 61, ⟨509, 18, (53 : ℚ) / 61⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264, (20 : ℚ) / 433], (25697 : ℚ) / 102, ⟨503, 18, (44 : ℚ) / 51⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324], (7364 : ℚ) / 29, ⟨507, 18, (25 : ℚ) / 29⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324], (25201 : ℚ) / 98, ⟨514, 18, (15 : ℚ) / 49⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (30 : ℚ) / 661], (27057 : ℚ) / 106, ⟨510, 18, (27 : ℚ) / 53⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (11 : ℚ) / 437, (24 : ℚ) / 715], (34803 : ℚ) / 136, ⟨511, 18, (55 : ℚ) / 68⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (3 : ℚ) / 181, (4 : ℚ) / 181, (16 : ℚ) / 543], (12464 : ℚ) / 49, ⟨508, 18, (36 : ℚ) / 49⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469], (10386 : ℚ) / 41, ⟨506, 18, (26 : ℚ) / 41⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 264], (14123 : ℚ) / 56, ⟨504, 18, (11 : ℚ) / 28⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264], (29529 : ℚ) / 118, ⟨500, 18, (29 : ℚ) / 59⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75], (25619 : ℚ) / 104, ⟨492, 18, (35 : ℚ) / 52⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75], (17720 : ℚ) / 71, ⟨499, 18, (11 : ℚ) / 71⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (19 : ℚ) / 590], (3752 : ℚ) / 15, ⟨500, 18, (4 : ℚ) / 15⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (12 : ℚ) / 673, (16 : ℚ) / 673], (30745 : ℚ) / 124, ⟨495, 18, (55 : ℚ) / 62⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (5 : ℚ) / 429, (3 : ℚ) / 193, (4 : ℚ) / 193], (26271 : ℚ) / 106, ⟨495, 18, (36 : ℚ) / 53⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423], (11585 : ℚ) / 47, ⟨492, 18, (46 : ℚ) / 47⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75, (25 : ℚ) / 1324], (10987 : ℚ) / 45, ⟨488, 18, (14 : ℚ) / 45⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532], (25959 : ℚ) / 110, ⟨471, 18, (54 : ℚ) / 55⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532], (14877 : ℚ) / 61, ⟨487, 18, (47 : ℚ) / 61⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (44 : ℚ) / 1935], (45247 : ℚ) / 190, ⟨476, 18, (27 : ℚ) / 95⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (3 : ℚ) / 241, (4 : ℚ) / 241], (12935 : ℚ) / 54, ⟨479, 18, (2 : ℚ) / 27⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 626, (9 : ℚ) / 845, (12 : ℚ) / 845], (33329 : ℚ) / 138, ⟨483, 18, (2 : ℚ) / 69⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75], (27629 : ℚ) / 116, ⟨476, 18, (21 : ℚ) / 58⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110], (31023 : ℚ) / 136, ⟨456, 18, (15 : ℚ) / 68⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110], (8499 : ℚ) / 37, ⟨459, 18, (15 : ℚ) / 37⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (3 : ℚ) / 191], (27919 : ℚ) / 122, ⟨457, 18, (42 : ℚ) / 61⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 359, (4 : ℚ) / 359], (12065 : ℚ) / 52, ⟨464, 18, (1 : ℚ) / 26⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529], (8968 : ℚ) / 39, ⟨459, 18, (35 : ℚ) / 39⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 3/2]` (`B ≤ 265.3312`). -/
theorem cells_13_G_baseLcm_i3_ok :
            cells_13_G_baseLcm_i3.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i4 : List CellRow := [
  ⟨3, 9, 57, (321100 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017, (7 : ℚ) / 134, (14 : ℚ) / 201], (26537 : ℚ) / 100, ⟨530, 18, (37 : ℚ) / 50⟩⟩,
  ⟨3, 9, 63, (354900 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (4 : ℚ) / 117, (15 : ℚ) / 329, (20 : ℚ) / 329], (24803 : ℚ) / 94, ⟨527, 18, (34 : ℚ) / 47⟩⟩,
  ⟨3, 9, 60, (338000 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (11 : ℚ) / 469, (33 : ℚ) / 1055, (44 : ℚ) / 1055, (16 : ℚ) / 279], (6011 : ℚ) / 23, ⟨522, 18, (16 : ℚ) / 23⟩⟩,
  ⟨3, 9, 63, (354900 : ℚ) / 2479, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (32761 : ℚ) / 275625, (36481 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297, (9 : ℚ) / 235, (16 : ℚ) / 279], (22111 : ℚ) / 86, ⟨514, 18, (9 : ℚ) / 43⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305], (18383 : ℚ) / 72, ⟨510, 18, (23 : ℚ) / 36⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (32761 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017, (2 : ℚ) / 31], (123035 : ℚ) / 472, ⟨521, 18, (79 : ℚ) / 236⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (13 : ℚ) / 330, (26 : ℚ) / 495], (10639 : ℚ) / 41, ⟨518, 18, (40 : ℚ) / 41⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 281, (19 : ℚ) / 572, (7 : ℚ) / 149], (14202 : ℚ) / 55, ⟨516, 18, (24 : ℚ) / 55⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (33 : ℚ) / 2014, (13 : ℚ) / 595, (19 : ℚ) / 652, (7 : ℚ) / 149], (36701 : ℚ) / 142, ⟨516, 18, (65 : ℚ) / 71⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297, (7 : ℚ) / 149], (14159 : ℚ) / 55, ⟨514, 18, (48 : ℚ) / 55⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 633, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (48 : ℚ) / 2563, (8 : ℚ) / 305, (7 : ℚ) / 149], (24481 : ℚ) / 96, ⟨510, 18, (1 : ℚ) / 48⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305, (7 : ℚ) / 149], (20665 : ℚ) / 82, ⟨504, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017], (22615 : ℚ) / 89, ⟨508, 18, (18 : ℚ) / 89⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017], (24703 : ℚ) / 96, ⟨514, 18, (31 : ℚ) / 48⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (15 : ℚ) / 334], (23499 : ℚ) / 92, ⟨510, 18, (39 : ℚ) / 46⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 281, (19 : ℚ) / 572], (16133 : ℚ) / 63, ⟨512, 18, (10 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (33 : ℚ) / 2014, (13 : ℚ) / 595, (19 : ℚ) / 652], (41743 : ℚ) / 164, ⟨509, 18, (5 : ℚ) / 82⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297], (13943 : ℚ) / 55, ⟨507, 18, (1 : ℚ) / 55⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 633, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (48 : ℚ) / 2563, (8 : ℚ) / 305], (32305 : ℚ) / 128, ⟨504, 18, (49 : ℚ) / 64⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305], (39569 : ℚ) / 158, ⟨500, 18, (69 : ℚ) / 79⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530], (49041 : ℚ) / 199, ⟨492, 18, (174 : ℚ) / 199⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530], (36453 : ℚ) / 146, ⟨499, 18, (26 : ℚ) / 73⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (14 : ℚ) / 439], (26525 : ℚ) / 106, ⟨500, 18, (25 : ℚ) / 53⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (10 : ℚ) / 567, (21 : ℚ) / 893], (8929 : ℚ) / 36, ⟨496, 18, (1 : ℚ) / 18⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (3 : ℚ) / 260, (1 : ℚ) / 65, (4 : ℚ) / 195], (10662 : ℚ) / 43, ⟨495, 18, (39 : ℚ) / 43⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 633, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (48 : ℚ) / 2563], (9371 : ℚ) / 38, ⟨493, 18, (4 : ℚ) / 19⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017], (32733 : ℚ) / 134, ⟨488, 18, (37 : ℚ) / 67⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108], (7789 : ℚ) / 33, ⟨472, 18, (2 : ℚ) / 33⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108], (16099 : ℚ) / 66, ⟨487, 18, (28 : ℚ) / 33⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (2 : ℚ) / 89], (42869 : ℚ) / 180, ⟨476, 18, (29 : ℚ) / 90⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (6 : ℚ) / 487, (8 : ℚ) / 487], (16771 : ℚ) / 70, ⟨479, 18, (6 : ℚ) / 35⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 885, (11 : ℚ) / 1043, (44 : ℚ) / 3129], (5556 : ℚ) / 23, ⟨483, 18, (3 : ℚ) / 23⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530], (10244 : ℚ) / 43, ⟨476, 18, (20 : ℚ) / 43⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637], (4333 : ℚ) / 19, ⟨456, 18, (2 : ℚ) / 19⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637], (31691 : ℚ) / 138, ⟨459, 18, (20 : ℚ) / 69⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (11 : ℚ) / 708], (20137 : ℚ) / 88, ⟨457, 18, (29 : ℚ) / 44⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 846, (14 : ℚ) / 1269], (32481 : ℚ) / 140, ⟨464, 18, (1 : ℚ) / 70⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962], (14946 : ℚ) / 65, ⟨459, 18, (57 : ℚ) / 65⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[3/2, 25/16]` (`B ≤ 265.37`). -/
theorem cells_13_G_baseLcm_i4_ok :
            cells_13_G_baseLcm_i4.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i5 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269, (11 : ℚ) / 212, (11 : ℚ) / 159], (39271 : ℚ) / 148, ⟨530, 18, (51 : ℚ) / 74⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (7 : ℚ) / 206, (14 : ℚ) / 309, (29 : ℚ) / 480], (36937 : ℚ) / 140, ⟨527, 18, (47 : ℚ) / 70⟩⟩,
  ⟨3, 9, 60, (4056000 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (8 : ℚ) / 343, (13 : ℚ) / 418, (26 : ℚ) / 627, (16 : ℚ) / 281], (42335 : ℚ) / 162, ⟨522, 18, (53 : ℚ) / 81⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 31093, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (400689 : ℚ) / 3389281, (27889 : ℚ) / 159201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (11 : ℚ) / 289, (16 : ℚ) / 281], (19535 : ℚ) / 76, ⟨514, 18, (3 : ℚ) / 38⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (15843 : ℚ) / 62, ⟨511, 18, (2 : ℚ) / 31⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (400689 : ℚ) / 3389281], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 265], (10696 : ℚ) / 41, ⟨521, 18, (31 : ℚ) / 41⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (20 : ℚ) / 507, (80 : ℚ) / 1521], (82037 : ℚ) / 316, ⟨519, 18, (35 : ℚ) / 158⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (11 : ℚ) / 444, (11 : ℚ) / 333, (10 : ℚ) / 211], (9817 : ℚ) / 38, ⟨516, 18, (13 : ℚ) / 19⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (7 : ℚ) / 429, (18 : ℚ) / 827, (24 : ℚ) / 827, (10 : ℚ) / 211], (43445 : ℚ) / 168, ⟨517, 18, (17 : ℚ) / 84⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821, (10 : ℚ) / 211], (8498 : ℚ) / 33, ⟨515, 18, (1 : ℚ) / 33⟩⟩,
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (3 : ℚ) / 161, (17 : ℚ) / 652, (10 : ℚ) / 211], (16073 : ℚ) / 63, ⟨510, 18, (16 : ℚ) / 63⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (10 : ℚ) / 211], (31771 : ℚ) / 126, ⟨504, 18, (19 : ℚ) / 63⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269], (10171 : ℚ) / 40, ⟨508, 18, (11 : ℚ) / 20⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269], (41972 : ℚ) / 163, ⟨514, 18, (162 : ℚ) / 163⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (13 : ℚ) / 291], (54187 : ℚ) / 212, ⟨511, 18, (21 : ℚ) / 106⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (11 : ℚ) / 444, (11 : ℚ) / 333], (24601 : ℚ) / 96, ⟨512, 18, (25 : ℚ) / 48⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (7 : ℚ) / 429, (18 : ℚ) / 827, (24 : ℚ) / 827], (6623 : ℚ) / 26, ⟨509, 18, (6 : ℚ) / 13⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821], (19277 : ℚ) / 76, ⟨507, 18, (11 : ℚ) / 38⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (3 : ℚ) / 161, (17 : ℚ) / 652], (44955 : ℚ) / 178, ⟨505, 18, (10 : ℚ) / 89⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (41605 : ℚ) / 166, ⟨501, 18, (22 : ℚ) / 83⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913], (15781 : ℚ) / 64, ⟨493, 18, (5 : ℚ) / 32⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913], (23483 : ℚ) / 94, ⟨499, 18, (30 : ℚ) / 47⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (2 : ℚ) / 63], (88883 : ℚ) / 355, ⟨500, 18, (266 : ℚ) / 355⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (9 : ℚ) / 512, (3 : ℚ) / 128], (6453 : ℚ) / 26, ⟨496, 18, (5 : ℚ) / 13⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (7 : ℚ) / 610, (14 : ℚ) / 915, (56 : ℚ) / 2745], (28775 : ℚ) / 116, ⟨496, 18, (7 : ℚ) / 58⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (3 : ℚ) / 161], (12337 : ℚ) / 50, ⟨493, 18, (12 : ℚ) / 25⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269], (23710 : ℚ) / 97, ⟨488, 18, (84 : ℚ) / 97⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539], (10154 : ℚ) / 43, ⟨472, 18, (12 : ℚ) / 43⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539], (21719 : ℚ) / 89, ⟨488, 18, (6 : ℚ) / 89⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 223], (32885 : ℚ) / 138, ⟨476, 18, (41 : ℚ) / 69⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (8 : ℚ) / 653, (14 : ℚ) / 857], (9826 : ℚ) / 41, ⟨479, 18, (13 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (9 : ℚ) / 1144, (3 : ℚ) / 286, (2 : ℚ) / 143], (20542 : ℚ) / 85, ⟨483, 18, (29 : ℚ) / 85⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913], (17400 : ℚ) / 73, ⟨476, 18, (52 : ℚ) / 73⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649], (5248 : ℚ) / 23, ⟨456, 18, (8 : ℚ) / 23⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649], (17692 : ℚ) / 77, ⟨459, 18, (41 : ℚ) / 77⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 583], (30211 : ℚ) / 132, ⟨457, 18, (49 : ℚ) / 66⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 243, (8 : ℚ) / 729], (21351 : ℚ) / 92, ⟨464, 18, (7 : ℚ) / 46⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537], (22543 : ℚ) / 98, ⟨460, 18, (3 : ℚ) / 49⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[25/16, 13/8]` (`B ≤ 265.3446`). -/
theorem cells_13_G_baseLcm_i5_ok :
            cells_13_G_baseLcm_i5.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i6 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603, (17 : ℚ) / 329, (35 : ℚ) / 508], (36089 : ℚ) / 136, ⟨530, 18, (49 : ℚ) / 68⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (13 : ℚ) / 385, (19 : ℚ) / 422, (29 : ℚ) / 483], (27435 : ℚ) / 104, ⟨527, 18, (31 : ℚ) / 52⟩⟩,
  ⟨3, 9, 60, (4056000 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (8 : ℚ) / 345, (3 : ℚ) / 97, (4 : ℚ) / 97, (19 : ℚ) / 336], (10713 : ℚ) / 41, ⟨522, 18, (24 : ℚ) / 41⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 32453, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (1600225 : ℚ) / 13608721, (1782225 : ℚ) / 10233601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103, (7 : ℚ) / 185, (19 : ℚ) / 336], (17732 : ℚ) / 69, ⟨513, 18, (67 : ℚ) / 69⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420], (34759 : ℚ) / 136, ⟨511, 18, (11 : ℚ) / 68⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (1600225 : ℚ) / 13608721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603, (21 : ℚ) / 328], (8351 : ℚ) / 32, ⟨521, 18, (15 : ℚ) / 16⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (10 : ℚ) / 253, (35 : ℚ) / 664], (45679 : ℚ) / 176, ⟨519, 18, (7 : ℚ) / 88⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 284, (7 : ℚ) / 213, (13 : ℚ) / 272], (21179 : ℚ) / 82, ⟨516, 18, (23 : ℚ) / 41⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (5 : ℚ) / 308, (5 : ℚ) / 231, (11 : ℚ) / 381, (13 : ℚ) / 272], (8015 : ℚ) / 31, ⟨517, 18, (3 : ℚ) / 31⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103, (13 : ℚ) / 272], (25229 : ℚ) / 98, ⟨514, 18, (43 : ℚ) / 49⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 257, (8 : ℚ) / 771, (18 : ℚ) / 1301, (24 : ℚ) / 1301, (11 : ℚ) / 420, (13 : ℚ) / 272], (20411 : ℚ) / 80, ⟨510, 18, (11 : ℚ) / 40⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420, (13 : ℚ) / 272], (30761 : ℚ) / 122, ⟨504, 18, (17 : ℚ) / 61⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603], (8399 : ℚ) / 33, ⟨509, 18, (1 : ℚ) / 33⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603], (30413 : ℚ) / 118, ⟨515, 18, (28 : ℚ) / 59⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (41 : ℚ) / 923], (14578 : ℚ) / 57, ⟨511, 18, (29 : ℚ) / 57⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 284, (7 : ℚ) / 213], (25898 : ℚ) / 101, ⟨512, 18, (84 : ℚ) / 101⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (5 : ℚ) / 308, (5 : ℚ) / 231, (11 : ℚ) / 381], (21921 : ℚ) / 86, ⟨509, 18, (34 : ℚ) / 43⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103], (3553 : ℚ) / 14, ⟨507, 18, (4 : ℚ) / 7⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 257, (8 : ℚ) / 771, (18 : ℚ) / 1301, (24 : ℚ) / 1301, (11 : ℚ) / 420], (9353 : ℚ) / 37, ⟨505, 18, (21 : ℚ) / 37⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420], (17057 : ℚ) / 68, ⟨501, 18, (23 : ℚ) / 34⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535], (13815 : ℚ) / 56, ⟨493, 18, (11 : ℚ) / 28⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535], (3999 : ℚ) / 16, ⟨499, 18, (7 : ℚ) / 8⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (12 : ℚ) / 383], (12778 : ℚ) / 51, ⟨501, 18, (5 : ℚ) / 51⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (15 : ℚ) / 863, (7 : ℚ) / 302], (91411 : ℚ) / 368, ⟨496, 18, (147 : ℚ) / 184⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 793, (12 : ℚ) / 793, (9 : ℚ) / 446], (9931 : ℚ) / 40, ⟨496, 18, (11 : ℚ) / 20⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 257, (8 : ℚ) / 771, (18 : ℚ) / 1301, (24 : ℚ) / 1301], (72617 : ℚ) / 294, ⟨493, 18, (146 : ℚ) / 147⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603], (65571 : ℚ) / 268, ⟨489, 18, (45 : ℚ) / 134⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433], (21733 : ℚ) / 92, ⟨472, 18, (21 : ℚ) / 46⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433], (11962 : ℚ) / 49, ⟨488, 18, (12 : ℚ) / 49⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (5 : ℚ) / 224], (27653 : ℚ) / 116, ⟨476, 18, (45 : ℚ) / 58⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (10 : ℚ) / 821, (7 : ℚ) / 431], (22535 : ℚ) / 94, ⟨479, 18, (22 : ℚ) / 47⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 511, (5 : ℚ) / 479, (6 : ℚ) / 431], (31913 : ℚ) / 132, ⟨483, 18, (35 : ℚ) / 66⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535], (31001 : ℚ) / 130, ⟨476, 18, (61 : ℚ) / 65⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819], (31953 : ℚ) / 140, ⟨456, 18, (33 : ℚ) / 70⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819], (14709 : ℚ) / 64, ⟨459, 18, (21 : ℚ) / 32⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 326], (23807 : ℚ) / 104, ⟨457, 18, (43 : ℚ) / 52⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 733, (5 : ℚ) / 458], (12768 : ℚ) / 55, ⟨464, 18, (16 : ℚ) / 55⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805], (26233 : ℚ) / 114, ⟨460, 18, (13 : ℚ) / 57⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 27/16]` (`B ≤ 265.3603`). -/
theorem cells_13_G_baseLcm_i6_ok :
            cells_13_G_baseLcm_i6.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i7 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555], (16453 : ℚ) / 62, ⟨530, 18, (23 : ℚ) / 31⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385], (13984 : ℚ) / 53, ⟨527, 18, (37 : ℚ) / 53⟩⟩,
  ⟨3, 9, 60, (156000 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (105073 : ℚ) / 402, ⟨522, 18, (151 : ℚ) / 201⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 1301, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (17989 : ℚ) / 70, ⟨513, 18, (34 : ℚ) / 35⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 9987, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (10733 : ℚ) / 42, ⟨511, 18, (2 : ℚ) / 21⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 9987, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (377407 : ℚ) / 1446, ⟨522, 18, (1 : ℚ) / 723⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (14 : ℚ) / 353, (11 : ℚ) / 208], (12713 : ℚ) / 49, ⟨518, 18, (44 : ℚ) / 49⟩⟩,
  ⟨4, 8, 516, (5813600 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458, (4 : ℚ) / 83], (29947 : ℚ) / 116, ⟨516, 18, (19 : ℚ) / 58⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557, (4 : ℚ) / 83], (37207 : ℚ) / 144, ⟨516, 18, (55 : ℚ) / 72⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (4 : ℚ) / 83], (5917 : ℚ) / 23, ⟨514, 18, (12 : ℚ) / 23⟩⟩,
  ⟨4, 8, 999, (11255400 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (16064 : ℚ) / 63, ⟨509, 18, (61 : ℚ) / 63⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (62515 : ℚ) / 248, ⟨504, 18, (19 : ℚ) / 124⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[27/16, 7/4]` (`B ≤ 265.371`). -/
theorem cells_13_G_baseLcm_i7_ok :
            cells_13_G_baseLcm_i7.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i8 : List CellRow := [
  ⟨3, 9, 57, (1284400 : ℚ) / 11901, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 98, (10 : ℚ) / 147], (15660 : ℚ) / 59, ⟨530, 18, (50 : ℚ) / 59⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (18 : ℚ) / 539, (24 : ℚ) / 539, (32 : ℚ) / 539], (30613 : ℚ) / 116, ⟨527, 18, (47 : ℚ) / 58⟩⟩,
  ⟨3, 9, 60, (1352000 : ℚ) / 11901, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (6 : ℚ) / 263, (8 : ℚ) / 263, (32 : ℚ) / 789, (11 : ℚ) / 195], (26143 : ℚ) / 100, ⟨522, 18, (43 : ℚ) / 50⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (13 : ℚ) / 350, (11 : ℚ) / 195], (14656 : ℚ) / 57, ⟨514, 18, (14 : ℚ) / 57⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (6905 : ℚ) / 27, ⟨511, 18, (13 : ℚ) / 27⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494, (25 : ℚ) / 399], (24021 : ℚ) / 92, ⟨522, 18, (9 : ℚ) / 46⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (6 : ℚ) / 151, (8 : ℚ) / 151], (38399 : ℚ) / 148, ⟨518, 18, (67 : ℚ) / 74⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (5 : ℚ) / 206, (10 : ℚ) / 309, (12 : ℚ) / 245], (23239 : ℚ) / 90, ⟨516, 18, (19 : ℚ) / 45⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 313, (15 : ℚ) / 704, (5 : ℚ) / 176, (12 : ℚ) / 245], (35151 : ℚ) / 136, ⟨516, 18, (63 : ℚ) / 68⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (12 : ℚ) / 245], (15957 : ℚ) / 62, ⟨514, 18, (23 : ℚ) / 31⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588, (5 : ℚ) / 196, (12 : ℚ) / 245], (11476 : ℚ) / 45, ⟨510, 18, (2 : ℚ) / 45⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (3 : ℚ) / 583, (4 : ℚ) / 583, (7 : ℚ) / 765, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196, (12 : ℚ) / 245], (14879 : ℚ) / 59, ⟨504, 18, (22 : ℚ) / 59⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494], (15047 : ℚ) / 59, ⟨510, 18, (4 : ℚ) / 59⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494], (11105 : ℚ) / 43, ⟨516, 18, (22 : ℚ) / 43⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (8 : ℚ) / 183], (41019 : ℚ) / 160, ⟨512, 18, (59 : ℚ) / 80⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (5 : ℚ) / 206, (10 : ℚ) / 309], (7197 : ℚ) / 28, ⟨514, 18, (1 : ℚ) / 14⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 313, (15 : ℚ) / 704, (5 : ℚ) / 176], (145890 : ℚ) / 571, ⟨510, 18, (570 : ℚ) / 571⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572], (35617 : ℚ) / 140, ⟨508, 18, (57 : ℚ) / 70⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588, (5 : ℚ) / 196], (37497 : ℚ) / 148, ⟨506, 18, (53 : ℚ) / 74⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(2 : ℚ) / 2651, (3 : ℚ) / 583, (4 : ℚ) / 583, (7 : ℚ) / 765, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (11824 : ℚ) / 47, ⟨503, 18, (7 : ℚ) / 47⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155], (7169 : ℚ) / 29, ⟨494, 18, (12 : ℚ) / 29⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155], (16780 : ℚ) / 67, ⟨500, 18, (60 : ℚ) / 67⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (15 : ℚ) / 482], (19579 : ℚ) / 78, ⟨502, 18, (1 : ℚ) / 39⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (12 : ℚ) / 697, (9 : ℚ) / 392], (22891 : ℚ) / 92, ⟨497, 18, (29 : ℚ) / 46⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 89, (4 : ℚ) / 267, (16 : ℚ) / 801], (18153 : ℚ) / 73, ⟨497, 18, (25 : ℚ) / 73⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588], (155367 : ℚ) / 628, ⟨494, 18, (251 : ℚ) / 314⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(2 : ℚ) / 2651, (3 : ℚ) / 583, (4 : ℚ) / 583, (7 : ℚ) / 765, (2 : ℚ) / 155, (9 : ℚ) / 494], (25259 : ℚ) / 103, ⟨490, 18, (48 : ℚ) / 103⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552], (12779 : ℚ) / 54, ⟨473, 18, (8 : ℚ) / 27⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552], (14428 : ℚ) / 59, ⟨489, 18, (5 : ℚ) / 59⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (11 : ℚ) / 501], (11223 : ℚ) / 47, ⟨477, 18, (27 : ℚ) / 47⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 417, (11 : ℚ) / 688], (6964 : ℚ) / 29, ⟨480, 18, (8 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 389, (4 : ℚ) / 389, (12 : ℚ) / 875], (20829 : ℚ) / 86, ⟨484, 18, (17 : ℚ) / 43⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(2 : ℚ) / 2651, (3 : ℚ) / 583, (4 : ℚ) / 583, (7 : ℚ) / 765, (2 : ℚ) / 155], (18405 : ℚ) / 77, ⟨478, 18, (4 : ℚ) / 77⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163], (8227 : ℚ) / 36, ⟨457, 18, (1 : ℚ) / 18⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 1163], (5753 : ℚ) / 25, ⟨460, 18, (6 : ℚ) / 25⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (3 : ℚ) / 199], (25444 : ℚ) / 111, ⟨458, 18, (50 : ℚ) / 111⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (11 : ℚ) / 1365, (15 : ℚ) / 1396], (26039 : ℚ) / 112, ⟨464, 18, (55 : ℚ) / 56⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(2 : ℚ) / 2651, (3 : ℚ) / 583, (4 : ℚ) / 583, (7 : ℚ) / 765], (40121 : ℚ) / 174, ⟨461, 18, (14 : ℚ) / 87⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/4, 29/16]` (`B ≤ 265.4237`). -/
theorem cells_13_G_baseLcm_i8_ok :
            cells_13_G_baseLcm_i8.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i9 : List CellRow := [
  ⟨3, 9, 57, (59280 : ℚ) / 581, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (9 : ℚ) / 499, (13 : ℚ) / 258, (26 : ℚ) / 387], (10882 : ℚ) / 41, ⟨530, 18, (34 : ℚ) / 41⟩⟩,
  ⟨3, 9, 63, (9360 : ℚ) / 83, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (19 : ℚ) / 576, (19 : ℚ) / 432, (19 : ℚ) / 324], (54893 : ℚ) / 208, ⟨527, 18, (85 : ℚ) / 104⟩⟩,
  ⟨3, 9, 60, (62400 : ℚ) / 581, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (3 : ℚ) / 133, (4 : ℚ) / 133, (15 : ℚ) / 374, (36 : ℚ) / 647], (43399 : ℚ) / 166, ⟨522, 18, (73 : ℚ) / 83⟩⟩,
  ⟨3, 9, 63, (9360 : ℚ) / 83, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (2025 : ℚ) / 17689, (1771561 : ℚ) / 10413529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424, (4 : ℚ) / 109, (36 : ℚ) / 647], (19023 : ℚ) / 74, ⟨514, 18, (5 : ℚ) / 37⟩⟩,
  ⟨4, 8, 55, (232375 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436], (18670 : ℚ) / 73, ⟨511, 18, (37 : ℚ) / 73⟩⟩,
  ⟨4, 8, 308, (185900 : ℚ) / 193, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (2025 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (9 : ℚ) / 499, (13 : ℚ) / 210], (24545 : ℚ) / 94, ⟨522, 18, (11 : ℚ) / 47⟩⟩,
  ⟨4, 8, 441, (266175 : ℚ) / 193, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (11 : ℚ) / 276, (11 : ℚ) / 207], (36819 : ℚ) / 142, ⟨518, 18, (41 : ℚ) / 71⟩⟩,
  ⟨4, 8, 516, (2180100 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (11 : ℚ) / 458, (9 : ℚ) / 281, (10 : ℚ) / 201], (17806 : ℚ) / 69, ⟨516, 18, (8 : ℚ) / 69⟩⟩,
  ⟨4, 8, 729, (3080025 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604, (10 : ℚ) / 201], (16792 : ℚ) / 65, ⟨516, 18, (44 : ℚ) / 65⟩⟩,
  ⟨4, 8, 891, (3764475 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424, (10 : ℚ) / 201], (21087 : ℚ) / 82, ⟨514, 18, (13 : ℚ) / 41⟩⟩,
  ⟨4, 8, 999, (4220775 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 918, (3 : ℚ) / 295, (4 : ℚ) / 295, (13 : ℚ) / 719, (11 : ℚ) / 436, (10 : ℚ) / 201], (25741 : ℚ) / 101, ⟨509, 18, (73 : ℚ) / 101⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 1351, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 589, (4 : ℚ) / 589, (7 : ℚ) / 773, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436, (10 : ℚ) / 201], (12097 : ℚ) / 48, ⟨504, 18, (1 : ℚ) / 24⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (9 : ℚ) / 499], (57171 : ℚ) / 224, ⟨510, 18, (51 : ℚ) / 112⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (9 : ℚ) / 499], (51173 : ℚ) / 198, ⟨516, 18, (89 : ℚ) / 99⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313, (17 : ℚ) / 393], (43103 : ℚ) / 168, ⟨513, 18, (11 : ℚ) / 84⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (11 : ℚ) / 458, (9 : ℚ) / 281], (40129 : ℚ) / 156, ⟨514, 18, (37 : ℚ) / 78⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (6 : ℚ) / 379, (8 : ℚ) / 379, (17 : ℚ) / 604], (12275 : ℚ) / 48, ⟨511, 18, (11 : ℚ) / 24⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 457, (11 : ℚ) / 754, (5 : ℚ) / 257, (11 : ℚ) / 424], (31055 : ℚ) / 122, ⟨509, 18, (6 : ℚ) / 61⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 918, (3 : ℚ) / 295, (4 : ℚ) / 295, (13 : ℚ) / 719, (11 : ℚ) / 436], (34483 : ℚ) / 136, ⟨507, 18, (7 : ℚ) / 68⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601, (1404225 : ℚ) / 18054001], [(1 : ℚ) / 1283, (3 : ℚ) / 589, (4 : ℚ) / 589, (7 : ℚ) / 773, (4 : ℚ) / 313, (9 : ℚ) / 499, (11 : ℚ) / 436], (37261 : ℚ) / 148, ⟨503, 18, (39 : ℚ) / 74⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313], (46499 : ℚ) / 188, ⟨494, 18, (63 : ℚ) / 94⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (4 : ℚ) / 313], (39591 : ℚ) / 158, ⟨501, 18, (12 : ℚ) / 79⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332, (9 : ℚ) / 292], (19589 : ℚ) / 78, ⟨502, 18, (11 : ℚ) / 39⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (9 : ℚ) / 527, (11 : ℚ) / 483], (25146 : ℚ) / 101, ⟨497, 18, (95 : ℚ) / 101⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (16 : ℚ) / 1439, (64 : ℚ) / 4317, (39 : ℚ) / 1973], (12188 : ℚ) / 49, ⟨497, 18, (23 : ℚ) / 49⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 918, (3 : ℚ) / 295, (4 : ℚ) / 295, (13 : ℚ) / 719], (23267 : ℚ) / 94, ⟨495, 18, (2 : ℚ) / 47⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209, (4761 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 589, (4 : ℚ) / 589, (7 : ℚ) / 773, (4 : ℚ) / 313, (9 : ℚ) / 499], (4907 : ℚ) / 20, ⟨490, 18, (7 : ℚ) / 10⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332], (55391 : ℚ) / 234, ⟨473, 18, (50 : ℚ) / 117⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (3 : ℚ) / 332], (12475 : ℚ) / 51, ⟨489, 18, (11 : ℚ) / 51⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (1026169 : ℚ) / 29735209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882, (6 : ℚ) / 275], (9794 : ℚ) / 41, ⟨477, 18, (31 : ℚ) / 41⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (3 : ℚ) / 253, (4 : ℚ) / 253], (42265 : ℚ) / 176, ⟨480, 18, (25 : ℚ) / 88⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (12 : ℚ) / 1571, (16 : ℚ) / 1571, (64 : ℚ) / 4713], (28585 : ℚ) / 118, ⟨484, 18, (29 : ℚ) / 59⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481, (1026169 : ℚ) / 29735209], [(1 : ℚ) / 1283, (3 : ℚ) / 589, (4 : ℚ) / 589, (7 : ℚ) / 773, (4 : ℚ) / 313], (27733 : ℚ) / 116, ⟨478, 18, (9 : ℚ) / 58⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882], (26515 : ℚ) / 116, ⟨457, 18, (9 : ℚ) / 58⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (11 : ℚ) / 1882], (23017 : ℚ) / 100, ⟨460, 18, (17 : ℚ) / 50⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (4225 : ℚ) / 194481], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 336], (36667 : ℚ) / 160, ⟨458, 18, (27 : ℚ) / 80⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 1003, (32 : ℚ) / 3009], (29293 : ℚ) / 126, ⟨464, 18, (61 : ℚ) / 63⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (156025 : ℚ) / 12299049, (4225 : ℚ) / 194481], [(1 : ℚ) / 1283, (3 : ℚ) / 589, (4 : ℚ) / 589, (7 : ℚ) / 773], (16601 : ℚ) / 72, ⟨461, 18, (5 : ℚ) / 36⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[29/16, 31/16]` (`B ≤ 265.4146`). -/
theorem cells_13_G_baseLcm_i9_ok :
            cells_13_G_baseLcm_i9.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i10 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 42103, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (5 : ℚ) / 284, (15 : ℚ) / 301, (20 : ℚ) / 301], (33973 : ℚ) / 128, ⟨530, 18, (53 : ℚ) / 64⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 42103, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (10 : ℚ) / 307, (40 : ℚ) / 921, (15 : ℚ) / 259], (23219 : ℚ) / 88, ⟨527, 18, (31 : ℚ) / 44⟩⟩,
  ⟨3, 9, 60, (4056000 : ℚ) / 42103, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (9 : ℚ) / 403, (12 : ℚ) / 403, (16 : ℚ) / 403, (9 : ℚ) / 164], (27187 : ℚ) / 104, ⟨522, 18, (43 : ℚ) / 52⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 42103, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (395641 : ℚ) / 3493161, (1766241 : ℚ) / 10504081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (17 : ℚ) / 469, (9 : ℚ) / 164], (16445 : ℚ) / 64, ⟨513, 18, (29 : ℚ) / 32⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 11643, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397], (27631 : ℚ) / 108, ⟨511, 18, (37 : ℚ) / 54⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 11643, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (395641 : ℚ) / 3493161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (5 : ℚ) / 284, (18 : ℚ) / 293], (28737 : ℚ) / 110, ⟨522, 18, (27 : ℚ) / 55⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 3881, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (1 : ℚ) / 25, (4 : ℚ) / 75], (12699 : ℚ) / 49, ⟨518, 18, (16 : ℚ) / 49⟩⟩,
  ⟨4, 8, 516, (5813600 : ℚ) / 3881, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (1 : ℚ) / 42, (2 : ℚ) / 63, (14 : ℚ) / 277], (40761 : ℚ) / 158, ⟨515, 18, (76 : ℚ) / 79⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 3881, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (11 : ℚ) / 702, (7 : ℚ) / 335, (9 : ℚ) / 323, (14 : ℚ) / 277], (10587 : ℚ) / 41, ⟨516, 18, (18 : ℚ) / 41⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 3881, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208, (14 : ℚ) / 277], (49343 : ℚ) / 192, ⟨513, 18, (95 : ℚ) / 96⟩⟩,
  ⟨4, 8, 999, (11255400 : ℚ) / 3881, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730, (10 : ℚ) / 397, (14 : ℚ) / 277], (32617 : ℚ) / 128, ⟨509, 18, (41 : ℚ) / 64⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3881, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 994, (10 : ℚ) / 1491, (17 : ℚ) / 1901, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397, (14 : ℚ) / 277], (11091 : ℚ) / 44, ⟨504, 18, (3 : ℚ) / 22⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (5 : ℚ) / 284], (25579 : ℚ) / 100, ⟨511, 18, (29 : ℚ) / 50⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (5 : ℚ) / 284], (21239 : ℚ) / 82, ⟨518, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627, (11 : ℚ) / 257], (32387 : ℚ) / 126, ⟨514, 18, (5 : ℚ) / 63⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (1 : ℚ) / 42, (2 : ℚ) / 63], (17269 : ℚ) / 67, ⟨515, 18, (33 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (11 : ℚ) / 702, (7 : ℚ) / 335, (9 : ℚ) / 323], (13066 : ℚ) / 51, ⟨512, 18, (20 : ℚ) / 51⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (31 : ℚ) / 1208], (27027 : ℚ) / 106, ⟨509, 18, (50 : ℚ) / 53⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730, (10 : ℚ) / 397], (7877 : ℚ) / 31, ⟨508, 18, (6 : ℚ) / 31⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569, (28561 : ℚ) / 370881], [(2 : ℚ) / 2651, (5 : ℚ) / 994, (10 : ℚ) / 1491, (17 : ℚ) / 1901, (8 : ℚ) / 627, (5 : ℚ) / 284, (10 : ℚ) / 397], (17163 : ℚ) / 68, ⟨504, 18, (27 : ℚ) / 34⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627], (25765 : ℚ) / 104, ⟨495, 18, (25 : ℚ) / 52⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (8 : ℚ) / 627], (13553 : ℚ) / 54, ⟨501, 18, (26 : ℚ) / 27⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677, (13 : ℚ) / 428], (49823 : ℚ) / 198, ⟨503, 18, (26 : ℚ) / 99⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (15 : ℚ) / 892, (5 : ℚ) / 223], (63857 : ℚ) / 256, ⟨498, 18, (113 : ℚ) / 128⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 640, (7 : ℚ) / 480, (7 : ℚ) / 360], (39373 : ℚ) / 158, ⟨498, 18, (31 : ℚ) / 79⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730], (22077 : ℚ) / 89, ⟨496, 18, (10 : ℚ) / 89⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089, (1212201 : ℚ) / 23396569], [(2 : ℚ) / 2651, (5 : ℚ) / 994, (10 : ℚ) / 1491, (17 : ℚ) / 1901, (8 : ℚ) / 627, (5 : ℚ) / 284], (27549 : ℚ) / 112, ⟨491, 18, (53 : ℚ) / 56⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677], (36989 : ℚ) / 156, ⟨474, 18, (17 : ℚ) / 78⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (6 : ℚ) / 677], (78401 : ℚ) / 320, ⟨490, 18, (1 : ℚ) / 160⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (1022121 : ℚ) / 29888089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349, (4 : ℚ) / 185], (8133 : ℚ) / 34, ⟨478, 18, (7 : ℚ) / 17⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 597, (27 : ℚ) / 1727], (94729 : ℚ) / 394, ⟨480, 18, (169 : ℚ) / 197⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 529, (11 : ℚ) / 1091, (13 : ℚ) / 967], (2911 : ℚ) / 12, ⟨485, 18, (1 : ℚ) / 6⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025, (1022121 : ℚ) / 29888089], [(2 : ℚ) / 2651, (5 : ℚ) / 994, (10 : ℚ) / 1491, (17 : ℚ) / 1901, (8 : ℚ) / 627], (38327 : ℚ) / 160, ⟨479, 18, (7 : ℚ) / 80⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349], (28377 : ℚ) / 124, ⟨457, 18, (43 : ℚ) / 62⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 349], (9448 : ℚ) / 41, ⟨460, 18, (36 : ℚ) / 41⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (822649 : ℚ) / 38378025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (13 : ℚ) / 891], (46117 : ℚ) / 201, ⟨458, 18, (176 : ℚ) / 201⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 382, (2 : ℚ) / 191], (22817 : ℚ) / 98, ⟨465, 18, (32 : ℚ) / 49⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (38809 : ℚ) / 3087049, (822649 : ℚ) / 38378025], [(2 : ℚ) / 2651, (5 : ℚ) / 994, (10 : ℚ) / 1491, (17 : ℚ) / 1901], (9241 : ℚ) / 40, ⟨462, 18, (1 : ℚ) / 20⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[31/16, 33/16]` (`B ≤ 265.4141`). -/
theorem cells_13_G_baseLcm_i10_ok :
            cells_13_G_baseLcm_i10.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i11 : List CellRow := [
  ⟨3, 9, 57, (642200 : ℚ) / 7791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 223, (44 : ℚ) / 669], (27595 : ℚ) / 104, ⟨530, 18, (35 : ℚ) / 52⟩⟩,
  ⟨3, 9, 63, (33800 : ℚ) / 371, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (1 : ℚ) / 31, (4 : ℚ) / 93, (16 : ℚ) / 279], (39041 : ℚ) / 148, ⟨527, 18, (43 : ℚ) / 74⟩⟩,
  ⟨3, 9, 60, (676000 : ℚ) / 7791, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (13 : ℚ) / 592, (7 : ℚ) / 239, (28 : ℚ) / 717, (11 : ℚ) / 201], (83627 : ℚ) / 320, ⟨522, 18, (107 : ℚ) / 160⟩⟩,
  ⟨3, 9, 63, (33800 : ℚ) / 371, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (1575025 : ℚ) / 14130081, (1760929 : ℚ) / 10595025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713, (10 : ℚ) / 281, (11 : ℚ) / 201], (156155 : ℚ) / 608, ⟨513, 18, (203 : ℚ) / 304⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444], (14078 : ℚ) / 55, ⟨511, 18, (51 : ℚ) / 55⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (1575025 : ℚ) / 14130081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (6 : ℚ) / 343, (16 : ℚ) / 265], (9148 : ℚ) / 35, ⟨522, 18, (26 : ℚ) / 35⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (6 : ℚ) / 149, (8 : ℚ) / 149], (37821 : ℚ) / 146, ⟨518, 18, (7 : ℚ) / 73⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (14 : ℚ) / 597, (55 : ℚ) / 1759, (14 : ℚ) / 271], (17533 : ℚ) / 68, ⟨515, 18, (23 : ℚ) / 34⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 389, (8 : ℚ) / 389, (32 : ℚ) / 1167, (14 : ℚ) / 271], (29935 : ℚ) / 116, ⟨516, 18, (7 : ℚ) / 58⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713, (14 : ℚ) / 271], (18491 : ℚ) / 72, ⟨513, 18, (23 : ℚ) / 36⟩⟩,
  ⟨4, 8, 999, (67532400 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 946, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (11 : ℚ) / 444, (14 : ℚ) / 271], (55019 : ℚ) / 216, ⟨509, 18, (47 : ℚ) / 108⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 24979, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (3 : ℚ) / 605, (4 : ℚ) / 605, (5 : ℚ) / 567, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444, (14 : ℚ) / 271], (19157 : ℚ) / 76, ⟨504, 18, (5 : ℚ) / 38⟩⟩,
  ⟨5, 7, 1345, (363688 : ℚ) / 59, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (6 : ℚ) / 343], (45079 : ℚ) / 176, ⟨512, 18, (23 : ℚ) / 88⟩⟩,
  ⟨5, 7, 2208, (2985216 : ℚ) / 295, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (6 : ℚ) / 343], (40459 : ℚ) / 156, ⟨518, 18, (55 : ℚ) / 78⟩⟩,
  ⟨5, 7, 3963, (5357976 : ℚ) / 295, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724, (20 : ℚ) / 473], (43761 : ℚ) / 170, ⟨514, 18, (71 : ℚ) / 85⟩⟩,
  ⟨5, 7, 6115, (1653496 : ℚ) / 59, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (14 : ℚ) / 597, (55 : ℚ) / 1759], (10581 : ℚ) / 41, ⟨516, 18, (6 : ℚ) / 41⟩⟩,
  ⟨5, 7, 6561, (8870472 : ℚ) / 295, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 389, (8 : ℚ) / 389, (32 : ℚ) / 1167], (19751 : ℚ) / 77, ⟨513, 18, (1 : ℚ) / 77⟩⟩,
  ⟨5, 7, 8019, (10841688 : ℚ) / 295, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (10 : ℚ) / 939, (19 : ℚ) / 1338, (27 : ℚ) / 1426, (18 : ℚ) / 713], (16337 : ℚ) / 64, ⟨510, 18, (17 : ℚ) / 32⟩⟩,
  ⟨5, 7, 10981, (14846312 : ℚ) / 295, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 946, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57, (11 : ℚ) / 444], (10433 : ℚ) / 41, ⟨508, 18, (38 : ℚ) / 41⟩⟩,
  ⟨5, 7, 13609, (18399368 : ℚ) / 295, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041, (87025 : ℚ) / 1147041], [(2 : ℚ) / 2651, (3 : ℚ) / 605, (4 : ℚ) / 605, (5 : ℚ) / 567, (9 : ℚ) / 724, (6 : ℚ) / 343, (11 : ℚ) / 444], (46527 : ℚ) / 184, ⟨505, 18, (67 : ℚ) / 92⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724], (48641 : ℚ) / 196, ⟨496, 18, (33 : ℚ) / 98⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (9 : ℚ) / 724], (5531 : ℚ) / 22, ⟨502, 18, (9 : ℚ) / 11⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151, (12 : ℚ) / 401], (18647 : ℚ) / 74, ⟨503, 18, (36 : ℚ) / 37⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (7 : ℚ) / 423, (13 : ℚ) / 589], (32471 : ℚ) / 130, ⟨499, 18, (36 : ℚ) / 65⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (12 : ℚ) / 1115, (16 : ℚ) / 1115, (34 : ℚ) / 1777], (22955 : ℚ) / 92, ⟨499, 18, (1 : ℚ) / 46⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 946, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57], (57639 : ℚ) / 232, ⟨496, 18, (103 : ℚ) / 116⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025, (301401 : ℚ) / 5900041], [(2 : ℚ) / 2651, (3 : ℚ) / 605, (4 : ℚ) / 605, (5 : ℚ) / 567, (9 : ℚ) / 724, (6 : ℚ) / 343], (3204 : ℚ) / 13, ⟨492, 18, (12 : ℚ) / 13⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151], (11631 : ℚ) / 49, ⟨474, 18, (36 : ℚ) / 49⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (10 : ℚ) / 1151], (21583 : ℚ) / 88, ⟨490, 18, (23 : ℚ) / 44⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (1014049 : ℚ) / 30195025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178, (14 : ℚ) / 663], (10777 : ℚ) / 45, ⟨478, 18, (44 : ℚ) / 45⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 349, (16 : ℚ) / 1047], (9629 : ℚ) / 40, ⟨481, 18, (9 : ℚ) / 20⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (10 : ℚ) / 1349, (23 : ℚ) / 2327, (92 : ℚ) / 6981], (16765 : ℚ) / 69, ⟨485, 18, (65 : ℚ) / 69⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729, (1014049 : ℚ) / 30195025], [(2 : ℚ) / 2651, (3 : ℚ) / 605, (4 : ℚ) / 605, (5 : ℚ) / 567, (9 : ℚ) / 724], (24479 : ℚ) / 102, ⟨479, 18, (50 : ℚ) / 51⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178], (28393 : ℚ) / 124, ⟨457, 18, (59 : ℚ) / 62⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (1 : ℚ) / 178], (10145 : ℚ) / 44, ⟨461, 18, (3 : ℚ) / 22⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (12769 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (8 : ℚ) / 559], (36271 : ℚ) / 158, ⟨459, 18, (10 : ℚ) / 79⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 388, (1 : ℚ) / 97], (16079 : ℚ) / 69, ⟨466, 18, (4 : ℚ) / 69⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (12769 : ℚ) / 603729], [(2 : ℚ) / 2651, (3 : ℚ) / 605, (4 : ℚ) / 605, (5 : ℚ) / 567], (9946 : ℚ) / 43, ⟨462, 18, (26 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[33/16, 9/4]` (`B ≤ 265.3365`). -/
theorem cells_13_G_baseLcm_i11_ok :
            cells_13_G_baseLcm_i11.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i12 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 2089, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (29 : ℚ) / 594, (58 : ℚ) / 891], (31263 : ℚ) / 118, ⟨529, 18, (52 : ℚ) / 59⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 2089, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (14 : ℚ) / 439, (29 : ℚ) / 682, (11 : ℚ) / 194], (25285 : ℚ) / 96, ⟨526, 18, (37 : ℚ) / 48⟩⟩,
  ⟨3, 9, 60, (156000 : ℚ) / 2089, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (42 : ℚ) / 1931, (56 : ℚ) / 1931, (65 : ℚ) / 1681, (19 : ℚ) / 352], (27133 : ℚ) / 104, ⟨521, 18, (41 : ℚ) / 52⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 2089, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (32041 : ℚ) / 290521, (1755625 : ℚ) / 10686361], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (7 : ℚ) / 197, (19 : ℚ) / 352], (15383 : ℚ) / 60, ⟨512, 18, (23 : ℚ) / 30⟩⟩,
  ⟨4, 8, 55, (929500 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (8444 : ℚ) / 33, ⟨511, 18, (25 : ℚ) / 33⟩⟩,
  ⟨4, 8, 308, (5205200 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (32041 : ℚ) / 290521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683, (13 : ℚ) / 217], (19331 : ℚ) / 74, ⟨522, 18, (17 : ℚ) / 37⟩⟩,
  ⟨4, 8, 441, (7452900 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (7 : ℚ) / 173, (28 : ℚ) / 519], (21213 : ℚ) / 82, ⟨517, 18, (16 : ℚ) / 41⟩⟩,
  ⟨4, 8, 516, (8720400 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812, (17 : ℚ) / 322], (34507 : ℚ) / 134, ⟨515, 18, (2 : ℚ) / 67⟩⟩,
  ⟨4, 8, 729, (12320100 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593, (17 : ℚ) / 322], (15979 : ℚ) / 62, ⟨515, 18, (14 : ℚ) / 31⟩⟩,
  ⟨4, 8, 891, (15057900 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369, (17 : ℚ) / 322], (36931 : ℚ) / 144, ⟨512, 18, (67 : ℚ) / 72⟩⟩,
  ⟨4, 8, 999, (16883100 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108, (17 : ℚ) / 322], (50887 : ℚ) / 200, ⟨508, 18, (87 : ℚ) / 100⟩⟩,
  ⟨4, 8, 1053, (17795700 : ℚ) / 6889, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (32 : ℚ) / 3679, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108, (17 : ℚ) / 322], (21659 : ℚ) / 86, ⟨503, 18, (30 : ℚ) / 43⟩⟩,
  ⟨5, 7, 1345, (90922000 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (16636 : ℚ) / 65, ⟨511, 18, (57 : ℚ) / 65⟩⟩,
  ⟨5, 7, 2208, (149260800 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (29 : ℚ) / 1683], (27471 : ℚ) / 106, ⟨518, 18, (17 : ℚ) / 53⟩⟩,
  ⟨5, 7, 3963, (267898800 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408, (26 : ℚ) / 625], (7717 : ℚ) / 30, ⟨514, 18, (7 : ℚ) / 15⟩⟩,
  ⟨5, 7, 6115, (413374000 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (13 : ℚ) / 563, (25 : ℚ) / 812], (11863 : ℚ) / 46, ⟨515, 18, (18 : ℚ) / 23⟩⟩,
  ⟨5, 7, 6561, (443523600 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (9 : ℚ) / 593, (12 : ℚ) / 593, (16 : ℚ) / 593], (30245 : ℚ) / 118, ⟨512, 18, (37 : ℚ) / 59⟩⟩,
  ⟨5, 7, 8019, (542084400 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 859, (12 : ℚ) / 859, (16 : ℚ) / 859, (34 : ℚ) / 1369], (33667 : ℚ) / 132, ⟨510, 18, (7 : ℚ) / 66⟩⟩,
  ⟨5, 7, 10981, (742315600 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405, (27 : ℚ) / 1108], (22889 : ℚ) / 90, ⟨508, 18, (29 : ℚ) / 45⟩⟩,
  ⟨5, 7, 13609, (919968400 : ℚ) / 16271, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641, (1385329 : ℚ) / 18533025], [(2 : ℚ) / 2651, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (32 : ℚ) / 3679, (5 : ℚ) / 408, (29 : ℚ) / 1683, (27 : ℚ) / 1108], (17948 : ℚ) / 71, ⟨505, 18, (41 : ℚ) / 71⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (7704 : ℚ) / 31, ⟨497, 18, (1 : ℚ) / 31⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (5 : ℚ) / 408], (36253 : ℚ) / 144, ⟨503, 18, (37 : ℚ) / 72⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352, (10 : ℚ) / 339], (50467 : ℚ) / 200, ⟨504, 18, (67 : ℚ) / 100⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 491, (32 : ℚ) / 1473], (2251 : ℚ) / 9, ⟨500, 18, (2 : ℚ) / 9⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 850, (6 : ℚ) / 425, (8 : ℚ) / 425], (18987 : ℚ) / 76, ⟨499, 18, (25 : ℚ) / 38⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 686, (7 : ℚ) / 720, (7 : ℚ) / 540, (7 : ℚ) / 405], (1493 : ℚ) / 6, ⟨497, 18, (2 : ℚ) / 3⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641, (1199025 : ℚ) / 23804641], [(2 : ℚ) / 2651, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (32 : ℚ) / 3679, (5 : ℚ) / 408, (29 : ℚ) / 1683], (138767 : ℚ) / 562, ⟨493, 18, (234 : ℚ) / 281⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (10693 : ℚ) / 45, ⟨475, 18, (11 : ℚ) / 45⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 352], (29953 : ℚ) / 122, ⟨491, 18, (2 : ℚ) / 61⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908, (8 : ℚ) / 385], (40753 : ℚ) / 170, ⟨479, 18, (38 : ℚ) / 85⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 355, (16 : ℚ) / 1065], (18071 : ℚ) / 75, ⟨481, 18, (67 : ℚ) / 75⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (1 : ℚ) / 137, (4 : ℚ) / 411, (16 : ℚ) / 1233], (49141 : ℚ) / 202, ⟨486, 18, (55 : ℚ) / 101⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169, (63001 : ℚ) / 1901641], [(2 : ℚ) / 2651, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (32 : ℚ) / 3679, (5 : ℚ) / 408], (17305 : ℚ) / 72, ⟨480, 18, (25 : ℚ) / 36⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908], (19474 : ℚ) / 85, ⟨458, 18, (18 : ℚ) / 85⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 908], (26761 : ℚ) / 116, ⟨461, 18, (23 : ℚ) / 58⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 499], (20213 : ℚ) / 88, ⟨459, 18, (17 : ℚ) / 44⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 657, (11 : ℚ) / 1084], (30787 : ℚ) / 132, ⟨466, 18, (31 : ℚ) / 66⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (811801 : ℚ) / 38900169], [(2 : ℚ) / 2651, (5 : ℚ) / 1022, (10 : ℚ) / 1533, (32 : ℚ) / 3679], (6947 : ℚ) / 30, ⟨463, 18, (2 : ℚ) / 15⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[9/4, 39/16]` (`B ≤ 264.9407`). -/
theorem cells_13_G_baseLcm_i12_ok :
            cells_13_G_baseLcm_i12.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i13 : List CellRow := [
  ⟨3, 9, 57, (154128 : ℚ) / 2507, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (2 : ℚ) / 119, (24 : ℚ) / 503, (32 : ℚ) / 503], (51941 : ℚ) / 196, ⟨530, 18, (1 : ℚ) / 98⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (11 : ℚ) / 353, (15 : ℚ) / 361, (20 : ℚ) / 361], (35301 : ℚ) / 134, ⟨526, 18, (59 : ℚ) / 67⟩⟩,
  ⟨3, 9, 60, (162240 : ℚ) / 2507, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (17 : ℚ) / 320], (27143 : ℚ) / 104, ⟨521, 18, (51 : ℚ) / 52⟩⟩,
  ⟨3, 9, 63, (170352 : ℚ) / 2507, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (1521 : ℚ) / 14161, (1745041 : ℚ) / 10870209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869, (1 : ℚ) / 29, (17 : ℚ) / 320], (17696 : ℚ) / 69, ⟨512, 18, (64 : ℚ) / 69⟩⟩,
  ⟨4, 8, 55, (464750 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253], (8189 : ℚ) / 32, ⟨511, 18, (13 : ℚ) / 16⟩⟩,
  ⟨4, 8, 308, (2602600 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (1521 : ℚ) / 14161], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (2 : ℚ) / 119, (11 : ℚ) / 189], (17505 : ℚ) / 67, ⟨522, 18, (36 : ℚ) / 67⟩⟩,
  ⟨4, 8, 441, (3726450 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (25 : ℚ) / 617, (13 : ℚ) / 238], (37711 : ℚ) / 146, ⟨516, 18, (43 : ℚ) / 73⟩⟩,
  ⟨4, 8, 516, (4360200 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (9 : ℚ) / 400, (3 : ℚ) / 100, (13 : ℚ) / 238], (25717 : ℚ) / 100, ⟨514, 18, (17 : ℚ) / 50⟩⟩,
  ⟨4, 8, 729, (6160050 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (6 : ℚ) / 407, (7 : ℚ) / 356, (7 : ℚ) / 267, (13 : ℚ) / 238], (9777 : ℚ) / 38, ⟨514, 18, (11 : ℚ) / 19⟩⟩,
  ⟨4, 8, 891, (7528950 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869, (13 : ℚ) / 238], (66589 : ℚ) / 260, ⟨512, 18, (29 : ℚ) / 130⟩⟩,
  ⟨4, 8, 999, (8441550 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (3 : ℚ) / 178, (6 : ℚ) / 253, (13 : ℚ) / 238], (74735 : ℚ) / 294, ⟨508, 18, (59 : ℚ) / 147⟩⟩,
  ⟨4, 8, 1053, (8897850 : ℚ) / 3923, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253, (13 : ℚ) / 238], (7300 : ℚ) / 29, ⟨503, 18, (13 : ℚ) / 29⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (2 : ℚ) / 119], (83983 : ℚ) / 328, ⟨512, 18, (15 : ℚ) / 164⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (2 : ℚ) / 119], (18408 : ℚ) / 71, ⟨518, 18, (38 : ℚ) / 71⟩⟩,
  ⟨5, 7, 3963, (53579760 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167, (25 : ℚ) / 617], (58161 : ℚ) / 226, ⟨514, 18, (79 : ℚ) / 113⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (9 : ℚ) / 400, (3 : ℚ) / 100], (10837 : ℚ) / 42, ⟨516, 18, (1 : ℚ) / 21⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (6 : ℚ) / 407, (7 : ℚ) / 356, (7 : ℚ) / 267], (28199 : ℚ) / 110, ⟨512, 18, (39 : ℚ) / 55⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (9 : ℚ) / 883, (7 : ℚ) / 515, (17 : ℚ) / 938, (21 : ℚ) / 869], (4338 : ℚ) / 17, ⟨510, 18, (6 : ℚ) / 17⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (3 : ℚ) / 178, (6 : ℚ) / 253], (5855 : ℚ) / 23, ⟨509, 18, (3 : ℚ) / 23⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849, (85849 : ℚ) / 1177225], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119, (6 : ℚ) / 253], (23289 : ℚ) / 92, ⟨506, 18, (13 : ℚ) / 46⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167], (24656 : ℚ) / 99, ⟨498, 18, (10 : ℚ) / 99⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (2 : ℚ) / 167], (45917 : ℚ) / 182, ⟨504, 18, (53 : ℚ) / 91⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616, (15 : ℚ) / 521], (12391 : ℚ) / 49, ⟨505, 18, (37 : ℚ) / 49⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (9 : ℚ) / 569, (12 : ℚ) / 569], (35079 : ℚ) / 140, ⟨501, 18, (9 : ℚ) / 70⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (11 : ℚ) / 1068, (5 : ℚ) / 364, (5 : ℚ) / 273], (21281 : ℚ) / 85, ⟨500, 18, (62 : ℚ) / 85⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (3 : ℚ) / 178], (22953 : ℚ) / 92, ⟨498, 18, (45 : ℚ) / 46⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601, (297025 : ℚ) / 6036849], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167, (2 : ℚ) / 119], (5449 : ℚ) / 22, ⟨495, 18, (4 : ℚ) / 11⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616], (33321 : ℚ) / 140, ⟨476, 18, (1 : ℚ) / 70⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 616], (37377 : ℚ) / 152, ⟨491, 18, (61 : ℚ) / 76⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (9 : ℚ) / 448], (22561 : ℚ) / 94, ⟨480, 18, (1 : ℚ) / 47⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (3 : ℚ) / 274, (2 : ℚ) / 137], (17375 : ℚ) / 72, ⟨482, 18, (23 : ℚ) / 36⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 983, (13 : ℚ) / 1369, (44 : ℚ) / 3475], (24619 : ℚ) / 101, ⟨487, 18, (51 : ℚ) / 101⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49, (998001 : ℚ) / 30813601], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353, (2 : ℚ) / 167], (43853 : ℚ) / 182, ⟨481, 18, (82 : ℚ) / 91⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (22459 : ℚ) / 98, ⟨458, 18, (17 : ℚ) / 49⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (10846 : ℚ) / 47, ⟨461, 18, (25 : ℚ) / 47⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 516], (33567 : ℚ) / 146, ⟨459, 18, (60 : ℚ) / 73⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (8 : ℚ) / 1079, (13 : ℚ) / 1315], (10978 : ℚ) / 47, ⟨467, 18, (7 : ℚ) / 47⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (1 : ℚ) / 49], [(2 : ℚ) / 2651, (4 : ℚ) / 837, (9 : ℚ) / 1412, (3 : ℚ) / 353], (34339 : ℚ) / 148, ⟨464, 18, (3 : ℚ) / 74⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[39/16, 45/16]` (`B ≤ 265.0051`). -/
theorem cells_13_G_baseLcm_i13_ok :
            cells_13_G_baseLcm_i13.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i14 : List CellRow := [
  ⟨3, 9, 57, (101400 : ℚ) / 2159, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (46 : ℚ) / 1011, (91 : ℚ) / 1500], (13535 : ℚ) / 51, ⟨530, 18, (40 : ℚ) / 51⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 169, (20 : ℚ) / 507, (80 : ℚ) / 1521], (37180 : ℚ) / 141, ⟨527, 18, (53 : ℚ) / 141⟩⟩,
  ⟨3, 9, 60, (2028000 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (9 : ℚ) / 452, (3 : ℚ) / 113, (4 : ℚ) / 113, (14 : ℚ) / 277], (18273 : ℚ) / 70, ⟨522, 18, (3 : ℚ) / 35⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 41021, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (383161 : ℚ) / 3759721, (1681 : ℚ) / 11025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265, (6 : ℚ) / 181, (14 : ℚ) / 277], (22101 : ℚ) / 86, ⟨513, 18, (42 : ℚ) / 43⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 20541, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (9 : ℚ) / 401], (15106 : ℚ) / 59, ⟨512, 18, (4 : ℚ) / 59⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 20541, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (383161 : ℚ) / 3759721], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323, (60 : ℚ) / 1079], (67947 : ℚ) / 260, ⟨522, 18, (87 : ℚ) / 130⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (11 : ℚ) / 290, (65 : ℚ) / 1106], (29353 : ℚ) / 114, ⟨514, 18, (55 : ℚ) / 57⟩⟩,
  ⟨4, 8, 516, (5813600 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 527, (29 : ℚ) / 1042, (65 : ℚ) / 1106], (101461 : ℚ) / 396, ⟨512, 18, (85 : ℚ) / 198⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983, (65 : ℚ) / 1106], (16413 : ℚ) / 64, ⟨512, 18, (29 : ℚ) / 32⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265, (65 : ℚ) / 1106], (17635 : ℚ) / 69, ⟨511, 18, (11 : ℚ) / 69⟩⟩,
  ⟨4, 8, 999, (11255400 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (9 : ℚ) / 1351, (7 : ℚ) / 788, (7 : ℚ) / 591, (13 : ℚ) / 823, (9 : ℚ) / 401, (65 : ℚ) / 1106], (12701 : ℚ) / 50, ⟨508, 18, (1 : ℚ) / 25⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 6847, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (5 : ℚ) / 323, (9 : ℚ) / 401, (65 : ℚ) / 1106], (46283 : ℚ) / 184, ⟨503, 18, (7 : ℚ) / 92⟩⟩,
  ⟨5, 7, 1345, (22730500 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323], (25663 : ℚ) / 100, ⟨513, 18, (13 : ℚ) / 50⟩⟩,
  ⟨5, 7, 2208, (37315200 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (5 : ℚ) / 323], (36899 : ℚ) / 142, ⟨519, 18, (50 : ℚ) / 71⟩⟩,
  ⟨5, 7, 3963, (66974700 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (11 : ℚ) / 290], (9024 : ℚ) / 35, ⟨515, 18, (23 : ℚ) / 35⟩⟩,
  ⟨5, 7, 6115, (103343500 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 527, (29 : ℚ) / 1042], (10076 : ℚ) / 39, ⟨516, 18, (28 : ℚ) / 39⟩⟩,
  ⟨5, 7, 6561, (110880900 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (6 : ℚ) / 437, (8 : ℚ) / 437, (24 : ℚ) / 983], (28249 : ℚ) / 110, ⟨513, 18, (34 : ℚ) / 55⟩⟩,
  ⟨5, 7, 8019, (135521100 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 733, (15 : ℚ) / 1178, (9 : ℚ) / 530, (6 : ℚ) / 265], (7934 : ℚ) / 31, ⟨511, 18, (27 : ℚ) / 31⟩⟩,
  ⟨5, 7, 10981, (1335100 : ℚ) / 37, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (9 : ℚ) / 1351, (7 : ℚ) / 788, (7 : ℚ) / 591, (13 : ℚ) / 823, (9 : ℚ) / 401], (29147 : ℚ) / 114, ⟨511, 18, (20 : ℚ) / 57⟩⟩,
  ⟨5, 7, 13609, (229992100 : ℚ) / 5143, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025, (21025 : ℚ) / 305809], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (5 : ℚ) / 323, (9 : ℚ) / 401], (32035 : ℚ) / 126, ⟨508, 18, (31 : ℚ) / 63⟩⟩,
  ⟨6, 6, 16952, (286488800 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (12247 : ℚ) / 49, ⟨499, 18, (43 : ℚ) / 49⟩⟩,
  ⟨6, 6, 27910, (471679000 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (32407 : ℚ) / 128, ⟨506, 18, (23 : ℚ) / 64⟩⟩,
  ⟨6, 6, 73429, (1240950100 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (10 : ℚ) / 381], (16489 : ℚ) / 65, ⟨507, 18, (23 : ℚ) / 65⟩⟩,
  ⟨6, 6, 73429, (1240950100 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (5 : ℚ) / 343, (20 : ℚ) / 1029], (26159 : ℚ) / 104, ⟨503, 18, (3 : ℚ) / 52⟩⟩,
  ⟨6, 6, 101500, (1715350000 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 521, (7 : ℚ) / 547, (5 : ℚ) / 293], (56369 : ℚ) / 224, ⟨503, 18, (33 : ℚ) / 112⟩⟩,
  ⟨6, 6, 131769, (2226896100 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (9 : ℚ) / 1351, (7 : ℚ) / 788, (7 : ℚ) / 591, (13 : ℚ) / 823], (22095 : ℚ) / 88, ⟨502, 18, (7 : ℚ) / 44⟩⟩,
  ⟨6, 6, 153954, (2601822600 : ℚ) / 2809, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1159929 : ℚ) / 25050025], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001, (5 : ℚ) / 323], (36393 : ℚ) / 146, ⟨498, 18, (39 : ℚ) / 73⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (12630 : ℚ) / 53, ⟨476, 18, (32 : ℚ) / 53⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547], (12556 : ℚ) / 51, ⟨492, 18, (20 : ℚ) / 51⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (36 : ℚ) / 1943], (9862 : ℚ) / 41, ⟨481, 18, (3 : ℚ) / 41⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (3 : ℚ) / 292, (1 : ℚ) / 73], (18161 : ℚ) / 75, ⟨484, 18, (22 : ℚ) / 75⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 742, (7 : ℚ) / 779, (11 : ℚ) / 918], (8569 : ℚ) / 35, ⟨489, 18, (23 : ℚ) / 35⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2651, (3 : ℚ) / 647, (4 : ℚ) / 647, (7 : ℚ) / 849, (22 : ℚ) / 2001], (22273 : ℚ) / 92, ⟨484, 18, (9 : ℚ) / 46⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (22459 : ℚ) / 98, ⟨458, 18, (17 : ℚ) / 49⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (10846 : ℚ) / 47, ⟨461, 18, (25 : ℚ) / 47⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 530], (24389 : ℚ) / 106, ⟨460, 18, (9 : ℚ) / 53⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 551, (16 : ℚ) / 1653], (35545 : ℚ) / 152, ⟨467, 18, (53 : ℚ) / 76⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625], [(2 : ℚ) / 2651, (5 : ℚ) / 1066, (6 : ℚ) / 959, (8 : ℚ) / 959], (13943 : ℚ) / 60, ⟨464, 18, (23 : ℚ) / 30⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[45/16, 65/16]` (`B ≤ 265.3922`). -/
theorem cells_13_G_baseLcm_i14_ok :
            cells_13_G_baseLcm_i14.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i15 : List CellRow := [
  ⟨3, 9, 57, (256880 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (5 : ℚ) / 128, (5 : ℚ) / 96], (27297 : ℚ) / 104, ⟨524, 18, (49 : ℚ) / 52⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 271, (28 : ℚ) / 813, (31 : ℚ) / 675], (42061 : ℚ) / 161, ⟨522, 18, (80 : ℚ) / 161⟩⟩,
  ⟨3, 9, 60, (270400 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 388, (7 : ℚ) / 291, (17 : ℚ) / 530, (21 : ℚ) / 491], (7690269 : ℚ) / 29696, ⟨517, 20, (13853 : ℚ) / 14848⟩⟩,
  ⟨3, 9, 63, (283920 : ℚ) / 12031, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1671849 : ℚ) / 12201049], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (8 : ℚ) / 267, (32 : ℚ) / 801], (15033 : ℚ) / 59, ⟨509, 18, (35 : ℚ) / 59⟩⟩,
  ⟨4, 8, 55, (232375 : ℚ) / 5648, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330], (71425 : ℚ) / 284, ⟨502, 18, (141 : ℚ) / 142⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[65/16, 13/2]` (`B ≤ 262.4712`). -/
theorem cells_13_G_baseLcm_i15_ok :
            cells_13_G_baseLcm_i15.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def tables_13_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (21 : ℚ) / 16, cells_13_G_baseLcm_i0⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_13_G_baseLcm_i1⟩,
  ⟨(11 : ℚ) / 8, (23 : ℚ) / 16, cells_13_G_baseLcm_i2⟩,
  ⟨(23 : ℚ) / 16, (3 : ℚ) / 2, cells_13_G_baseLcm_i3⟩,
  ⟨(3 : ℚ) / 2, (25 : ℚ) / 16, cells_13_G_baseLcm_i4⟩,
  ⟨(25 : ℚ) / 16, (13 : ℚ) / 8, cells_13_G_baseLcm_i5⟩,
  ⟨(13 : ℚ) / 8, (27 : ℚ) / 16, cells_13_G_baseLcm_i6⟩,
  ⟨(27 : ℚ) / 16, (7 : ℚ) / 4, cells_13_G_baseLcm_i7⟩,
  ⟨(7 : ℚ) / 4, (29 : ℚ) / 16, cells_13_G_baseLcm_i8⟩,
  ⟨(29 : ℚ) / 16, (31 : ℚ) / 16, cells_13_G_baseLcm_i9⟩,
  ⟨(31 : ℚ) / 16, (33 : ℚ) / 16, cells_13_G_baseLcm_i10⟩,
  ⟨(33 : ℚ) / 16, (9 : ℚ) / 4, cells_13_G_baseLcm_i11⟩,
  ⟨(9 : ℚ) / 4, (39 : ℚ) / 16, cells_13_G_baseLcm_i12⟩,
  ⟨(39 : ℚ) / 16, (45 : ℚ) / 16, cells_13_G_baseLcm_i13⟩,
  ⟨(45 : ℚ) / 16, (65 : ℚ) / 16, cells_13_G_baseLcm_i14⟩,
  ⟨(65 : ℚ) / 16, (13 : ℚ) / 2, cells_13_G_baseLcm_i15⟩
]

theorem tables_13_G_baseLcm_cover :
    checkWCover 13 (tables_13_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_13_G_baseLcm_all_ok :
    ∀ t ∈ tables_13_G_baseLcm, t.rows.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
  intro t ht
  simp only [tables_13_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_13_G_baseLcm_i0_ok
  · exact cells_13_G_baseLcm_i1_ok
  · exact cells_13_G_baseLcm_i2_ok
  · exact cells_13_G_baseLcm_i3_ok
  · exact cells_13_G_baseLcm_i4_ok
  · exact cells_13_G_baseLcm_i5_ok
  · exact cells_13_G_baseLcm_i6_ok
  · exact cells_13_G_baseLcm_i7_ok
  · exact cells_13_G_baseLcm_i8_ok
  · exact cells_13_G_baseLcm_i9_ok
  · exact cells_13_G_baseLcm_i10_ok
  · exact cells_13_G_baseLcm_i11_ok
  · exact cells_13_G_baseLcm_i12_ok
  · exact cells_13_G_baseLcm_i13_ok
  · exact cells_13_G_baseLcm_i14_ok
  · exact cells_13_G_baseLcm_i15_ok

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_14`
    (`D = 360360`, `B_scen = 265.429`, `B_target = 265.4321`,
    `53` primes in `[19..307]`). -/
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
        266 4 14 100 modulus_13_G_baseLcm_p_gt_14 primes_13_G_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `G/baseLcm/B191`
    (`D = 360360`, `B_scen = 265.429`, `B_target = 265.4321`,
    `45` primes in `[191..461]`). -/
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
        266 1 56 100 modulus_13_G_baseLcm_B191 primes_13_G_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_G_baseLcm

/-! ### `n = 14` (`k = 15`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 314.8894`, `B_target = 314.8921`, `5` intervals) -/

section Track_14_G_baseLcm

def B_scen_14_G_baseLcm : ℚ := (71165 : ℚ) / 226
def B_target_14_G_baseLcm : ℚ := (3148921 : ℚ) / 10000
theorem B_scen_le_target_14_G_baseLcm : B_scen_14_G_baseLcm ≤ B_target_14_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_15` (`62` primes, `[17..373]`). -/
def primes_14_G_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 337, 359, 373
]
def NQ_14_G_baseLcm_p_gt_15 : ℕ := 160744355589541502313023303523365869465558454899507687704621839043479102094094182956606905127745230732852918119170586890046266948941
def modulus_14_G_baseLcm_p_gt_15 : ℕ := 57925835980247175773521077657680124720608644807586590341237525917708129230627779770242864331834271346890877573424312691697072757720378760

theorem primes_14_G_baseLcm_p_gt_15_prod_eq : (primes_14_G_baseLcm_p_gt_15.prod : ℕ) = NQ_14_G_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_G_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 315 1 10 100 modulus_14_G_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_p_gt_15 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 315 1 10 100 modulus_14_G_baseLcm_p_gt_15
    primes_14_G_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B211` (`52` primes, `[211..523]`). -/
def primes_14_G_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  503, 509, 521, 523
]
def NQ_14_G_baseLcm_B211 : ℕ := 2237746213553303166504690411584626712083459498647705183878536786156479857690704742273812885980985932180557078292486844359404101249171
def modulus_14_G_baseLcm_B211 : ℕ := 806394225516068329081630236718636081966395464932687040062469516259349081517422360925791211592108090520585548733480559233354861926151261560

theorem primes_14_G_baseLcm_B211_prod_eq : (primes_14_G_baseLcm_B211.prod : ℕ) = NQ_14_G_baseLcm_B211 := by decide +kernel

theorem primes_14_G_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 315 1 10 100 modulus_14_G_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_B211 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 315 1 10 100 modulus_14_G_baseLcm_B211
    primes_14_G_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_G_baseLcm_i0 : List CellRow := [
  ⟨4, 9, 99, (70560 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (35437 : ℚ) / 114, ⟨621, 18, (40 : ℚ) / 57⟩⟩,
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
    (cells_14_G_baseLcm_i0.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i0_ok_p2 :
    (cells_14_G_baseLcm_i0.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i0_ok :
    cells_14_G_baseLcm_i0.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i0 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i0_ok_p1 cells_14_G_baseLcm_i0_ok_p2

def prevCells_14_G_baseLcm_i0_s3 : List CellRow := [
  ⟨4, 9, 99, (70560 : ℚ) / 241, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (41119 : ℚ) / 132, ⟨623, 18, (1 : ℚ) / 66⟩⟩,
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

theorem prevCells_14_G_baseLcm_i0_s3_ok_p1 :
    (prevCells_14_G_baseLcm_i0_s3.take 21).all (checkCellRow 14 ((47963 : ℚ) / 152)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i0_s3_ok_p2 :
    (prevCells_14_G_baseLcm_i0_s3.drop 21).all (checkCellRow 14 ((47963 : ℚ) / 152)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i0_s3_ok :
    prevCells_14_G_baseLcm_i0_s3.all (checkCellRow 14 ((47963 : ℚ) / 152)) = true :=
  StagedCells.list_all_of_split 21 prevCells_14_G_baseLcm_i0_s3 (checkCellRow 14 ((47963 : ℚ) / 152)) prevCells_14_G_baseLcm_i0_s3_ok_p1 prevCells_14_G_baseLcm_i0_s3_ok_p2

def lam_14_G_baseLcm_i0_s3 : List (ℕ × ℚ) := [(4, (10012100211926932581208 : ℚ)), (5, (5638993602682288391542 : ℚ)), (6, (1610423350556824923600 : ℚ)), (7, (480546441486065274467 : ℚ)), (8, (71924501327655256302 : ℚ)), (9, (7775036675026498608 : ℚ))]

theorem lam_14_G_baseLcm_i0_s3_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i0_s3.take 21).take 10).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s3_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i0_s3.take 21).drop 10).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s3_ok_p1 :
    (prevCells_14_G_baseLcm_i0_s3.take 21).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true :=
  StagedCells.list_all_of_split 10 (prevCells_14_G_baseLcm_i0_s3.take 21) (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) lam_14_G_baseLcm_i0_s3_ok_p1_p1 lam_14_G_baseLcm_i0_s3_ok_p1_p2

theorem lam_14_G_baseLcm_i0_s3_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i0_s3.drop 21).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s3_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i0_s3.drop 21).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i0_s3_ok_p2 :
    (prevCells_14_G_baseLcm_i0_s3.drop 21).all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i0_s3.drop 21) (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) lam_14_G_baseLcm_i0_s3_ok_p2_p1 lam_14_G_baseLcm_i0_s3_ok_p2_p2

theorem lam_14_G_baseLcm_i0_s3_ok :
    prevCells_14_G_baseLcm_i0_s3.all (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) = true :=
  StagedCells.list_all_of_split 21 prevCells_14_G_baseLcm_i0_s3 (checkCellLambdaRow lam_14_G_baseLcm_i0_s3) lam_14_G_baseLcm_i0_s3_ok_p1 lam_14_G_baseLcm_i0_s3_ok_p2

def dmaxW_14_G_baseLcm_i0_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨617, 18, (10 : ℚ) / 23⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨591, 18, (52 : ℚ) / 55⟩⟩
]

theorem dmaxW_14_G_baseLcm_i0_s3_ok :
    dmaxW_14_G_baseLcm_i0_s3.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i0_s3) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i0_s3 : ℚ := (47963 : ℚ) / 152

def pdW_14_G_baseLcm_i0_s3 : List PddWitness := [
  ⟨1, 11, 177, (2 : ℚ), ⟨624, 18, (15 : ℚ) / 61⟩, 316, 1, 45, 100⟩,
  ⟨11, 2, 52, (11415 : ℚ), ⟨621, 18, (31 : ℚ) / 35⟩, 316, 1, 45, 100⟩,
  ⟨11, 3, 52, (59872 : ℚ), ⟨617, 18, (23 : ℚ) / 83⟩, 316, 1, 45, 100⟩,
  ⟨12, 2, 16, (3527 : ℚ), ⟨621, 18, (93 : ℚ) / 104⟩, 316, 1, 45, 100⟩
]

theorem pdW_14_G_baseLcm_i0_s3_ok :
    pdW_14_G_baseLcm_i0_s3.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i0_s3 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i0_s3 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_G_baseLcm_i1 : List CellRow := [
  ⟨4, 9, 99, (123200 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (306916 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (10 : ℚ) / 163], (31139 : ℚ) / 100, ⟨622, 18, (39 : ℚ) / 50⟩⟩,
  ⟨4, 9, 315, (392000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837, (7 : ℚ) / 172, (7 : ℚ) / 129], (10387 : ℚ) / 33, ⟨629, 18, (17 : ℚ) / 33⟩⟩,
  ⟨4, 9, 366, (1366400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (17 : ℚ) / 703, (68 : ℚ) / 2109, (11 : ℚ) / 213], (9719 : ℚ) / 31, ⟨627, 18, (1 : ℚ) / 31⟩⟩,
  ⟨4, 9, 405, (504000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (7 : ℚ) / 436, (7 : ℚ) / 327, (28 : ℚ) / 981, (11 : ℚ) / 213], (23735 : ℚ) / 76, ⟨624, 18, (23 : ℚ) / 38⟩⟩,
  ⟨4, 9, 456, (1702400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (19 : ℚ) / 1692, (9 : ℚ) / 601, (12 : ℚ) / 601, (9 : ℚ) / 338, (11 : ℚ) / 213], (20843 : ℚ) / 67, ⟨622, 18, (12 : ℚ) / 67⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 874, (11 : ℚ) / 1030, (9 : ℚ) / 632, (3 : ℚ) / 158, (2 : ℚ) / 79, (11 : ℚ) / 213], (84641 : ℚ) / 274, ⟨617, 18, (112 : ℚ) / 137⟩⟩,
  ⟨4, 9, 546, (2038400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 526, (2 : ℚ) / 263, (5 : ℚ) / 493, (19 : ℚ) / 1405, (11 : ℚ) / 601, (37 : ℚ) / 1481, (11 : ℚ) / 213], (13798 : ℚ) / 45, ⟨613, 18, (11 : ℚ) / 45⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (5 : ℚ) / 1274, (10 : ℚ) / 1911, (16 : ℚ) / 2293, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (37 : ℚ) / 1481, (11 : ℚ) / 213], (63177 : ℚ) / 208, ⟨607, 18, (49 : ℚ) / 104⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601], (17698 : ℚ) / 57, ⟨620, 18, (56 : ℚ) / 57⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601], (18821 : ℚ) / 60, ⟨627, 18, (11 : ℚ) / 30⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837, (10 : ℚ) / 231], (46529 : ℚ) / 150, ⟨620, 18, (29 : ℚ) / 75⟩⟩,
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (17 : ℚ) / 703, (68 : ℚ) / 2109], (48373 : ℚ) / 154, ⟨628, 18, (17 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (7 : ℚ) / 436, (7 : ℚ) / 327, (28 : ℚ) / 981], (348681 : ℚ) / 1114, ⟨625, 18, (556 : ℚ) / 557⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (19 : ℚ) / 1692, (9 : ℚ) / 601, (12 : ℚ) / 601, (9 : ℚ) / 338], (21145 : ℚ) / 68, ⟨621, 18, (31 : ℚ) / 34⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 874, (11 : ℚ) / 1030, (9 : ℚ) / 632, (3 : ℚ) / 158, (2 : ℚ) / 79], (65955 : ℚ) / 214, ⟨616, 18, (43 : ℚ) / 107⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 526, (2 : ℚ) / 263, (5 : ℚ) / 493, (19 : ℚ) / 1405, (11 : ℚ) / 601, (37 : ℚ) / 1481], (48347 : ℚ) / 158, ⟨611, 18, (78 : ℚ) / 79⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025, (6724 : ℚ) / 81225], [(2 : ℚ) / 3155, (5 : ℚ) / 1274, (10 : ℚ) / 1911, (16 : ℚ) / 2293, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601, (37 : ℚ) / 1481], (27949 : ℚ) / 92, ⟨607, 18, (27 : ℚ) / 46⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837], (609 : ℚ) / 2, ⟨608, 18, (1 : ℚ)⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (11 : ℚ) / 837], (53891 : ℚ) / 176, ⟨612, 18, (35 : ℚ) / 88⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523, (5 : ℚ) / 159], (18100 : ℚ) / 59, ⟨613, 18, (33 : ℚ) / 59⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (9 : ℚ) / 512, (3 : ℚ) / 128], (41677 : ℚ) / 136, ⟨612, 18, (61 : ℚ) / 68⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (1 : ℚ) / 86, (2 : ℚ) / 129, (8 : ℚ) / 387], (43233 : ℚ) / 142, ⟨608, 18, (65 : ℚ) / 71⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 993, (11 : ℚ) / 1024, (5 : ℚ) / 349, (20 : ℚ) / 1047], (15415 : ℚ) / 51, ⟨604, 18, (26 : ℚ) / 51⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 526, (2 : ℚ) / 263, (5 : ℚ) / 493, (19 : ℚ) / 1405, (11 : ℚ) / 601], (29969 : ℚ) / 100, ⟨599, 18, (19 : ℚ) / 50⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025, (244036 : ℚ) / 4223025], [(2 : ℚ) / 3155, (5 : ℚ) / 1274, (10 : ℚ) / 1911, (16 : ℚ) / 2293, (5 : ℚ) / 523, (11 : ℚ) / 837, (11 : ℚ) / 601], (21734 : ℚ) / 73, ⟨595, 18, (33 : ℚ) / 73⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523], (24241 : ℚ) / 83, ⟨584, 18, (10 : ℚ) / 83⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (5 : ℚ) / 523], (16199 : ℚ) / 54, ⟨599, 18, (26 : ℚ) / 27⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763, (20 : ℚ) / 881], (61198 : ℚ) / 207, ⟨591, 18, (59 : ℚ) / 207⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 949, (7 : ℚ) / 415], (47213 : ℚ) / 160, ⟨590, 18, (13 : ℚ) / 80⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 727, (7 : ℚ) / 636, (7 : ℚ) / 477], (17111 : ℚ) / 58, ⟨590, 18, (1 : ℚ) / 29⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 526, (2 : ℚ) / 263, (5 : ℚ) / 493, (19 : ℚ) / 1405], (23979 : ℚ) / 82, ⟨584, 18, (35 : ℚ) / 41⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025, (586756 : ℚ) / 14861025], [(2 : ℚ) / 3155, (5 : ℚ) / 1274, (10 : ℚ) / 1911, (16 : ℚ) / 2293, (5 : ℚ) / 523, (11 : ℚ) / 837], (16215 : ℚ) / 56, ⟨579, 18, (3 : ℚ) / 28⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763], (15947 : ℚ) / 56, ⟨569, 18, (15 : ℚ) / 28⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (12 : ℚ) / 1763], (8308 : ℚ) / 29, ⟨572, 18, (28 : ℚ) / 29⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (1110916 : ℚ) / 42185025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679, (9 : ℚ) / 550], (12188 : ℚ) / 43, ⟨566, 18, (38 : ℚ) / 43⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 449, (11 : ℚ) / 926], (62851 : ℚ) / 218, ⟨576, 18, (67 : ℚ) / 109⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 863, (5 : ℚ) / 647, (20 : ℚ) / 1941], (19433 : ℚ) / 68, ⟨571, 18, (19 : ℚ) / 34⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025, (1110916 : ℚ) / 42185025], [(2 : ℚ) / 3155, (5 : ℚ) / 1274, (10 : ℚ) / 1911, (16 : ℚ) / 2293, (5 : ℚ) / 523], (36909 : ℚ) / 130, ⟨567, 18, (54 : ℚ) / 65⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679], (57557 : ℚ) / 214, ⟨537, 18, (98 : ℚ) / 107⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 679], (14147 : ℚ) / 52, ⟨544, 18, (3 : ℚ) / 26⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (894916 : ℚ) / 53363025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 802], (22781 : ℚ) / 83, ⟨548, 18, (78 : ℚ) / 83⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 818, (10 : ℚ) / 1227], (71575 : ℚ) / 262, ⟨546, 18, (49 : ℚ) / 131⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (75076 : ℚ) / 7535025, (894916 : ℚ) / 53363025], [(2 : ℚ) / 3155, (5 : ℚ) / 1274, (10 : ℚ) / 1911, (16 : ℚ) / 2293], (19565 : ℚ) / 72, ⟨543, 18, (17 : ℚ) / 36⟩⟩
]

theorem cells_14_G_baseLcm_i1_ok_p1 :
    (cells_14_G_baseLcm_i1.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i1_ok_p2 :
    (cells_14_G_baseLcm_i1.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i1_ok :
    cells_14_G_baseLcm_i1.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i1 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i1_ok_p1 cells_14_G_baseLcm_i1_ok_p2

def cells_14_G_baseLcm_i2 : List CellRow := [
  ⟨4, 9, 99, (7761600 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (1898884 : ℚ) / 16524225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (10 : ℚ) / 169], (11525 : ℚ) / 37, ⟨622, 18, (36 : ℚ) / 37⟩⟩,
  ⟨4, 9, 315, (24696000 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313, (13 : ℚ) / 315, (29 : ℚ) / 527], (24816 : ℚ) / 79, ⟨628, 18, (20 : ℚ) / 79⟩⟩,
  ⟨4, 9, 366, (28694400 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (3 : ℚ) / 128, (1 : ℚ) / 32, (13 : ℚ) / 239], (23159 : ℚ) / 74, ⟨625, 18, (34 : ℚ) / 37⟩⟩,
  ⟨4, 9, 405, (31752000 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181, (13 : ℚ) / 239], (38031 : ℚ) / 122, ⟨623, 18, (28 : ℚ) / 61⟩⟩,
  ⟨4, 9, 456, (35750400 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247, (13 : ℚ) / 239], (11791 : ℚ) / 38, ⟨620, 18, (11 : ℚ) / 19⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 906, (14 : ℚ) / 1359, (5 : ℚ) / 364, (5 : ℚ) / 273, (20 : ℚ) / 819, (13 : ℚ) / 239], (25889 : ℚ) / 84, ⟨616, 18, (17 : ℚ) / 42⟩⟩,
  ⟨4, 9, 546, (42806400 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1637, (12 : ℚ) / 1637, (16 : ℚ) / 1637, (64 : ℚ) / 4911, (7 : ℚ) / 398, (7 : ℚ) / 288, (13 : ℚ) / 239], (56333 : ℚ) / 184, ⟨612, 18, (29 : ℚ) / 92⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 39059, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (1 : ℚ) / 265, (4 : ℚ) / 795, (16 : ℚ) / 2385, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288, (13 : ℚ) / 239], (22461 : ℚ) / 74, ⟨607, 18, (2 : ℚ) / 37⟩⟩,
  ⟨5, 8, 945, (12348000 : ℚ) / 3943, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (116935 : ℚ) / 376, ⟨621, 18, (187 : ℚ) / 188⟩⟩,
  ⟨5, 8, 1491, (19482400 : ℚ) / 3943, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (18223 : ℚ) / 58, ⟨628, 18, (11 : ℚ) / 29⟩⟩,
  ⟨5, 8, 2142, (27988800 : ℚ) / 3943, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313, (15 : ℚ) / 358], (17707 : ℚ) / 57, ⟨621, 18, (17 : ℚ) / 57⟩⟩,
  ⟨5, 8, 5137, (201370400 : ℚ) / 11829, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (3 : ℚ) / 128, (1 : ℚ) / 32], (27683 : ℚ) / 88, ⟨629, 18, (7 : ℚ) / 44⟩⟩,
  ⟨5, 8, 5768, (226105600 : ℚ) / 11829, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (11 : ℚ) / 708, (11 : ℚ) / 531, (5 : ℚ) / 181], (32599 : ℚ) / 104, ⟨626, 18, (47 : ℚ) / 52⟩⟩,
  ⟨5, 8, 5768, (226105600 : ℚ) / 11829, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 462, (7 : ℚ) / 485, (24 : ℚ) / 1247, (32 : ℚ) / 1247], (97711 : ℚ) / 314, ⟨622, 18, (57 : ℚ) / 157⟩⟩,
  ⟨5, 8, 5768, (226105600 : ℚ) / 11829, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 906, (14 : ℚ) / 1359, (5 : ℚ) / 364, (5 : ℚ) / 273, (20 : ℚ) / 819], (7713 : ℚ) / 25, ⟨617, 18, (1 : ℚ) / 25⟩⟩,
  ⟨5, 8, 6435, (84084000 : ℚ) / 3943, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1637, (12 : ℚ) / 1637, (16 : ℚ) / 1637, (64 : ℚ) / 4911, (7 : ℚ) / 398, (7 : ℚ) / 288], (50275 : ℚ) / 164, ⟨613, 18, (9 : ℚ) / 82⟩⟩,
  ⟨5, 8, 7605, (99372000 : ℚ) / 3943, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225, (3364 : ℚ) / 42025], [(2 : ℚ) / 3155, (1 : ℚ) / 265, (4 : ℚ) / 795, (16 : ℚ) / 2385, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398, (7 : ℚ) / 288], (34421 : ℚ) / 113, ⟨609, 18, (25 : ℚ) / 113⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313], (43405 : ℚ) / 142, ⟨611, 18, (24 : ℚ) / 71⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (4 : ℚ) / 313], (32581 : ℚ) / 106, ⟨614, 18, (39 : ℚ) / 53⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326, (13 : ℚ) / 428], (70223 : ℚ) / 228, ⟨615, 18, (113 : ℚ) / 114⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (22 : ℚ) / 1297, (88 : ℚ) / 3891], (40918 : ℚ) / 133, ⟨615, 18, (41 : ℚ) / 133⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807], (30547 : ℚ) / 100, ⟨610, 18, (47 : ℚ) / 50⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689], (62495 : ℚ) / 206, ⟨606, 18, (77 : ℚ) / 103⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1637, (12 : ℚ) / 1637, (16 : ℚ) / 1637, (64 : ℚ) / 4911, (7 : ℚ) / 398], (606215 : ℚ) / 2014, ⟨602, 18, (1 : ℚ) / 1007⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (1 : ℚ) / 265, (4 : ℚ) / 795, (16 : ℚ) / 2385, (3 : ℚ) / 326, (4 : ℚ) / 313, (7 : ℚ) / 398], (12271 : ℚ) / 41, ⟨598, 18, (24 : ℚ) / 41⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326], (8791 : ℚ) / 30, ⟨586, 18, (1 : ℚ) / 15⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (3 : ℚ) / 326], (6621 : ℚ) / 22, ⟨601, 18, (10 : ℚ) / 11⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797, (2 : ℚ) / 91], (31437 : ℚ) / 106, ⟨593, 18, (8 : ℚ) / 53⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 413, (14 : ℚ) / 867], (42599 : ℚ) / 144, ⟨591, 18, (47 : ℚ) / 72⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 757, (5 : ℚ) / 473, (19 : ℚ) / 1348], (26332 : ℚ) / 89, ⟨591, 18, (65 : ℚ) / 89⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1637, (12 : ℚ) / 1637, (16 : ℚ) / 1637, (64 : ℚ) / 4911], (7043 : ℚ) / 24, ⟨586, 18, (11 : ℚ) / 12⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625, (5207524 : ℚ) / 136539225], [(2 : ℚ) / 3155, (1 : ℚ) / 265, (4 : ℚ) / 795, (16 : ℚ) / 2385, (3 : ℚ) / 326, (4 : ℚ) / 313], (18323 : ℚ) / 63, ⟨581, 18, (43 : ℚ) / 63⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797], (43963 : ℚ) / 154, ⟨570, 18, (73 : ℚ) / 77⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 797], (25847 : ℚ) / 90, ⟨574, 18, (17 : ℚ) / 45⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (174724 : ℚ) / 6890625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (8 : ℚ) / 517], (36064 : ℚ) / 127, ⟨567, 18, (119 : ℚ) / 127⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 589, (3 : ℚ) / 265], (16183 : ℚ) / 56, ⟨577, 18, (27 : ℚ) / 28⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1979, (14 : ℚ) / 1889, (41 : ℚ) / 4149], (8313 : ℚ) / 29, ⟨573, 18, (9 : ℚ) / 29⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025, (174724 : ℚ) / 6890625], [(2 : ℚ) / 3155, (1 : ℚ) / 265, (4 : ℚ) / 795, (16 : ℚ) / 2385, (3 : ℚ) / 326], (38761 : ℚ) / 136, ⟨570, 18, (1 : ℚ) / 68⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31753 : ℚ) / 118, ⟨538, 18, (11 : ℚ) / 59⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (38107 : ℚ) / 140, ⟨544, 18, (27 : ℚ) / 70⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3511876 : ℚ) / 217415025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 660], (10170 : ℚ) / 37, ⟨549, 18, (27 : ℚ) / 37⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (1 : ℚ) / 171, (4 : ℚ) / 513], (8488 : ℚ) / 31, ⟨547, 18, (19 : ℚ) / 31⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (3511876 : ℚ) / 217415025], [(2 : ℚ) / 3155, (1 : ℚ) / 265, (4 : ℚ) / 795, (16 : ℚ) / 2385], (11175 : ℚ) / 41, ⟨545, 18, (5 : ℚ) / 41⟩⟩
]

theorem cells_14_G_baseLcm_i2_ok_p1 :
    (cells_14_G_baseLcm_i2.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i2_ok_p2 :
    (cells_14_G_baseLcm_i2.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i2_ok :
    cells_14_G_baseLcm_i2.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i2 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i2_ok_p1 cells_14_G_baseLcm_i2_ok_p2

def cells_14_G_baseLcm_i3 : List CellRow := [
  ⟨4, 9, 99, (485100 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (7496644 : ℚ) / 68310225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535, (11 : ℚ) / 194], (22375 : ℚ) / 72, ⟨621, 18, (19 : ℚ) / 36⟩⟩,
  ⟨4, 9, 315, (1543500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (16 : ℚ) / 399, (19 : ℚ) / 327], (21883 : ℚ) / 70, ⟨625, 18, (8 : ℚ) / 35⟩⟩,
  ⟨4, 9, 366, (1793400 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 359, (20 : ℚ) / 673, (19 : ℚ) / 327], (61651 : ℚ) / 198, ⟨622, 18, (73 : ℚ) / 99⟩⟩,
  ⟨4, 9, 405, (1984500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (8 : ℚ) / 545, (11 : ℚ) / 562, (13 : ℚ) / 498, (19 : ℚ) / 327], (46493 : ℚ) / 150, ⟨619, 18, (68 : ℚ) / 75⟩⟩,
  ⟨4, 9, 456, (2234400 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535, (19 : ℚ) / 327], (11419 : ℚ) / 37, ⟨617, 18, (9 : ℚ) / 37⟩⟩,
  ⟨4, 9, 495, (2425500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859, (19 : ℚ) / 327], (27001 : ℚ) / 88, ⟨613, 18, (29 : ℚ) / 44⟩⟩,
  ⟨4, 9, 546, (2675400 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649, (9 : ℚ) / 535, (20 : ℚ) / 859, (19 : ℚ) / 327], (69571 : ℚ) / 228, ⟨610, 18, (31 : ℚ) / 114⟩⟩,
  ⟨4, 9, 585, (2866500 : ℚ) / 3607, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859, (19 : ℚ) / 327], (53249 : ℚ) / 176, ⟨605, 18, (9 : ℚ) / 88⟩⟩,
  ⟨5, 8, 945, (74088000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535], (5915 : ℚ) / 19, ⟨622, 18, (12 : ℚ) / 19⟩⟩,
  ⟨5, 8, 1491, (116894400 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (9 : ℚ) / 535], (38999 : ℚ) / 124, ⟨629, 18, (1 : ℚ) / 62⟩⟩,
  ⟨5, 8, 2142, (167932800 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429, (16 : ℚ) / 399], (25499 : ℚ) / 82, ⟨621, 18, (38 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5137, (402740800 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 359, (20 : ℚ) / 673], (46589 : ℚ) / 148, ⟨629, 18, (43 : ℚ) / 74⟩⟩,
  ⟨5, 8, 5768, (452211200 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (8 : ℚ) / 545, (11 : ℚ) / 562, (13 : ℚ) / 498], (13793 : ℚ) / 44, ⟨626, 18, (21 : ℚ) / 22⟩⟩,
  ⟨5, 8, 5768, (452211200 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 683, (6 : ℚ) / 439, (8 : ℚ) / 439, (13 : ℚ) / 535], (52301 : ℚ) / 168, ⟨622, 18, (53 : ℚ) / 84⟩⟩,
  ⟨5, 8, 5768, (452211200 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403, (20 : ℚ) / 859], (30277 : ℚ) / 98, ⟨617, 18, (44 : ℚ) / 49⟩⟩,
  ⟨5, 8, 6435, (504504000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649, (9 : ℚ) / 535, (20 : ℚ) / 859], (57779 : ℚ) / 188, ⟨614, 18, (63 : ℚ) / 94⟩⟩,
  ⟨5, 8, 7605, (596232000 : ℚ) / 28867, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225, (268324 : ℚ) / 3515625], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535, (20 : ℚ) / 859], (38485 : ℚ) / 126, ⟨610, 18, (55 : ℚ) / 63⟩⟩,
  ⟨6, 7, 16952, (1329036800 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429], (28241 : ℚ) / 92, ⟨613, 18, (43 : ℚ) / 46⟩⟩,
  ⟨6, 7, 21609, (1694145600 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 1429], (374721 : ℚ) / 1214, ⟨617, 18, (202 : ℚ) / 607⟩⟩,
  ⟨6, 7, 56178, (4404355200 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (11 : ℚ) / 383], (28445 : ℚ) / 92, ⟨618, 18, (17 : ℚ) / 46⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (12 : ℚ) / 755, (16 : ℚ) / 755], (16978 : ℚ) / 55, ⟨617, 18, (21 : ℚ) / 55⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 667, (9 : ℚ) / 643, (12 : ℚ) / 643], (11959 : ℚ) / 39, ⟨613, 18, (11 : ℚ) / 39⟩⟩,
  ⟨6, 7, 77105, (6045032000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 273, (8 : ℚ) / 819, (9 : ℚ) / 691, (7 : ℚ) / 403], (18289 : ℚ) / 60, ⟨609, 18, (19 : ℚ) / 30⟩⟩,
  ⟨6, 7, 80877, (6340756800 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649, (9 : ℚ) / 535], (35727 : ℚ) / 118, ⟨605, 18, (32 : ℚ) / 59⟩⟩,
  ⟨6, 7, 98865, (7751016000 : ℚ) / 16213, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225, (1444 : ℚ) / 27225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429, (9 : ℚ) / 535], (16561 : ℚ) / 55, ⟨602, 18, (12 : ℚ) / 55⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (12933 : ℚ) / 44, ⟨587, 18, (19 : ℚ) / 22⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (22639 : ℚ) / 75, ⟨603, 18, (53 : ℚ) / 75⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (11 : ℚ) / 543], (46985 : ℚ) / 158, ⟨594, 18, (59 : ℚ) / 79⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 443, (9 : ℚ) / 598], (29681 : ℚ) / 100, ⟨593, 18, (31 : ℚ) / 50⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (11 : ℚ) / 1475, (9 : ℚ) / 905, (5 : ℚ) / 377], (18423 : ℚ) / 62, ⟨594, 18, (9 : ℚ) / 31⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 577, (4 : ℚ) / 577, (6 : ℚ) / 649, (8 : ℚ) / 649], (46613 : ℚ) / 158, ⟨590, 18, (3 : ℚ) / 79⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (5098564 : ℚ) / 140778225], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695, (17 : ℚ) / 1429], (50301 : ℚ) / 172, ⟨584, 18, (77 : ℚ) / 86⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (19142 : ℚ) / 67, ⟨571, 18, (27 : ℚ) / 67⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (53172 : ℚ) / 185, ⟨574, 18, (154 : ℚ) / 185⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (16214 : ℚ) / 57, ⟨568, 18, (52 : ℚ) / 57⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (6664 : ℚ) / 23, ⟨579, 18, (11 : ℚ) / 23⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (24449 : ℚ) / 85, ⟨575, 18, (23 : ℚ) / 85⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695], (22889 : ℚ) / 80, ⟨572, 18, (9 : ℚ) / 40⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31753 : ℚ) / 118, ⟨538, 18, (11 : ℚ) / 59⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (38107 : ℚ) / 140, ⟨544, 18, (27 : ℚ) / 70⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 769], (859651 : ℚ) / 3126, ⟨550, 18, (1 : ℚ) / 1563⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 868, (5 : ℚ) / 651], (15345 : ℚ) / 56, ⟨548, 18, (1 : ℚ) / 28⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151], (134507 : ℚ) / 493, ⟨545, 18, (329 : ℚ) / 493⟩⟩
]

theorem cells_14_G_baseLcm_i3_ok_p1 :
    (cells_14_G_baseLcm_i3.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i3_ok_p2 :
    (cells_14_G_baseLcm_i3.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i3_ok :
    cells_14_G_baseLcm_i3.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i3 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i3_ok_p1 cells_14_G_baseLcm_i3_ok_p2

def cells_14_G_baseLcm_i4 : List CellRow := [
  ⟨4, 9, 99, (1552320 : ℚ) / 23207, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (11 : ℚ) / 207], (38795 : ℚ) / 126, ⟨615, 18, (50 : ℚ) / 63⟩⟩,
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

theorem cells_14_G_baseLcm_i4_ok_p1 :
    (cells_14_G_baseLcm_i4.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i4_ok_p2 :
    (cells_14_G_baseLcm_i4.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i4_ok :
    cells_14_G_baseLcm_i4.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i4 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i4_ok_p1 cells_14_G_baseLcm_i4_ok_p2

def tables_14_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (31 : ℚ) / 16, cells_14_G_baseLcm_i0⟩,
  ⟨(31 : ℚ) / 16, (19 : ℚ) / 8, cells_14_G_baseLcm_i1⟩,
  ⟨(19 : ℚ) / 8, (47 : ℚ) / 16, cells_14_G_baseLcm_i2⟩,
  ⟨(47 : ℚ) / 16, (63 : ℚ) / 16, cells_14_G_baseLcm_i3⟩,
  ⟨(63 : ℚ) / 16, (7 : ℚ), cells_14_G_baseLcm_i4⟩
]

theorem tables_14_G_baseLcm_cover :
    checkWCover 14 (tables_14_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_G_baseLcm_all_ok :
    ∀ t ∈ tables_14_G_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  intro t ht
  simp only [tables_14_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_14_G_baseLcm_i0_ok
  · exact cells_14_G_baseLcm_i1_ok
  · exact cells_14_G_baseLcm_i2_ok
  · exact cells_14_G_baseLcm_i3_ok
  · exact cells_14_G_baseLcm_i4_ok

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_15`
    (`D = 360360`, `B_scen = 314.8894`, `B_target = 314.8921`,
    `62` primes in `[17..373]`). -/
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
        315 1 10 100 modulus_14_G_baseLcm_p_gt_15 primes_14_G_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/B211`
    (`D = 360360`, `B_scen = 314.8894`, `B_target = 314.8921`,
    `52` primes in `[211..523]`). -/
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
        315 1 10 100 modulus_14_G_baseLcm_B211 primes_14_G_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_G_baseLcm

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n11`) -/

section OrbitAudits

theorem capAudit_11_r2_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 2 4 = some 9 := by
  decide +kernel

theorem capAudit_11_r3_a4 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 4 = some 0 := by
  decide +kernel

theorem capAudit_11_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 5 = some 39 := by
  decide +kernel

theorem capAudit_11_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 3 6 = some 75 := by
  decide +kernel

theorem capAudit_11_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 5 = some 100 := by
  decide +kernel

theorem capAudit_11_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11_clean 4 6 = some 525 := by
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

theorem capAudit_12_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 5 = some 39 := by
  decide +kernel

theorem capAudit_12_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 3 6 = some 49 := by
  decide +kernel

theorem capAudit_12_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 4 5 = some 100 := by
  decide +kernel

theorem capAudit_12_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12_clean 4 6 = some 350 := by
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

theorem capAudit_13_r3_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 5 = some 39 := by
  decide +kernel

theorem capAudit_13_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 3 6 = some 0 := by
  decide +kernel

theorem capAudit_13_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 5 = some 55 := by
  decide +kernel

theorem capAudit_13_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13_clean 4 6 = some 245 := by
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

theorem capAudit_14_r3_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 3 6 = some 45 := by
  decide +kernel

theorem capAudit_14_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 5 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 6 = some 225 := by
  decide +kernel

theorem capAudit_14_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14_clean 4 7 = some 276 := by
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
