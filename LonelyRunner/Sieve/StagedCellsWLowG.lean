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
# W-Sliced Track G (Sound ∀ s < j) Staged Cell Certificates & PDD-Sharp PD Verification (`k = 12..15`, `n = 11..14`)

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

/-! ### `n = 11` (`k = 12`) Track `G` / `baseLcm` (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7268`, `9` intervals) -/

section Track_11_G_baseLcm

def B_scen_11_G_baseLcm : ℚ := (29531 : ℚ) / 170
def B_target_11_G_baseLcm : ℚ := (434317 : ℚ) / 2500
theorem B_scen_le_target_11_G_baseLcm : B_scen_11_G_baseLcm ≤ B_target_11_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_12` (`38` primes, `[13..191]`). -/
def primes_11_G_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 181, 191
]
def NQ_11_G_baseLcm_p_gt_12 : ℕ := 446274087413792211471671380448343883549187813116706049866998578147307069
def modulus_11_G_baseLcm_p_gt_12 : ℕ := 12370717703110320101994730666028092451983486179595091702313200586243351952680

theorem primes_11_G_baseLcm_p_gt_12_prod_eq : (primes_11_G_baseLcm_p_gt_12.prod : ℕ) = NQ_11_G_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_G_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 174 1 27 100 modulus_11_G_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_p_gt_12 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 174 1 27 100 modulus_11_G_baseLcm_p_gt_12
    primes_11_G_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B47` (`34` primes, `[47..227]`). -/
def primes_11_G_baseLcm_B47 : List ℕ := [
  47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
  223, 227
]
def NQ_11_G_baseLcm_B47 : ℕ := 104393674394256968062095796644844685860098903024740146105089559088835817
def modulus_11_G_baseLcm_B47 : ℕ := 2893792654208803154681295482995094692041941591845796850033082577942528847240

theorem primes_11_G_baseLcm_B47_prod_eq : (primes_11_G_baseLcm_B47.prod : ℕ) = NQ_11_G_baseLcm_B47 := by decide +kernel

theorem primes_11_G_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 174 4 68 1000 modulus_11_G_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B47 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 174 4 68 1000 modulus_11_G_baseLcm_B47
    primes_11_G_baseLcm_B47_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B137` (`31` primes, `[137..307]`). -/
def primes_11_G_baseLcm_B137 : List ℕ := [
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307
]
def NQ_11_G_baseLcm_B137 : ℕ := 1193087253289621167760782705933418160278092412776733902291062160401049469
def modulus_11_G_baseLcm_B137 : ℕ := 33072378661188298770328896608474351402908721682171063771508243086317091280680

theorem primes_11_G_baseLcm_B137_prod_eq : (primes_11_G_baseLcm_B137.prod : ℕ) = NQ_11_G_baseLcm_B137 := by decide +kernel

theorem primes_11_G_baseLcm_B137_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 174 1 27 100 modulus_11_G_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B137 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 174 1 27 100 modulus_11_G_baseLcm_B137
    primes_11_G_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_G_baseLcm_i0 : List CellRow := [
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (297025 : ℚ) / 1790244, (16641 : ℚ) / 62500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459, (12 : ℚ) / 461, (19 : ℚ) / 222, (21 : ℚ) / 184], (13883 : ℚ) / 80, ⟨347, 18, (3 : ℚ) / 40⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459, (5 : ℚ) / 93, (20 : ℚ) / 279], (16001 : ℚ) / 94, ⟨340, 18, (21 : ℚ) / 47⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (9 : ℚ) / 259, (12 : ℚ) / 259, (16 : ℚ) / 259], (200853 : ℚ) / 1192, ⟨337, 18, (1 : ℚ) / 596⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (7 : ℚ) / 307, (9 : ℚ) / 296, (3 : ℚ) / 74, (13 : ℚ) / 215], (12882 : ℚ) / 77, ⟨334, 18, (46 : ℚ) / 77⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 401, (8 : ℚ) / 401, (22 : ℚ) / 827, (10 : ℚ) / 257, (13 : ℚ) / 215], (33309 : ℚ) / 202, ⟨329, 18, (80 : ℚ) / 101⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876, (297025 : ℚ) / 1790244], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257, (13 : ℚ) / 215], (57547 : ℚ) / 354, ⟨325, 18, (22 : ℚ) / 177⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459, (12 : ℚ) / 461], (12959 : ℚ) / 82, ⟨316, 18, (3 : ℚ) / 41⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459, (5 : ℚ) / 77], (18609 : ℚ) / 112, ⟨332, 18, (17 : ℚ) / 56⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (22 : ℚ) / 623, (21 : ℚ) / 446], (58451 : ℚ) / 350, ⟨334, 18, (1 : ℚ) / 175⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (7 : ℚ) / 307, (9 : ℚ) / 296, (3 : ℚ) / 74], (3802 : ℚ) / 23, ⟨330, 18, (14 : ℚ) / 23⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 401, (8 : ℚ) / 401, (22 : ℚ) / 827, (10 : ℚ) / 257], (5721 : ℚ) / 35, ⟨326, 18, (32 : ℚ) / 35⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257], (2253 : ℚ) / 14, ⟨321, 18, (6 : ℚ) / 7⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459], (20375 : ℚ) / 126, ⟨323, 18, (26 : ℚ) / 63⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459], (12921 : ℚ) / 79, ⟨327, 18, (9 : ℚ) / 79⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (77 : ℚ) / 1772], (22901 : ℚ) / 142, ⟨322, 18, (39 : ℚ) / 71⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (7 : ℚ) / 298, (12 : ℚ) / 383], (20177 : ℚ) / 125, ⟨322, 18, (104 : ℚ) / 125⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 401, (8 : ℚ) / 401, (22 : ℚ) / 827], (11241 : ℚ) / 70, ⟨321, 18, (6 : ℚ) / 35⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461], (47143 : ℚ) / 300, ⟨314, 18, (43 : ℚ) / 150⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145], (9407 : ℚ) / 62, ⟨303, 18, (14 : ℚ) / 31⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145], (14225 : ℚ) / 91, ⟨312, 18, (58 : ℚ) / 91⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (15 : ℚ) / 521], (28903 : ℚ) / 186, ⟨310, 18, (73 : ℚ) / 93⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 329, (3 : ℚ) / 148], (20963 : ℚ) / 136, ⟨308, 18, (19 : ℚ) / 68⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459], (19957 : ℚ) / 130, ⟨307, 18, (2 : ℚ) / 65⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449], (22331 : ℚ) / 154, ⟨290, 18, (1 : ℚ) / 77⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449], (15763 : ℚ) / 106, ⟨297, 18, (22 : ℚ) / 53⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 388], (30845 : ℚ) / 212, ⟨290, 18, (105 : ℚ) / 106⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402], (13597 : ℚ) / 92, ⟨295, 18, (27 : ℚ) / 46⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 1/1]` (`B ≤ 173.5375`). -/
theorem cells_11_G_baseLcm_i0_ok :
            cells_11_G_baseLcm_i0.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i1 : List CellRow := [
  ⟨2, 8, 15, (145200 : ℚ) / 3941, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (289 : ℚ) / 1764, (21025 : ℚ) / 79524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (7 : ℚ) / 272, (4 : ℚ) / 47, (16 : ℚ) / 141], (11459 : ℚ) / 66, ⟨347, 18, (8 : ℚ) / 33⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (7 : ℚ) / 132, (7 : ℚ) / 99], (20807 : ℚ) / 122, ⟨341, 18, (6 : ℚ) / 61⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (11 : ℚ) / 321, (17 : ℚ) / 372, (17 : ℚ) / 279], (7934 : ℚ) / 47, ⟨337, 18, (29 : ℚ) / 47⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874, (9 : ℚ) / 151], (8717 : ℚ) / 52, ⟨335, 18, (7 : ℚ) / 26⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 541, (32 : ℚ) / 1623, (26 : ℚ) / 989, (31 : ℚ) / 807, (9 : ℚ) / 151], (17185 : ℚ) / 104, ⟨330, 18, (25 : ℚ) / 52⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044, (289 : ℚ) / 1764], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (31 : ℚ) / 807, (9 : ℚ) / 151], (16293 : ℚ) / 100, ⟨325, 18, (43 : ℚ) / 50⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (7 : ℚ) / 272], (11554 : ℚ) / 73, ⟨316, 18, (40 : ℚ) / 73⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467, (12 : ℚ) / 187], (27621 : ℚ) / 166, ⟨332, 18, (65 : ℚ) / 83⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (10 : ℚ) / 287, (21 : ℚ) / 452], (10201 : ℚ) / 61, ⟨334, 18, (28 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (5 : ℚ) / 222, (10 : ℚ) / 333, (35 : ℚ) / 874], (16225 : ℚ) / 98, ⟨331, 18, (6 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 541, (32 : ℚ) / 1623, (26 : ℚ) / 989, (31 : ℚ) / 807], (41913 : ℚ) / 256, ⟨327, 18, (57 : ℚ) / 128⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900, (1026169 : ℚ) / 9847044], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272, (31 : ℚ) / 807], (24505 : ℚ) / 152, ⟨322, 18, (33 : ℚ) / 76⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467], (16350 : ℚ) / 101, ⟨323, 18, (77 : ℚ) / 101⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (8 : ℚ) / 467], (6713 : ℚ) / 41, ⟨327, 18, (19 : ℚ) / 41⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177, (3 : ℚ) / 70], (11623 : ℚ) / 72, ⟨322, 18, (31 : ℚ) / 36⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (11 : ℚ) / 474, (13 : ℚ) / 420], (10181 : ℚ) / 63, ⟨323, 18, (13 : ℚ) / 63⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 541, (32 : ℚ) / 1623, (26 : ℚ) / 989], (6592 : ℚ) / 41, ⟨321, 18, (23 : ℚ) / 41⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836, (866761 : ℚ) / 13176900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467, (7 : ℚ) / 272], (5665 : ℚ) / 36, ⟨314, 18, (13 : ℚ) / 18⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177], (5465 : ℚ) / 36, ⟨303, 18, (11 : ℚ) / 18⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (2 : ℚ) / 177], (18455 : ℚ) / 118, ⟨312, 18, (47 : ℚ) / 59⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209, (11 : ℚ) / 387], (18973 : ℚ) / 122, ⟨311, 18, (2 : ℚ) / 61⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 466, (13 : ℚ) / 649], (4011 : ℚ) / 26, ⟨308, 18, (7 : ℚ) / 13⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900, (175561 : ℚ) / 4384836], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485, (8 : ℚ) / 467], (12601 : ℚ) / 82, ⟨307, 18, (14 : ℚ) / 41⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209], (9719 : ℚ) / 67, ⟨290, 18, (8 : ℚ) / 67⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (4489 : ℚ) / 386884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 1209], (6843 : ℚ) / 46, ⟨297, 18, (12 : ℚ) / 23⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 279], (22703 : ℚ) / 156, ⟨291, 18, (5 : ℚ) / 78⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (4489 : ℚ) / 386884, (534361 : ℚ) / 23328900], [(1 : ℚ) / 799, (5 : ℚ) / 539, (6 : ℚ) / 485], (6062 : ℚ) / 41, ⟨295, 18, (29 : ℚ) / 41⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 17/16]` (`B ≤ 173.6212`). -/
theorem cells_11_G_baseLcm_i1_ok :
            cells_11_G_baseLcm_i1.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2617, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (1181569 : ℚ) / 7257636, (37249 : ℚ) / 142884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (10 : ℚ) / 393, (14 : ℚ) / 167, (37 : ℚ) / 331], (29531 : ℚ) / 170, ⟨347, 18, (36 : ℚ) / 85⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (18 : ℚ) / 341, (24 : ℚ) / 341], (8369 : ℚ) / 49, ⟨341, 18, (29 : ℚ) / 49⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (20 : ℚ) / 587, (80 : ℚ) / 1761, (55 : ℚ) / 908], (19947 : ℚ) / 118, ⟨338, 18, (5 : ℚ) / 59⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201, (10 : ℚ) / 169], (16447 : ℚ) / 98, ⟨335, 18, (32 : ℚ) / 49⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732, (19 : ℚ) / 493, (10 : ℚ) / 169], (13402 : ℚ) / 81, ⟨330, 18, (74 : ℚ) / 81⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1181569 : ℚ) / 7257636], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493, (10 : ℚ) / 169], (7507 : ℚ) / 46, ⟨326, 18, (9 : ℚ) / 23⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (10 : ℚ) / 393], (24731 : ℚ) / 156, ⟨317, 18, (5 : ℚ) / 78⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (19 : ℚ) / 297], (7997 : ℚ) / 48, ⟨333, 18, (5 : ℚ) / 24⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (6 : ℚ) / 173, (8 : ℚ) / 173], (20425 : ℚ) / 122, ⟨334, 18, (51 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201], (20217 : ℚ) / 122, ⟨331, 18, (26 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732, (19 : ℚ) / 493], (16226 : ℚ) / 99, ⟨327, 18, (79 : ℚ) / 99⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493], (12754 : ℚ) / 79, ⟨322, 18, (70 : ℚ) / 79⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (2107 : ℚ) / 13, ⟨324, 18, (2 : ℚ) / 13⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (20327 : ℚ) / 124, ⟨327, 18, (53 : ℚ) / 62⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719, (17 : ℚ) / 401], (8243 : ℚ) / 51, ⟨323, 18, (13 : ℚ) / 51⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (5 : ℚ) / 218, (10 : ℚ) / 327], (26533 : ℚ) / 164, ⟨323, 18, (47 : ℚ) / 82⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732], (6439 : ℚ) / 40, ⟨321, 18, (19 : ℚ) / 20⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59, (10 : ℚ) / 393], (12766 : ℚ) / 81, ⟨315, 18, (17 : ℚ) / 81⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719], (18537 : ℚ) / 122, ⟨303, 18, (54 : ℚ) / 61⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 719], (15497 : ℚ) / 99, ⟨313, 18, (7 : ℚ) / 99⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068, (8 : ℚ) / 285], (10739 : ℚ) / 69, ⟨311, 18, (19 : ℚ) / 69⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 539, (17 : ℚ) / 859], (18837 : ℚ) / 122, ⟨308, 18, (49 : ℚ) / 61⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327, (1 : ℚ) / 59], (13539 : ℚ) / 88, ⟨307, 18, (31 : ℚ) / 44⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068], (14221 : ℚ) / 98, ⟨290, 18, (11 : ℚ) / 49⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 1068], (19941 : ℚ) / 134, ⟨297, 18, (42 : ℚ) / 67⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 396], (18929 : ℚ) / 130, ⟨291, 18, (14 : ℚ) / 65⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 799, (1 : ℚ) / 109, (4 : ℚ) / 327], (18941 : ℚ) / 128, ⟨295, 18, (61 : ℚ) / 64⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[17/16, 9/8]` (`B ≤ 173.7118`). -/
theorem cells_11_G_baseLcm_i2_ok :
            cells_11_G_baseLcm_i2.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i2_s2 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2617, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (13 : ℚ) / 799, (52 : ℚ) / 2397, (10 : ℚ) / 157, (24 : ℚ) / 191], (4051 : ℚ) / 23, ⟨352, 18, (6 : ℚ) / 23⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (9 : ℚ) / 248, (3 : ℚ) / 62], (5261 : ℚ) / 30, ⟨350, 18, (11 : ℚ) / 15⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (9 : ℚ) / 364, (3 : ℚ) / 91, (4 : ℚ) / 91], (21673 : ℚ) / 124, ⟨349, 18, (35 : ℚ) / 62⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (15 : ℚ) / 862, (10 : ℚ) / 431, (37 : ℚ) / 1196, (37 : ℚ) / 897], (11686 : ℚ) / 67, ⟨348, 18, (56 : ℚ) / 67⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 404, (5 : ℚ) / 303, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409], (15863 : ℚ) / 92, ⟨344, 18, (39 : ℚ) / 46⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (9 : ℚ) / 427, (12 : ℚ) / 427, (16 : ℚ) / 427], (15458 : ℚ) / 91, ⟨339, 18, (67 : ℚ) / 91⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (13 : ℚ) / 799, (52 : ℚ) / 2397], (1921 : ℚ) / 12, ⟨320, 18, (1 : ℚ) / 6⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (19 : ℚ) / 297], (9355 : ℚ) / 56, ⟨334, 18, (3 : ℚ) / 28⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (6 : ℚ) / 173, (8 : ℚ) / 173], (16451 : ℚ) / 98, ⟨335, 18, (36 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (11 : ℚ) / 523, (17 : ℚ) / 606, (11 : ℚ) / 256], (11317 : ℚ) / 68, ⟨332, 18, (29 : ℚ) / 34⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (9 : ℚ) / 665, (12 : ℚ) / 665, (9 : ℚ) / 374, (11 : ℚ) / 256], (10066 : ℚ) / 61, ⟨330, 18, (2 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (10 : ℚ) / 1089, (40 : ℚ) / 3267, (43 : ℚ) / 2634, (17 : ℚ) / 781, (11 : ℚ) / 256], (14955 : ℚ) / 92, ⟨325, 18, (5 : ℚ) / 46⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (25029 : ℚ) / 154, ⟨325, 18, (4 : ℚ) / 77⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (23999 : ℚ) / 146, ⟨328, 18, (55 : ℚ) / 73⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (52441 : ℚ) / 864900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (17 : ℚ) / 448], (13991 : ℚ) / 86, ⟨325, 18, (16 : ℚ) / 43⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (11 : ℚ) / 523, (17 : ℚ) / 606], (12239 : ℚ) / 75, ⟨326, 18, (28 : ℚ) / 75⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900], [(1 : ℚ) / 900, (3 : ℚ) / 775, (9 : ℚ) / 665, (12 : ℚ) / 665, (9 : ℚ) / 374], (6833 : ℚ) / 42, ⟨325, 18, (8 : ℚ) / 21⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (52441 : ℚ) / 864900], [(1 : ℚ) / 900, (10 : ℚ) / 1089, (40 : ℚ) / 3267, (43 : ℚ) / 2634, (17 : ℚ) / 781], (8603 : ℚ) / 54, ⟨318, 18, (17 : ℚ) / 27⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719], (11277 : ℚ) / 74, ⟨304, 18, (29 : ℚ) / 37⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719], (10204 : ℚ) / 65, ⟨313, 18, (63 : ℚ) / 65⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 285], (3590 : ℚ) / 23, ⟨312, 18, (4 : ℚ) / 23⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 539, (17 : ℚ) / 859], (17653 : ℚ) / 114, ⟨309, 18, (40 : ℚ) / 57⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (4 : ℚ) / 433, (16 : ℚ) / 1299, (1 : ℚ) / 59], (8957 : ℚ) / 58, ⟨308, 18, (25 : ℚ) / 29⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068], (8297 : ℚ) / 57, ⟨291, 18, (7 : ℚ) / 57⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068], (11941 : ℚ) / 80, ⟨298, 18, (21 : ℚ) / 40⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 396], (12853 : ℚ) / 88, ⟨292, 18, (5 : ℚ) / 44⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (4 : ℚ) / 433, (16 : ℚ) / 1299], (43081 : ℚ) / 290, ⟨297, 18, (16 : ℚ) / 145⟩⟩
]

theorem prevCells_11_G_baseLcm_i2_s2_ok :
    prevCells_11_G_baseLcm_i2_s2.all (checkCellRow 11 ((4051 : ℚ) / 23)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i2_s2 : List (ℕ × ℚ) := [(2, (16928412290554958 : ℚ)), (3, (10390547339964762 : ℚ)), (4, (2045509104825704 : ℚ)), (5, (822934258593750 : ℚ)), (6, (160748351583750 : ℚ)), (7, (29213423190000 : ℚ))]

theorem lam_11_G_baseLcm_i2_s2_ok_p1 :
    (prevCells_11_G_baseLcm_i2_s2.take 13).all (checkCellLambdaRow lam_11_G_baseLcm_i2_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i2_s2_ok_p2 :
    (prevCells_11_G_baseLcm_i2_s2.drop 13).all (checkCellLambdaRow lam_11_G_baseLcm_i2_s2) = true := by
  decide +kernel

theorem lam_11_G_baseLcm_i2_s2_ok :
    prevCells_11_G_baseLcm_i2_s2.all (checkCellLambdaRow lam_11_G_baseLcm_i2_s2) = true :=
  StagedCells.list_all_of_split 13 prevCells_11_G_baseLcm_i2_s2 (checkCellLambdaRow lam_11_G_baseLcm_i2_s2) lam_11_G_baseLcm_i2_s2_ok_p1 lam_11_G_baseLcm_i2_s2_ok_p2

def dmaxW_11_G_baseLcm_i2_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨329, 18, (71 : ℚ) / 133⟩⟩
]

theorem dmaxW_11_G_baseLcm_i2_s2_ok :
    dmaxW_11_G_baseLcm_i2_s2.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i2_s2) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i2_s2 : ℚ := (4051 : ℚ) / 23

def pdW_11_G_baseLcm_i2_s2 : List PddWitness := [
  ⟨1, 9, 141, (2 : ℚ), ⟨349, 18, (40 : ℚ) / 43⟩, 177, 1, 86, 100⟩,
  ⟨6, 3, 161, (207 : ℚ), ⟨338, 18, (41 : ℚ) / 69⟩, 177, 1, 86, 100⟩,
  ⟨6, 4, 161, (346 : ℚ), ⟨333, 18, (54 : ℚ) / 59⟩, 177, 1, 86, 100⟩,
  ⟨6, 5, 161, (485 : ℚ), ⟨329, 18, (17 : ℚ) / 61⟩, 177, 1, 86, 100⟩,
  ⟨8, 2, 63, (298 : ℚ), ⟨343, 18, (32 : ℚ) / 129⟩, 177, 1, 86, 100⟩,
  ⟨8, 3, 63, (756 : ℚ), ⟨338, 18, (39 : ℚ) / 80⟩, 177, 1, 86, 100⟩,
  ⟨9, 2, 6, (301 : ℚ), ⟨343, 18, (23 : ℚ) / 96⟩, 177, 1, 86, 100⟩
]

theorem pdW_11_G_baseLcm_i2_s2_ok :
    pdW_11_G_baseLcm_i2_s2.all (checkPddWitnessRowQ 128 11 B_prior_11_G_baseLcm_i2_s2 StagedCellsLow.sharpM_11 lam_11_G_baseLcm_i2_s2 NQ_11_G_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_G_baseLcm_i3 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2771, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (1177225 : ℚ) / 7322436, (1338649 : ℚ) / 5171076], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771, (11 : ℚ) / 435, (43 : ℚ) / 517, (58 : ℚ) / 523], (9898 : ℚ) / 57, ⟨347, 18, (17 : ℚ) / 57⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771, (13 : ℚ) / 250, (19 : ℚ) / 274], (47221 : ℚ) / 276, ⟨342, 18, (25 : ℚ) / 138⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (4 : ℚ) / 119, (13 : ℚ) / 290, (26 : ℚ) / 435], (8807 : ℚ) / 52, ⟨338, 18, (19 : ℚ) / 26⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (11 : ℚ) / 497, (17 : ℚ) / 576, (17 : ℚ) / 432, (7 : ℚ) / 120], (13624 : ℚ) / 81, ⟨336, 18, (32 : ℚ) / 81⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 413, (8 : ℚ) / 413, (32 : ℚ) / 1239, (15 : ℚ) / 398, (7 : ℚ) / 120], (14255 : ℚ) / 86, ⟨331, 18, (22 : ℚ) / 43⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084, (1177225 : ℚ) / 7322436], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771, (11 : ℚ) / 435, (15 : ℚ) / 398, (7 : ℚ) / 120], (24201 : ℚ) / 148, ⟨327, 18, (3 : ℚ) / 74⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771, (11 : ℚ) / 435], (5237 : ℚ) / 33, ⟨317, 18, (13 : ℚ) / 33⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771, (8 : ℚ) / 127], (28693 : ℚ) / 172, ⟨333, 18, (55 : ℚ) / 86⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (9 : ℚ) / 263, (12 : ℚ) / 263], (62037 : ℚ) / 370, ⟨335, 18, (62 : ℚ) / 185⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (11 : ℚ) / 497, (17 : ℚ) / 576, (17 : ℚ) / 432], (28553 : ℚ) / 172, ⟨332, 18, (1 : ℚ) / 86⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 413, (8 : ℚ) / 413, (32 : ℚ) / 1239, (15 : ℚ) / 398], (23305 : ℚ) / 142, ⟨328, 18, (17 : ℚ) / 71⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771, (11 : ℚ) / 435, (15 : ℚ) / 398], (11965 : ℚ) / 74, ⟨323, 18, (14 : ℚ) / 37⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771], (8597 : ℚ) / 53, ⟨324, 18, (22 : ℚ) / 53⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771], (14109 : ℚ) / 86, ⟨328, 18, (5 : ℚ) / 43⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (11 : ℚ) / 261], (27823 : ℚ) / 172, ⟨323, 18, (45 : ℚ) / 86⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (5 : ℚ) / 219, (13 : ℚ) / 427], (19109 : ℚ) / 118, ⟨323, 18, (52 : ℚ) / 59⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 413, (8 : ℚ) / 413, (32 : ℚ) / 1239], (8859 : ℚ) / 55, ⟨322, 18, (8 : ℚ) / 55⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771, (11 : ℚ) / 435], (14511 : ℚ) / 92, ⟨315, 18, (21 : ℚ) / 46⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539], (17029 : ℚ) / 112, ⟨304, 18, (5 : ℚ) / 56⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539], (12531 : ℚ) / 80, ⟨313, 18, (11 : ℚ) / 40⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (11 : ℚ) / 393], (9657 : ℚ) / 62, ⟨311, 18, (16 : ℚ) / 31⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 339, (6 : ℚ) / 305], (20081 : ℚ) / 130, ⟨308, 18, (61 : ℚ) / 65⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771], (2617 : ℚ) / 17, ⟨307, 18, (15 : ℚ) / 17⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311], (8713 : ℚ) / 60, ⟨290, 18, (13 : ℚ) / 30⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311], (9084 : ℚ) / 61, ⟨297, 18, (51 : ℚ) / 61⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (14 : ℚ) / 797], (29711 : ℚ) / 204, ⟨291, 18, (29 : ℚ) / 102⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411], (3997 : ℚ) / 27, ⟨296, 18, (2 : ℚ) / 27⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[9/8, 19/16]` (`B ≤ 173.6491`). -/
theorem cells_11_G_baseLcm_i3_ok :
            cells_11_G_baseLcm_i3.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i4 : List CellRow := [
  ⟨2, 8, 15, (1210 : ℚ) / 39, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (73441 : ℚ) / 459684, (83521 : ℚ) / 324900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 133, (15 : ℚ) / 136], (6947 : ℚ) / 40, ⟨347, 18, (7 : ℚ) / 20⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (31 : ℚ) / 599, (57 : ℚ) / 826], (17477 : ℚ) / 102, ⟨342, 18, (35 : ℚ) / 51⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (12 : ℚ) / 359, (16 : ℚ) / 359, (23 : ℚ) / 387], (28493 : ℚ) / 168, ⟨339, 18, (17 : ℚ) / 84⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409, (15 : ℚ) / 259], (9935 : ℚ) / 59, ⟨336, 18, (46 : ℚ) / 59⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291, (15 : ℚ) / 259], (7137 : ℚ) / 43, ⟨331, 18, (41 : ℚ) / 43⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244, (73441 : ℚ) / 459684], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291, (15 : ℚ) / 259], (6060 : ℚ) / 37, ⟨327, 18, (21 : ℚ) / 37⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (1 : ℚ) / 40], (27341 : ℚ) / 172, ⟨317, 18, (79 : ℚ) / 86⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899, (13 : ℚ) / 207], (32405 : ℚ) / 194, ⟨334, 18, (7 : ℚ) / 97⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (14 : ℚ) / 411, (56 : ℚ) / 1233], (8393 : ℚ) / 50, ⟨335, 18, (18 : ℚ) / 25⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409], (19939 : ℚ) / 120, ⟨332, 18, (19 : ℚ) / 60⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431, (11 : ℚ) / 291], (13637 : ℚ) / 83, ⟨328, 18, (50 : ℚ) / 83⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900, (1018081 : ℚ) / 9998244], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40, (11 : ℚ) / 291], (3724 : ℚ) / 23, ⟨323, 18, (19 : ℚ) / 23⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899], (13967 : ℚ) / 86, ⟨324, 18, (35 : ℚ) / 43⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (15 : ℚ) / 899], (10841 : ℚ) / 66, ⟨328, 18, (17 : ℚ) / 33⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365, (59 : ℚ) / 1415], (12957 : ℚ) / 80, ⟨323, 18, (37 : ℚ) / 40⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (16 : ℚ) / 709, (30 : ℚ) / 997], (1297 : ℚ) / 8, ⟨324, 18, (1 : ℚ) / 4⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 209, (4 : ℚ) / 209, (11 : ℚ) / 431], (19675 : ℚ) / 122, ⟨322, 18, (33 : ℚ) / 61⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524, (214369 : ℚ) / 3348900], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899, (1 : ℚ) / 40], (5055 : ℚ) / 32, ⟨315, 18, (15 : ℚ) / 16⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365], (8979 : ℚ) / 59, ⟨304, 18, (22 : ℚ) / 59⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (4 : ℚ) / 365], (12072 : ℚ) / 77, ⟨313, 18, (43 : ℚ) / 77⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885, (11 : ℚ) / 398], (9353 : ℚ) / 60, ⟨311, 18, (23 : ℚ) / 30⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 343, (9 : ℚ) / 463], (48235 : ℚ) / 312, ⟨309, 18, (31 : ℚ) / 156⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100, (693889 : ℚ) / 17791524], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831, (15 : ℚ) / 899], (9093 : ℚ) / 59, ⟨308, 18, (14 : ℚ) / 59⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885], (32541 : ℚ) / 224, ⟨290, 18, (61 : ℚ) / 112⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (358801 : ℚ) / 31606884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (12 : ℚ) / 1885], (5661 : ℚ) / 38, ⟨297, 18, (18 : ℚ) / 19⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 404], (18069 : ℚ) / 124, ⟨291, 18, (27 : ℚ) / 62⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (358801 : ℚ) / 31606884, (14641 : ℚ) / 656100], [(1 : ℚ) / 799, (5 : ℚ) / 554, (10 : ℚ) / 831], (19853 : ℚ) / 134, ⟨296, 18, (21 : ℚ) / 67⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/16, 5/4]` (`B ≤ 173.675`). -/
theorem cells_11_G_baseLcm_i4_ok :
            cells_11_G_baseLcm_i4.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i5 : List CellRow := [
  ⟨2, 8, 15, (242000 : ℚ) / 8237, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (130321 : ℚ) / 820836, (148225 : ℚ) / 580644], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241, (9 : ℚ) / 362, (11 : ℚ) / 134, (15 : ℚ) / 137], (17186 : ℚ) / 99, ⟨347, 18, (19 : ℚ) / 99⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (1014049 : ℚ) / 10074276, (130321 : ℚ) / 820836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241, (11 : ℚ) / 214, (17 : ℚ) / 248], (32933 : ℚ) / 192, ⟨343, 18, (5 : ℚ) / 96⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276, (130321 : ℚ) / 820836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (9 : ℚ) / 271, (12 : ℚ) / 271, (15 : ℚ) / 254], (7980 : ℚ) / 47, ⟨339, 18, (27 : ℚ) / 47⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276, (130321 : ℚ) / 820836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (40 : ℚ) / 1841, (27 : ℚ) / 932, (9 : ℚ) / 233, (14 : ℚ) / 241], (12479 : ℚ) / 74, ⟨337, 18, (10 : ℚ) / 37⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276, (130321 : ℚ) / 820836], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 771, (9 : ℚ) / 473, (12 : ℚ) / 473, (22 : ℚ) / 595, (14 : ℚ) / 241], (8309 : ℚ) / 50, ⟨332, 18, (9 : ℚ) / 25⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276, (130321 : ℚ) / 820836], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241, (9 : ℚ) / 362, (22 : ℚ) / 595, (14 : ℚ) / 241], (22633 : ℚ) / 138, ⟨328, 18, (1 : ℚ) / 69⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241, (9 : ℚ) / 362], (11296 : ℚ) / 71, ⟨318, 18, (14 : ℚ) / 71⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241, (6 : ℚ) / 97], (15385 : ℚ) / 92, ⟨334, 18, (21 : ℚ) / 46⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 119, (13 : ℚ) / 290], (17817 : ℚ) / 106, ⟨336, 18, (9 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (40 : ℚ) / 1841, (27 : ℚ) / 932, (9 : ℚ) / 233], (14645 : ℚ) / 88, ⟨332, 18, (37 : ℚ) / 44⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 771, (9 : ℚ) / 473, (12 : ℚ) / 473, (22 : ℚ) / 595], (7897 : ℚ) / 48, ⟨329, 18, (1 : ℚ) / 24⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241, (9 : ℚ) / 362, (22 : ℚ) / 595], (15891 : ℚ) / 98, ⟨324, 18, (15 : ℚ) / 49⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241], (20477 : ℚ) / 126, ⟨325, 18, (2 : ℚ) / 63⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241], (38133 : ℚ) / 232, ⟨328, 18, (85 : ℚ) / 116⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (8 : ℚ) / 193], (28201 : ℚ) / 174, ⟨324, 18, (13 : ℚ) / 87⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (7 : ℚ) / 312, (7 : ℚ) / 234], (10059 : ℚ) / 62, ⟨324, 18, (15 : ℚ) / 31⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 771, (9 : ℚ) / 473, (12 : ℚ) / 473], (19687 : ℚ) / 122, ⟨322, 18, (45 : ℚ) / 61⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241, (9 : ℚ) / 362], (19919 : ℚ) / 126, ⟨316, 18, (11 : ℚ) / 63⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917], (23449 : ℚ) / 154, ⟨304, 18, (41 : ℚ) / 77⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917], (11137 : ℚ) / 71, ⟨313, 18, (51 : ℚ) / 71⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (11 : ℚ) / 400], (8578 : ℚ) / 55, ⟨311, 18, (51 : ℚ) / 55⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (26 : ℚ) / 1795, (9 : ℚ) / 466], (15467 : ℚ) / 100, ⟨309, 18, (17 : ℚ) / 50⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241], (4472 : ℚ) / 29, ⟨308, 18, (12 : ℚ) / 29⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793], (18311 : ℚ) / 126, ⟨290, 18, (41 : ℚ) / 63⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793], (28017 : ℚ) / 188, ⟨298, 18, (5 : ℚ) / 94⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 523], (13701 : ℚ) / 94, ⟨291, 18, (24 : ℚ) / 47⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919], (13043 : ℚ) / 88, ⟨296, 18, (19 : ℚ) / 44⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 21/16]` (`B ≤ 173.596`). -/
theorem cells_11_G_baseLcm_i5_ok :
            cells_11_G_baseLcm_i5.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i6 : List CellRow := [
  ⟨2, 8, 15, (726000 : ℚ) / 26311, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (1168561 : ℚ) / 7452900, (1329409 : ℚ) / 5280804], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361, (30 : ℚ) / 1231, (11 : ℚ) / 136, (11 : ℚ) / 102], (6599 : ℚ) / 38, ⟨347, 18, (6 : ℚ) / 19⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (253009 : ℚ) / 2528100, (1168561 : ℚ) / 7452900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361, (4 : ℚ) / 79, (16 : ℚ) / 237], (28523 : ℚ) / 166, ⟨343, 18, (54 : ℚ) / 83⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100, (1168561 : ℚ) / 7452900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (2 : ℚ) / 61, (8 : ℚ) / 183, (13 : ℚ) / 223], (7316 : ℚ) / 43, ⟨340, 18, (12 : ℚ) / 43⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100, (1168561 : ℚ) / 7452900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 324, (7 : ℚ) / 243, (28 : ℚ) / 729, (11 : ℚ) / 194], (30067 : ℚ) / 178, ⟨337, 18, (74 : ℚ) / 89⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100, (1168561 : ℚ) / 7452900], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 638, (6 : ℚ) / 319, (8 : ℚ) / 319, (22 : ℚ) / 593, (11 : ℚ) / 194], (20977 : ℚ) / 126, ⟨332, 18, (61 : ℚ) / 63⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100, (1168561 : ℚ) / 7452900], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361, (30 : ℚ) / 1231, (22 : ℚ) / 593, (11 : ℚ) / 194], (7067 : ℚ) / 43, ⟨328, 18, (30 : ℚ) / 43⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361, (30 : ℚ) / 1231], (7011 : ℚ) / 44, ⟨318, 18, (15 : ℚ) / 22⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361, (15 : ℚ) / 244], (6361 : ℚ) / 38, ⟨334, 18, (15 : ℚ) / 19⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (8 : ℚ) / 239, (32 : ℚ) / 717], (22885 : ℚ) / 136, ⟨336, 18, (37 : ℚ) / 68⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 324, (7 : ℚ) / 243, (28 : ℚ) / 729], (19655 : ℚ) / 118, ⟨333, 18, (8 : ℚ) / 59⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 638, (6 : ℚ) / 319, (8 : ℚ) / 319, (22 : ℚ) / 593], (24045 : ℚ) / 146, ⟨329, 18, (28 : ℚ) / 73⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361, (30 : ℚ) / 1231, (22 : ℚ) / 593], (21107 : ℚ) / 130, ⟨324, 18, (47 : ℚ) / 65⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361], (8783 : ℚ) / 54, ⟨325, 18, (8 : ℚ) / 27⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361], (62016 : ℚ) / 377, ⟨328, 18, (376 : ℚ) / 377⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (18 : ℚ) / 439], (8276 : ℚ) / 51, ⟨324, 18, (28 : ℚ) / 51⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (9 : ℚ) / 406, (6 : ℚ) / 203], (1137 : ℚ) / 7, ⟨324, 18, (6 : ℚ) / 7⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 638, (6 : ℚ) / 319, (8 : ℚ) / 319], (19387 : ℚ) / 120, ⟨323, 18, (7 : ℚ) / 60⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361, (30 : ℚ) / 1231], (13615 : ℚ) / 86, ⟨316, 18, (27 : ℚ) / 43⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652], (4877 : ℚ) / 32, ⟨304, 18, (13 : ℚ) / 16⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652], (152917 : ℚ) / 974, ⟨313, 18, (486 : ℚ) / 487⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (9 : ℚ) / 329], (23407 : ℚ) / 150, ⟨312, 18, (7 : ℚ) / 75⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 486, (14 : ℚ) / 729], (8665 : ℚ) / 56, ⟨309, 18, (13 : ℚ) / 28⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361], (10957 : ℚ) / 71, ⟨308, 18, (46 : ℚ) / 71⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961], (4216 : ℚ) / 29, ⟨290, 18, (22 : ℚ) / 29⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961], (9243 : ℚ) / 62, ⟨298, 18, (5 : ℚ) / 31⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 471], (16041 : ℚ) / 110, ⟨291, 18, (36 : ℚ) / 55⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169], (6972 : ℚ) / 47, ⟨296, 18, (32 : ℚ) / 47⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 173.6579`). -/
theorem cells_11_G_baseLcm_i6_ok :
            cells_11_G_baseLcm_i6.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i7 : List CellRow := [
  ⟨2, 8, 15, (45375 : ℚ) / 1747, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (286225 : ℚ) / 1954404, (1366561 : ℚ) / 4848804], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454, (9 : ℚ) / 392, (16 : ℚ) / 183, (18 : ℚ) / 133], (9699 : ℚ) / 56, ⟨346, 18, (11 : ℚ) / 28⟩⟩,
  ⟨3, 7, 97, (4694800 : ℚ) / 15063, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (247009 : ℚ) / 2643876, (286225 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454, (7 : ℚ) / 148, (7 : ℚ) / 111], (21537 : ℚ) / 124, ⟨347, 18, (23 : ℚ) / 62⟩⟩,
  ⟨3, 7, 105, (1694000 : ℚ) / 5021, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876, (286225 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (16 : ℚ) / 523, (33 : ℚ) / 809, (13 : ℚ) / 239], (8599 : ℚ) / 50, ⟨343, 18, (24 : ℚ) / 25⟩⟩,
  ⟨3, 7, 127, (6146800 : ℚ) / 15063, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876, (286225 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (8 : ℚ) / 399, (5 : ℚ) / 187, (20 : ℚ) / 561, (15 : ℚ) / 283], (18257 : ℚ) / 107, ⟨341, 18, (27 : ℚ) / 107⟩⟩,
  ⟨3, 7, 135, (2178000 : ℚ) / 5021, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876, (286225 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 685, (12 : ℚ) / 685, (5 : ℚ) / 214, (14 : ℚ) / 407, (15 : ℚ) / 283], (42083 : ℚ) / 250, ⟨336, 18, (83 : ℚ) / 125⟩⟩,
  ⟨3, 7, 157, (7598800 : ℚ) / 15063, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876, (286225 : ℚ) / 1954404], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454, (9 : ℚ) / 392, (14 : ℚ) / 407, (15 : ℚ) / 283], (52114 : ℚ) / 313, ⟨332, 18, (312 : ℚ) / 313⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454, (9 : ℚ) / 392], (33465 : ℚ) / 208, ⟨321, 18, (81 : ℚ) / 104⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454, (16 : ℚ) / 279], (60501 : ℚ) / 358, ⟨337, 18, (178 : ℚ) / 179⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (15 : ℚ) / 481, (20 : ℚ) / 481], (18005 : ℚ) / 106, ⟨339, 18, (38 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1125, (10890000 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (8 : ℚ) / 399, (5 : ℚ) / 187, (20 : ℚ) / 561], (9745 : ℚ) / 58, ⟨336, 18, (1 : ℚ) / 29⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 685, (12 : ℚ) / 685, (5 : ℚ) / 214, (14 : ℚ) / 407], (17293 : ℚ) / 104, ⟨332, 18, (29 : ℚ) / 52⟩⟩,
  ⟨4, 6, 1485, (14374800 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454, (9 : ℚ) / 392, (14 : ℚ) / 407], (196115 : ℚ) / 1194, ⟨328, 18, (299 : ℚ) / 597⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454], (16223 : ℚ) / 99, ⟨327, 18, (73 : ℚ) / 99⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454], (9446 : ℚ) / 57, ⟨331, 18, (25 : ℚ) / 57⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (16 : ℚ) / 417], (13893 : ℚ) / 85, ⟨326, 18, (76 : ℚ) / 85⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (5 : ℚ) / 243, (9 : ℚ) / 328], (14385 : ℚ) / 88, ⟨326, 18, (41 : ℚ) / 44⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 685, (12 : ℚ) / 685, (5 : ℚ) / 214], (19853 : ℚ) / 122, ⟨325, 18, (28 : ℚ) / 61⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454, (9 : ℚ) / 392], (17257 : ℚ) / 108, ⟨319, 18, (31 : ℚ) / 54⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311], (17926 : ℚ) / 117, ⟨306, 18, (50 : ℚ) / 117⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311], (23671 : ℚ) / 150, ⟨315, 18, (46 : ℚ) / 75⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (10 : ℚ) / 399], (25393 : ℚ) / 162, ⟨313, 18, (40 : ℚ) / 81⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 601, (3 : ℚ) / 169], (20539 : ℚ) / 132, ⟨311, 18, (13 : ℚ) / 66⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454], (4975 : ℚ) / 32, ⟨310, 18, (15 : ℚ) / 16⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (14851 : ℚ) / 102, ⟨291, 18, (10 : ℚ) / 51⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (18961 : ℚ) / 127, ⟨298, 18, (76 : ℚ) / 127⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 703], (11556 : ℚ) / 79, ⟨292, 18, (44 : ℚ) / 79⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174], (18485 : ℚ) / 124, ⟨298, 18, (9 : ℚ) / 62⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 33/16]` (`B ≤ 173.6855`). -/
theorem cells_11_G_baseLcm_i7_ok :
            cells_11_G_baseLcm_i7.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def cells_11_G_baseLcm_i8 : List CellRow := [
  ⟨2, 8, 15, (242000 : ℚ) / 16293, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (1104601 : ℚ) / 8468100, (332929 : ℚ) / 1313316], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352, (62 : ℚ) / 807, (31 : ℚ) / 252], (16102 : ℚ) / 93, ⟨346, 18, (26 : ℚ) / 93⟩⟩,
  ⟨3, 7, 97, (293425 : ℚ) / 1528, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (8 : ℚ) / 193, (11 : ℚ) / 199], (9367 : ℚ) / 54, ⟨346, 18, (25 : ℚ) / 27⟩⟩,
  ⟨3, 7, 105, (317625 : ℚ) / 1528, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (10 : ℚ) / 373, (33 : ℚ) / 923, (44 : ℚ) / 923], (6698 : ℚ) / 39, ⟨343, 18, (19 : ℚ) / 39⟩⟩,
  ⟨3, 7, 127, (384175 : ℚ) / 1528, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798, (11 : ℚ) / 234], (17417 : ℚ) / 102, ⟨341, 18, (26 : ℚ) / 51⟩⟩,
  ⟨3, 7, 135, (408375 : ℚ) / 1528, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67, (11 : ℚ) / 234], (57749 : ℚ) / 342, ⟨337, 18, (122 : ℚ) / 171⟩⟩,
  ⟨3, 7, 157, (474925 : ℚ) / 1528, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596, (1104601 : ℚ) / 8468100], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352, (2 : ℚ) / 67, (11 : ℚ) / 234], (2173 : ℚ) / 13, ⟨334, 18, (4 : ℚ) / 13⟩⟩,
  ⟨4, 6, 55, (2662000 : ℚ) / 12783, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (7 : ℚ) / 352], (6805 : ℚ) / 42, ⟨324, 18, (1 : ℚ) / 21⟩⟩,
  ⟨4, 6, 600, (9680000 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371, (9 : ℚ) / 181], (18884 : ℚ) / 111, ⟨340, 18, (28 : ℚ) / 111⟩⟩,
  ⟨4, 6, 1029, (16601200 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (11 : ℚ) / 406, (22 : ℚ) / 609], (18127 : ℚ) / 106, ⟨342, 18, (1 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1125, (18150000 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (29324 : ℚ) / 173, ⟨339, 18, (1 : ℚ) / 173⟩⟩,
  ⟨4, 6, 1323, (21344400 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67], (17825 : ℚ) / 106, ⟨336, 18, (17 : ℚ) / 53⟩⟩,
  ⟨4, 6, 1485, (23958000 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352, (2 : ℚ) / 67], (13301 : ℚ) / 80, ⟨332, 18, (21 : ℚ) / 40⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (10551 : ℚ) / 64, ⟨329, 18, (23 : ℚ) / 32⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (5 : ℚ) / 371], (16671 : ℚ) / 100, ⟨333, 18, (21 : ℚ) / 50⟩⟩,
  ⟨5, 5, 7203, (4648336 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217, (28 : ℚ) / 839], (7072 : ℚ) / 43, ⟨328, 18, (40 : ℚ) / 43⟩⟩,
  ⟨5, 5, 11025, (1422960 : ℚ) / 23, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (5 : ℚ) / 274, (10 : ℚ) / 411], (13183 : ℚ) / 80, ⟨329, 18, (23 : ℚ) / 40⟩⟩,
  ⟨5, 5, 15309, (9879408 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809], (22369 : ℚ) / 136, ⟨328, 18, (65 : ℚ) / 68⟩⟩,
  ⟨5, 5, 14553, (9391536 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352], (82773 : ℚ) / 512, ⟨323, 18, (85 : ℚ) / 256⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217], (43277 : ℚ) / 282, ⟨306, 18, (131 : ℚ) / 141⟩⟩,
  ⟨6, 4, 50421, (122018820 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (2 : ℚ) / 217], (19283 : ℚ) / 122, ⟨316, 18, (7 : ℚ) / 61⟩⟩,
  ⟨6, 4, 108045, (261468900 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (15 : ℚ) / 661], (11797 : ℚ) / 75, ⟨314, 18, (44 : ℚ) / 75⟩⟩,
  ⟨6, 4, 137781, (333430020 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (10 : ℚ) / 813, (32 : ℚ) / 1951], (24409 : ℚ) / 156, ⟨312, 18, (73 : ℚ) / 78⟩⟩,
  ⟨6, 4, 216513, (523961460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713], (27241 : ℚ) / 174, ⟨313, 18, (10 : ℚ) / 87⟩⟩,
  ⟨7, 3, 420175, (1016823500 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (14851 : ℚ) / 102, ⟨291, 18, (10 : ℚ) / 51⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (18961 : ℚ) / 127, ⟨298, 18, (76 : ℚ) / 127⟩⟩,
  ⟨7, 3, 1240029, (3000870180 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 460], (21379 : ℚ) / 146, ⟨292, 18, (63 : ℚ) / 73⟩⟩,
  ⟨7, 3, 3247695, (7859421900 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676], [(1 : ℚ) / 799, (6 : ℚ) / 739, (8 : ℚ) / 739], (7914 : ℚ) / 53, ⟨298, 18, (34 : ℚ) / 53⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[33/16, 11/2]` (`B ≤ 173.463`). -/
theorem cells_11_G_baseLcm_i8_ok :
            cells_11_G_baseLcm_i8.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def tables_11_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (1 : ℚ), cells_11_G_baseLcm_i0⟩,
  ⟨(1 : ℚ), (17 : ℚ) / 16, cells_11_G_baseLcm_i1⟩,
  ⟨(17 : ℚ) / 16, (9 : ℚ) / 8, cells_11_G_baseLcm_i2⟩,
  ⟨(9 : ℚ) / 8, (19 : ℚ) / 16, cells_11_G_baseLcm_i3⟩,
  ⟨(19 : ℚ) / 16, (5 : ℚ) / 4, cells_11_G_baseLcm_i4⟩,
  ⟨(5 : ℚ) / 4, (21 : ℚ) / 16, cells_11_G_baseLcm_i5⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_11_G_baseLcm_i6⟩,
  ⟨(11 : ℚ) / 8, (33 : ℚ) / 16, cells_11_G_baseLcm_i7⟩,
  ⟨(33 : ℚ) / 16, (11 : ℚ) / 2, cells_11_G_baseLcm_i8⟩
]

theorem tables_11_G_baseLcm_cover :
    checkWCover 11 (tables_11_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_G_baseLcm_all_ok :
    ∀ t ∈ tables_11_G_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
  intro t ht
  simp only [tables_11_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_11_G_baseLcm_i0_ok
  · exact cells_11_G_baseLcm_i1_ok
  · exact cells_11_G_baseLcm_i2_ok
  · exact cells_11_G_baseLcm_i3_ok
  · exact cells_11_G_baseLcm_i4_ok
  · exact cells_11_G_baseLcm_i5_ok
  · exact cells_11_G_baseLcm_i6_ok
  · exact cells_11_G_baseLcm_i7_ok
  · exact cells_11_G_baseLcm_i8_ok

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_12`
    (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7268`,
    `38` primes in `[13..191]`). -/
    theorem lonelyRunnerPosInt_W_11_G_baseLcm_p_gt_12 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11)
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
        174 1 27 100 modulus_11_G_baseLcm_p_gt_12 primes_11_G_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B47`
    (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7268`,
    `34` primes in `[47..227]`). -/
    theorem lonelyRunnerPosInt_W_11_G_baseLcm_B47 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11)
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
        174 4 68 1000 modulus_11_G_baseLcm_B47 primes_11_G_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B137`
    (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7268`,
    `31` primes in `[137..307]`). -/
    theorem lonelyRunnerPosInt_W_11_G_baseLcm_B137 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 11 GenumCapsLow.genumCaps11)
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
        174 1 27 100 modulus_11_G_baseLcm_B137 primes_11_G_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_G_baseLcm

/-! ### `n = 12` (`k = 13`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 214.5479`, `B_target = 214.5499`, `14` intervals) -/

section Track_12_G_baseLcm

def B_scen_12_G_baseLcm : ℚ := (15662 : ℚ) / 73
def B_target_12_G_baseLcm : ℚ := (2145499 : ℚ) / 10000
theorem B_scen_le_target_12_G_baseLcm : B_scen_12_G_baseLcm ≤ B_target_12_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_13` (`44` primes, `[17..233]`). -/
def primes_12_G_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233
]
def NQ_12_G_baseLcm_p_gt_13 : ℕ := 4775048806325057134445383427638289191917998821315441342556853295848409766018498491220639
def modulus_12_G_baseLcm_p_gt_13 : ℕ := 1720736587847297588968738371983733893199570055249232442203787653691932943282426116296269470040

theorem primes_12_G_baseLcm_p_gt_13_prod_eq : (primes_12_G_baseLcm_p_gt_13.prod : ℕ) = NQ_12_G_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_G_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 215 1 45 100 modulus_12_G_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_p_gt_13 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 215 1 45 100 modulus_12_G_baseLcm_p_gt_13
    primes_12_G_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B157` (`37` primes, `[157..367]`). -/
def primes_12_G_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353, 359, 367
]
def NQ_12_G_baseLcm_B157 : ℕ := 53986556370856979403546452253149347678602344736527075217044391940612325379994645767692963
def modulus_12_G_baseLcm_B157 : ℕ := 19454595453802021097861999533944898929461140949254896825214117079719057573934870548845836146680

theorem primes_12_G_baseLcm_B157_prod_eq : (primes_12_G_baseLcm_B157.prod : ℕ) = NQ_12_G_baseLcm_B157 := by decide +kernel

theorem primes_12_G_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 215 1 45 100 modulus_12_G_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B157 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 215 1 45 100 modulus_12_G_baseLcm_B157
    primes_12_G_baseLcm_B157_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B167` (`37` primes, `[167..379]`). -/
def primes_12_G_baseLcm_B167 : List ℕ := [
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379
]
def NQ_12_G_baseLcm_B167 : ℕ := 298226623206554593698610891159820399096595587056723967105932341661855441444011687243228131
def modulus_12_G_baseLcm_B167 : ℕ := 107468945938714013385231420738352879018449185751761048786293778641266226878764051614969689287160

theorem primes_12_G_baseLcm_B167_prod_eq : (primes_12_G_baseLcm_B167.prod : ℕ) = NQ_12_G_baseLcm_B167 := by decide +kernel

theorem primes_12_G_baseLcm_B167_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167 215 1 45 100 modulus_12_G_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B167 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B167 215 1 45 100 modulus_12_G_baseLcm_B167
    primes_12_G_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_G_baseLcm_i0 : List CellRow := [
  ⟨3, 8, 60, (345600 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (324900 : ℚ) / 2900209, (5885476 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608, (9 : ℚ) / 170, (6 : ℚ) / 85], (76291 : ℚ) / 356, ⟨428, 18, (107 : ℚ) / 178⟩⟩,
  ⟨3, 8, 63, (362880 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (1127844 : ℚ) / 15311569, (324900 : ℚ) / 2900209, (5885476 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (33 : ℚ) / 958, (13 : ℚ) / 283, (31 : ℚ) / 506], (12321 : ℚ) / 58, ⟨424, 18, (25 : ℚ) / 29⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (324900 : ℚ) / 2900209, (5885476 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (10 : ℚ) / 433, (15 : ℚ) / 487, (20 : ℚ) / 487, (10 : ℚ) / 169], (276847 : ℚ) / 1310, ⟨422, 18, (437 : ℚ) / 655⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (324900 : ℚ) / 2900209, (5885476 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 317, (11 : ℚ) / 523, (17 : ℚ) / 606, (13 : ℚ) / 339, (10 : ℚ) / 169], (27229 : ℚ) / 130, ⟨418, 18, (59 : ℚ) / 65⟩⟩,
  ⟨3, 8, 93, (17280 : ℚ) / 61, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (324900 : ℚ) / 2900209, (5885476 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 269, (13 : ℚ) / 339, (10 : ℚ) / 169], (26541 : ℚ) / 128, ⟨414, 18, (45 : ℚ) / 64⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (324900 : ℚ) / 2900209, (5885476 : ℚ) / 34374769], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608, (7 : ℚ) / 269, (13 : ℚ) / 339, (10 : ℚ) / 169], (12677 : ℚ) / 62, ⟨408, 18, (29 : ℚ) / 31⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608, (7 : ℚ) / 269], (22401 : ℚ) / 110, ⟨407, 18, (16 : ℚ) / 55⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (324900 : ℚ) / 2900209], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608, (15 : ℚ) / 233], (73879 : ℚ) / 350, ⟨422, 18, (29 : ℚ) / 175⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (13 : ℚ) / 336, (13 : ℚ) / 252], (6881 : ℚ) / 33, ⟨417, 18, (1 : ℚ) / 33⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (13 : ℚ) / 536, (13 : ℚ) / 402, (3 : ℚ) / 65], (17825 : ℚ) / 86, ⟨414, 18, (23 : ℚ) / 43⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 317, (11 : ℚ) / 523, (17 : ℚ) / 606, (3 : ℚ) / 65], (11334 : ℚ) / 55, ⟨412, 18, (8 : ℚ) / 55⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 269, (3 : ℚ) / 65], (27791 : ℚ) / 136, ⟨408, 18, (47 : ℚ) / 68⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608, (7 : ℚ) / 269, (3 : ℚ) / 65], (17397 : ℚ) / 86, ⟨404, 18, (25 : ℚ) / 43⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608], (13274 : ℚ) / 65, ⟨408, 18, (28 : ℚ) / 65⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608], (18951 : ℚ) / 92, ⟨411, 18, (45 : ℚ) / 46⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (3 : ℚ) / 68], (24421 : ℚ) / 119, ⟨410, 18, (52 : ℚ) / 119⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (13 : ℚ) / 536, (13 : ℚ) / 402], (3539 : ℚ) / 17, ⟨416, 18, (6 : ℚ) / 17⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 317, (11 : ℚ) / 523, (17 : ℚ) / 606], (4109 : ℚ) / 20, ⟨410, 18, (9 : ℚ) / 10⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 269], (18806 : ℚ) / 93, ⟨404, 18, (40 : ℚ) / 93⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608, (7 : ℚ) / 269], (17583 : ℚ) / 88, ⟨399, 18, (27 : ℚ) / 44⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481], (27951 : ℚ) / 142, ⟨393, 18, (48 : ℚ) / 71⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481], (59861 : ℚ) / 298, ⟨401, 18, (112 : ℚ) / 149⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (7 : ℚ) / 229], (4624 : ℚ) / 23, ⟨402, 18, (2 : ℚ) / 23⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (11 : ℚ) / 661, (15 : ℚ) / 676], (8523 : ℚ) / 43, ⟨396, 18, (18 : ℚ) / 43⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423], (5324 : ℚ) / 27, ⟨394, 18, (10 : ℚ) / 27⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608], (10280 : ℚ) / 53, ⟨387, 18, (49 : ℚ) / 53⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693], (20677 : ℚ) / 110, ⟨375, 18, (52 : ℚ) / 55⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693], (21287 : ℚ) / 110, ⟨387, 18, (2 : ℚ) / 55⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 241], (17761 : ℚ) / 94, ⟨377, 18, (42 : ℚ) / 47⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 91, (4 : ℚ) / 273], (17921 : ℚ) / 92, ⟨389, 18, (27 : ℚ) / 46⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481], (20699 : ℚ) / 108, ⟨383, 18, (17 : ℚ) / 54⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817], (15727 : ℚ) / 88, ⟨357, 18, (19 : ℚ) / 44⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817], (29267 : ℚ) / 162, ⟨361, 18, (26 : ℚ) / 81⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (22 : ℚ) / 1671], (24567 : ℚ) / 134, ⟨366, 18, (45 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089], (16409 : ℚ) / 91, ⟨360, 18, (58 : ℚ) / 91⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 21/16]` (`B ≤ 214.3006`). -/
theorem cells_12_G_baseLcm_i0_ok :
            cells_12_G_baseLcm_i0.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i1 : List CellRow := [
  ⟨3, 8, 60, (1728000 : ℚ) / 9713, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335, (15 : ℚ) / 287, (20 : ℚ) / 287], (24457 : ℚ) / 114, ⟨429, 18, (4 : ℚ) / 57⟩⟩,
  ⟨3, 8, 63, (1814400 : ℚ) / 9713, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (5 : ℚ) / 147, (20 : ℚ) / 441, (15 : ℚ) / 248], (9996 : ℚ) / 47, ⟨425, 18, (17 : ℚ) / 47⟩⟩,
  ⟨3, 8, 75, (2160000 : ℚ) / 9713, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (9 : ℚ) / 392, (3 : ℚ) / 98, (2 : ℚ) / 49, (22 : ℚ) / 381], (8249 : ℚ) / 39, ⟨423, 18, (1 : ℚ) / 39⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 9713, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (7 : ℚ) / 446, (9 : ℚ) / 430, (6 : ℚ) / 215, (13 : ℚ) / 341, (22 : ℚ) / 381], (29347 : ℚ) / 140, ⟨419, 18, (17 : ℚ) / 70⟩⟩,
  ⟨3, 8, 93, (2678400 : ℚ) / 9713, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481, (10 : ℚ) / 383, (13 : ℚ) / 341, (22 : ℚ) / 381], (18887 : ℚ) / 91, ⟨415, 18, (9 : ℚ) / 91⟩⟩,
  ⟨3, 8, 99, (259200 : ℚ) / 883, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625, (5866084 : ℚ) / 34680321], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383, (13 : ℚ) / 341, (22 : ℚ) / 381], (21697 : ℚ) / 106, ⟨409, 18, (20 : ℚ) / 53⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383], (19979 : ℚ) / 98, ⟨407, 18, (36 : ℚ) / 49⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (5189284 : ℚ) / 46580625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335, (7 : ℚ) / 109], (11201 : ℚ) / 53, ⟨422, 18, (36 : ℚ) / 53⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (13 : ℚ) / 335, (31 : ℚ) / 599], (9807 : ℚ) / 47, ⟨417, 18, (15 : ℚ) / 47⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (9 : ℚ) / 373, (12 : ℚ) / 373, (33 : ℚ) / 709], (29031 : ℚ) / 140, ⟨414, 18, (51 : ℚ) / 70⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (7 : ℚ) / 446, (9 : ℚ) / 430, (6 : ℚ) / 215, (33 : ℚ) / 709], (25565 : ℚ) / 124, ⟨412, 18, (21 : ℚ) / 62⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481, (10 : ℚ) / 383, (33 : ℚ) / 709], (29853 : ℚ) / 146, ⟨408, 18, (69 : ℚ) / 73⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383, (33 : ℚ) / 709], (17005 : ℚ) / 84, ⟨404, 18, (37 : ℚ) / 42⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335], (7156 : ℚ) / 35, ⟨408, 18, (32 : ℚ) / 35⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335], (43721 : ℚ) / 212, ⟨412, 18, (49 : ℚ) / 106⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (7 : ℚ) / 159], (12941 : ℚ) / 63, ⟨410, 18, (52 : ℚ) / 63⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (9 : ℚ) / 373, (12 : ℚ) / 373], (14791 : ℚ) / 71, ⟨416, 18, (46 : ℚ) / 71⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (7 : ℚ) / 446, (9 : ℚ) / 430, (6 : ℚ) / 215], (14803 : ℚ) / 72, ⟨411, 18, (7 : ℚ) / 36⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481, (10 : ℚ) / 383], (26311 : ℚ) / 130, ⟨404, 18, (51 : ℚ) / 65⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383], (27201 : ℚ) / 136, ⟨400, 18, (1 : ℚ) / 68⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059], (10048 : ℚ) / 51, ⟨394, 18, (2 : ℚ) / 51⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059], (7037 : ℚ) / 35, ⟨402, 18, (4 : ℚ) / 35⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (15 : ℚ) / 497], (7847 : ℚ) / 39, ⟨402, 18, (16 : ℚ) / 39⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (4 : ℚ) / 243, (9 : ℚ) / 410], (11507 : ℚ) / 58, ⟨396, 18, (23 : ℚ) / 29⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481], (25265 : ℚ) / 128, ⟨394, 18, (49 : ℚ) / 64⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335], (15923 : ℚ) / 82, ⟨388, 18, (15 : ℚ) / 41⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243], (12976 : ℚ) / 69, ⟨376, 18, (8 : ℚ) / 69⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243], (11229 : ℚ) / 58, ⟨387, 18, (6 : ℚ) / 29⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (9 : ℚ) / 439], (10021 : ℚ) / 53, ⟨378, 18, (8 : ℚ) / 53⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1749, (26 : ℚ) / 1795], (19883 : ℚ) / 102, ⟨389, 18, (44 : ℚ) / 51⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059], (24169 : ℚ) / 126, ⟨383, 18, (40 : ℚ) / 63⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031], (3933 : ℚ) / 22, ⟨357, 18, (6 : ℚ) / 11⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031], (15361 : ℚ) / 85, ⟨361, 18, (37 : ℚ) / 85⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 688], (29890 : ℚ) / 163, ⟨366, 18, (122 : ℚ) / 163⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219], (47621 : ℚ) / 264, ⟨360, 18, (101 : ℚ) / 132⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 214.5351`). -/
theorem cells_12_G_baseLcm_i1_ok :
            cells_12_G_baseLcm_i1.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i2 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 20351, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (1295044 : ℚ) / 11689561, (1464100 : ℚ) / 8708401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393, (23 : ℚ) / 443, (9 : ℚ) / 130], (24451 : ℚ) / 114, ⟨428, 18, (55 : ℚ) / 57⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 20351, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (4485924 : ℚ) / 61858225, (1295044 : ℚ) / 11689561, (1464100 : ℚ) / 8708401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (12 : ℚ) / 355, (11 : ℚ) / 244, (11 : ℚ) / 183], (26153 : ℚ) / 123, ⟨425, 18, (31 : ℚ) / 123⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 20351, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (1295044 : ℚ) / 11689561, (1464100 : ℚ) / 8708401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (5 : ℚ) / 219, (13 : ℚ) / 427, (19 : ℚ) / 468, (9 : ℚ) / 157], (21569 : ℚ) / 102, ⟨422, 18, (47 : ℚ) / 51⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 20351, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (1295044 : ℚ) / 11689561, (1464100 : ℚ) / 8708401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (7 : ℚ) / 451, (16 : ℚ) / 773, (47 : ℚ) / 1703, (7 : ℚ) / 183, (9 : ℚ) / 157], (17189 : ℚ) / 82, ⟨419, 18, (10 : ℚ) / 41⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 20351, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (1295044 : ℚ) / 11689561, (1464100 : ℚ) / 8708401], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215, (11 : ℚ) / 430, (7 : ℚ) / 183, (9 : ℚ) / 157], (7263 : ℚ) / 35, ⟨415, 18, (1 : ℚ) / 35⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 20351, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (1295044 : ℚ) / 11689561, (1464100 : ℚ) / 8708401], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393, (11 : ℚ) / 430, (7 : ℚ) / 183, (9 : ℚ) / 157], (10848 : ℚ) / 53, ⟨409, 18, (19 : ℚ) / 53⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393, (11 : ℚ) / 430], (25313 : ℚ) / 124, ⟨408, 18, (17 : ℚ) / 62⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (1295044 : ℚ) / 11689561], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393, (3 : ℚ) / 47], (18191 : ℚ) / 86, ⟨423, 18, (2 : ℚ) / 43⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (11 : ℚ) / 283, (17 : ℚ) / 328], (21293 : ℚ) / 102, ⟨417, 18, (26 : ℚ) / 51⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (19 : ℚ) / 797, (37 : ℚ) / 1164, (7 : ℚ) / 148], (73869 : ℚ) / 356, ⟨414, 18, (177 : ℚ) / 178⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (7 : ℚ) / 451, (16 : ℚ) / 773, (47 : ℚ) / 1703, (7 : ℚ) / 148], (16919 : ℚ) / 82, ⟨412, 18, (27 : ℚ) / 41⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215, (11 : ℚ) / 430, (7 : ℚ) / 148], (12685 : ℚ) / 62, ⟨409, 18, (6 : ℚ) / 31⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393, (11 : ℚ) / 430, (7 : ℚ) / 148], (21272 : ℚ) / 105, ⟨405, 18, (19 : ℚ) / 105⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393], (27417 : ℚ) / 134, ⟨409, 18, (14 : ℚ) / 67⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393], (16923 : ℚ) / 82, ⟨412, 18, (31 : ℚ) / 41⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (21 : ℚ) / 484], (11720 : ℚ) / 57, ⟨411, 18, (13 : ℚ) / 57⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (19 : ℚ) / 797, (37 : ℚ) / 1164], (9802 : ℚ) / 47, ⟨417, 18, (5 : ℚ) / 47⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (7 : ℚ) / 451, (16 : ℚ) / 773, (47 : ℚ) / 1703], (15439 : ℚ) / 75, ⟨411, 18, (53 : ℚ) / 75⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215, (11 : ℚ) / 430], (6281 : ℚ) / 31, ⟨405, 18, (7 : ℚ) / 31⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393, (11 : ℚ) / 430], (13417 : ℚ) / 67, ⟨400, 18, (34 : ℚ) / 67⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573], (2957 : ℚ) / 15, ⟨394, 18, (4 : ℚ) / 15⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573], (15289 : ℚ) / 76, ⟨402, 18, (13 : ℚ) / 38⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (10 : ℚ) / 333], (35835 : ℚ) / 178, ⟨402, 18, (57 : ℚ) / 89⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (17 : ℚ) / 1038, (9 : ℚ) / 412], (16675 : ℚ) / 84, ⟨397, 18, (1 : ℚ) / 42⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215], (10269 : ℚ) / 52, ⟨394, 18, (25 : ℚ) / 26⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393], (14573 : ℚ) / 75, ⟨388, 18, (46 : ℚ) / 75⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343], (1317 : ℚ) / 7, ⟨376, 18, (2 : ℚ) / 7⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343], (26729 : ℚ) / 138, ⟨387, 18, (26 : ℚ) / 69⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (1 : ℚ) / 49], (15511 : ℚ) / 82, ⟨378, 18, (13 : ℚ) / 41⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 833, (5 : ℚ) / 347], (40949 : ℚ) / 210, ⟨389, 18, (104 : ℚ) / 105⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573], (18807 : ℚ) / 98, ⟨383, 18, (40 : ℚ) / 49⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665], (6259 : ℚ) / 35, ⟨357, 18, (23 : ℚ) / 35⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665], (13558 : ℚ) / 75, ⟨361, 18, (41 : ℚ) / 75⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 923], (22743 : ℚ) / 124, ⟨366, 18, (51 : ℚ) / 62⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761], (35367 : ℚ) / 196, ⟨360, 18, (87 : ℚ) / 98⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 23/16]` (`B ≤ 214.4825`). -/
theorem cells_12_G_baseLcm_i2_ok :
            cells_12_G_baseLcm_i2.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i3 : List CellRow := [
  ⟨3, 8, 60, (32000 : ℚ) / 197, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (20164 : ℚ) / 184041, (34596 : ℚ) / 207025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395, (13 : ℚ) / 252, (13 : ℚ) / 189], (22303 : ℚ) / 104, ⟨428, 18, (47 : ℚ) / 52⟩⟩,
  ⟨3, 8, 63, (33600 : ℚ) / 197, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (1119364 : ℚ) / 15515721, (20164 : ℚ) / 184041, (34596 : ℚ) / 207025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (13 : ℚ) / 387, (28 : ℚ) / 625, (27 : ℚ) / 452], (97371 : ℚ) / 458, ⟨425, 18, (46 : ℚ) / 229⟩⟩,
  ⟨3, 8, 75, (40000 : ℚ) / 197, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (20164 : ℚ) / 184041, (34596 : ℚ) / 207025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 310, (14 : ℚ) / 465, (56 : ℚ) / 1395, (13 : ℚ) / 226], (32573 : ℚ) / 154, ⟨423, 18, (2 : ℚ) / 77⟩⟩,
  ⟨3, 8, 81, (43200 : ℚ) / 197, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (20164 : ℚ) / 184041, (34596 : ℚ) / 207025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 583, (7 : ℚ) / 340, (7 : ℚ) / 255, (11 : ℚ) / 294, (13 : ℚ) / 226], (7127 : ℚ) / 34, ⟨419, 18, (4 : ℚ) / 17⟩⟩,
  ⟨3, 8, 93, (49600 : ℚ) / 197, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (20164 : ℚ) / 184041, (34596 : ℚ) / 207025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189, (10 : ℚ) / 393, (11 : ℚ) / 294, (13 : ℚ) / 226], (10997 : ℚ) / 53, ⟨414, 18, (52 : ℚ) / 53⟩⟩,
  ⟨3, 8, 99, (52800 : ℚ) / 197, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (20164 : ℚ) / 184041, (34596 : ℚ) / 207025], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395, (10 : ℚ) / 393, (11 : ℚ) / 294, (13 : ℚ) / 226], (33161 : ℚ) / 162, ⟨409, 18, (32 : ℚ) / 81⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395, (10 : ℚ) / 393], (12464 : ℚ) / 61, ⟨408, 18, (40 : ℚ) / 61⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (20164 : ℚ) / 184041], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395, (11 : ℚ) / 175], (6565 : ℚ) / 31, ⟨423, 18, (17 : ℚ) / 31⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (13 : ℚ) / 334, (15 : ℚ) / 289], (48457 : ℚ) / 232, ⟨417, 18, (85 : ℚ) / 116⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (8 : ℚ) / 337, (12 : ℚ) / 379, (39 : ℚ) / 818], (25747 : ℚ) / 124, ⟨415, 18, (17 : ℚ) / 62⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 583, (7 : ℚ) / 340, (7 : ℚ) / 255, (39 : ℚ) / 818], (19611 : ℚ) / 95, ⟨412, 18, (82 : ℚ) / 95⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189, (10 : ℚ) / 393, (39 : ℚ) / 818], (26199 : ℚ) / 128, ⟨409, 18, (23 : ℚ) / 64⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395, (10 : ℚ) / 393, (39 : ℚ) / 818], (23515 : ℚ) / 116, ⟨405, 18, (25 : ℚ) / 58⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395], (7781 : ℚ) / 38, ⟨409, 18, (10 : ℚ) / 19⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395], (11153 : ℚ) / 54, ⟨413, 18, (2 : ℚ) / 27⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (6 : ℚ) / 139], (15433 : ℚ) / 75, ⟨411, 18, (41 : ℚ) / 75⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (8 : ℚ) / 337, (12 : ℚ) / 379], (23379 : ℚ) / 112, ⟨417, 18, (27 : ℚ) / 56⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 583, (7 : ℚ) / 340, (7 : ℚ) / 255], (53561 : ℚ) / 260, ⟨412, 18, (1 : ℚ) / 130⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189, (10 : ℚ) / 393], (16625 : ℚ) / 82, ⟨405, 18, (20 : ℚ) / 41⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395, (10 : ℚ) / 393], (13629 : ℚ) / 68, ⟨400, 18, (29 : ℚ) / 34⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572], (21107 : ℚ) / 107, ⟨394, 18, (56 : ℚ) / 107⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572], (29591 : ℚ) / 147, ⟨402, 18, (88 : ℚ) / 147⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (8 : ℚ) / 267], (18334 : ℚ) / 91, ⟨402, 18, (86 : ℚ) / 91⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (3 : ℚ) / 184, (1 : ℚ) / 46], (7349 : ℚ) / 37, ⟨397, 18, (9 : ℚ) / 37⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189], (17387 : ℚ) / 88, ⟨395, 18, (7 : ℚ) / 44⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395], (20417 : ℚ) / 105, ⟨388, 18, (94 : ℚ) / 105⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743], (13368 : ℚ) / 71, ⟨376, 18, (40 : ℚ) / 71⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743], (21321 : ℚ) / 110, ⟨387, 18, (36 : ℚ) / 55⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 443], (13436 : ℚ) / 71, ⟨378, 18, (34 : ℚ) / 71⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1117, (5 : ℚ) / 349], (9168 : ℚ) / 47, ⟨390, 18, (6 : ℚ) / 47⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572], (10369 : ℚ) / 54, ⟨384, 18, (1 : ℚ) / 27⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (3041 : ℚ) / 17, ⟨357, 18, (13 : ℚ) / 17⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (14647 : ℚ) / 81, ⟨361, 18, (53 : ℚ) / 81⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (10 : ℚ) / 779], (14679 : ℚ) / 80, ⟨366, 18, (39 : ℚ) / 40⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667], (19501 : ℚ) / 108, ⟨361, 18, (7 : ℚ) / 54⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 3/2]` (`B ≤ 214.4519`). -/
theorem cells_12_G_baseLcm_i3_ok :
            cells_12_G_baseLcm_i3.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i4 : List CellRow := [
  ⟨3, 8, 60, (216000 : ℚ) / 1391, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (5152900 : ℚ) / 47293129, (91204 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57, (15 : ℚ) / 292, (5 : ℚ) / 73], (27879 : ℚ) / 130, ⟨428, 18, (59 : ℚ) / 65⟩⟩,
  ⟨3, 8, 63, (226800 : ℚ) / 1391, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (4468996 : ℚ) / 62267881, (5152900 : ℚ) / 47293129, (91204 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (13 : ℚ) / 389, (25 : ℚ) / 561, (41 : ℚ) / 690], (32313 : ℚ) / 152, ⟨425, 18, (13 : ℚ) / 76⟩⟩,
  ⟨3, 8, 75, (270000 : ℚ) / 1391, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (5152900 : ℚ) / 47293129, (91204 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (9 : ℚ) / 401, (12 : ℚ) / 401, (16 : ℚ) / 401, (2 : ℚ) / 35], (36793 : ℚ) / 174, ⟨422, 18, (79 : ℚ) / 87⟩⟩,
  ⟨3, 8, 81, (291600 : ℚ) / 1391, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (5152900 : ℚ) / 47293129, (91204 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (7 : ℚ) / 456, (7 : ℚ) / 342, (14 : ℚ) / 513, (10 : ℚ) / 269, (2 : ℚ) / 35], (20953 : ℚ) / 100, ⟨419, 18, (3 : ℚ) / 50⟩⟩,
  ⟨3, 8, 93, (334800 : ℚ) / 1391, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (5152900 : ℚ) / 47293129, (91204 : ℚ) / 549081], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (6 : ℚ) / 235, (10 : ℚ) / 269, (2 : ℚ) / 35], (28631 : ℚ) / 138, ⟨414, 18, (65 : ℚ) / 69⟩⟩,
  ⟨3, 8, 99, (356400 : ℚ) / 1391, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (5152900 : ℚ) / 47293129, (91204 : ℚ) / 549081], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57, (6 : ℚ) / 235, (10 : ℚ) / 269, (2 : ℚ) / 35], (32753 : ℚ) / 160, ⟨409, 18, (33 : ℚ) / 80⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57, (6 : ℚ) / 235], (28225 : ℚ) / 138, ⟨409, 18, (4 : ℚ) / 69⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (5152900 : ℚ) / 47293129], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57, (18 : ℚ) / 287], (22897 : ℚ) / 108, ⟨424, 18, (1 : ℚ) / 54⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (13 : ℚ) / 333, (19 : ℚ) / 365], (26333 : ℚ) / 126, ⟨417, 18, (62 : ℚ) / 63⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (3 : ℚ) / 127, (4 : ℚ) / 127, (11 : ℚ) / 229], (21187 : ℚ) / 102, ⟨415, 18, (22 : ℚ) / 51⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (7 : ℚ) / 456, (7 : ℚ) / 342, (14 : ℚ) / 513, (11 : ℚ) / 229], (11357 : ℚ) / 55, ⟨412, 18, (54 : ℚ) / 55⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (6 : ℚ) / 235, (11 : ℚ) / 229], (11674 : ℚ) / 57, ⟨409, 18, (35 : ℚ) / 57⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57, (6 : ℚ) / 235, (11 : ℚ) / 229], (26779 : ℚ) / 132, ⟨405, 18, (49 : ℚ) / 66⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57], (13324 : ℚ) / 65, ⟨409, 18, (63 : ℚ) / 65⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57], (5996 : ℚ) / 29, ⟨413, 18, (15 : ℚ) / 29⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (9 : ℚ) / 209], (8032 : ℚ) / 39, ⟨411, 18, (35 : ℚ) / 39⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (3 : ℚ) / 127, (4 : ℚ) / 127], (12323 : ℚ) / 59, ⟨417, 18, (43 : ℚ) / 59⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (7 : ℚ) / 456, (7 : ℚ) / 342, (14 : ℚ) / 513], (21023 : ℚ) / 102, ⟨412, 18, (11 : ℚ) / 51⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (6 : ℚ) / 235], (24147 : ℚ) / 119, ⟨405, 18, (99 : ℚ) / 119⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57, (6 : ℚ) / 235], (22069 : ℚ) / 110, ⟨401, 18, (14 : ℚ) / 55⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163], (24283 : ℚ) / 123, ⟨394, 18, (104 : ℚ) / 123⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163], (15311 : ℚ) / 76, ⟨402, 18, (35 : ℚ) / 38⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (5 : ℚ) / 169], (19153 : ℚ) / 95, ⟨403, 18, (21 : ℚ) / 95⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 559, (7 : ℚ) / 326], (6957 : ℚ) / 35, ⟨397, 18, (19 : ℚ) / 35⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437], (15624 : ℚ) / 79, ⟨395, 18, (43 : ℚ) / 79⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57], (33483 : ℚ) / 172, ⟨389, 18, (29 : ℚ) / 86⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001], (23543 : ℚ) / 125, ⟨376, 18, (86 : ℚ) / 125⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001], (33349 : ℚ) / 172, ⟨387, 18, (67 : ℚ) / 86⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (11 : ℚ) / 549], (5869 : ℚ) / 31, ⟨378, 18, (20 : ℚ) / 31⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 753, (7 : ℚ) / 494], (11907 : ℚ) / 61, ⟨390, 18, (24 : ℚ) / 61⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163], (12876 : ℚ) / 67, ⟨384, 18, (24 : ℚ) / 67⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (3041 : ℚ) / 17, ⟨357, 18, (13 : ℚ) / 17⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (14647 : ℚ) / 81, ⟨361, 18, (53 : ℚ) / 81⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 392], (21289 : ℚ) / 116, ⟨367, 18, (3 : ℚ) / 58⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447], (13547 : ℚ) / 75, ⟨361, 18, (19 : ℚ) / 75⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[3/2, 25/16]` (`B ≤ 214.4538`). -/
theorem cells_12_G_baseLcm_i4_ok :
            cells_12_G_baseLcm_i4.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i5 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 23269, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 98, (10 : ℚ) / 147], (24657 : ℚ) / 115, ⟨428, 18, (94 : ℚ) / 115⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 23269, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (9 : ℚ) / 271, (12 : ℚ) / 271, (16 : ℚ) / 271], (18066 : ℚ) / 85, ⟨425, 18, (7 : ℚ) / 85⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 23269, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (5 : ℚ) / 224, (5 : ℚ) / 168, (5 : ℚ) / 126, (8 : ℚ) / 141], (19027 : ℚ) / 90, ⟨422, 18, (37 : ℚ) / 45⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 23269, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (14 : ℚ) / 379, (8 : ℚ) / 141], (37500 : ℚ) / 179, ⟨418, 18, (178 : ℚ) / 179⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 23269, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (33601 : ℚ) / 162, ⟨414, 18, (67 : ℚ) / 81⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 23269, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (1285956 : ℚ) / 11868025, (5827396 : ℚ) / 35295481], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (14 : ℚ) / 379, (8 : ℚ) / 141], (10643 : ℚ) / 52, ⟨409, 18, (9 : ℚ) / 26⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (33981 : ℚ) / 166, ⟨409, 18, (34 : ℚ) / 83⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (1285956 : ℚ) / 11868025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573, (21 : ℚ) / 337], (53047 : ℚ) / 250, ⟨424, 18, (47 : ℚ) / 125⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (7 : ℚ) / 179, (17 : ℚ) / 326], (18399 : ℚ) / 88, ⟨418, 18, (7 : ℚ) / 44⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 298, (12 : ℚ) / 383, (23 : ℚ) / 475], (13508 : ℚ) / 65, ⟨415, 18, (41 : ℚ) / 65⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221, (23 : ℚ) / 475], (11776 : ℚ) / 57, ⟨413, 18, (11 : ℚ) / 57⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197, (23 : ℚ) / 475], (20079 : ℚ) / 98, ⟨409, 18, (38 : ℚ) / 49⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197, (23 : ℚ) / 475], (8525 : ℚ) / 42, ⟨405, 18, (20 : ℚ) / 21⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (67486 : ℚ) / 329, ⟨410, 18, (82 : ℚ) / 329⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (10 : ℚ) / 573], (26483 : ℚ) / 128, ⟨413, 18, (51 : ℚ) / 64⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584, (20 : ℚ) / 467], (25143 : ℚ) / 122, ⟨412, 18, (11 : ℚ) / 61⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 298, (12 : ℚ) / 383], (17139 : ℚ) / 82, ⟨418, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 131, (8 : ℚ) / 393, (6 : ℚ) / 221], (18151 : ℚ) / 88, ⟨412, 18, (23 : ℚ) / 44⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604, (5 : ℚ) / 197], (31675 : ℚ) / 156, ⟨406, 18, (7 : ℚ) / 78⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225, (4356 : ℚ) / 61009], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573, (5 : ℚ) / 197], (26503 : ℚ) / 132, ⟨401, 18, (37 : ℚ) / 66⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584], (50173 : ℚ) / 254, ⟨395, 18, (8 : ℚ) / 127⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (7 : ℚ) / 584], (11691 : ℚ) / 58, ⟨403, 18, (4 : ℚ) / 29⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377, (29 : ℚ) / 985], (37117 : ℚ) / 184, ⟨403, 18, (41 : ℚ) / 92⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 312, (5 : ℚ) / 234], (19093 : ℚ) / 96, ⟨397, 18, (37 : ℚ) / 48⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 781, (14 : ℚ) / 1025, (11 : ℚ) / 604], (10289 : ℚ) / 52, ⟨395, 18, (19 : ℚ) / 26⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849, (3755844 : ℚ) / 81631225], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584, (10 : ℚ) / 573], (36425 : ℚ) / 187, ⟨389, 18, (107 : ℚ) / 187⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377], (14132 : ℚ) / 75, ⟨376, 18, (64 : ℚ) / 75⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 377], (6983 : ℚ) / 36, ⟨387, 18, (17 : ℚ) / 18⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (7 : ℚ) / 351], (5114 : ℚ) / 27, ⟨378, 18, (22 : ℚ) / 27⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 757, (22 : ℚ) / 1561], (4491 : ℚ) / 23, ⟨390, 18, (12 : ℚ) / 23⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321, (17956 : ℚ) / 628849], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797, (7 : ℚ) / 584], (15958 : ℚ) / 83, ⟨384, 18, (44 : ℚ) / 83⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (26483 : ℚ) / 148, ⟨357, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (20259 : ℚ) / 112, ⟨361, 18, (43 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 710], (29003 : ℚ) / 158, ⟨367, 18, (10 : ℚ) / 79⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (574564 : ℚ) / 34680321], [(1 : ℚ) / 1015, (4 : ℚ) / 599, (16 : ℚ) / 1797], (14997 : ℚ) / 83, ⟨361, 18, (31 : ℚ) / 83⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[25/16, 13/8]` (`B ≤ 214.4087`). -/
theorem cells_12_G_baseLcm_i5_ok :
            cells_12_G_baseLcm_i5.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i6 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (5134756 : ℚ) / 47651409, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288, (11 : ℚ) / 217, (19 : ℚ) / 281], (29151 : ℚ) / 136, ⟨428, 18, (47 : ℚ) / 68⟩⟩,
  ⟨3, 8, 63, (3628800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (1110916 : ℚ) / 15721225, (5134756 : ℚ) / 47651409, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (10 : ℚ) / 303, (29 : ℚ) / 659, (47 : ℚ) / 801], (25923 : ℚ) / 122, ⟨424, 18, (59 : ℚ) / 61⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (5134756 : ℚ) / 47651409, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (16 : ℚ) / 721, (14 : ℚ) / 473, (56 : ℚ) / 1419, (4 : ℚ) / 71], (12470 : ℚ) / 59, ⟨422, 18, (42 : ℚ) / 59⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (5134756 : ℚ) / 47651409, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 265, (16 : ℚ) / 795, (64 : ℚ) / 2385, (25 : ℚ) / 674, (4 : ℚ) / 71], (28487 : ℚ) / 136, ⟨418, 18, (63 : ℚ) / 68⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (5134756 : ℚ) / 47651409, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773, (5 : ℚ) / 201, (25 : ℚ) / 674, (4 : ℚ) / 71], (12651 : ℚ) / 61, ⟨414, 18, (48 : ℚ) / 61⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 24293, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (5134756 : ℚ) / 47651409, (1454436 : ℚ) / 8862529], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288, (5 : ℚ) / 201, (25 : ℚ) / 674, (4 : ℚ) / 71], (6345 : ℚ) / 31, ⟨409, 18, (11 : ℚ) / 31⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288, (5 : ℚ) / 201], (11272 : ℚ) / 55, ⟨409, 18, (49 : ℚ) / 55⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (5134756 : ℚ) / 47651409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288, (7 : ℚ) / 113], (35249 : ℚ) / 166, ⟨424, 18, (57 : ℚ) / 83⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (13 : ℚ) / 332, (13 : ℚ) / 249], (42249 : ℚ) / 202, ⟨418, 18, (31 : ℚ) / 101⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (11 : ℚ) / 474, (13 : ℚ) / 420, (20 : ℚ) / 407], (18506 : ℚ) / 89, ⟨415, 18, (77 : ℚ) / 89⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 265, (16 : ℚ) / 795, (64 : ℚ) / 2385, (20 : ℚ) / 407], (61601 : ℚ) / 298, ⟨413, 18, (64 : ℚ) / 149⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773, (5 : ℚ) / 201, (20 : ℚ) / 407], (10251 : ℚ) / 50, ⟨410, 18, (1 : ℚ) / 25⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288, (5 : ℚ) / 201, (20 : ℚ) / 407], (26001 : ℚ) / 128, ⟨406, 18, (17 : ℚ) / 64⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288], (19293 : ℚ) / 94, ⟨410, 18, (23 : ℚ) / 47⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288], (11179 : ℚ) / 54, ⟨414, 18, (1 : ℚ) / 27⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (22 : ℚ) / 521], (22689 : ℚ) / 110, ⟨412, 18, (29 : ℚ) / 55⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (11 : ℚ) / 474, (13 : ℚ) / 420], (25943 : ℚ) / 124, ⟨418, 18, (27 : ℚ) / 62⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 265, (16 : ℚ) / 795, (64 : ℚ) / 2385], (9704 : ℚ) / 47, ⟨412, 18, (44 : ℚ) / 47⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773, (5 : ℚ) / 201], (13009 : ℚ) / 64, ⟨406, 18, (17 : ℚ) / 32⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288, (5 : ℚ) / 201], (23721 : ℚ) / 118, ⟨402, 18, (3 : ℚ) / 59⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503], (5059097 : ℚ) / 25600, ⟨395, 20, (3097 : ℚ) / 12800⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503], (7663 : ℚ) / 38, ⟨403, 18, (6 : ℚ) / 19⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (7 : ℚ) / 239], (20585 : ℚ) / 102, ⟨403, 18, (32 : ℚ) / 51⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 565, (12 : ℚ) / 565], (14126 : ℚ) / 71, ⟨397, 18, (65 : ℚ) / 71⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773], (5741 : ℚ) / 29, ⟨395, 18, (27 : ℚ) / 29⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288], (13059 : ℚ) / 67, ⟨389, 18, (55 : ℚ) / 67⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650], (6974 : ℚ) / 37, ⟨376, 18, (36 : ℚ) / 37⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650], (18239 : ℚ) / 94, ⟨388, 18, (3 : ℚ) / 47⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 101], (3789 : ℚ) / 20, ⟨378, 18, (9 : ℚ) / 10⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 571, (8 : ℚ) / 571], (24221 : ℚ) / 124, ⟨390, 18, (41 : ℚ) / 62⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503], (12888 : ℚ) / 67, ⟨384, 18, (48 : ℚ) / 67⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (26483 : ℚ) / 148, ⟨357, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (20259 : ℚ) / 112, ⟨361, 18, (43 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 397], (17993 : ℚ) / 98, ⟨367, 18, (10 : ℚ) / 49⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129], (42838 : ℚ) / 237, ⟨361, 18, (119 : ℚ) / 237⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 27/16]` (`B ≤ 214.3456`). -/
theorem cells_12_G_baseLcm_i6_ok :
            cells_12_G_baseLcm_i6.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i7 : List CellRow := [
  ⟨3, 8, 60, (64000 : ℚ) / 469, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (30276 : ℚ) / 284089, (5808100 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521, (20 : ℚ) / 397, (35 : ℚ) / 521], (31719 : ℚ) / 148, ⟨428, 18, (47 : ℚ) / 74⟩⟩,
  ⟨3, 8, 63, (9600 : ℚ) / 67, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (26244 : ℚ) / 373321, (30276 : ℚ) / 284089, (5808100 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (2 : ℚ) / 61, (8 : ℚ) / 183, (13 : ℚ) / 223], (16360 : ℚ) / 77, ⟨424, 18, (72 : ℚ) / 77⟩⟩,
  ⟨3, 8, 75, (80000 : ℚ) / 469, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (30276 : ℚ) / 284089, (5808100 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (7 : ℚ) / 319, (6 : ℚ) / 205, (8 : ℚ) / 205, (16 : ℚ) / 283], (31289 : ℚ) / 148, ⟨422, 18, (61 : ℚ) / 74⟩⟩,
  ⟨3, 8, 81, (86400 : ℚ) / 469, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (30276 : ℚ) / 284089, (5808100 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75, (7 : ℚ) / 193, (16 : ℚ) / 283], (24295 : ℚ) / 116, ⟨418, 18, (51 : ℚ) / 58⟩⟩,
  ⟨3, 8, 93, (99200 : ℚ) / 469, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (30276 : ℚ) / 284089, (5808100 : ℚ) / 35605089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111, (7 : ℚ) / 283, (7 : ℚ) / 193, (16 : ℚ) / 283], (9747 : ℚ) / 47, ⟨414, 18, (36 : ℚ) / 47⟩⟩,
  ⟨3, 8, 99, (105600 : ℚ) / 469, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (30276 : ℚ) / 284089, (5808100 : ℚ) / 35605089], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521, (7 : ℚ) / 283, (7 : ℚ) / 193, (16 : ℚ) / 283], (21291 : ℚ) / 104, ⟨409, 18, (23 : ℚ) / 52⟩⟩,
  ⟨4, 7, 55, (10560 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521, (7 : ℚ) / 283], (1641 : ℚ) / 8, ⟨410, 18, (1 : ℚ) / 4⟩⟩,
  ⟨4, 7, 470, (90240 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (30276 : ℚ) / 284089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521, (23 : ℚ) / 377], (28911 : ℚ) / 136, ⟨425, 18, (11 : ℚ) / 68⟩⟩,
  ⟨4, 7, 525, (14400 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (2 : ℚ) / 51, (8 : ℚ) / 153], (40804 : ℚ) / 195, ⟨418, 18, (98 : ℚ) / 195⟩⟩,
  ⟨4, 7, 620, (119040 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (4 : ℚ) / 173, (7 : ℚ) / 227, (5 : ℚ) / 101], (14356 : ℚ) / 69, ⟨416, 18, (8 : ℚ) / 69⟩⟩,
  ⟨4, 7, 729, (139968 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75, (5 : ℚ) / 101], (21919 : ℚ) / 106, ⟨413, 18, (30 : ℚ) / 53⟩⟩,
  ⟨4, 7, 891, (171072 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111, (7 : ℚ) / 283, (5 : ℚ) / 101], (12101 : ℚ) / 59, ⟨410, 18, (12 : ℚ) / 59⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521, (7 : ℚ) / 283, (5 : ℚ) / 101], (13619 : ℚ) / 67, ⟨406, 18, (36 : ℚ) / 67⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521], (29987 : ℚ) / 146, ⟨410, 18, (57 : ℚ) / 73⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521], (13880 : ℚ) / 67, ⟨414, 18, (22 : ℚ) / 67⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (5 : ℚ) / 119], (4541 : ℚ) / 22, ⟨412, 18, (9 : ℚ) / 11⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (4 : ℚ) / 173, (7 : ℚ) / 227], (16751 : ℚ) / 80, ⟨418, 18, (31 : ℚ) / 40⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75], (28095 : ℚ) / 136, ⟨413, 18, (11 : ℚ) / 68⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111, (7 : ℚ) / 283], (33763 : ℚ) / 166, ⟨406, 18, (65 : ℚ) / 83⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521, (7 : ℚ) / 283], (36217 : ℚ) / 180, ⟨402, 18, (37 : ℚ) / 90⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837], (10480 : ℚ) / 53, ⟨395, 18, (25 : ℚ) / 53⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837], (10694 : ℚ) / 53, ⟨403, 18, (29 : ℚ) / 53⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (9 : ℚ) / 308], (21407 : ℚ) / 106, ⟨403, 18, (48 : ℚ) / 53⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (6 : ℚ) / 379, (8 : ℚ) / 379], (18709 : ℚ) / 94, ⟨398, 18, (3 : ℚ) / 47⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111], (24163 : ℚ) / 122, ⟨396, 18, (7 : ℚ) / 61⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521], (10338 : ℚ) / 53, ⟨390, 18, (6 : ℚ) / 53⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648], (35459 : ℚ) / 188, ⟨377, 18, (21 : ℚ) / 94⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648], (13591 : ℚ) / 70, ⟨388, 18, (11 : ℚ) / 35⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (7 : ℚ) / 356], (24255 : ℚ) / 128, ⟨378, 18, (63 : ℚ) / 64⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 670, (9 : ℚ) / 646], (30873 : ℚ) / 158, ⟨390, 18, (63 : ℚ) / 79⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837], (15013 : ℚ) / 78, ⟨384, 18, (37 : ℚ) / 39⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (26483 : ℚ) / 148, ⟨357, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (20259 : ℚ) / 112, ⟨361, 18, (43 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 402], (17633 : ℚ) / 96, ⟨367, 18, (17 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141], (13204 : ℚ) / 73, ⟨361, 18, (55 : ℚ) / 73⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[27/16, 7/4]` (`B ≤ 214.3176`). -/
theorem cells_12_G_baseLcm_i7_ok :
            cells_12_G_baseLcm_i7.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i8 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 26369, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (5098564 : ℚ) / 48372025, (5788836 : ℚ) / 35916049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294, (14 : ℚ) / 281, (19 : ℚ) / 286], (15662 : ℚ) / 73, ⟨429, 18, (7 : ℚ) / 73⟩⟩,
  ⟨3, 8, 63, (518400 : ℚ) / 3767, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (5788836 : ℚ) / 35916049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (13 : ℚ) / 401, (15 : ℚ) / 347, (20 : ℚ) / 347], (9783 : ℚ) / 46, ⟨425, 18, (8 : ℚ) / 23⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 26369, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (5788836 : ℚ) / 35916049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (11 : ℚ) / 507, (9 : ℚ) / 311, (12 : ℚ) / 311, (15 : ℚ) / 269], (13541 : ℚ) / 64, ⟨423, 18, (5 : ℚ) / 32⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 26369, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (5788836 : ℚ) / 35916049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569, (12 : ℚ) / 335, (15 : ℚ) / 269], (39817 : ℚ) / 190, ⟨419, 18, (12 : ℚ) / 95⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 26369, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (5788836 : ℚ) / 35916049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770, (12 : ℚ) / 335, (15 : ℚ) / 269], (14740 : ℚ) / 71, ⟨415, 18, (15 : ℚ) / 71⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 26369, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (5788836 : ℚ) / 35916049], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770, (12 : ℚ) / 335, (15 : ℚ) / 269], (17629 : ℚ) / 86, ⟨409, 18, (42 : ℚ) / 43⟩⟩,
  ⟨4, 7, 55, (1584000 : ℚ) / 7567, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770], (20941 : ℚ) / 102, ⟨410, 18, (31 : ℚ) / 51⟩⟩,
  ⟨4, 7, 470, (288000 : ℚ) / 161, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (5098564 : ℚ) / 48372025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294, (17 : ℚ) / 281], (9363 : ℚ) / 44, ⟨425, 18, (13 : ℚ) / 22⟩⟩,
  ⟨4, 7, 525, (2160000 : ℚ) / 1081, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (13 : ℚ) / 330, (26 : ℚ) / 495], (17997 : ℚ) / 86, ⟨418, 18, (23 : ℚ) / 43⟩⟩,
  ⟨4, 7, 620, (17856000 : ℚ) / 7567, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (10 : ℚ) / 437, (13 : ℚ) / 426, (11 : ℚ) / 219], (9778 : ℚ) / 47, ⟨416, 18, (4 : ℚ) / 47⟩⟩,
  ⟨4, 7, 729, (20995200 : ℚ) / 7567, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569, (11 : ℚ) / 219], (7649 : ℚ) / 37, ⟨413, 18, (17 : ℚ) / 37⟩⟩,
  ⟨4, 7, 891, (25660800 : ℚ) / 7567, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770, (11 : ℚ) / 219], (19489 : ℚ) / 95, ⟨410, 18, (28 : ℚ) / 95⟩⟩,
  ⟨4, 7, 1089, (31363200 : ℚ) / 7567, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770, (11 : ℚ) / 219], (7931 : ℚ) / 39, ⟨406, 18, (28 : ℚ) / 39⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (25099 : ℚ) / 122, ⟨411, 18, (28 : ℚ) / 61⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (62251 : ℚ) / 300, ⟨415, 18, (1 : ℚ) / 150⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (50 : ℚ) / 1199], (69451 : ℚ) / 336, ⟨413, 18, (67 : ℚ) / 168⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (10 : ℚ) / 437, (13 : ℚ) / 426], (23479 : ℚ) / 112, ⟨419, 18, (15 : ℚ) / 56⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569], (26469 : ℚ) / 128, ⟨413, 18, (37 : ℚ) / 64⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770], (31777 : ℚ) / 156, ⟨407, 18, (31 : ℚ) / 78⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770], (35071 : ℚ) / 174, ⟨403, 18, (10 : ℚ) / 87⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (10493 : ℚ) / 53, ⟨395, 18, (51 : ℚ) / 53⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (32323 : ℚ) / 160, ⟨404, 18, (3 : ℚ) / 80⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (6 : ℚ) / 209], (14557 : ℚ) / 72, ⟨404, 18, (13 : ℚ) / 36⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 193, (4 : ℚ) / 193], (29290 : ℚ) / 147, ⟨398, 18, (74 : ℚ) / 147⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241], (35108 : ℚ) / 177, ⟨396, 18, (124 : ℚ) / 177⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294], (33217 : ℚ) / 170, ⟨390, 18, (67 : ℚ) / 85⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529], (33217 : ℚ) / 176, ⟨377, 18, (41 : ℚ) / 88⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529], (11851 : ℚ) / 61, ⟨388, 18, (34 : ℚ) / 61⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 571], (42853 : ℚ) / 226, ⟨379, 18, (26 : ℚ) / 113⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 292, (1 : ℚ) / 73], (44597 : ℚ) / 228, ⟨391, 18, (23 : ℚ) / 114⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769], (7516 : ℚ) / 39, ⟨385, 18, (17 : ℚ) / 39⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (26483 : ℚ) / 148, ⟨357, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (20259 : ℚ) / 112, ⟨361, 18, (43 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 733], (20213 : ℚ) / 110, ⟨367, 18, (28 : ℚ) / 55⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461], (52127 : ℚ) / 288, ⟨361, 18, (143 : ℚ) / 144⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/4, 15/8]` (`B ≤ 214.5479`). -/
theorem cells_12_G_baseLcm_i8_ok :
            cells_12_G_baseLcm_i8.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def prevCells_12_G_baseLcm_i8_s3 : List CellRow := [
  ⟨3, 8, 60, (3456000 : ℚ) / 26369, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (5098564 : ℚ) / 48372025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294, (32 : ℚ) / 865, (11 : ℚ) / 223], (4588 : ℚ) / 21, ⟨436, 18, (20 : ℚ) / 21⟩⟩,
  ⟨3, 8, 63, (518400 : ℚ) / 3767, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (9 : ℚ) / 358, (6 : ℚ) / 179, (8 : ℚ) / 179], (28289 : ℚ) / 130, ⟨435, 18, (14 : ℚ) / 65⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 26369, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (3 : ℚ) / 169, (4 : ℚ) / 169, (16 : ℚ) / 507, (17 : ℚ) / 404], (15424 : ℚ) / 71, ⟨434, 18, (34 : ℚ) / 71⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 26369, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (8 : ℚ) / 629, (29 : ℚ) / 1710, (58 : ℚ) / 2565, (119 : ℚ) / 3947, (121 : ℚ) / 3010], (6686 : ℚ) / 31, ⟨431, 18, (11 : ℚ) / 31⟩⟩,
  ⟨3, 8, 93, (5356800 : ℚ) / 26369, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 544, (5 : ℚ) / 408, (5 : ℚ) / 306, (10 : ℚ) / 459, (33 : ℚ) / 1136, (11 : ℚ) / 284], (4486 : ℚ) / 21, ⟨427, 18, (5 : ℚ) / 21⟩⟩,
  ⟨3, 8, 99, (5702400 : ℚ) / 26369, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (7 : ℚ) / 439, (28 : ℚ) / 1317, (11 : ℚ) / 388, (11 : ℚ) / 291], (66085 : ℚ) / 314, ⟨420, 18, (145 : ℚ) / 157⟩⟩,
  ⟨4, 7, 55, (1584000 : ℚ) / 7567, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770], (9666 : ℚ) / 47, ⟨411, 18, (15 : ℚ) / 47⟩⟩,
  ⟨4, 7, 470, (288000 : ℚ) / 161, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (5098564 : ℚ) / 48372025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294, (17 : ℚ) / 281], (18331 : ℚ) / 86, ⟨426, 18, (13 : ℚ) / 43⟩⟩,
  ⟨4, 7, 525, (2160000 : ℚ) / 1081, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (13 : ℚ) / 330, (26 : ℚ) / 495], (27251 : ℚ) / 130, ⟨419, 18, (16 : ℚ) / 65⟩⟩,
  ⟨4, 7, 620, (17856000 : ℚ) / 7567, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (10 : ℚ) / 437, (13 : ℚ) / 426, (11 : ℚ) / 219], (24591 : ℚ) / 118, ⟨416, 18, (47 : ℚ) / 59⟩⟩,
  ⟨4, 7, 729, (20995200 : ℚ) / 7567, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569, (11 : ℚ) / 219], (16981 : ℚ) / 82, ⟨414, 18, (7 : ℚ) / 41⟩⟩,
  ⟨4, 7, 891, (25660800 : ℚ) / 7567, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770, (11 : ℚ) / 219], (33086 : ℚ) / 161, ⟨411, 18, (1 : ℚ) / 161⟩⟩,
  ⟨4, 7, 1089, (31363200 : ℚ) / 7567, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770, (11 : ℚ) / 219], (43209 : ℚ) / 212, ⟨407, 18, (67 : ℚ) / 106⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (9686 : ℚ) / 47, ⟨412, 18, (8 : ℚ) / 47⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (16213 : ℚ) / 78, ⟨415, 18, (28 : ℚ) / 39⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (50 : ℚ) / 1199], (26296 : ℚ) / 127, ⟨414, 18, (14 : ℚ) / 127⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (10 : ℚ) / 437, (13 : ℚ) / 426], (20159 : ℚ) / 96, ⟨419, 18, (47 : ℚ) / 48⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569], (15743 : ℚ) / 76, ⟨414, 18, (11 : ℚ) / 38⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770], (11223 : ℚ) / 55, ⟨408, 18, (6 : ℚ) / 55⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770], (14141 : ℚ) / 70, ⟨404, 18, (1 : ℚ) / 35⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (19437 : ℚ) / 98, ⟨396, 18, (33 : ℚ) / 49⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (70831 : ℚ) / 350, ⟨404, 18, (131 : ℚ) / 175⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (6 : ℚ) / 209], (13975 : ℚ) / 69, ⟨405, 18, (5 : ℚ) / 69⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 193, (4 : ℚ) / 193], (26947 : ℚ) / 135, ⟨399, 18, (29 : ℚ) / 135⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241], (3378 : ℚ) / 17, ⟨397, 18, (7 : ℚ) / 17⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (5 : ℚ) / 294], (9205 : ℚ) / 47, ⟨391, 18, (33 : ℚ) / 47⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529], (23447 : ℚ) / 124, ⟨378, 18, (11 : ℚ) / 62⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529], (26081 : ℚ) / 134, ⟨389, 18, (18 : ℚ) / 67⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (11 : ℚ) / 571], (32675 : ℚ) / 172, ⟨379, 18, (81 : ℚ) / 86⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 292, (1 : ℚ) / 73], (4507 : ℚ) / 23, ⟨391, 18, (21 : ℚ) / 23⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769], (7727 : ℚ) / 40, ⟨386, 18, (7 : ℚ) / 20⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (13985 : ℚ) / 78, ⟨358, 18, (23 : ℚ) / 39⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (17399 : ℚ) / 96, ⟨362, 18, (23 : ℚ) / 48⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (9 : ℚ) / 733], (21725 : ℚ) / 118, ⟨368, 18, (13 : ℚ) / 59⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261], (15605 : ℚ) / 86, ⟨362, 18, (39 : ℚ) / 43⟩⟩
]

theorem prevCells_12_G_baseLcm_i8_s3_ok :
    prevCells_12_G_baseLcm_i8_s3.all (checkCellRow 12 ((4588 : ℚ) / 21)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i8_s3 : List (ℕ × ℚ) := [(3, (1717570939413769686 : ℚ)), (4, (405826481220193197 : ℚ)), (5, (178744965223957190 : ℚ)), (6, (39131246214062888 : ℚ)), (7, (9802344947828580 : ℚ)), (8, (1011228961356495 : ℚ))]

theorem lam_12_G_baseLcm_i8_s3_ok_p1 :
    (prevCells_12_G_baseLcm_i8_s3.take 17).all (checkCellLambdaRow lam_12_G_baseLcm_i8_s3) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i8_s3_ok_p2 :
    (prevCells_12_G_baseLcm_i8_s3.drop 17).all (checkCellLambdaRow lam_12_G_baseLcm_i8_s3) = true := by
  decide +kernel

theorem lam_12_G_baseLcm_i8_s3_ok :
    prevCells_12_G_baseLcm_i8_s3.all (checkCellLambdaRow lam_12_G_baseLcm_i8_s3) = true :=
  StagedCells.list_all_of_split 17 prevCells_12_G_baseLcm_i8_s3 (checkCellLambdaRow lam_12_G_baseLcm_i8_s3) lam_12_G_baseLcm_i8_s3_ok_p1 lam_12_G_baseLcm_i8_s3_ok_p2

def dmaxW_12_G_baseLcm_i8_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 154, 1, (79524 : ℚ) / 80694289, (1 : ℚ), ⟨411, 18, (1 : ℚ) / 19⟩⟩
]

theorem dmaxW_12_G_baseLcm_i8_s3_ok :
    dmaxW_12_G_baseLcm_i8_s3.all (checkDmaxWitnessCellRowQ 128 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_G_baseLcm lam_12_G_baseLcm_i8_s3) = true := by
  decide +kernel

def B_prior_12_G_baseLcm_i8_s3 : ℚ := (4588 : ℚ) / 21

def pdW_12_G_baseLcm_i8_s3 : List PddWitness := [
  ⟨1, 10, 154, (7 : ℚ) / 3, ⟨436, 18, (17 : ℚ) / 61⟩, 219, 1, 52, 100⟩,
  ⟨9, 2, 51, (763 : ℚ), ⟨429, 18, (12 : ℚ) / 47⟩, 219, 1, 52, 100⟩,
  ⟨9, 3, 51, (2273 : ℚ), ⟨423, 18, (11 : ℚ) / 57⟩, 219, 1, 52, 100⟩,
  ⟨10, 2, 18, (458 : ℚ), ⟨430, 18, (23 : ℚ) / 32⟩, 219, 1, 52, 100⟩
]

theorem pdW_12_G_baseLcm_i8_s3_ok :
    pdW_12_G_baseLcm_i8_s3.all (checkPddWitnessRowQ 128 12 B_prior_12_G_baseLcm_i8_s3 StagedCellsLow.sharpM_12 lam_12_G_baseLcm_i8_s3 NQ_12_G_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_G_baseLcm_i9 : List CellRow := [
  ⟨3, 8, 60, (1152000 : ℚ) / 9493, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297, (3 : ℚ) / 61, (4 : ℚ) / 61], (19733 : ℚ) / 92, ⟨428, 18, (45 : ℚ) / 46⟩⟩,
  ⟨3, 8, 63, (1209600 : ℚ) / 9493, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (13 : ℚ) / 406, (19 : ℚ) / 445, (76 : ℚ) / 1335], (14033 : ℚ) / 66, ⟨425, 18, (8 : ℚ) / 33⟩⟩,
  ⟨3, 8, 75, (1440000 : ℚ) / 9493, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (5 : ℚ) / 233, (19 : ℚ) / 664, (19 : ℚ) / 498, (11 : ℚ) / 200], (30883 : ℚ) / 146, ⟨423, 18, (4 : ℚ) / 73⟩⟩,
  ⟨3, 8, 81, (1555200 : ℚ) / 9493, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 273, (11 : ℚ) / 563, (13 : ℚ) / 499, (15 : ℚ) / 424, (11 : ℚ) / 200], (18224 : ℚ) / 87, ⟨418, 18, (82 : ℚ) / 87⟩⟩,
  ⟨3, 8, 93, (1785600 : ℚ) / 9493, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540, (26 : ℚ) / 1065, (15 : ℚ) / 424, (11 : ℚ) / 200], (8095 : ℚ) / 39, ⟨415, 18, (5 : ℚ) / 39⟩⟩,
  ⟨3, 8, 99, (172800 : ℚ) / 863, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361, (5769604 : ℚ) / 36228361], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065, (15 : ℚ) / 424, (11 : ℚ) / 200], (69289 : ℚ) / 338, ⟨409, 18, (168 : ℚ) / 169⟩⟩,
  ⟨4, 7, 55, (44000 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065], (2667 : ℚ) / 13, ⟨410, 18, (4 : ℚ) / 13⟩⟩,
  ⟨4, 7, 470, (376000 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (5080516 : ℚ) / 48734361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297, (11 : ℚ) / 184], (25093 : ℚ) / 118, ⟨425, 18, (18 : ℚ) / 59⟩⟩,
  ⟨4, 7, 525, (420000 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (13 : ℚ) / 329, (45 : ℚ) / 854], (50985 : ℚ) / 244, ⟨417, 18, (111 : ℚ) / 122⟩⟩,
  ⟨4, 7, 620, (496000 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (6 : ℚ) / 265, (8 : ℚ) / 265, (8 : ℚ) / 157], (104291 : ℚ) / 502, ⟨415, 18, (126 : ℚ) / 251⟩⟩,
  ⟨4, 7, 729, (583200 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 273, (11 : ℚ) / 563, (13 : ℚ) / 499, (8 : ℚ) / 157], (7843 : ℚ) / 38, ⟨412, 18, (15 : ℚ) / 19⟩⟩,
  ⟨4, 7, 891, (712800 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540, (26 : ℚ) / 1065, (8 : ℚ) / 157], (10448 : ℚ) / 51, ⟨409, 18, (37 : ℚ) / 51⟩⟩,
  ⟨4, 7, 1089, (871200 : ℚ) / 227, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065, (8 : ℚ) / 157], (45703 : ℚ) / 225, ⟨406, 18, (56 : ℚ) / 225⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297], (8857 : ℚ) / 43, ⟨411, 18, (41 : ℚ) / 43⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297], (93280 : ℚ) / 449, ⟨415, 18, (225 : ℚ) / 449⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (4 : ℚ) / 97], (13245 : ℚ) / 64, ⟨413, 18, (29 : ℚ) / 32⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (6 : ℚ) / 265, (8 : ℚ) / 265], (24767 : ℚ) / 118, ⟨419, 18, (46 : ℚ) / 59⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 273, (11 : ℚ) / 563, (13 : ℚ) / 499], (107227 : ℚ) / 518, ⟨414, 18, (1 : ℚ) / 259⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540, (26 : ℚ) / 1065], (16113 : ℚ) / 79, ⟨407, 18, (73 : ℚ) / 79⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065], (23417 : ℚ) / 116, ⟨403, 18, (43 : ℚ) / 58⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604], (42606 : ℚ) / 215, ⟨396, 18, (72 : ℚ) / 215⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604], (24669 : ℚ) / 122, ⟨404, 18, (25 : ℚ) / 61⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (11 : ℚ) / 387], (13761 : ℚ) / 68, ⟨404, 18, (25 : ℚ) / 34⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (8 : ℚ) / 521, (6 : ℚ) / 293], (13559 : ℚ) / 68, ⟨398, 18, (27 : ℚ) / 34⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540], (24223 : ℚ) / 122, ⟨397, 18, (6 : ℚ) / 61⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297], (27977 : ℚ) / 143, ⟨391, 18, (41 : ℚ) / 143⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486], (8121 : ℚ) / 43, ⟨377, 18, (31 : ℚ) / 43⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486], (25856 : ℚ) / 133, ⟨388, 18, (108 : ℚ) / 133⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 579], (25799 : ℚ) / 136, ⟨379, 18, (27 : ℚ) / 68⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 492, (5 : ℚ) / 369], (21139 : ℚ) / 108, ⟨391, 18, (25 : ℚ) / 54⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604], (6173 : ℚ) / 32, ⟨385, 18, (13 : ℚ) / 16⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (26483 : ℚ) / 148, ⟨357, 18, (65 : ℚ) / 74⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (20259 : ℚ) / 112, ⟨361, 18, (43 : ℚ) / 56⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 165], (36031 : ℚ) / 196, ⟨367, 18, (65 : ℚ) / 98⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233], (38761 : ℚ) / 214, ⟨362, 18, (27 : ℚ) / 107⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 2/1]` (`B ≤ 214.4891`). -/
theorem cells_12_G_baseLcm_i9_ok :
            cells_12_G_baseLcm_i9.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i10 : List CellRow := [
  ⟨3, 8, 60, (128000 : ℚ) / 1139, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (5062500 : ℚ) / 49098049, (5750404 : ℚ) / 36542025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60, (17 : ℚ) / 350, (25 : ℚ) / 386], (37313 : ℚ) / 174, ⟨428, 18, (77 : ℚ) / 87⟩⟩,
  ⟨3, 8, 63, (134400 : ℚ) / 1139, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (4384836 : ℚ) / 64336441, (5062500 : ℚ) / 49098049, (5750404 : ℚ) / 36542025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (8 : ℚ) / 253, (7 : ℚ) / 166, (14 : ℚ) / 249], (28487 : ℚ) / 134, ⟨425, 18, (12 : ℚ) / 67⟩⟩,
  ⟨3, 8, 75, (160000 : ℚ) / 1139, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (5062500 : ℚ) / 49098049, (5750404 : ℚ) / 36542025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 377, (32 : ℚ) / 1131, (65 : ℚ) / 1723, (16 : ℚ) / 295], (208750 : ℚ) / 987, ⟨422, 18, (986 : ℚ) / 987⟩⟩,
  ⟨3, 8, 81, (172800 : ℚ) / 1139, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (5062500 : ℚ) / 49098049, (5750404 : ℚ) / 36542025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (1 : ℚ) / 69, (4 : ℚ) / 207, (16 : ℚ) / 621, (13 : ℚ) / 372, (16 : ℚ) / 295], (24293 : ℚ) / 116, ⟨418, 18, (49 : ℚ) / 58⟩⟩,
  ⟨3, 8, 93, (198400 : ℚ) / 1139, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (5062500 : ℚ) / 49098049, (5750404 : ℚ) / 36542025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (7 : ℚ) / 290, (13 : ℚ) / 372, (16 : ℚ) / 295], (5188 : ℚ) / 25, ⟨415, 18, (1 : ℚ) / 25⟩⟩,
  ⟨3, 8, 99, (211200 : ℚ) / 1139, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (5062500 : ℚ) / 49098049, (5750404 : ℚ) / 36542025], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60, (7 : ℚ) / 290, (13 : ℚ) / 372, (16 : ℚ) / 295], (118489 : ℚ) / 578, ⟨409, 18, (288 : ℚ) / 289⟩⟩,
  ⟨4, 7, 55, (3168000 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60, (7 : ℚ) / 290], (15789 : ℚ) / 77, ⟨410, 18, (8 : ℚ) / 77⟩⟩,
  ⟨4, 7, 470, (27072000 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60, (13 : ℚ) / 220], (8077 : ℚ) / 38, ⟨425, 18, (2 : ℚ) / 19⟩⟩,
  ⟨4, 7, 525, (30240000 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (13 : ℚ) / 328, (13 : ℚ) / 246], (15443 : ℚ) / 74, ⟨417, 18, (14 : ℚ) / 37⟩⟩,
  ⟨4, 7, 620, (35712000 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 357, (15 : ℚ) / 502, (11 : ℚ) / 213], (35691 : ℚ) / 172, ⟨415, 18, (1 : ℚ) / 86⟩⟩,
  ⟨4, 7, 729, (41990400 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (1 : ℚ) / 69, (4 : ℚ) / 207, (16 : ℚ) / 621, (11 : ℚ) / 213], (23087 : ℚ) / 112, ⟨412, 18, (15 : ℚ) / 56⟩⟩,
  ⟨4, 7, 891, (51321600 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (7 : ℚ) / 290, (11 : ℚ) / 213], (30691 : ℚ) / 150, ⟨409, 18, (16 : ℚ) / 75⟩⟩,
  ⟨4, 7, 1089, (62726400 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60, (7 : ℚ) / 290, (11 : ℚ) / 213], (11769 : ℚ) / 58, ⟨405, 18, (24 : ℚ) / 29⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60], (18768 : ℚ) / 91, ⟨412, 18, (44 : ℚ) / 91⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60], (13313 : ℚ) / 64, ⟨416, 18, (1 : ℚ) / 32⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (35 : ℚ) / 858], (30669 : ℚ) / 148, ⟨414, 18, (33 : ℚ) / 74⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 357, (15 : ℚ) / 502], (32785 : ℚ) / 156, ⟨420, 18, (25 : ℚ) / 78⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (1 : ℚ) / 69, (4 : ℚ) / 207, (16 : ℚ) / 621], (8083 : ℚ) / 39, ⟨414, 18, (20 : ℚ) / 39⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (7 : ℚ) / 290], (24915 : ℚ) / 122, ⟨408, 18, (27 : ℚ) / 61⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60, (7 : ℚ) / 290], (14961 : ℚ) / 74, ⟨404, 18, (13 : ℚ) / 37⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697], (8530 : ℚ) / 43, ⟨396, 18, (32 : ℚ) / 43⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697], (12347 : ℚ) / 61, ⟨404, 18, (50 : ℚ) / 61⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (13 : ℚ) / 462], (8103 : ℚ) / 40, ⟨405, 18, (3 : ℚ) / 20⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (6 : ℚ) / 395, (8 : ℚ) / 395], (12973 : ℚ) / 65, ⟨399, 18, (11 : ℚ) / 65⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807], (5366 : ℚ) / 27, ⟨397, 18, (13 : ℚ) / 27⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60], (4897 : ℚ) / 25, ⟨391, 18, (19 : ℚ) / 25⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960], (25327 : ℚ) / 134, ⟨378, 18, (1 : ℚ) / 67⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960], (16537 : ℚ) / 85, ⟨389, 18, (9 : ℚ) / 85⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (11 : ℚ) / 586], (15376 : ℚ) / 81, ⟨379, 18, (53 : ℚ) / 81⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 199, (8 : ℚ) / 597], (7247 : ℚ) / 37, ⟨391, 18, (27 : ℚ) / 37⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697], (23363 : ℚ) / 121, ⟨386, 18, (20 : ℚ) / 121⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (39737 : ℚ) / 222, ⟨357, 18, (110 : ℚ) / 111⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (12123 : ℚ) / 67, ⟨361, 18, (59 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 585], (2023 : ℚ) / 11, ⟨367, 18, (9 : ℚ) / 11⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059], (8156 : ℚ) / 45, ⟨362, 18, (22 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[2/1, 17/8]` (`B ≤ 214.4425`). -/
theorem cells_12_G_baseLcm_i10_ok :
            cells_12_G_baseLcm_i10.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i11 : List CellRow := [
  ⟨3, 8, 60, (138240 : ℚ) / 1357, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (1258884 : ℚ) / 12411529, (2116 : ℚ) / 13689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245, (18 : ℚ) / 377, (24 : ℚ) / 377], (37753 : ℚ) / 176, ⟨429, 18, (1 : ℚ) / 88⟩⟩,
  ⟨3, 8, 63, (145152 : ℚ) / 1357, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (4351396 : ℚ) / 65173329, (1258884 : ℚ) / 12411529, (2116 : ℚ) / 13689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (11 : ℚ) / 354, (22 : ℚ) / 531, (49 : ℚ) / 887], (48907 : ℚ) / 230, ⟨425, 18, (32 : ℚ) / 115⟩⟩,
  ⟨3, 8, 75, (172800 : ℚ) / 1357, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (1258884 : ℚ) / 12411529, (2116 : ℚ) / 13689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (25 : ℚ) / 1199, (33 : ℚ) / 1187, (43 : ℚ) / 1160, (11 : ℚ) / 207], (27069 : ℚ) / 128, ⟨422, 18, (61 : ℚ) / 64⟩⟩,
  ⟨3, 8, 81, (186624 : ℚ) / 1357, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (1258884 : ℚ) / 12411529, (2116 : ℚ) / 13689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159, (7 : ℚ) / 202, (11 : ℚ) / 207], (19687 : ℚ) / 94, ⟨418, 18, (41 : ℚ) / 47⟩⟩,
  ⟨3, 8, 93, (214272 : ℚ) / 1357, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (1258884 : ℚ) / 12411529, (2116 : ℚ) / 13689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589, (11 : ℚ) / 466, (7 : ℚ) / 202, (11 : ℚ) / 207], (12873 : ℚ) / 62, ⟨415, 18, (8 : ℚ) / 31⟩⟩,
  ⟨3, 8, 99, (228096 : ℚ) / 1357, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (1258884 : ℚ) / 12411529, (2116 : ℚ) / 13689], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245, (11 : ℚ) / 466, (7 : ℚ) / 202, (11 : ℚ) / 207], (28315 : ℚ) / 138, ⟨410, 18, (25 : ℚ) / 69⟩⟩,
  ⟨4, 7, 55, (8250 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245, (11 : ℚ) / 466], (32425 : ℚ) / 158, ⟨410, 18, (35 : ℚ) / 79⟩⟩,
  ⟨4, 7, 470, (70500 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (1258884 : ℚ) / 12411529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245, (6 : ℚ) / 103], (9783 : ℚ) / 46, ⟨425, 18, (8 : ℚ) / 23⟩⟩,
  ⟨4, 7, 525, (11250 : ℚ) / 7, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (10 : ℚ) / 251, (11 : ℚ) / 207], (8550 : ℚ) / 41, ⟨417, 18, (3 : ℚ) / 41⟩⟩,
  ⟨4, 7, 620, (93000 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (7 : ℚ) / 320, (7 : ℚ) / 240, (7 : ℚ) / 132], (17003 : ℚ) / 82, ⟨414, 18, (29 : ℚ) / 41⟩⟩,
  ⟨4, 7, 729, (109350 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159, (7 : ℚ) / 132], (36255 : ℚ) / 176, ⟨411, 18, (87 : ℚ) / 88⟩⟩,
  ⟨4, 7, 891, (133650 : ℚ) / 49, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589, (11 : ℚ) / 466, (7 : ℚ) / 132], (3273 : ℚ) / 16, ⟨409, 18, (1 : ℚ) / 8⟩⟩,
  ⟨4, 7, 1089, (163350 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245, (11 : ℚ) / 466, (7 : ℚ) / 132], (10756 : ℚ) / 53, ⟨405, 18, (47 : ℚ) / 53⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245], (3307 : ℚ) / 16, ⟨413, 18, (3 : ℚ) / 8⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245], (64623 : ℚ) / 310, ⟨416, 18, (143 : ℚ) / 155⟩⟩,
  ⟨5, 6, 5145, (29635200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (22 : ℚ) / 551], (29905 : ℚ) / 144, ⟨415, 18, (25 : ℚ) / 72⟩⟩,
  ⟨5, 6, 12005, (69148800 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (7 : ℚ) / 320, (7 : ℚ) / 240], (20426 : ℚ) / 97, ⟨421, 18, (15 : ℚ) / 97⟩⟩,
  ⟨5, 6, 10935, (62985600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159], (17861 : ℚ) / 86, ⟨415, 18, (16 : ℚ) / 43⟩⟩,
  ⟨5, 6, 10395, (59875200 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589, (11 : ℚ) / 466], (26617 : ℚ) / 130, ⟨409, 18, (32 : ℚ) / 65⟩⟩,
  ⟨5, 6, 11979, (68999040 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245, (11 : ℚ) / 466], (6286 : ℚ) / 31, ⟨405, 18, (17 : ℚ) / 31⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90], (40931 : ℚ) / 206, ⟨397, 18, (40 : ℚ) / 103⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90], (27977 : ℚ) / 138, ⟨405, 18, (32 : ℚ) / 69⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (9 : ℚ) / 328], (23531 : ℚ) / 116, ⟨405, 18, (41 : ℚ) / 58⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (13 : ℚ) / 877, (32 : ℚ) / 1619], (21187 : ℚ) / 106, ⟨399, 18, (40 : ℚ) / 53⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589], (7567 : ℚ) / 38, ⟨398, 18, (5 : ℚ) / 19⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245], (5694 : ℚ) / 29, ⟨392, 18, (20 : ℚ) / 29⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681], (9835 : ℚ) / 52, ⟨378, 18, (7 : ℚ) / 26⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681], (33485 : ℚ) / 172, ⟨389, 18, (31 : ℚ) / 86⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 274], (55099 : ℚ) / 290, ⟨379, 18, (144 : ℚ) / 145⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 509, (3 : ℚ) / 229], (5688 : ℚ) / 29, ⟨392, 18, (8 : ℚ) / 29⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985], (17795 : ℚ) / 92, ⟨386, 18, (39 : ℚ) / 46⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (39737 : ℚ) / 222, ⟨357, 18, (110 : ℚ) / 111⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (12123 : ℚ) / 67, ⟨361, 18, (59 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 254], (14351 : ℚ) / 78, ⟨367, 18, (38 : ℚ) / 39⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070], (26843 : ℚ) / 148, ⟨362, 18, (55 : ℚ) / 74⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[17/8, 19/8]` (`B ≤ 214.5057`). -/
theorem cells_12_G_baseLcm_i11_ok :
            cells_12_G_baseLcm_i11.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i12 : List CellRow := [
  ⟨3, 8, 60, (864000 : ℚ) / 10217, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571, (13 : ℚ) / 280, (13 : ℚ) / 210], (4504 : ℚ) / 21, ⟨428, 18, (20 : ℚ) / 21⟩⟩,
  ⟨3, 8, 63, (907200 : ℚ) / 10217, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (8 : ℚ) / 265, (19 : ℚ) / 472, (19 : ℚ) / 354], (14243 : ℚ) / 67, ⟨425, 18, (11 : ℚ) / 67⟩⟩,
  ⟨3, 8, 75, (1080000 : ℚ) / 10217, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (11 : ℚ) / 212], (15425 : ℚ) / 73, ⟨422, 18, (44 : ℚ) / 73⟩⟩,
  ⟨3, 8, 81, (1166400 : ℚ) / 10217, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326, (11 : ℚ) / 212], (8165 : ℚ) / 39, ⟨418, 18, (28 : ℚ) / 39⟩⟩,
  ⟨3, 8, 93, (1339200 : ℚ) / 10217, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212], (29497 : ℚ) / 142, ⟨415, 18, (32 : ℚ) / 71⟩⟩,
  ⟨3, 8, 99, (1425600 : ℚ) / 10217, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961, (5673924 : ℚ) / 37810201], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (11 : ℚ) / 326, (11 : ℚ) / 212], (10888 : ℚ) / 53, ⟨410, 18, (46 : ℚ) / 53⟩⟩,
  ⟨4, 7, 55, (352000 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571, (24 : ℚ) / 1057], (21367 : ℚ) / 104, ⟨410, 18, (47 : ℚ) / 52⟩⟩,
  ⟨4, 7, 470, (3008000 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571, (7 : ℚ) / 124], (12133 : ℚ) / 57, ⟨425, 18, (41 : ℚ) / 57⟩⟩,
  ⟨4, 7, 525, (3360000 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (1 : ℚ) / 26, (18 : ℚ) / 325], (1458 : ℚ) / 7, ⟨416, 18, (4 : ℚ) / 7⟩⟩,
  ⟨4, 7, 620, (3968000 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (9 : ℚ) / 430, (6 : ℚ) / 215, (18 : ℚ) / 325], (61685 : ℚ) / 298, ⟨413, 18, (148 : ℚ) / 149⟩⟩,
  ⟨4, 7, 729, (4665600 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (18 : ℚ) / 325], (20983 : ℚ) / 102, ⟨411, 18, (22 : ℚ) / 51⟩⟩,
  ⟨4, 7, 891, (5702400 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141, (24 : ℚ) / 1057, (18 : ℚ) / 325], (7156 : ℚ) / 35, ⟨408, 18, (32 : ℚ) / 35⟩⟩,
  ⟨4, 7, 1089, (6969600 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (18 : ℚ) / 325], (38163 : ℚ) / 188, ⟨405, 18, (93 : ℚ) / 94⟩⟩,
  ⟨5, 6, 1785, (102816000 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571], (12831 : ℚ) / 62, ⟨413, 18, (28 : ℚ) / 31⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571], (10645 : ℚ) / 51, ⟨417, 18, (23 : ℚ) / 51⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (1 : ℚ) / 26], (21211 : ℚ) / 102, ⟨415, 18, (46 : ℚ) / 51⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (9 : ℚ) / 430, (6 : ℚ) / 215], (44257 : ℚ) / 210, ⟨421, 18, (52 : ℚ) / 105⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911], (9565 : ℚ) / 46, ⟨415, 18, (20 : ℚ) / 23⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141, (24 : ℚ) / 1057], (37751 : ℚ) / 184, ⟨410, 18, (31 : ℚ) / 92⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (3457 : ℚ) / 17, ⟨406, 18, (12 : ℚ) / 17⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482], (3387 : ℚ) / 17, ⟨398, 18, (8 : ℚ) / 17⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482], (48379 : ℚ) / 238, ⟨406, 18, (65 : ℚ) / 119⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (15 : ℚ) / 574], (8131 : ℚ) / 40, ⟨406, 18, (11 : ℚ) / 20⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 493, (28 : ℚ) / 1479], (20841 : ℚ) / 104, ⟨400, 18, (41 : ℚ) / 52⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141], (13587 : ℚ) / 68, ⟨399, 18, (21 : ℚ) / 34⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571], (5521 : ℚ) / 28, ⟨394, 18, (5 : ℚ) / 14⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145], (20819 : ℚ) / 110, ⟨378, 18, (29 : ℚ) / 55⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145], (21429 : ℚ) / 110, ⟨389, 18, (34 : ℚ) / 55⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 288], (13511 : ℚ) / 71, ⟨380, 18, (42 : ℚ) / 71⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 741, (23 : ℚ) / 1826], (14549 : ℚ) / 74, ⟨393, 18, (8 : ℚ) / 37⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927], (8344 : ℚ) / 43, ⟨388, 18, (4 : ℚ) / 43⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (39737 : ℚ) / 222, ⟨357, 18, (110 : ℚ) / 111⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (12123 : ℚ) / 67, ⟨361, 18, (59 : ℚ) / 67⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 343], (20247 : ℚ) / 110, ⟨368, 18, (7 : ℚ) / 55⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (21598 : ℚ) / 119, ⟨362, 18, (118 : ℚ) / 119⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/8, 47/16]` (`B ≤ 214.4762`). -/
theorem cells_12_G_baseLcm_i12_ok :
            cells_12_G_baseLcm_i12.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def cells_12_G_baseLcm_i13 : List CellRow := [
  ⟨3, 8, 60, (1728000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (12 : ℚ) / 283, (16 : ℚ) / 283], (8787 : ℚ) / 41, ⟨428, 18, (26 : ℚ) / 41⟩⟩,
  ⟨3, 8, 63, (1814400 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (11 : ℚ) / 399, (5 : ℚ) / 136, (5 : ℚ) / 102], (15932 : ℚ) / 75, ⟨424, 18, (64 : ℚ) / 75⟩⟩,
  ⟨3, 8, 75, (2160000 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (7 : ℚ) / 379, (28 : ℚ) / 1137, (11 : ℚ) / 335, (28 : ℚ) / 589], (45241 : ℚ) / 214, ⟨422, 18, (87 : ℚ) / 107⟩⟩,
  ⟨3, 8, 81, (2332800 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356, (28 : ℚ) / 589], (11327 : ℚ) / 54, ⟨419, 18, (14 : ℚ) / 27⟩⟩,
  ⟨3, 8, 93, (2678400 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929, (11 : ℚ) / 356, (28 : ℚ) / 589], (6457 : ℚ) / 31, ⟨416, 18, (18 : ℚ) / 31⟩⟩,
  ⟨3, 8, 99, (2851200 : ℚ) / 29923, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849, (1387684 : ℚ) / 9979281], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (11 : ℚ) / 356, (28 : ℚ) / 589], (44083 : ℚ) / 214, ⟨411, 18, (106 : ℚ) / 107⟩⟩,
  ⟨4, 7, 55, (96000 : ℚ) / 907, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (5 : ℚ) / 244], (10459 : ℚ) / 51, ⟨410, 18, (8 : ℚ) / 51⟩⟩,
  ⟨4, 7, 470, (9024000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486, (13 : ℚ) / 253], (32715 : ℚ) / 154, ⟨424, 18, (67 : ℚ) / 77⟩⟩,
  ⟨4, 7, 525, (10080000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (20 : ℚ) / 573, (9 : ℚ) / 152], (3311 : ℚ) / 16, ⟨413, 18, (7 : ℚ) / 8⟩⟩,
  ⟨4, 7, 620, (11904000 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (6 : ℚ) / 311, (7 : ℚ) / 272, (9 : ℚ) / 152], (5971 : ℚ) / 29, ⟨411, 18, (23 : ℚ) / 29⟩⟩,
  ⟨4, 7, 729, (13996800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (9 : ℚ) / 152], (28279 : ℚ) / 138, ⟨409, 18, (58 : ℚ) / 69⟩⟩,
  ⟨4, 7, 891, (1555200 : ℚ) / 907, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929, (9 : ℚ) / 152], (19975 : ℚ) / 98, ⟨407, 18, (32 : ℚ) / 49⟩⟩,
  ⟨4, 7, 1089, (1900800 : ℚ) / 907, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (9 : ℚ) / 152], (17403 : ℚ) / 86, ⟨404, 18, (31 : ℚ) / 43⟩⟩,
  ⟨5, 6, 1785, (102816000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486], (10753 : ℚ) / 52, ⟨413, 18, (15 : ℚ) / 26⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486], (41921 : ℚ) / 201, ⟨417, 18, (25 : ℚ) / 201⟩⟩,
  ⟨5, 6, 5145, (296352000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (20 : ℚ) / 573], (8521 : ℚ) / 41, ⟨415, 18, (27 : ℚ) / 41⟩⟩,
  ⟨5, 6, 12005, (691488000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (6 : ℚ) / 311, (7 : ℚ) / 272], (55249 : ℚ) / 262, ⟨421, 18, (98 : ℚ) / 131⟩⟩,
  ⟨5, 6, 10935, (629856000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489], (23337 : ℚ) / 112, ⟨416, 18, (41 : ℚ) / 56⟩⟩,
  ⟨5, 6, 10395, (598752000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929], (28807 : ℚ) / 140, ⟨411, 18, (37 : ℚ) / 70⟩⟩,
  ⟨5, 6, 11979, (689990400 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (11217 : ℚ) / 55, ⟨407, 18, (49 : ℚ) / 55⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (17377 : ℚ) / 87, ⟨399, 18, (41 : ℚ) / 87⟩⟩,
  ⟨6, 5, 42875, (30870000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (15283 : ℚ) / 75, ⟨407, 18, (41 : ℚ) / 75⟩⟩,
  ⟨6, 5, 108045, (77792400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (13 : ℚ) / 530], (18769 : ℚ) / 92, ⟨408, 18, (1 : ℚ) / 46⟩⟩,
  ⟨6, 5, 98415, (70858800 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (24 : ℚ) / 1777, (17 : ℚ) / 944], (4027 : ℚ) / 20, ⟨402, 18, (7 : ℚ) / 10⟩⟩,
  ⟨6, 5, 130977, (94303440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 568, (5 : ℚ) / 426, (8 : ℚ) / 511], (34563 : ℚ) / 172, ⟨401, 18, (77 : ℚ) / 86⟩⟩,
  ⟨6, 5, 131769, (94873680 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (22613 : ℚ) / 114, ⟨396, 18, (41 : ℚ) / 57⟩⟩,
  ⟨7, 4, 300125, (288120000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145], (33373 : ℚ) / 176, ⟨379, 18, (21 : ℚ) / 88⟩⟩,
  ⟨7, 4, 756315, (726062400 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145], (16589 : ℚ) / 85, ⟨390, 18, (28 : ℚ) / 85⟩⟩,
  ⟨7, 4, 885735, (850305600 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (7 : ℚ) / 409], (29755 : ℚ) / 156, ⟨381, 18, (37 : ℚ) / 78⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (9 : ℚ) / 964, (3 : ℚ) / 241], (3745 : ℚ) / 19, ⟨394, 18, (4 : ℚ) / 19⟩⟩,
  ⟨7, 4, 3720087, (3571283520 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053], (13044 : ℚ) / 67, ⟨389, 18, (25 : ℚ) / 67⟩⟩,
  ⟨8, 3, 5764801, (3689472640 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214], (6636 : ℚ) / 37, ⟨358, 18, (26 : ℚ) / 37⟩⟩,
  ⟨8, 3, 7971615, (5101833600 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214], (17767 : ℚ) / 98, ⟨362, 18, (29 : ℚ) / 49⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (4 : ℚ) / 343], (5717 : ℚ) / 31, ⟨368, 18, (26 : ℚ) / 31⟩⟩,
  ⟨8, 3, 33480783, (21427701120 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1107, (3 : ℚ) / 478, (2 : ℚ) / 239], (15102 : ℚ) / 83, ⟨363, 18, (75 : ℚ) / 83⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[47/16, 6/1]` (`B ≤ 214.3171`). -/
theorem cells_12_G_baseLcm_i13_ok :
            cells_12_G_baseLcm_i13.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
          decide +kernel

def tables_12_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (21 : ℚ) / 16, cells_12_G_baseLcm_i0⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_12_G_baseLcm_i1⟩,
  ⟨(11 : ℚ) / 8, (23 : ℚ) / 16, cells_12_G_baseLcm_i2⟩,
  ⟨(23 : ℚ) / 16, (3 : ℚ) / 2, cells_12_G_baseLcm_i3⟩,
  ⟨(3 : ℚ) / 2, (25 : ℚ) / 16, cells_12_G_baseLcm_i4⟩,
  ⟨(25 : ℚ) / 16, (13 : ℚ) / 8, cells_12_G_baseLcm_i5⟩,
  ⟨(13 : ℚ) / 8, (27 : ℚ) / 16, cells_12_G_baseLcm_i6⟩,
  ⟨(27 : ℚ) / 16, (7 : ℚ) / 4, cells_12_G_baseLcm_i7⟩,
  ⟨(7 : ℚ) / 4, (15 : ℚ) / 8, cells_12_G_baseLcm_i8⟩,
  ⟨(15 : ℚ) / 8, (2 : ℚ), cells_12_G_baseLcm_i9⟩,
  ⟨(2 : ℚ), (17 : ℚ) / 8, cells_12_G_baseLcm_i10⟩,
  ⟨(17 : ℚ) / 8, (19 : ℚ) / 8, cells_12_G_baseLcm_i11⟩,
  ⟨(19 : ℚ) / 8, (47 : ℚ) / 16, cells_12_G_baseLcm_i12⟩,
  ⟨(47 : ℚ) / 16, (6 : ℚ), cells_12_G_baseLcm_i13⟩
]

theorem tables_12_G_baseLcm_cover :
    checkWCover 12 (tables_12_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_G_baseLcm_all_ok :
    ∀ t ∈ tables_12_G_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_G_baseLcm) = true := by
  intro t ht
  simp only [tables_12_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_12_G_baseLcm_i0_ok
  · exact cells_12_G_baseLcm_i1_ok
  · exact cells_12_G_baseLcm_i2_ok
  · exact cells_12_G_baseLcm_i3_ok
  · exact cells_12_G_baseLcm_i4_ok
  · exact cells_12_G_baseLcm_i5_ok
  · exact cells_12_G_baseLcm_i6_ok
  · exact cells_12_G_baseLcm_i7_ok
  · exact cells_12_G_baseLcm_i8_ok
  · exact cells_12_G_baseLcm_i9_ok
  · exact cells_12_G_baseLcm_i10_ok
  · exact cells_12_G_baseLcm_i11_ok
  · exact cells_12_G_baseLcm_i12_ok
  · exact cells_12_G_baseLcm_i13_ok

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_13`
    (`D = 360360`, `B_scen = 214.5479`, `B_target = 214.5499`,
    `44` primes in `[17..233]`). -/
    theorem lonelyRunnerPosInt_W_12_G_baseLcm_p_gt_13 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12)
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
        215 1 45 100 modulus_12_G_baseLcm_p_gt_13 primes_12_G_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/B157`
    (`D = 360360`, `B_scen = 214.5479`, `B_target = 214.5499`,
    `37` primes in `[157..367]`). -/
    theorem lonelyRunnerPosInt_W_12_G_baseLcm_B157 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12)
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
        215 1 45 100 modulus_12_G_baseLcm_B157 primes_12_G_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `G/baseLcm/B167`
    (`D = 360360`, `B_scen = 214.5479`, `B_target = 214.5499`,
    `37` primes in `[167..379]`). -/
    theorem lonelyRunnerPosInt_W_12_G_baseLcm_B167 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsLow.genumCaps12)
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
        215 1 45 100 modulus_12_G_baseLcm_B167 primes_12_G_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_12 tables_12_G_baseLcm_cover tables_12_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_G_baseLcm

/-! ### `n = 13` (`k = 14`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 265.371`, `B_target = 265.3835`, `16` intervals) -/

section Track_13_G_baseLcm

def B_scen_13_G_baseLcm : ℚ := (16453 : ℚ) / 62
def B_target_13_G_baseLcm : ℚ := (530767 : ℚ) / 2000
theorem B_scen_le_target_13_G_baseLcm : B_scen_13_G_baseLcm ≤ B_target_13_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_14` (`54` primes, `[17..281]`). -/
def primes_13_G_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281
]
def NQ_13_G_baseLcm_p_gt_14 : ℕ := 820776106797062721026722298188794107370212805430258883881693289723936103837992925308210427004541647747654576853
def modulus_13_G_baseLcm_p_gt_14 : ℕ := 295774877845389522149189647375313844531929886564848091395606993884917614379059130564066709475356628182344803314747080

theorem primes_13_G_baseLcm_p_gt_14_prod_eq : (primes_13_G_baseLcm_p_gt_14.prod : ℕ) = NQ_13_G_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_G_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 266 1 61 100 modulus_13_G_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_p_gt_14 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 266 1 61 100 modulus_13_G_baseLcm_p_gt_14
    primes_13_G_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B191` (`45` primes, `[191..449]`). -/
def primes_13_G_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449
]
def NQ_13_G_baseLcm_B191 : ℕ := 8884534260237382804073761390652357337180442277169810710832460381992092616566863118230835931405781758788504399789
def modulus_13_G_baseLcm_B191 : ℕ := 3201630766019143267276020654735483490026344179000912987755585423254670495306034793285664036241387514597025445507964040

theorem primes_13_G_baseLcm_B191_prod_eq : (primes_13_G_baseLcm_B191.prod : ℕ) = NQ_13_G_baseLcm_B191 := by decide +kernel

theorem primes_13_G_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 266 1 61 100 modulus_13_G_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_B191 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 266 1 61 100 modulus_13_G_baseLcm_B191
    primes_13_G_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_G_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 57, (38532 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (169 : ℚ) / 1369, (9 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411, (29 : ℚ) / 532, (29 : ℚ) / 399], (35523 : ℚ) / 134, ⟨530, 18, (13 : ℚ) / 67⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (5625 : ℚ) / 67081, (169 : ℚ) / 1369, (9 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (31 : ℚ) / 869, (42 : ℚ) / 883, (17 : ℚ) / 268], (45863 : ℚ) / 174, ⟨527, 18, (14 : ℚ) / 87⟩⟩,
  ⟨3, 9, 60, (40560 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (169 : ℚ) / 1369, (9 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (24 : ℚ) / 985, (9 : ℚ) / 277, (12 : ℚ) / 277, (18 : ℚ) / 299], (71537 : ℚ) / 274, ⟨522, 18, (23 : ℚ) / 137⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (169 : ℚ) / 1369, (9 : ℚ) / 49], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (8 : ℚ) / 675, (11 : ℚ) / 696, (9 : ℚ) / 427, (12 : ℚ) / 427, (15 : ℚ) / 379, (18 : ℚ) / 299], (11043 : ℚ) / 43, ⟨513, 18, (27 : ℚ) / 43⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411, (11 : ℚ) / 401], (28943 : ℚ) / 114, ⟨507, 18, (44 : ℚ) / 57⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (169 : ℚ) / 1369], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411, (13 : ℚ) / 194], (45633 : ℚ) / 176, ⟨518, 18, (49 : ℚ) / 88⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (17 : ℚ) / 438, (19 : ℚ) / 367], (19669 : ℚ) / 76, ⟨517, 18, (23 : ℚ) / 38⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (12 : ℚ) / 473, (16 : ℚ) / 473, (35 : ℚ) / 776], (15457 : ℚ) / 60, ⟨515, 18, (7 : ℚ) / 30⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (11 : ℚ) / 643, (25 : ℚ) / 1096, (25 : ℚ) / 822, (9 : ℚ) / 206], (26293 : ℚ) / 102, ⟨515, 18, (28 : ℚ) / 51⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (8 : ℚ) / 675, (11 : ℚ) / 696, (9 : ℚ) / 427, (12 : ℚ) / 427, (9 : ℚ) / 206], (7445 : ℚ) / 29, ⟨513, 18, (13 : ℚ) / 29⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513, (11 : ℚ) / 401, (9 : ℚ) / 206], (93275 : ℚ) / 366, ⟨509, 18, (128 : ℚ) / 183⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729, (8 : ℚ) / 411, (11 : ℚ) / 401, (9 : ℚ) / 206], (48723 : ℚ) / 194, ⟨502, 18, (29 : ℚ) / 97⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411], (24537 : ℚ) / 97, ⟨505, 18, (89 : ℚ) / 97⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411], (18445 : ℚ) / 72, ⟨512, 18, (13 : ℚ) / 36⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (25 : ℚ) / 533], (47413 : ℚ) / 186, ⟨509, 18, (76 : ℚ) / 93⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (2 : ℚ) / 77, (8 : ℚ) / 231], (40277 : ℚ) / 158, ⟨509, 18, (66 : ℚ) / 79⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (11 : ℚ) / 643, (25 : ℚ) / 1096, (25 : ℚ) / 822], (88428 : ℚ) / 349, ⟨506, 18, (262 : ℚ) / 349⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (8 : ℚ) / 675, (11 : ℚ) / 696, (9 : ℚ) / 427, (12 : ℚ) / 427], (19429 : ℚ) / 77, ⟨504, 18, (50 : ℚ) / 77⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513, (11 : ℚ) / 401], (25679 : ℚ) / 102, ⟨503, 18, (26 : ℚ) / 51⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729, (8 : ℚ) / 411, (11 : ℚ) / 401], (9725 : ℚ) / 39, ⟨498, 18, (28 : ℚ) / 39⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729], (7911 : ℚ) / 32, ⟨494, 18, (7 : ℚ) / 16⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729], (17209 : ℚ) / 69, ⟨498, 18, (56 : ℚ) / 69⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (7 : ℚ) / 211], (12983 : ℚ) / 52, ⟨499, 18, (9 : ℚ) / 26⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (5 : ℚ) / 272, (5 : ℚ) / 204], (28462 : ℚ) / 115, ⟨494, 18, (114 : ℚ) / 115⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (18038 : ℚ) / 73, ⟨494, 18, (14 : ℚ) / 73⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513], (15725 : ℚ) / 64, ⟨491, 18, (13 : ℚ) / 32⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729, (8 : ℚ) / 411], (40389 : ℚ) / 166, ⟨486, 18, (51 : ℚ) / 83⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544], (30677 : ℚ) / 130, ⟨471, 18, (62 : ℚ) / 65⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544], (15627 : ℚ) / 64, ⟨488, 18, (11 : ℚ) / 32⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (13 : ℚ) / 555], (20935 : ℚ) / 88, ⟨475, 18, (35 : ℚ) / 44⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (13 : ℚ) / 1013, (34 : ℚ) / 1987], (34451 : ℚ) / 142, ⟨485, 18, (16 : ℚ) / 71⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 243, (8 : ℚ) / 729, (32 : ℚ) / 2187], (19555 : ℚ) / 81, ⟨482, 18, (68 : ℚ) / 81⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729], (98985 : ℚ) / 416, ⟨475, 18, (185 : ℚ) / 208⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461], (86857 : ℚ) / 380, ⟨457, 18, (27 : ℚ) / 190⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461], (9875 : ℚ) / 43, ⟨459, 18, (13 : ℚ) / 43⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (11 : ℚ) / 678], (4410 : ℚ) / 19, ⟨464, 18, (4 : ℚ) / 19⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (1 : ℚ) / 116, (1 : ℚ) / 87], (42401 : ℚ) / 183, ⟨463, 18, (73 : ℚ) / 183⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029], (11945 : ℚ) / 52, ⟨459, 18, (11 : ℚ) / 26⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/4]` (`B ≤ 265.097`). -/
theorem cells_13_G_baseLcm_i0_ok :
            cells_13_G_baseLcm_i0.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i1 : List CellRow := [
  ⟨3, 9, 57, (963300 : ℚ) / 6133, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (12 : ℚ) / 223, (15 : ℚ) / 209], (7162 : ℚ) / 27, ⟨530, 18, (14 : ℚ) / 27⟩⟩,
  ⟨3, 9, 63, (1064700 : ℚ) / 6133, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (8 : ℚ) / 227, (32 : ℚ) / 681, (51 : ℚ) / 814], (191483 : ℚ) / 726, ⟨527, 18, (182 : ℚ) / 363⟩⟩,
  ⟨3, 9, 60, (1014000 : ℚ) / 6133, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (2 : ℚ) / 83, (8 : ℚ) / 249, (32 : ℚ) / 747, (13 : ℚ) / 219], (30829 : ℚ) / 118, ⟨522, 18, (31 : ℚ) / 59⟩⟩,
  ⟨3, 9, 63, (1064700 : ℚ) / 6133, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25281 : ℚ) / 207025, (450241 : ℚ) / 2480625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (12 : ℚ) / 307, (13 : ℚ) / 219], (117707 : ℚ) / 458, ⟨514, 18, (1 : ℚ) / 229⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (42185 : ℚ) / 166, ⟨508, 18, (21 : ℚ) / 83⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (25281 : ℚ) / 207025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467, (10 : ℚ) / 151], (12457 : ℚ) / 48, ⟨519, 18, (1 : ℚ) / 24⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (3 : ℚ) / 77, (4 : ℚ) / 77], (113897 : ℚ) / 440, ⟨517, 18, (157 : ℚ) / 220⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (3 : ℚ) / 118, (2 : ℚ) / 59, (8 : ℚ) / 177], (24731 : ℚ) / 96, ⟨515, 18, (11 : ℚ) / 48⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133, (11 : ℚ) / 247], (34031 : ℚ) / 132, ⟨515, 18, (41 : ℚ) / 66⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762, (11 : ℚ) / 247], (27476 : ℚ) / 107, ⟨513, 18, (61 : ℚ) / 107⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (8 : ℚ) / 295, (11 : ℚ) / 247], (41807 : ℚ) / 164, ⟨509, 18, (69 : ℚ) / 82⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295, (11 : ℚ) / 247], (32155 : ℚ) / 128, ⟨502, 18, (27 : ℚ) / 64⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467], (65053 : ℚ) / 257, ⟨506, 18, (64 : ℚ) / 257⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 467], (19226 : ℚ) / 75, ⟨512, 18, (52 : ℚ) / 75⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368, (9 : ℚ) / 194], (21937 : ℚ) / 86, ⟨510, 18, (7 : ℚ) / 43⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (10 : ℚ) / 389, (23 : ℚ) / 671], (2806 : ℚ) / 11, ⟨510, 18, (2 : ℚ) / 11⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133], (7099 : ℚ) / 28, ⟨507, 18, (1 : ℚ) / 14⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 341, (14 : ℚ) / 895, (37 : ℚ) / 1774, (49 : ℚ) / 1762], (24241 : ℚ) / 96, ⟨505, 18, (1 : ℚ) / 48⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570, (8 : ℚ) / 295], (25447 : ℚ) / 101, ⟨503, 18, (91 : ℚ) / 101⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625, (358801 : ℚ) / 4322241], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467, (8 : ℚ) / 295], (33439 : ℚ) / 134, ⟨499, 18, (6 : ℚ) / 67⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368], (6183 : ℚ) / 25, ⟨494, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (5 : ℚ) / 368], (17216 : ℚ) / 69, ⟨499, 18, (1 : ℚ) / 69⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209, (9 : ℚ) / 274], (32471 : ℚ) / 130, ⟨499, 18, (36 : ℚ) / 65⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (1 : ℚ) / 55, (4 : ℚ) / 165], (31195 : ℚ) / 126, ⟨495, 18, (10 : ℚ) / 63⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (12 : ℚ) / 1009, (16 : ℚ) / 1009, (7 : ℚ) / 331], (35599 : ℚ) / 144, ⟨494, 18, (31 : ℚ) / 72⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760, (11 : ℚ) / 570], (26549 : ℚ) / 108, ⟨491, 18, (35 : ℚ) / 54⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761, (1247689 : ℚ) / 22325625], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368, (9 : ℚ) / 467], (10467 : ℚ) / 43, ⟨486, 18, (36 : ℚ) / 43⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209], (14633 : ℚ) / 62, ⟨472, 18, (1 : ℚ) / 31⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (2 : ℚ) / 209], (31259 : ℚ) / 128, ⟨488, 18, (27 : ℚ) / 64⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080, (11 : ℚ) / 475], (40921 : ℚ) / 172, ⟨475, 18, (71 : ℚ) / 86⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (4 : ℚ) / 315, (16 : ℚ) / 945], (41253 : ℚ) / 170, ⟨485, 18, (28 : ℚ) / 85⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 491, (16 : ℚ) / 1473, (22 : ℚ) / 1519], (44915 : ℚ) / 186, ⟨482, 18, (89 : ℚ) / 93⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889, (263169 : ℚ) / 7187761], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807, (5 : ℚ) / 368], (27131 : ℚ) / 114, ⟨475, 18, (56 : ℚ) / 57⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080], (9369 : ℚ) / 41, ⟨457, 18, (1 : ℚ) / 41⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (7 : ℚ) / 1080], (17449 : ℚ) / 76, ⟨459, 18, (7 : ℚ) / 38⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (436921 : ℚ) / 62678889, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 2071, (10 : ℚ) / 623], (18103 : ℚ) / 78, ⟨464, 18, (7 : ℚ) / 39⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 586, (8 : ℚ) / 703], (35217 : ℚ) / 152, ⟨463, 18, (29 : ℚ) / 76⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (436921 : ℚ) / 62678889, (644809 : ℚ) / 47927929, (851929 : ℚ) / 37002889], [(1 : ℚ) / 1283, (6 : ℚ) / 1109, (8 : ℚ) / 1109, (27 : ℚ) / 2807], (23429 : ℚ) / 102, ⟨459, 18, (20 : ℚ) / 51⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 21/16]` (`B ≤ 265.2593`). -/
theorem cells_13_G_baseLcm_i1_ok :
            cells_13_G_baseLcm_i1.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i2 : List CellRow := [
  ⟨3, 9, 57, (385320 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476, (32 : ℚ) / 597, (124 : ℚ) / 1735], (19365 : ℚ) / 73, ⟨530, 18, (40 : ℚ) / 73⟩⟩,
  ⟨3, 9, 63, (425880 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 257, (12 : ℚ) / 257, (16 : ℚ) / 257], (19251 : ℚ) / 73, ⟨527, 18, (31 : ℚ) / 73⟩⟩,
  ⟨3, 9, 60, (405600 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (13 : ℚ) / 542, (15 : ℚ) / 469, (9 : ℚ) / 211, (24 : ℚ) / 407], (58781 : ℚ) / 225, ⟨522, 18, (112 : ℚ) / 225⟩⟩,
  ⟨3, 9, 63, (425880 : ℚ) / 2581, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (1615441 : ℚ) / 13300609, (1798281 : ℚ) / 9966649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (15 : ℚ) / 386, (24 : ℚ) / 407], (24667 : ℚ) / 96, ⟨513, 18, (43 : ℚ) / 48⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (25439 : ℚ) / 100, ⟨508, 18, (39 : ℚ) / 50⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (1615441 : ℚ) / 13300609], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476, (15 : ℚ) / 227], (28581 : ℚ) / 110, ⟨519, 18, (36 : ℚ) / 55⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (13 : ℚ) / 333, (19 : ℚ) / 365], (173011 : ℚ) / 668, ⟨517, 18, (333 : ℚ) / 334⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (11 : ℚ) / 432, (9 : ℚ) / 265, (12 : ℚ) / 265], (12115 : ℚ) / 47, ⟨515, 18, (25 : ℚ) / 47⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 416, (7 : ℚ) / 312, (7 : ℚ) / 234, (4 : ℚ) / 89], (16766 : ℚ) / 65, ⟨515, 18, (57 : ℚ) / 65⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253, (4 : ℚ) / 89], (22609 : ℚ) / 88, ⟨513, 18, (37 : ℚ) / 44⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157, (7 : ℚ) / 257, (4 : ℚ) / 89], (7908 : ℚ) / 31, ⟨510, 18, (6 : ℚ) / 31⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257, (4 : ℚ) / 89], (39723 : ℚ) / 158, ⟨502, 18, (65 : ℚ) / 79⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476], (3041 : ℚ) / 12, ⟨506, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476], (30540 : ℚ) / 119, ⟨513, 18, (33 : ℚ) / 119⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (28 : ℚ) / 607], (45441 : ℚ) / 178, ⟨510, 18, (51 : ℚ) / 89⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (19 : ℚ) / 742, (7 : ℚ) / 205], (13277 : ℚ) / 52, ⟨510, 18, (17 : ℚ) / 26⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 416, (7 : ℚ) / 312, (7 : ℚ) / 234], (16492 : ℚ) / 65, ⟨507, 18, (29 : ℚ) / 65⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253], (19711 : ℚ) / 78, ⟨505, 18, (16 : ℚ) / 39⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157, (7 : ℚ) / 257], (17653 : ℚ) / 70, ⟨504, 18, (13 : ℚ) / 35⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (10242 : ℚ) / 41, ⟨499, 18, (25 : ℚ) / 41⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367], (20789 : ℚ) / 84, ⟨494, 18, (41 : ℚ) / 42⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367], (48437 : ℚ) / 194, ⟨499, 18, (34 : ℚ) / 97⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (15 : ℚ) / 461], (31003 : ℚ) / 124, ⟨500, 18, (3 : ℚ) / 62⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (8 : ℚ) / 445, (7 : ℚ) / 292], (35189 : ℚ) / 142, ⟨495, 18, (44 : ℚ) / 71⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 934, (22 : ℚ) / 1401, (25 : ℚ) / 1194], (35635 : ℚ) / 144, ⟨494, 18, (67 : ℚ) / 72⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157], (22394 : ℚ) / 91, ⟨492, 18, (16 : ℚ) / 91⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476], (34119 : ℚ) / 140, ⟨487, 18, (29 : ℚ) / 70⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743], (24565 : ℚ) / 104, ⟨472, 18, (21 : ℚ) / 52⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743], (14175 : ℚ) / 58, ⟨488, 18, (23 : ℚ) / 29⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (13 : ℚ) / 564], (8569 : ℚ) / 36, ⟨476, 18, (1 : ℚ) / 18⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (10 : ℚ) / 791, (13 : ℚ) / 771], (29619 : ℚ) / 122, ⟨485, 18, (34 : ℚ) / 61⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 370, (2 : ℚ) / 185, (8 : ℚ) / 555], (64741 : ℚ) / 268, ⟨483, 18, (19 : ℚ) / 134⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367], (10717 : ℚ) / 45, ⟨476, 18, (14 : ℚ) / 45⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704], (13030 : ℚ) / 57, ⟨457, 18, (11 : ℚ) / 57⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704], (7809 : ℚ) / 34, ⟨459, 18, (6 : ℚ) / 17⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (32 : ℚ) / 2015], (45979 : ℚ) / 198, ⟨464, 18, (43 : ℚ) / 99⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 592, (5 : ℚ) / 444], (9273 : ℚ) / 40, ⟨463, 18, (13 : ℚ) / 20⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043], (9425 : ℚ) / 41, ⟨459, 18, (31 : ℚ) / 41⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[21/16, 11/8]` (`B ≤ 265.274`). -/
theorem cells_13_G_baseLcm_i2_ok :
            cells_13_G_baseLcm_i2.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i3 : List CellRow := [
  ⟨3, 9, 57, (19760 : ℚ) / 139, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 169, (12 : ℚ) / 169], (31301 : ℚ) / 118, ⟨530, 18, (31 : ℚ) / 59⟩⟩,
  ⟨3, 9, 63, (21840 : ℚ) / 139, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (10 : ℚ) / 287, (40 : ℚ) / 861, (160 : ℚ) / 2583], (29011 : ℚ) / 110, ⟨527, 18, (26 : ℚ) / 55⟩⟩,
  ⟨3, 9, 60, (20800 : ℚ) / 139, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (12 : ℚ) / 503, (16 : ℚ) / 503, (26 : ℚ) / 613, (12 : ℚ) / 205], (14367 : ℚ) / 55, ⟨522, 18, (24 : ℚ) / 55⟩⟩,
  ⟨3, 9, 63, (21840 : ℚ) / 139, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (403225 : ℚ) / 3337929, (112225 : ℚ) / 625681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (8 : ℚ) / 205, (12 : ℚ) / 205], (11050 : ℚ) / 43, ⟨513, 18, (41 : ℚ) / 43⟩⟩,
  ⟨4, 8, 55, (371800 : ℚ) / 1869, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (447851 : ℚ) / 1758, ⟨509, 18, (440 : ℚ) / 879⟩⟩,
  ⟨4, 8, 308, (297440 : ℚ) / 267, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (403225 : ℚ) / 3337929], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369, (9 : ℚ) / 137], (14825 : ℚ) / 57, ⟨520, 18, (10 : ℚ) / 57⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (17 : ℚ) / 434, (7 : ℚ) / 134], (22291 : ℚ) / 86, ⟨518, 18, (17 : ℚ) / 43⟩⟩,
  ⟨4, 8, 516, (1162720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (17 : ℚ) / 672, (11 : ℚ) / 326, (13 : ℚ) / 284], (5932 : ℚ) / 23, ⟨515, 18, (19 : ℚ) / 23⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (21 : ℚ) / 1261, (28 : ℚ) / 1261, (13 : ℚ) / 439, (13 : ℚ) / 284], (26075 : ℚ) / 101, ⟨516, 18, (34 : ℚ) / 101⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461, (13 : ℚ) / 284], (10028 : ℚ) / 39, ⟨514, 18, (10 : ℚ) / 39⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263, (2 : ℚ) / 75, (13 : ℚ) / 284], (11486 : ℚ) / 45, ⟨510, 18, (22 : ℚ) / 45⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75, (13 : ℚ) / 284], (25161 : ℚ) / 100, ⟨503, 18, (11 : ℚ) / 50⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369], (40075 : ℚ) / 158, ⟨507, 18, (22 : ℚ) / 79⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369], (9247 : ℚ) / 36, ⟨513, 18, (13 : ℚ) / 18⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (11 : ℚ) / 241], (51631 : ℚ) / 202, ⟨511, 18, (20 : ℚ) / 101⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (17 : ℚ) / 672, (11 : ℚ) / 326], (35275 : ℚ) / 138, ⟨511, 18, (16 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (21 : ℚ) / 1261, (28 : ℚ) / 1261, (13 : ℚ) / 439], (28202 : ℚ) / 111, ⟨508, 18, (16 : ℚ) / 111⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461], (23785 : ℚ) / 94, ⟨506, 18, (3 : ℚ) / 47⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263, (2 : ℚ) / 75], (37363 : ℚ) / 148, ⟨504, 18, (67 : ℚ) / 74⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (12256 : ℚ) / 49, ⟨500, 18, (12 : ℚ) / 49⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224], (13873 : ℚ) / 56, ⟨495, 18, (13 : ℚ) / 28⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224], (33989 : ℚ) / 136, ⟨499, 18, (57 : ℚ) / 68⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (9 : ℚ) / 278], (14511 : ℚ) / 58, ⟨500, 18, (11 : ℚ) / 29⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (5 : ℚ) / 279, (13 : ℚ) / 544], (233615 : ℚ) / 942, ⟨495, 18, (470 : ℚ) / 471⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48], (22781 : ℚ) / 92, ⟨495, 18, (11 : ℚ) / 46⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263], (37425 : ℚ) / 152, ⟨492, 18, (33 : ℚ) / 76⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369], (15121 : ℚ) / 62, ⟨487, 18, (24 : ℚ) / 31⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953], (57193 : ℚ) / 242, ⟨472, 18, (81 : ℚ) / 121⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953], (4157 : ℚ) / 17, ⟨489, 18, (1 : ℚ) / 17⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 394], (23347 : ℚ) / 98, ⟨476, 18, (23 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (9 : ℚ) / 719, (11 : ℚ) / 659], (35473 : ℚ) / 146, ⟨485, 18, (68 : ℚ) / 73⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 623, (7 : ℚ) / 654, (14 : ℚ) / 981], (28045 : ℚ) / 116, ⟨483, 18, (31 : ℚ) / 58⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224], (3337 : ℚ) / 14, ⟨476, 18, (5 : ℚ) / 7⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571], (10751 : ℚ) / 47, ⟨457, 18, (23 : ℚ) / 47⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571], (35393 : ℚ) / 154, ⟨459, 18, (50 : ℚ) / 77⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (4 : ℚ) / 253], (28341 : ℚ) / 122, ⟨464, 18, (37 : ℚ) / 61⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 119, (4 : ℚ) / 357], (14841 : ℚ) / 64, ⟨463, 18, (25 : ℚ) / 32⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738], (14488 : ℚ) / 63, ⟨459, 18, (59 : ℚ) / 63⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 23/16]` (`B ≤ 265.2627`). -/
theorem cells_13_G_baseLcm_i3_ok :
            cells_13_G_baseLcm_i3.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i4 : List CellRow := [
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
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 264, (20 : ℚ) / 433], (52121 : ℚ) / 204, ⟨510, 18, (101 : ℚ) / 102⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264, (20 : ℚ) / 433], (25697 : ℚ) / 102, ⟨503, 18, (44 : ℚ) / 51⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324], (7364 : ℚ) / 29, ⟨507, 18, (25 : ℚ) / 29⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (25 : ℚ) / 1324], (25201 : ℚ) / 98, ⟨514, 18, (15 : ℚ) / 49⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75, (30 : ℚ) / 661], (9980 : ℚ) / 39, ⟨511, 18, (31 : ℚ) / 39⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (11 : ℚ) / 437, (24 : ℚ) / 715], (27127 : ℚ) / 106, ⟨511, 18, (44 : ℚ) / 53⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (3 : ℚ) / 181, (4 : ℚ) / 181, (16 : ℚ) / 543], (12464 : ℚ) / 49, ⟨508, 18, (36 : ℚ) / 49⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (11 : ℚ) / 958, (10 : ℚ) / 653, (30 : ℚ) / 1469, (40 : ℚ) / 1469], (10386 : ℚ) / 41, ⟨506, 18, (26 : ℚ) / 41⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 264], (5308 : ℚ) / 21, ⟨505, 18, (11 : ℚ) / 21⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041, (356409 : ℚ) / 4380649], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75, (25 : ℚ) / 1324, (7 : ℚ) / 264], (48347 : ℚ) / 193, ⟨501, 18, (1 : ℚ) / 193⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75], (39183 : ℚ) / 158, ⟨495, 18, (78 : ℚ) / 79⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (1 : ℚ) / 75], (23517 : ℚ) / 94, ⟨500, 18, (17 : ℚ) / 47⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532, (19 : ℚ) / 590], (20287 : ℚ) / 81, ⟨500, 18, (74 : ℚ) / 81⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (12 : ℚ) / 673, (16 : ℚ) / 673], (43695 : ℚ) / 176, ⟨496, 18, (47 : ℚ) / 88⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (5 : ℚ) / 429, (3 : ℚ) / 193, (4 : ℚ) / 193], (74359 : ℚ) / 300, ⟨495, 18, (109 : ℚ) / 150⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423], (11585 : ℚ) / 47, ⟨492, 18, (46 : ℚ) / 47⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225, (25281 : ℚ) / 461041], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75, (25 : ℚ) / 1324], (24423 : ℚ) / 100, ⟨488, 18, (23 : ℚ) / 50⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532], (24603 : ℚ) / 104, ⟨473, 18, (7 : ℚ) / 52⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (5 : ℚ) / 532], (40141 : ℚ) / 164, ⟨489, 18, (43 : ℚ) / 82⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110, (44 : ℚ) / 1935], (13831 : ℚ) / 58, ⟨476, 18, (27 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (3 : ℚ) / 241, (4 : ℚ) / 241], (9484 : ℚ) / 39, ⟨486, 18, (14 : ℚ) / 39⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 626, (9 : ℚ) / 845, (12 : ℚ) / 845], (72117 : ℚ) / 298, ⟨484, 18, (1 : ℚ) / 149⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321, (5329 : ℚ) / 148225], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529, (1 : ℚ) / 75], (25299 : ℚ) / 106, ⟨477, 18, (18 : ℚ) / 53⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110], (29763 : ℚ) / 130, ⟨457, 18, (58 : ℚ) / 65⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (7 : ℚ) / 1110], (8741 : ℚ) / 38, ⟨460, 18, (1 : ℚ) / 19⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 527, (3 : ℚ) / 191], (17669 : ℚ) / 76, ⟨464, 18, (37 : ℚ) / 38⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 359, (4 : ℚ) / 359], (11141 : ℚ) / 48, ⟨464, 18, (5 : ℚ) / 24⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (434281 : ℚ) / 62900761, (638401 : ℚ) / 48316401, (844561 : ℚ) / 37344321], [(2 : ℚ) / 2651, (7 : ℚ) / 1317, (10 : ℚ) / 1411, (5 : ℚ) / 529], (53879 : ℚ) / 234, ⟨460, 18, (59 : ℚ) / 117⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/16, 3/2]` (`B ≤ 265.3312`). -/
theorem cells_13_G_baseLcm_i4_ok :
            cells_13_G_baseLcm_i4.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i5 : List CellRow := [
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
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 633, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (48 : ℚ) / 2563, (8 : ℚ) / 305, (7 : ℚ) / 149], (89961 : ℚ) / 352, ⟨511, 18, (25 : ℚ) / 176⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305, (7 : ℚ) / 149], (20665 : ℚ) / 82, ⟨504, 18, (1 : ℚ) / 41⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017], (22615 : ℚ) / 89, ⟨508, 18, (18 : ℚ) / 89⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (19 : ℚ) / 1017], (24703 : ℚ) / 96, ⟨514, 18, (31 : ℚ) / 48⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530, (15 : ℚ) / 334], (65041 : ℚ) / 254, ⟨512, 18, (17 : ℚ) / 127⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 281, (19 : ℚ) / 572], (25609 : ℚ) / 100, ⟨512, 18, (9 : ℚ) / 50⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (33 : ℚ) / 2014, (13 : ℚ) / 595, (19 : ℚ) / 652], (41743 : ℚ) / 164, ⟨509, 18, (5 : ℚ) / 82⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99, (8 : ℚ) / 297], (13943 : ℚ) / 55, ⟨507, 18, (1 : ℚ) / 55⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 633, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (48 : ℚ) / 2563, (8 : ℚ) / 305], (19477 : ℚ) / 77, ⟨505, 18, (69 : ℚ) / 77⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289, (22201 : ℚ) / 275625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017, (8 : ℚ) / 305], (15543 : ℚ) / 62, ⟨501, 18, (12 : ℚ) / 31⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530], (18359 : ℚ) / 74, ⟨496, 18, (7 : ℚ) / 37⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (7 : ℚ) / 530], (17770 : ℚ) / 71, ⟨500, 18, (40 : ℚ) / 71⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108, (14 : ℚ) / 439], (14783 : ℚ) / 59, ⟨501, 18, (7 : ℚ) / 59⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (10 : ℚ) / 567, (21 : ℚ) / 893], (23345 : ℚ) / 94, ⟨496, 18, (33 : ℚ) / 47⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (3 : ℚ) / 260, (1 : ℚ) / 65, (4 : ℚ) / 195], (10911 : ℚ) / 44, ⟨495, 18, (21 : ℚ) / 22⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 633, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (48 : ℚ) / 2563], (9371 : ℚ) / 38, ⟨493, 18, (4 : ℚ) / 19⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201, (1234321 : ℚ) / 22724289], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530, (19 : ℚ) / 1017], (18815 : ℚ) / 77, ⟨488, 18, (54 : ℚ) / 77⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108], (14433 : ℚ) / 61, ⟨473, 18, (13 : ℚ) / 61⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (1 : ℚ) / 108], (35741 : ℚ) / 146, ⟨489, 18, (44 : ℚ) / 73⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637, (2 : ℚ) / 89], (31003 : ℚ) / 130, ⟨476, 18, (63 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (6 : ℚ) / 487, (8 : ℚ) / 487], (22377 : ℚ) / 92, ⟨486, 18, (21 : ℚ) / 46⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 885, (11 : ℚ) / 1043, (44 : ℚ) / 3129], (31467 : ℚ) / 130, ⟨484, 18, (7 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625, (65025 : ℚ) / 1825201], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962, (7 : ℚ) / 530], (24827 : ℚ) / 104, ⟨477, 18, (23 : ℚ) / 52⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637], (38911 : ℚ) / 170, ⟨457, 18, (66 : ℚ) / 85⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 637], (14488 : ℚ) / 63, ⟨459, 18, (59 : ℚ) / 63⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (11 : ℚ) / 708], (33011 : ℚ) / 142, ⟨464, 18, (67 : ℚ) / 71⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 846, (14 : ℚ) / 1269], (20192 : ℚ) / 87, ⟨464, 18, (16 : ℚ) / 87⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (3249 : ℚ) / 247009, (17161 : ℚ) / 765625], [(1 : ℚ) / 1283, (9 : ℚ) / 1711, (7 : ℚ) / 998, (9 : ℚ) / 962], (14275 : ℚ) / 62, ⟨460, 18, (15 : ℚ) / 31⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[3/2, 25/16]` (`B ≤ 265.37`). -/
theorem cells_13_G_baseLcm_i5_ok :
            cells_13_G_baseLcm_i5.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i6 : List CellRow := [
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
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (3 : ℚ) / 161, (17 : ℚ) / 652, (10 : ℚ) / 211], (4091 : ℚ) / 16, ⟨511, 18, (3 : ℚ) / 8⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652, (10 : ℚ) / 211], (31771 : ℚ) / 126, ⟨504, 18, (19 : ℚ) / 63⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269], (10171 : ℚ) / 40, ⟨508, 18, (11 : ℚ) / 20⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (5 : ℚ) / 269], (41972 : ℚ) / 163, ⟨514, 18, (162 : ℚ) / 163⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913, (13 : ℚ) / 291], (15887 : ℚ) / 62, ⟨512, 18, (15 : ℚ) / 31⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (11 : ℚ) / 444, (11 : ℚ) / 333], (12301 : ℚ) / 48, ⟨512, 18, (13 : ℚ) / 24⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (7 : ℚ) / 429, (18 : ℚ) / 827, (24 : ℚ) / 827], (6623 : ℚ) / 26, ⟨509, 18, (6 : ℚ) / 13⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (13 : ℚ) / 1150, (26 : ℚ) / 1725, (29 : ℚ) / 1443, (22 : ℚ) / 821], (19277 : ℚ) / 76, ⟨507, 18, (11 : ℚ) / 38⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (3 : ℚ) / 161, (17 : ℚ) / 652], (18731 : ℚ) / 74, ⟨506, 18, (9 : ℚ) / 37⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769, (1418481 : ℚ) / 17698849], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269, (17 : ℚ) / 652], (79281 : ℚ) / 316, ⟨501, 18, (123 : ℚ) / 158⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913], (4220 : ℚ) / 17, ⟨496, 18, (8 : ℚ) / 17⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (12 : ℚ) / 913], (29049 : ℚ) / 116, ⟨500, 18, (49 : ℚ) / 58⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539, (2 : ℚ) / 63], (13287 : ℚ) / 53, ⟨501, 18, (21 : ℚ) / 53⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (9 : ℚ) / 512, (3 : ℚ) / 128], (31313 : ℚ) / 126, ⟨497, 18, (2 : ℚ) / 63⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (7 : ℚ) / 610, (14 : ℚ) / 915, (56 : ℚ) / 2745], (50113 : ℚ) / 202, ⟨496, 18, (17 : ℚ) / 101⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 509, (7 : ℚ) / 668, (7 : ℚ) / 501, (3 : ℚ) / 161], (12337 : ℚ) / 50, ⟨493, 18, (12 : ℚ) / 25⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921, (308025 : ℚ) / 5697769], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913, (5 : ℚ) / 269], (32275 : ℚ) / 132, ⟨489, 18, (1 : ℚ) / 66⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539], (20831 : ℚ) / 88, ⟨473, 18, (19 : ℚ) / 44⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 539], (16409 : ℚ) / 67, ⟨489, 18, (55 : ℚ) / 67⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649, (5 : ℚ) / 223], (25771 : ℚ) / 108, ⟨477, 18, (13 : ℚ) / 54⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (8 : ℚ) / 653, (14 : ℚ) / 857], (25060 : ℚ) / 103, ⟨486, 18, (62 : ℚ) / 103⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (9 : ℚ) / 1144, (3 : ℚ) / 286, (2 : ℚ) / 143], (16709 : ℚ) / 69, ⟨484, 18, (22 : ℚ) / 69⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089, (1038361 : ℚ) / 29278921], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537, (12 : ℚ) / 913], (16958 : ℚ) / 71, ⟨477, 18, (49 : ℚ) / 71⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649], (23817 : ℚ) / 104, ⟨458, 18, (1 : ℚ) / 52⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (4 : ℚ) / 649], (17947 : ℚ) / 78, ⟨460, 18, (7 : ℚ) / 39⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 583], (8603 : ℚ) / 37, ⟨465, 18, (1 : ℚ) / 37⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 243, (8 : ℚ) / 729], (27395 : ℚ) / 118, ⟨464, 18, (19 : ℚ) / 59⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (39601 : ℚ) / 3038049, (52441 : ℚ) / 2350089], [(1 : ℚ) / 1283, (1 : ℚ) / 191, (4 : ℚ) / 573, (5 : ℚ) / 537], (91673 : ℚ) / 398, ⟨460, 18, (133 : ℚ) / 199⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[25/16, 13/8]` (`B ≤ 265.3446`). -/
theorem cells_13_G_baseLcm_i6_ok :
            cells_13_G_baseLcm_i6.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i7 : List CellRow := [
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
  ⟨4, 8, 1089, (73616400 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 257, (8 : ℚ) / 771, (18 : ℚ) / 1301, (24 : ℚ) / 1301, (11 : ℚ) / 420, (13 : ℚ) / 272], (13552 : ℚ) / 53, ⟨511, 18, (21 : ℚ) / 53⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 19163, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420, (13 : ℚ) / 272], (30761 : ℚ) / 122, ⟨504, 18, (17 : ℚ) / 61⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603], (8399 : ℚ) / 33, ⟨509, 18, (1 : ℚ) / 33⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (11 : ℚ) / 603], (30413 : ℚ) / 118, ⟨515, 18, (28 : ℚ) / 59⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535, (41 : ℚ) / 923], (18717 : ℚ) / 73, ⟨512, 18, (58 : ℚ) / 73⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 284, (7 : ℚ) / 213], (17437 : ℚ) / 68, ⟨512, 18, (29 : ℚ) / 34⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (5 : ℚ) / 308, (5 : ℚ) / 231, (11 : ℚ) / 381], (21921 : ℚ) / 86, ⟨509, 18, (34 : ℚ) / 43⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (17 : ℚ) / 1512, (17 : ℚ) / 1134, (34 : ℚ) / 1701, (136 : ℚ) / 5103], (3553 : ℚ) / 14, ⟨507, 18, (4 : ℚ) / 7⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 257, (8 : ℚ) / 771, (18 : ℚ) / 1301, (24 : ℚ) / 1301, (11 : ℚ) / 420], (15961 : ℚ) / 63, ⟨506, 18, (44 : ℚ) / 63⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809, (7225 : ℚ) / 90601], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603, (11 : ℚ) / 420], (29127 : ℚ) / 116, ⟨502, 18, (11 : ℚ) / 58⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535], (20365 : ℚ) / 82, ⟨496, 18, (29 : ℚ) / 41⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (7 : ℚ) / 535], (24553 : ℚ) / 98, ⟨501, 18, (4 : ℚ) / 49⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433, (12 : ℚ) / 383], (25589 : ℚ) / 102, ⟨501, 18, (38 : ℚ) / 51⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (15 : ℚ) / 863, (7 : ℚ) / 302], (16167 : ℚ) / 65, ⟨497, 18, (29 : ℚ) / 65⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (9 : ℚ) / 793, (12 : ℚ) / 793, (9 : ℚ) / 446], (35755 : ℚ) / 144, ⟨496, 18, (43 : ℚ) / 72⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 257, (8 : ℚ) / 771, (18 : ℚ) / 1301, (24 : ℚ) / 1301], (72617 : ℚ) / 294, ⟨493, 18, (146 : ℚ) / 147⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681, (76729 : ℚ) / 1432809], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535, (11 : ℚ) / 603], (31327 : ℚ) / 128, ⟨489, 18, (31 : ℚ) / 64⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433], (30311 : ℚ) / 128, ⟨473, 18, (39 : ℚ) / 64⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (4 : ℚ) / 433], (347899 : ℚ) / 1420, ⟨489, 18, (709 : ℚ) / 710⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819, (5 : ℚ) / 224], (33897 : ℚ) / 142, ⟨477, 18, (30 : ℚ) / 71⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (10 : ℚ) / 821, (7 : ℚ) / 431], (20687 : ℚ) / 85, ⟨486, 18, (64 : ℚ) / 85⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 511, (5 : ℚ) / 479, (6 : ℚ) / 431], (15262 : ℚ) / 63, ⟨484, 18, (32 : ℚ) / 63⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321, (259081 : ℚ) / 7338681], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805, (7 : ℚ) / 535], (39667 : ℚ) / 166, ⟨477, 18, (76 : ℚ) / 83⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819], (3207 : ℚ) / 14, ⟨458, 18, (1 : ℚ) / 7⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 819], (7595 : ℚ) / 33, ⟨460, 18, (10 : ℚ) / 33⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 326], (66511 : ℚ) / 286, ⟨465, 18, (16 : ℚ) / 143⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 733, (5 : ℚ) / 458], (35299 : ℚ) / 152, ⟨464, 18, (35 : ℚ) / 76⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (632025 : ℚ) / 48706441, (837225 : ℚ) / 37687321], [(1 : ℚ) / 1283, (5 : ℚ) / 959, (13 : ℚ) / 1870, (26 : ℚ) / 2805], (20968 : ℚ) / 91, ⟨460, 18, (76 : ℚ) / 91⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 27/16]` (`B ≤ 265.3603`). -/
theorem cells_13_G_baseLcm_i7_ok :
            cells_13_G_baseLcm_i7.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i8 : List CellRow := [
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
  ⟨4, 8, 1089, (12269400 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (28621 : ℚ) / 112, ⟨511, 18, (5 : ℚ) / 56⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3329, [(85849 : ℚ) / 110103049, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 581, (4 : ℚ) / 581, (9 : ℚ) / 980, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (62515 : ℚ) / 248, ⟨504, 18, (19 : ℚ) / 124⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (1783 : ℚ) / 7, ⟨509, 18, (3 : ℚ) / 7⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (12123 : ℚ) / 47, ⟨515, 18, (41 : ℚ) / 47⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[27/16, 7/4]` (`B ≤ 265.371`). -/
theorem cells_13_G_baseLcm_i8_ok :
            cells_13_G_baseLcm_i8.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def prevCells_13_G_baseLcm_i8_s4 : List CellRow := [
  ⟨3, 9, 57, (148200 : ℚ) / 1301, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (19 : ℚ) / 370, (38 : ℚ) / 555], (22303 : ℚ) / 84, ⟨531, 18, (1 : ℚ) / 42⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 1301, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (13 : ℚ) / 387, (25 : ℚ) / 558, (23 : ℚ) / 385], (25871 : ℚ) / 98, ⟨527, 18, (48 : ℚ) / 49⟩⟩,
  ⟨3, 9, 60, (156000 : ℚ) / 1301, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (5 : ℚ) / 218, (10 : ℚ) / 327, (21 : ℚ) / 515, (18 : ℚ) / 317], (31905 : ℚ) / 122, ⟨523, 18, (2 : ℚ) / 61⟩⟩,
  ⟨3, 9, 63, (163800 : ℚ) / 1301, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (1595169 : ℚ) / 13712209, (444889 : ℚ) / 2569609], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (20 : ℚ) / 541, (18 : ℚ) / 317], (38569 : ℚ) / 150, ⟨514, 18, (19 : ℚ) / 75⟩⟩,
  ⟨4, 8, 55, (1859000 : ℚ) / 9987, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (35285 : ℚ) / 138, ⟨511, 18, (26 : ℚ) / 69⟩⟩,
  ⟨4, 8, 308, (10410400 : ℚ) / 9987, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1595169 : ℚ) / 13712209], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437, (15 : ℚ) / 238], (24025 : ℚ) / 92, ⟨522, 18, (13 : ℚ) / 46⟩⟩,
  ⟨4, 8, 441, (4968600 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (14 : ℚ) / 353, (11 : ℚ) / 208], (10124 : ℚ) / 39, ⟨519, 18, (7 : ℚ) / 39⟩⟩,
  ⟨4, 8, 516, (5813600 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458, (4 : ℚ) / 83], (33063 : ℚ) / 128, ⟨516, 18, (39 : ℚ) / 64⟩⟩,
  ⟨4, 8, 729, (8213400 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557, (4 : ℚ) / 83], (44983 : ℚ) / 174, ⟨517, 18, (4 : ℚ) / 87⟩⟩,
  ⟨4, 8, 891, (10038600 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981, (4 : ℚ) / 83], (28829 : ℚ) / 112, ⟨514, 18, (45 : ℚ) / 56⟩⟩,
  ⟨4, 8, 1089, (12269400 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (31705 : ℚ) / 124, ⟨511, 18, (23 : ℚ) / 62⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (18163 : ℚ) / 72, ⟨504, 18, (19 : ℚ) / 36⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (17585 : ℚ) / 69, ⟨509, 18, (49 : ℚ) / 69⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (8 : ℚ) / 437], (70197 : ℚ) / 272, ⟨516, 18, (21 : ℚ) / 136⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540, (11 : ℚ) / 248], (39029 : ℚ) / 152, ⟨513, 18, (41 : ℚ) / 76⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 285, (15 : ℚ) / 458], (7960 : ℚ) / 31, ⟨513, 18, (17 : ℚ) / 31⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (9 : ℚ) / 557, (12 : ℚ) / 557, (16 : ℚ) / 557], (22457 : ℚ) / 88, ⟨510, 18, (17 : ℚ) / 44⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (9 : ℚ) / 805, (12 : ℚ) / 805, (13 : ℚ) / 654, (26 : ℚ) / 981], (28202 : ℚ) / 111, ⟨508, 18, (16 : ℚ) / 111⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192], (39571 : ℚ) / 156, ⟨507, 18, (25 : ℚ) / 78⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192], (8804 : ℚ) / 35, ⟨503, 18, (3 : ℚ) / 35⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (16664 : ℚ) / 67, ⟨497, 18, (29 : ℚ) / 67⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (7 : ℚ) / 540], (28603 : ℚ) / 114, ⟨501, 18, (46 : ℚ) / 57⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099, (32 : ℚ) / 1023], (31147 : ℚ) / 124, ⟨502, 18, (23 : ℚ) / 62⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (5 : ℚ) / 289, (20 : ℚ) / 867], (20915 : ℚ) / 84, ⟨497, 18, (41 : ℚ) / 42⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (7 : ℚ) / 620, (7 : ℚ) / 465, (11 : ℚ) / 548], (5965 : ℚ) / 24, ⟨497, 18, (1 : ℚ) / 12⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362], (30167 : ℚ) / 122, ⟨494, 18, (33 : ℚ) / 61⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437], (30399 : ℚ) / 124, ⟨490, 18, (19 : ℚ) / 62⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (6639 : ℚ) / 28, ⟨474, 18, (3 : ℚ) / 14⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (10 : ℚ) / 1099], (13001 : ℚ) / 53, ⟨490, 18, (32 : ℚ) / 53⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827, (3 : ℚ) / 136], (31069 : ℚ) / 130, ⟨477, 18, (64 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (1 : ℚ) / 83, (4 : ℚ) / 249], (33625 : ℚ) / 138, ⟨487, 18, (22 : ℚ) / 69⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (1 : ℚ) / 129, (4 : ℚ) / 387, (9 : ℚ) / 653], (15283 : ℚ) / 63, ⟨485, 18, (11 : ℚ) / 63⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540], (17715 : ℚ) / 74, ⟨478, 18, (29 : ℚ) / 37⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827], (22469 : ℚ) / 98, ⟨458, 18, (27 : ℚ) / 49⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (5 : ℚ) / 827], (10366 : ℚ) / 45, ⟨460, 18, (32 : ℚ) / 45⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (2209 : ℚ) / 321489, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 1063, (18 : ℚ) / 1189], (27701 : ℚ) / 119, ⟨465, 18, (67 : ℚ) / 119⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 617, (11 : ℚ) / 1018], (70681 : ℚ) / 304, ⟨465, 18, (1 : ℚ) / 152⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979], (15463 : ℚ) / 67, ⟨461, 18, (39 : ℚ) / 67⟩⟩
]

theorem prevCells_13_G_baseLcm_i8_s4_ok :
    prevCells_13_G_baseLcm_i8_s4.all (checkCellRow 13 ((22303 : ℚ) / 84)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i8_s4 : List (ℕ × ℚ) := [(3, (185906539984028358903 : ℚ)), (4, (56040076213033591776 : ℚ)), (5, (25319864184432944445 : ℚ)), (6, (6713939547055723288 : ℚ)), (7, (2058153902205938244 : ℚ)), (8, (224814625673503852 : ℚ))]

theorem lam_13_G_baseLcm_i8_s4_ok_p1 :
    (prevCells_13_G_baseLcm_i8_s4.take 19).all (checkCellLambdaRow lam_13_G_baseLcm_i8_s4) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i8_s4_ok_p2 :
    (prevCells_13_G_baseLcm_i8_s4.drop 19).all (checkCellLambdaRow lam_13_G_baseLcm_i8_s4) = true := by
  decide +kernel

theorem lam_13_G_baseLcm_i8_s4_ok :
    prevCells_13_G_baseLcm_i8_s4.all (checkCellLambdaRow lam_13_G_baseLcm_i8_s4) = true :=
  StagedCells.list_all_of_split 19 prevCells_13_G_baseLcm_i8_s4 (checkCellLambdaRow lam_13_G_baseLcm_i8_s4) lam_13_G_baseLcm_i8_s4_ok_p1 lam_13_G_baseLcm_i8_s4_ok_p2

def dmaxW_13_G_baseLcm_i8_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 11, 165, 2, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨525, 18, (17 : ℚ) / 63⟩⟩,
  ⟨1, 12, 165, 1, (85849 : ℚ) / 110103049, (1 : ℚ), ⟨501, 18, (14 : ℚ) / 31⟩⟩
]

theorem dmaxW_13_G_baseLcm_i8_s4_ok :
    dmaxW_13_G_baseLcm_i8_s4.all (checkDmaxWitnessCellRowQ 128 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_G_baseLcm lam_13_G_baseLcm_i8_s4) = true := by
  decide +kernel

def B_prior_13_G_baseLcm_i8_s4 : ℚ := (22303 : ℚ) / 84

def pdW_13_G_baseLcm_i8_s4 : List PddWitness := [
  ⟨1, 10, 165, (3 : ℚ) / 2, ⟨526, 18, (1 : ℚ) / 694⟩, 266, 1, 48, 100⟩
]

theorem pdW_13_G_baseLcm_i8_s4_ok :
    pdW_13_G_baseLcm_i8_s4.all (checkPddWitnessRowQ 128 13 B_prior_13_G_baseLcm_i8_s4 StagedCellsLow.sharpM_13 lam_13_G_baseLcm_i8_s4 NQ_13_G_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_G_baseLcm_i9 : List CellRow := [
  ⟨3, 9, 57, (1284400 : ℚ) / 11901, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 98, (10 : ℚ) / 147], (40323 : ℚ) / 152, ⟨530, 18, (43 : ℚ) / 76⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (18 : ℚ) / 539, (24 : ℚ) / 539, (32 : ℚ) / 539], (36927 : ℚ) / 140, ⟨527, 18, (37 : ℚ) / 70⟩⟩,
  ⟨3, 9, 60, (1352000 : ℚ) / 11901, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (6 : ℚ) / 263, (8 : ℚ) / 263, (32 : ℚ) / 789, (11 : ℚ) / 195], (33445 : ℚ) / 128, ⟨522, 18, (37 : ℚ) / 64⟩⟩,
  ⟨3, 9, 63, (473200 : ℚ) / 3967, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (398161 : ℚ) / 3441025, (1776889 : ℚ) / 10323369], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (13 : ℚ) / 350, (11 : ℚ) / 195], (14391 : ℚ) / 56, ⟨513, 18, (27 : ℚ) / 28⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (156427 : ℚ) / 612, ⟨511, 18, (61 : ℚ) / 306⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (398161 : ℚ) / 3441025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494, (25 : ℚ) / 399], (30271 : ℚ) / 116, ⟨521, 18, (53 : ℚ) / 58⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (6 : ℚ) / 151, (8 : ℚ) / 151], (44083 : ℚ) / 170, ⟨518, 18, (53 : ℚ) / 85⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (5 : ℚ) / 206, (10 : ℚ) / 309, (12 : ℚ) / 245], (14710 : ℚ) / 57, ⟨516, 18, (8 : ℚ) / 57⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 313, (15 : ℚ) / 704, (5 : ℚ) / 176, (12 : ℚ) / 245], (39265 : ℚ) / 152, ⟨516, 18, (49 : ℚ) / 76⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572, (12 : ℚ) / 245], (32411 : ℚ) / 126, ⟨514, 18, (29 : ℚ) / 63⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588, (5 : ℚ) / 196, (12 : ℚ) / 245], (24267 : ℚ) / 95, ⟨510, 18, (84 : ℚ) / 95⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196, (12 : ℚ) / 245], (28727 : ℚ) / 114, ⟨503, 18, (56 : ℚ) / 57⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494], (59645 : ℚ) / 234, ⟨509, 18, (92 : ℚ) / 117⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494], (51623 : ℚ) / 200, ⟨516, 18, (23 : ℚ) / 100⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (8 : ℚ) / 183], (29797 : ℚ) / 116, ⟨513, 18, (43 : ℚ) / 58⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (5 : ℚ) / 206, (10 : ℚ) / 309], (19011 : ℚ) / 74, ⟨513, 18, (30 : ℚ) / 37⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 313, (15 : ℚ) / 704, (5 : ℚ) / 176], (13534 : ℚ) / 53, ⟨510, 18, (38 : ℚ) / 53⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572], (39157 : ℚ) / 154, ⟨508, 18, (41 : ℚ) / 77⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588, (5 : ℚ) / 196], (5837 : ℚ) / 23, ⟨507, 18, (13 : ℚ) / 23⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (57373 : ℚ) / 228, ⟨503, 18, (31 : ℚ) / 114⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155], (27857 : ℚ) / 112, ⟨497, 18, (25 : ℚ) / 56⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155], (19571 : ℚ) / 78, ⟨501, 18, (32 : ℚ) / 39⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (15 : ℚ) / 482], (21854 : ℚ) / 87, ⟨502, 18, (34 : ℚ) / 87⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (12 : ℚ) / 697, (9 : ℚ) / 392], (110555 : ℚ) / 444, ⟨497, 18, (221 : ℚ) / 222⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 89, (4 : ℚ) / 267, (16 : ℚ) / 801], (18393 : ℚ) / 74, ⟨497, 18, (4 : ℚ) / 37⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588], (27693 : ℚ) / 112, ⟨494, 18, (29 : ℚ) / 56⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494], (19609 : ℚ) / 80, ⟨490, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552], (45283 : ℚ) / 191, ⟨474, 18, (32 : ℚ) / 191⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552], (19377 : ℚ) / 79, ⟨490, 18, (44 : ℚ) / 79⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (11 : ℚ) / 501], (7886 : ℚ) / 33, ⟨477, 18, (31 : ℚ) / 33⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 417, (11 : ℚ) / 688], (14862 : ℚ) / 61, ⟨487, 18, (17 : ℚ) / 61⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 389, (4 : ℚ) / 389, (12 : ℚ) / 875], (74219 : ℚ) / 306, ⟨485, 18, (14 : ℚ) / 153⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155], (29197 : ℚ) / 122, ⟨478, 18, (39 : ℚ) / 61⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163], (50429 : ℚ) / 220, ⟨458, 18, (49 : ℚ) / 110⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163], (17503 : ℚ) / 76, ⟨460, 18, (23 : ℚ) / 38⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (3 : ℚ) / 199], (34909 : ℚ) / 150, ⟨465, 18, (34 : ℚ) / 75⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (11 : ℚ) / 1365, (15 : ℚ) / 1396], (25103 : ℚ) / 108, ⟨464, 18, (47 : ℚ) / 54⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063], (10381 : ℚ) / 45, ⟨461, 18, (17 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/4, 29/16]` (`B ≤ 265.2829`). -/
theorem cells_13_G_baseLcm_i9_ok :
            cells_13_G_baseLcm_i9.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i10 : List CellRow := [
  ⟨3, 9, 57, (59280 : ℚ) / 581, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331, (11 : ℚ) / 217, (24 : ℚ) / 355], (38733 : ℚ) / 146, ⟨530, 18, (43 : ℚ) / 73⟩⟩,
  ⟨3, 9, 63, (9360 : ℚ) / 83, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (7 : ℚ) / 211, (5 : ℚ) / 113, (20 : ℚ) / 339], (67529 : ℚ) / 256, ⟨527, 18, (73 : ℚ) / 128⟩⟩,
  ⟨3, 9, 60, (62400 : ℚ) / 581, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (11 : ℚ) / 485, (15 : ℚ) / 496, (5 : ℚ) / 124, (7 : ℚ) / 125], (20644 : ℚ) / 79, ⟨522, 18, (50 : ℚ) / 79⟩⟩,
  ⟨3, 9, 63, (9360 : ℚ) / 83, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (1590121 : ℚ) / 13816089, (110889 : ℚ) / 648025], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987, (11 : ℚ) / 298, (7 : ℚ) / 125], (14648 : ℚ) / 57, ⟨513, 18, (55 : ℚ) / 57⟩⟩,
  ⟨4, 8, 55, (232375 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276], (7159 : ℚ) / 28, ⟨511, 18, (5 : ℚ) / 14⟩⟩,
  ⟨4, 8, 308, (185900 : ℚ) / 193, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (1590121 : ℚ) / 13816089], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331, (17 : ℚ) / 273], (48031 : ℚ) / 184, ⟨522, 18, (7 : ℚ) / 92⟩⟩,
  ⟨4, 8, 441, (266175 : ℚ) / 193, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (8 : ℚ) / 201, (19 : ℚ) / 358], (12187 : ℚ) / 47, ⟨518, 18, (28 : ℚ) / 47⟩⟩,
  ⟨4, 8, 516, (2180100 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 290, (14 : ℚ) / 435, (4 : ℚ) / 81], (34581 : ℚ) / 134, ⟨516, 18, (9 : ℚ) / 67⟩⟩,
  ⟨4, 8, 729, (3080025 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (10 : ℚ) / 629, (23 : ℚ) / 1085, (29 : ℚ) / 1026, (4 : ℚ) / 81], (36681 : ℚ) / 142, ⟨516, 18, (45 : ℚ) / 71⟩⟩,
  ⟨4, 8, 891, (3764475 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987, (4 : ℚ) / 81], (29321 : ℚ) / 114, ⟨514, 18, (23 : ℚ) / 57⟩⟩,
  ⟨4, 8, 1089, (4601025 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 261, (6 : ℚ) / 587, (8 : ℚ) / 587, (32 : ℚ) / 1761, (7 : ℚ) / 276, (4 : ℚ) / 81], (16604 : ℚ) / 65, ⟨510, 18, (58 : ℚ) / 65⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276, (4 : ℚ) / 81], (7310 : ℚ) / 29, ⟨504, 18, (4 : ℚ) / 29⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331], (31388 : ℚ) / 123, ⟨510, 18, (46 : ℚ) / 123⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331], (5685 : ℚ) / 22, ⟨516, 18, (9 : ℚ) / 11⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (86 : ℚ) / 1977], (15687 : ℚ) / 61, ⟨514, 18, (20 : ℚ) / 61⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 290, (14 : ℚ) / 435], (52985 : ℚ) / 206, ⟨514, 18, (43 : ℚ) / 103⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (10 : ℚ) / 629, (23 : ℚ) / 1085, (29 : ℚ) / 1026], (11249 : ℚ) / 44, ⟨511, 18, (7 : ℚ) / 22⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987], (14509 : ℚ) / 57, ⟨509, 18, (5 : ℚ) / 57⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 261, (6 : ℚ) / 587, (8 : ℚ) / 587, (32 : ℚ) / 1761, (7 : ℚ) / 276], (35573 : ℚ) / 140, ⟨508, 18, (13 : ℚ) / 70⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276], (12601 : ℚ) / 50, ⟨504, 18, (1 : ℚ) / 25⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545], (15935 : ℚ) / 64, ⟨497, 18, (31 : ℚ) / 32⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545], (8791 : ℚ) / 35, ⟨502, 18, (12 : ℚ) / 35⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 226], (23637 : ℚ) / 94, ⟨502, 18, (43 : ℚ) / 47⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (11 : ℚ) / 642, (13 : ℚ) / 569], (34897 : ℚ) / 140, ⟨498, 18, (37 : ℚ) / 70⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (11 : ℚ) / 984, (11 : ℚ) / 738, (22 : ℚ) / 1107], (26621 : ℚ) / 107, ⟨497, 18, (63 : ℚ) / 107⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 261, (6 : ℚ) / 587, (8 : ℚ) / 587, (32 : ℚ) / 1761], (27476 : ℚ) / 111, ⟨495, 18, (7 : ℚ) / 111⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545, (6 : ℚ) / 331], (26755 : ℚ) / 109, ⟨490, 18, (100 : ℚ) / 109⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887], (17324 : ℚ) / 73, ⟨474, 18, (46 : ℚ) / 73⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887], (12521 : ℚ) / 51, ⟨491, 18, (1 : ℚ) / 51⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (4 : ℚ) / 183], (20093 : ℚ) / 84, ⟨478, 18, (17 : ℚ) / 42⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 587, (9 : ℚ) / 566], (18045 : ℚ) / 74, ⟨487, 18, (26 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 912, (7 : ℚ) / 684, (7 : ℚ) / 513], (7769 : ℚ) / 32, ⟨485, 18, (9 : ℚ) / 16⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545], (45051 : ℚ) / 188, ⟨479, 18, (25 : ℚ) / 94⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671], (12389 : ℚ) / 54, ⟨458, 18, (23 : ℚ) / 27⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671], (18671 : ℚ) / 81, ⟨461, 18, (1 : ℚ) / 81⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 267], (22825 : ℚ) / 98, ⟨465, 18, (40 : ℚ) / 49⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 873, (15 : ℚ) / 1403], (9073 : ℚ) / 39, ⟨465, 18, (11 : ℚ) / 39⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549], (8315 : ℚ) / 36, ⟨461, 18, (17 : ℚ) / 18⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[29/16, 15/8]` (`B ≤ 265.2945`). -/
theorem cells_13_G_baseLcm_i10_ok :
            cells_13_G_baseLcm_i10.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i11 : List CellRow := [
  ⟨3, 9, 57, (481650 : ℚ) / 4987, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113, (15 : ℚ) / 299, (20 : ℚ) / 299], (14064 : ℚ) / 53, ⟨530, 18, (38 : ℚ) / 53⟩⟩,
  ⟨3, 9, 63, (532350 : ℚ) / 4987, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (29 : ℚ) / 885, (17 : ℚ) / 389, (25 : ℚ) / 429], (30073 : ℚ) / 114, ⟨527, 18, (34 : ℚ) / 57⟩⟩,
  ⟨3, 9, 60, (507000 : ℚ) / 4987, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (7 : ℚ) / 312, (7 : ℚ) / 234, (14 : ℚ) / 351, (10 : ℚ) / 181], (12805 : ℚ) / 49, ⟨522, 18, (32 : ℚ) / 49⟩⟩,
  ⟨3, 9, 63, (532350 : ℚ) / 4987, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (1585081 : ℚ) / 13920361, (9025 : ℚ) / 53361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (7 : ℚ) / 192, (10 : ℚ) / 181], (16187 : ℚ) / 63, ⟨513, 18, (55 : ℚ) / 63⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 22449, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (34267 : ℚ) / 134, ⟨511, 18, (30 : ℚ) / 67⟩⟩,
  ⟨4, 8, 308, (2974400 : ℚ) / 3207, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1585081 : ℚ) / 13920361], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113, (11 : ℚ) / 178], (55881 : ℚ) / 214, ⟨522, 18, (27 : ℚ) / 107⟩⟩,
  ⟨4, 8, 441, (1419600 : ℚ) / 1069, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (21 : ℚ) / 526, (9 : ℚ) / 169], (9329 : ℚ) / 36, ⟨518, 18, (5 : ℚ) / 18⟩⟩,
  ⟨4, 8, 516, (11627200 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (7 : ℚ) / 293, (13 : ℚ) / 408, (16 : ℚ) / 319], (28887 : ℚ) / 112, ⟨515, 18, (47 : ℚ) / 56⟩⟩,
  ⟨4, 8, 729, (16426800 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250, (16 : ℚ) / 319], (31501 : ℚ) / 122, ⟨516, 18, (25 : ℚ) / 61⟩⟩,
  ⟨4, 8, 891, (20077200 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589, (16 : ℚ) / 319], (93547 : ℚ) / 364, ⟨513, 18, (181 : ℚ) / 182⟩⟩,
  ⟨4, 8, 1089, (24538800 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 927, (16 : ℚ) / 1589, (31 : ℚ) / 2309, (51 : ℚ) / 2849, (17 : ℚ) / 671, (16 : ℚ) / 319], (38303 : ℚ) / 150, ⟨510, 18, (53 : ℚ) / 75⟩⟩,
  ⟨4, 8, 1053, (23727600 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (16 : ℚ) / 319], (15368 : ℚ) / 61, ⟨503, 18, (53 : ℚ) / 61⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113], (26569 : ℚ) / 104, ⟨510, 18, (49 : ℚ) / 52⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113], (22765 : ℚ) / 88, ⟨517, 18, (17 : ℚ) / 44⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (17 : ℚ) / 395], (17758 : ℚ) / 69, ⟨514, 18, (50 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (7 : ℚ) / 293, (13 : ℚ) / 408], (19563 : ℚ) / 76, ⟨514, 18, (31 : ℚ) / 38⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (16889 : ℚ) / 66, ⟨511, 18, (26 : ℚ) / 33⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589], (30053 : ℚ) / 118, ⟨509, 18, (22 : ℚ) / 59⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 927, (16 : ℚ) / 1589, (31 : ℚ) / 2309, (51 : ℚ) / 2849, (17 : ℚ) / 671], (31539 : ℚ) / 124, ⟨508, 18, (43 : ℚ) / 62⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (35817 : ℚ) / 142, ⟨504, 18, (33 : ℚ) / 71⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393], (13203 : ℚ) / 53, ⟨498, 18, (12 : ℚ) / 53⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393], (109567 : ℚ) / 436, ⟨502, 18, (131 : ℚ) / 218⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (8 : ℚ) / 263], (51335 : ℚ) / 204, ⟨503, 18, (29 : ℚ) / 102⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (5 : ℚ) / 296, (5 : ℚ) / 222], (499 : ℚ) / 2, ⟨498, 18, (1 : ℚ)⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (13 : ℚ) / 1182, (21 : ℚ) / 1432, (7 : ℚ) / 358], (8465 : ℚ) / 34, ⟨497, 18, (16 : ℚ) / 17⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 927, (16 : ℚ) / 1589, (31 : ℚ) / 2309, (51 : ℚ) / 2849], (34689 : ℚ) / 140, ⟨495, 18, (39 : ℚ) / 70⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113], (29971 : ℚ) / 122, ⟨491, 18, (20 : ℚ) / 61⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667], (21127 : ℚ) / 89, ⟨474, 18, (68 : ℚ) / 89⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667], (6385 : ℚ) / 26, ⟨491, 18, (2 : ℚ) / 13⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (20 : ℚ) / 921], (18665 : ℚ) / 78, ⟨478, 18, (23 : ℚ) / 39⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (6 : ℚ) / 509, (8 : ℚ) / 509], (40481 : ℚ) / 166, ⟨487, 18, (60 : ℚ) / 83⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 658, (10 : ℚ) / 987, (40 : ℚ) / 2961], (28169 : ℚ) / 116, ⟨485, 18, (39 : ℚ) / 58⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393], (14381 : ℚ) / 60, ⟨479, 18, (11 : ℚ) / 30⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691], (4819 : ℚ) / 21, ⟨458, 18, (20 : ℚ) / 21⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691], (36889 : ℚ) / 160, ⟨461, 18, (9 : ℚ) / 80⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (8 : ℚ) / 541], (33065 : ℚ) / 142, ⟨465, 18, (50 : ℚ) / 71⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 126, (2 : ℚ) / 189], (16517 : ℚ) / 71, ⟨465, 18, (19 : ℚ) / 71⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442], (11779 : ℚ) / 51, ⟨461, 18, (47 : ℚ) / 51⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 2/1]` (`B ≤ 265.3585`). -/
theorem cells_13_G_baseLcm_i11_ok :
            cells_13_G_baseLcm_i11.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i12 : List CellRow := [
  ⟨3, 9, 57, (1926600 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (24649 : ℚ) / 219961, (6889 : ℚ) / 41209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398, (7 : ℚ) / 141, (28 : ℚ) / 423], (30511 : ℚ) / 115, ⟨530, 18, (72 : ℚ) / 115⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (1394761 : ℚ) / 18292729, (24649 : ℚ) / 219961, (6889 : ℚ) / 41209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (11 : ℚ) / 339, (9 : ℚ) / 208, (3 : ℚ) / 52], (40093 : ℚ) / 152, ⟨527, 18, (41 : ℚ) / 76⟩⟩,
  ⟨3, 9, 60, (2028000 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (24649 : ℚ) / 219961, (6889 : ℚ) / 41209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (7 : ℚ) / 317, (21 : ℚ) / 713, (28 : ℚ) / 713, (13 : ℚ) / 236], (22995 : ℚ) / 88, ⟨522, 18, (27 : ℚ) / 44⟩⟩,
  ⟨3, 9, 63, (2129400 : ℚ) / 22193, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (24649 : ℚ) / 219961, (6889 : ℚ) / 41209], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 467, (20 : ℚ) / 1401, (15 : ℚ) / 788, (5 : ℚ) / 197, (13 : ℚ) / 363, (13 : ℚ) / 236], (6677 : ℚ) / 26, ⟨513, 18, (8 : ℚ) / 13⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 24129, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398, (7 : ℚ) / 281], (43499 : ℚ) / 170, ⟨511, 18, (64 : ℚ) / 85⟩⟩,
  ⟨4, 8, 308, (2974400 : ℚ) / 3447, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (24649 : ℚ) / 219961], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398, (15 : ℚ) / 247], (10190 : ℚ) / 39, ⟨522, 18, (22 : ℚ) / 39⟩⟩,
  ⟨4, 8, 441, (473200 : ℚ) / 383, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (8 : ℚ) / 199, (26 : ℚ) / 485], (4922 : ℚ) / 19, ⟨518, 18, (2 : ℚ) / 19⟩⟩,
  ⟨4, 8, 516, (11627200 : ℚ) / 8043, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (7 : ℚ) / 297, (11 : ℚ) / 350, (2 : ℚ) / 39], (69099 : ℚ) / 268, ⟨515, 18, (89 : ℚ) / 134⟩⟩,
  ⟨4, 8, 729, (5475600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (11 : ℚ) / 709, (44 : ℚ) / 2127, (47 : ℚ) / 1704, (2 : ℚ) / 39], (23227 : ℚ) / 90, ⟨516, 18, (7 : ℚ) / 45⟩⟩,
  ⟨4, 8, 891, (6692400 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 467, (20 : ℚ) / 1401, (15 : ℚ) / 788, (5 : ℚ) / 197, (2 : ℚ) / 39], (35697 : ℚ) / 139, ⟨513, 18, (87 : ℚ) / 139⟩⟩,
  ⟨4, 8, 1089, (8179600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 941, (11 : ℚ) / 1109, (31 : ℚ) / 2344, (31 : ℚ) / 1758, (7 : ℚ) / 281, (2 : ℚ) / 39], (20164 : ℚ) / 79, ⟨510, 18, (38 : ℚ) / 79⟩⟩,
  ⟨4, 8, 1053, (7909200 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881, (7 : ℚ) / 398, (7 : ℚ) / 281, (2 : ℚ) / 39], (16377 : ℚ) / 65, ⟨503, 18, (59 : ℚ) / 65⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398], (15103 : ℚ) / 59, ⟨511, 18, (57 : ℚ) / 59⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398], (31623 : ℚ) / 122, ⟨518, 18, (25 : ℚ) / 61⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (15 : ℚ) / 353], (27597 : ℚ) / 107, ⟨515, 18, (89 : ℚ) / 107⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (7 : ℚ) / 297, (11 : ℚ) / 350], (27341 : ℚ) / 106, ⟨515, 18, (46 : ℚ) / 53⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (11 : ℚ) / 709, (44 : ℚ) / 2127, (47 : ℚ) / 1704], (23587 : ℚ) / 92, ⟨512, 18, (35 : ℚ) / 46⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 467, (20 : ℚ) / 1401, (15 : ℚ) / 788, (5 : ℚ) / 197], (6633 : ℚ) / 26, ⟨510, 18, (3 : ℚ) / 13⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 941, (11 : ℚ) / 1109, (31 : ℚ) / 2344, (31 : ℚ) / 1758, (7 : ℚ) / 281], (15036 : ℚ) / 59, ⟨509, 18, (41 : ℚ) / 59⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881, (7 : ℚ) / 398, (7 : ℚ) / 281], (31861 : ℚ) / 126, ⟨505, 18, (46 : ℚ) / 63⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881], (25208 : ℚ) / 101, ⟨499, 18, (17 : ℚ) / 101⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881], (29709 : ℚ) / 118, ⟨503, 18, (32 : ℚ) / 59⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (4 : ℚ) / 133], (7814 : ℚ) / 31, ⟨504, 18, (4 : ℚ) / 31⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (16 : ℚ) / 961, (22 : ℚ) / 991], (4248 : ℚ) / 17, ⟨499, 18, (13 : ℚ) / 17⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 647, (16 : ℚ) / 1109, (54 : ℚ) / 2807], (31909 : ℚ) / 128, ⟨498, 18, (37 : ℚ) / 64⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 941, (11 : ℚ) / 1109, (31 : ℚ) / 2344, (31 : ℚ) / 1758], (30773 : ℚ) / 124, ⟨496, 18, (21 : ℚ) / 62⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881, (7 : ℚ) / 398], (26342 : ℚ) / 107, ⟨492, 18, (40 : ℚ) / 107⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683], (6181 : ℚ) / 26, ⟨475, 18, (6 : ℚ) / 13⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683], (23117 : ℚ) / 94, ⟨491, 18, (40 : ℚ) / 47⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (1 : ℚ) / 47], (10783 : ℚ) / 45, ⟨479, 18, (11 : ℚ) / 45⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 347, (16 : ℚ) / 1041], (27345 : ℚ) / 112, ⟨488, 18, (17 : ℚ) / 56⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 537, (16 : ℚ) / 1611, (33 : ℚ) / 2492], (21647 : ℚ) / 89, ⟨486, 18, (40 : ℚ) / 89⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881], (53797 : ℚ) / 224, ⟨480, 18, (37 : ℚ) / 112⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178], (18833 : ℚ) / 82, ⟨459, 18, (14 : ℚ) / 41⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178], (136143 : ℚ) / 590, ⟨461, 18, (148 : ℚ) / 295⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 486], (10020 : ℚ) / 43, ⟨466, 18, (2 : ℚ) / 43⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 386, (2 : ℚ) / 193], (19797 : ℚ) / 85, ⟨465, 18, (69 : ℚ) / 85⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113], (12260 : ℚ) / 53, ⟨462, 18, (34 : ℚ) / 53⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[2/1, 35/16]` (`B ≤ 265.313`). -/
theorem cells_13_G_baseLcm_i12_ok :
            cells_13_G_baseLcm_i12.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i13 : List CellRow := [
  ⟨3, 9, 57, (3853200 : ℚ) / 51707, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (97969 : ℚ) / 893025, (109561 : ℚ) / 670761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583, (13 : ℚ) / 268, (13 : ℚ) / 201], (143811 : ℚ) / 542, ⟨530, 18, (181 : ℚ) / 271⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 51707, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (9 : ℚ) / 121, (97969 : ℚ) / 893025, (109561 : ℚ) / 670761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (11 : ℚ) / 347, (26 : ℚ) / 615, (50 : ℚ) / 887], (17937 : ℚ) / 68, ⟨527, 18, (19 : ℚ) / 34⟩⟩,
  ⟨3, 9, 60, (4056000 : ℚ) / 51707, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (97969 : ℚ) / 893025, (109561 : ℚ) / 670761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (4 : ℚ) / 185, (16 : ℚ) / 555, (64 : ℚ) / 1665, (17 : ℚ) / 317], (33447 : ℚ) / 128, ⟨522, 18, (39 : ℚ) / 64⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 51707, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (97969 : ℚ) / 893025, (109561 : ℚ) / 670761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54, (2 : ℚ) / 81, (16 : ℚ) / 453, (17 : ℚ) / 317], (18746 : ℚ) / 73, ⟨513, 18, (43 : ℚ) / 73⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583, (4 : ℚ) / 165], (11781 : ℚ) / 46, ⟨512, 18, (5 : ℚ) / 23⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (97969 : ℚ) / 893025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583, (19 : ℚ) / 319], (28761 : ℚ) / 110, ⟨522, 18, (51 : ℚ) / 55⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (19 : ℚ) / 469, (39 : ℚ) / 722], (35203 : ℚ) / 136, ⟨517, 18, (47 : ℚ) / 68⟩⟩,
  ⟨4, 8, 516, (34881600 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (11 : ℚ) / 479, (17 : ℚ) / 555, (16 : ℚ) / 301], (34529 : ℚ) / 134, ⟨515, 18, (24 : ℚ) / 67⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (7 : ℚ) / 464, (7 : ℚ) / 348, (7 : ℚ) / 261, (16 : ℚ) / 301], (24755 : ℚ) / 96, ⟨515, 18, (35 : ℚ) / 48⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54, (2 : ℚ) / 81, (16 : ℚ) / 301], (14885 : ℚ) / 58, ⟨513, 18, (8 : ℚ) / 29⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 827, (8 : ℚ) / 827, (17 : ℚ) / 1318, (34 : ℚ) / 1977, (4 : ℚ) / 165, (16 : ℚ) / 301], (7145 : ℚ) / 28, ⟨510, 18, (5 : ℚ) / 14⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393, (10 : ℚ) / 583, (4 : ℚ) / 165, (16 : ℚ) / 301], (26209 : ℚ) / 104, ⟨504, 18, (1 : ℚ) / 52⟩⟩,
  ⟨5, 7, 1345, (45461000 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583], (17161 : ℚ) / 67, ⟨512, 18, (18 : ℚ) / 67⟩⟩,
  ⟨5, 7, 2208, (24876800 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583], (41497 : ℚ) / 160, ⟨518, 18, (57 : ℚ) / 80⟩⟩,
  ⟨5, 7, 4375, (147875000 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (19 : ℚ) / 459], (17291 : ℚ) / 67, ⟨516, 18, (10 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6125, (207025000 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (11 : ℚ) / 479, (17 : ℚ) / 555], (25811 : ℚ) / 100, ⟨516, 18, (11 : ℚ) / 50⟩⟩,
  ⟨5, 7, 6561, (73920600 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (7 : ℚ) / 464, (7 : ℚ) / 348, (7 : ℚ) / 261], (69767 : ℚ) / 272, ⟨512, 18, (135 : ℚ) / 136⟩⟩,
  ⟨5, 7, 8019, (90347400 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54, (2 : ℚ) / 81], (16082 : ℚ) / 63, ⟨510, 18, (34 : ℚ) / 63⟩⟩,
  ⟨5, 7, 11979, (134963400 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 827, (8 : ℚ) / 827, (17 : ℚ) / 1318, (34 : ℚ) / 1977, (4 : ℚ) / 165], (24491 : ℚ) / 96, ⟨510, 18, (11 : ℚ) / 48⟩⟩,
  ⟨5, 7, 14157, (159502200 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393, (10 : ℚ) / 583, (4 : ℚ) / 165], (1013 : ℚ) / 4, ⟨506, 18, (1 : ℚ) / 2⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393], (39521 : ℚ) / 158, ⟨500, 18, (21 : ℚ) / 79⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393], (6308 : ℚ) / 25, ⟨504, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (13 : ℚ) / 443], (170269 : ℚ) / 674, ⟨505, 18, (84 : ℚ) / 337⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (4 : ℚ) / 247, (16 : ℚ) / 741], (14772 : ℚ) / 59, ⟨500, 18, (44 : ℚ) / 59⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 95, (4 : ℚ) / 285, (7 : ℚ) / 374], (41471 : ℚ) / 166, ⟨499, 18, (54 : ℚ) / 83⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 827, (8 : ℚ) / 827, (17 : ℚ) / 1318, (34 : ℚ) / 1977], (12441 : ℚ) / 50, ⟨497, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393, (10 : ℚ) / 583], (11113 : ℚ) / 45, ⟨493, 18, (41 : ℚ) / 45⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356], (14526 : ℚ) / 61, ⟨476, 18, (16 : ℚ) / 61⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356], (11331 : ℚ) / 46, ⟨492, 18, (15 : ℚ) / 23⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (15 : ℚ) / 727], (35033 : ℚ) / 146, ⟨479, 18, (66 : ℚ) / 73⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 625, (18 : ℚ) / 1205], (20051 : ℚ) / 82, ⟨489, 18, (2 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 413, (4 : ℚ) / 413, (7 : ℚ) / 542], (1706 : ℚ) / 7, ⟨487, 18, (3 : ℚ) / 7⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393], (11557 : ℚ) / 48, ⟨481, 18, (13 : ℚ) / 24⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (47339 : ℚ) / 206, ⟨459, 18, (62 : ℚ) / 103⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (9697 : ℚ) / 42, ⟨461, 18, (16 : ℚ) / 21⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 287], (8863 : ℚ) / 38, ⟨466, 18, (9 : ℚ) / 19⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 1057, (11 : ℚ) / 1090], (80938 : ℚ) / 347, ⟨466, 18, (174 : ℚ) / 347⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347], (2086 : ℚ) / 9, ⟨463, 18, (5 : ℚ) / 9⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[35/16, 5/2]` (`B ≤ 265.3339`). -/
theorem cells_13_G_baseLcm_i13_ok :
            cells_13_G_baseLcm_i13.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i14 : List CellRow := [
  ⟨3, 9, 57, (40560 : ℚ) / 691, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302, (11 : ℚ) / 233, (26 : ℚ) / 413], (62069 : ℚ) / 234, ⟨530, 18, (59 : ℚ) / 117⟩⟩,
  ⟨3, 9, 63, (851760 : ℚ) / 13129, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (9 : ℚ) / 292, (3 : ℚ) / 73, (4 : ℚ) / 73], (220953 : ℚ) / 838, ⟨527, 18, (140 : ℚ) / 419⟩⟩,
  ⟨3, 9, 60, (811200 : ℚ) / 13129, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (11 : ℚ) / 525, (29 : ℚ) / 1038, (58 : ℚ) / 1557, (12 : ℚ) / 229], (23246 : ℚ) / 89, ⟨522, 18, (34 : ℚ) / 89⟩⟩,
  ⟨3, 9, 63, (851760 : ℚ) / 13129, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (7921 : ℚ) / 74529, (1739761 : ℚ) / 10962721], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251, (11 : ℚ) / 323, (12 : ℚ) / 229], (17963 : ℚ) / 70, ⟨513, 18, (8 : ℚ) / 35⟩⟩,
  ⟨4, 8, 55, (3718000 : ℚ) / 32871, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380], (31235 : ℚ) / 122, ⟨512, 18, (3 : ℚ) / 61⟩⟩,
  ⟨4, 8, 308, (20820800 : ℚ) / 32871, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (7921 : ℚ) / 74529], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302, (16 : ℚ) / 277], (43397 : ℚ) / 166, ⟨522, 18, (71 : ℚ) / 83⟩⟩,
  ⟨4, 8, 441, (9937200 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (13 : ℚ) / 323, (13 : ℚ) / 235], (14463 : ℚ) / 56, ⟨516, 18, (15 : ℚ) / 28⟩⟩,
  ⟨4, 8, 516, (11627200 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (11 : ℚ) / 493, (18 : ℚ) / 605, (13 : ℚ) / 235], (28283 : ℚ) / 110, ⟨514, 18, (13 : ℚ) / 55⟩⟩,
  ⟨4, 8, 729, (16426800 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (8 : ℚ) / 549, (13 : ℚ) / 669, (32 : ℚ) / 1235, (13 : ℚ) / 235], (22885 : ℚ) / 89, ⟨514, 18, (24 : ℚ) / 89⟩⟩,
  ⟨4, 8, 891, (20077200 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251, (13 : ℚ) / 235], (27137 : ℚ) / 106, ⟨512, 18, (1 : ℚ) / 53⟩⟩,
  ⟨4, 8, 1089, (24538800 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 571, (16 : ℚ) / 1713, (17 : ℚ) / 1365, (32 : ℚ) / 1927, (9 : ℚ) / 380, (13 : ℚ) / 235], (3312 : ℚ) / 13, ⟨509, 18, (7 : ℚ) / 13⟩⟩,
  ⟨4, 8, 1053, (23727600 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380, (13 : ℚ) / 235], (71011 : ℚ) / 282, ⟨503, 18, (88 : ℚ) / 141⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302], (26415 : ℚ) / 103, ⟨512, 18, (94 : ℚ) / 103⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302], (29863 : ℚ) / 115, ⟨519, 18, (41 : ℚ) / 115⟩⟩,
  ⟨5, 7, 4375, (8450000 : ℚ) / 509, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (13 : ℚ) / 323], (37719 : ℚ) / 146, ⟨516, 18, (51 : ℚ) / 73⟩⟩,
  ⟨5, 7, 6125, (11830000 : ℚ) / 509, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (11 : ℚ) / 493, (18 : ℚ) / 605], (34621 : ℚ) / 134, ⟨516, 18, (49 : ℚ) / 67⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (8 : ℚ) / 549, (13 : ℚ) / 669, (32 : ℚ) / 1235], (142147 : ℚ) / 554, ⟨513, 18, (46 : ℚ) / 277⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251], (36275 : ℚ) / 142, ⟨510, 18, (65 : ℚ) / 71⟩⟩,
  ⟨5, 7, 11979, (161956080 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 571, (16 : ℚ) / 1713, (17 : ℚ) / 1365, (32 : ℚ) / 1927, (9 : ℚ) / 380], (34751 : ℚ) / 136, ⟨511, 18, (3 : ℚ) / 68⟩⟩,
  ⟨5, 7, 14157, (191402640 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380], (33003 : ℚ) / 130, ⟨507, 18, (48 : ℚ) / 65⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254], (12049 : ℚ) / 48, ⟨502, 18, (1 : ℚ) / 24⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254], (19497 : ℚ) / 77, ⟨506, 18, (32 : ℚ) / 77⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (4 : ℚ) / 141], (6338 : ℚ) / 25, ⟨507, 18, (1 : ℚ) / 25⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (7 : ℚ) / 451, (13 : ℚ) / 628], (9543 : ℚ) / 38, ⟨502, 18, (5 : ℚ) / 19⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111], (45127 : ℚ) / 180, ⟨501, 18, (37 : ℚ) / 90⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 571, (16 : ℚ) / 1713, (17 : ℚ) / 1365, (32 : ℚ) / 1927], (9745 : ℚ) / 39, ⟨499, 18, (29 : ℚ) / 39⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302], (18120 : ℚ) / 73, ⟨496, 18, (32 : ℚ) / 73⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255], (7403 : ℚ) / 31, ⟨477, 18, (19 : ℚ) / 31⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255], (190191 : ℚ) / 770, ⟨494, 18, (1 : ℚ) / 385⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (8 : ℚ) / 407], (29819 : ℚ) / 124, ⟨480, 18, (59 : ℚ) / 62⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (12 : ℚ) / 1115, (16 : ℚ) / 1115], (30403 : ℚ) / 124, ⟨490, 18, (23 : ℚ) / 62⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 998, (10 : ℚ) / 1069, (23 : ℚ) / 1844], (10515 : ℚ) / 43, ⟨489, 18, (3 : ℚ) / 43⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254], (21037 : ℚ) / 87, ⟨483, 18, (53 : ℚ) / 87⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (24381 : ℚ) / 106, ⟨460, 18, (1 : ℚ) / 53⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (12941 : ℚ) / 56, ⟨462, 18, (5 : ℚ) / 28⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 376], (9581 : ℚ) / 41, ⟨467, 18, (15 : ℚ) / 41⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (12 : ℚ) / 1645, (5 : ℚ) / 514], (34145 : ℚ) / 146, ⟨467, 18, (54 : ℚ) / 73⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358], (35355 : ℚ) / 152, ⟨465, 18, (15 : ℚ) / 76⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/2, 49/16]` (`B ≤ 265.2521`). -/
theorem cells_13_G_baseLcm_i14_ok :
            cells_13_G_baseLcm_i14.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def cells_13_G_baseLcm_i15 : List CellRow := [
  ⟨3, 9, 57, (963300 : ℚ) / 24293, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (11 : ℚ) / 255, (13 : ℚ) / 226], (24664 : ℚ) / 93, ⟨530, 18, (38 : ℚ) / 93⟩⟩,
  ⟨3, 9, 63, (1064700 : ℚ) / 24293, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (13 : ℚ) / 462, (17 : ℚ) / 453, (58 : ℚ) / 1159], (1318 : ℚ) / 5, ⟨527, 18, (1 : ℚ) / 5⟩⟩,
  ⟨3, 9, 60, (1014000 : ℚ) / 24293, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 368, (7 : ℚ) / 276, (7 : ℚ) / 207, (7 : ℚ) / 145], (10708 : ℚ) / 41, ⟨522, 18, (14 : ℚ) / 41⟩⟩,
  ⟨3, 9, 63, (1064700 : ℚ) / 24293, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (1515361 : ℚ) / 15421329, (1703025 : ℚ) / 11621281], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 353, (7 : ℚ) / 145], (48379 : ℚ) / 188, ⟨514, 18, (63 : ℚ) / 94⟩⟩,
  ⟨4, 8, 55, (286000 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (7 : ℚ) / 330], (25041 : ℚ) / 98, ⟨511, 18, (2 : ℚ) / 49⟩⟩,
  ⟨4, 8, 308, (1601600 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (1515361 : ℚ) / 15421329], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465, (11 : ℚ) / 210], (28171 : ℚ) / 108, ⟨521, 18, (37 : ℚ) / 54⟩⟩,
  ⟨4, 8, 441, (2293200 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193, (11 : ℚ) / 182], (34375 : ℚ) / 134, ⟨513, 18, (4 : ℚ) / 67⟩⟩,
  ⟨4, 8, 516, (2683200 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186, (11 : ℚ) / 182], (21200 : ℚ) / 83, ⟨510, 18, (70 : ℚ) / 83⟩⟩,
  ⟨4, 8, 729, (3790800 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211, (11 : ℚ) / 182], (35811 : ℚ) / 140, ⟨511, 18, (41 : ℚ) / 70⟩⟩,
  ⟨4, 8, 891, (4633200 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590, (11 : ℚ) / 182], (17343 : ℚ) / 68, ⟨510, 18, (3 : ℚ) / 34⟩⟩,
  ⟨4, 8, 1089, (5662800 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330, (11 : ℚ) / 182], (24126 : ℚ) / 95, ⟨507, 18, (87 : ℚ) / 95⟩⟩,
  ⟨4, 8, 1053, (5475600 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 182], (18312 : ℚ) / 73, ⟨501, 18, (51 : ℚ) / 73⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (1023 : ℚ) / 4, ⟨511, 18, (1 : ℚ) / 2⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (46097 : ℚ) / 178, ⟨517, 18, (84 : ℚ) / 89⟩⟩,
  ⟨5, 7, 4375, (59150000 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193], (42263 : ℚ) / 164, ⟨515, 18, (33 : ℚ) / 82⟩⟩,
  ⟨5, 7, 6125, (82810000 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186], (13919 : ℚ) / 54, ⟨515, 18, (14 : ℚ) / 27⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (37937 : ℚ) / 148, ⟨512, 18, (49 : ℚ) / 74⟩⟩,
  ⟨5, 7, 8019, (9856080 : ℚ) / 443, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590], (43449 : ℚ) / 170, ⟨511, 18, (14 : ℚ) / 85⟩⟩,
  ⟨5, 7, 11979, (14723280 : ℚ) / 443, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330], (75717 : ℚ) / 296, ⟨511, 18, (89 : ℚ) / 148⟩⟩,
  ⟨5, 7, 14157, (17400240 : ℚ) / 443, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (67055 : ℚ) / 264, ⟨507, 18, (131 : ℚ) / 132⟩⟩,
  ⟨6, 6, 21875, (295750000 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (34147 : ℚ) / 136, ⟨502, 18, (11 : ℚ) / 68⟩⟩,
  ⟨6, 6, 30625, (414050000 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (14183 : ℚ) / 56, ⟨506, 18, (15 : ℚ) / 28⟩⟩,
  ⟨6, 6, 77175, (1043406000 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 426], (52747 : ℚ) / 208, ⟨507, 18, (19 : ℚ) / 104⟩⟩,
  ⟨6, 6, 77175, (1043406000 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 139, (8 : ℚ) / 417], (38229 : ℚ) / 152, ⟨503, 18, (1 : ℚ) / 76⟩⟩,
  ⟨6, 6, 101871, (1377295920 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (49771 : ℚ) / 198, ⟨502, 18, (73 : ℚ) / 99⟩⟩,
  ⟨6, 6, 131769, (1781516880 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023], (40131 : ℚ) / 160, ⟨501, 18, (51 : ℚ) / 80⟩⟩,
  ⟨6, 6, 155727, (2105429040 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (17182 : ℚ) / 69, ⟨498, 18, (2 : ℚ) / 69⟩⟩,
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

        /-- Kernel `checkCellFinal` check for interval `[49/16, 13/2]` (`B ≤ 265.2043`). -/
theorem cells_13_G_baseLcm_i15_ok :
            cells_13_G_baseLcm_i15.all (checkCellRow 13 B_scen_13_G_baseLcm) = true := by
          decide +kernel

def tables_13_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 4, cells_13_G_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 4, (21 : ℚ) / 16, cells_13_G_baseLcm_i1⟩,
  ⟨(21 : ℚ) / 16, (11 : ℚ) / 8, cells_13_G_baseLcm_i2⟩,
  ⟨(11 : ℚ) / 8, (23 : ℚ) / 16, cells_13_G_baseLcm_i3⟩,
  ⟨(23 : ℚ) / 16, (3 : ℚ) / 2, cells_13_G_baseLcm_i4⟩,
  ⟨(3 : ℚ) / 2, (25 : ℚ) / 16, cells_13_G_baseLcm_i5⟩,
  ⟨(25 : ℚ) / 16, (13 : ℚ) / 8, cells_13_G_baseLcm_i6⟩,
  ⟨(13 : ℚ) / 8, (27 : ℚ) / 16, cells_13_G_baseLcm_i7⟩,
  ⟨(27 : ℚ) / 16, (7 : ℚ) / 4, cells_13_G_baseLcm_i8⟩,
  ⟨(7 : ℚ) / 4, (29 : ℚ) / 16, cells_13_G_baseLcm_i9⟩,
  ⟨(29 : ℚ) / 16, (15 : ℚ) / 8, cells_13_G_baseLcm_i10⟩,
  ⟨(15 : ℚ) / 8, (2 : ℚ), cells_13_G_baseLcm_i11⟩,
  ⟨(2 : ℚ), (35 : ℚ) / 16, cells_13_G_baseLcm_i12⟩,
  ⟨(35 : ℚ) / 16, (5 : ℚ) / 2, cells_13_G_baseLcm_i13⟩,
  ⟨(5 : ℚ) / 2, (49 : ℚ) / 16, cells_13_G_baseLcm_i14⟩,
  ⟨(49 : ℚ) / 16, (13 : ℚ) / 2, cells_13_G_baseLcm_i15⟩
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
    (`D = 360360`, `B_scen = 265.371`, `B_target = 265.3835`,
    `54` primes in `[17..281]`). -/
    theorem lonelyRunnerPosInt_W_13_G_baseLcm_p_gt_14 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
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
        266 1 61 100 modulus_13_G_baseLcm_p_gt_14 primes_13_G_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `G/baseLcm/B191`
    (`D = 360360`, `B_scen = 265.371`, `B_target = 265.3835`,
    `45` primes in `[191..449]`). -/
    theorem lonelyRunnerPosInt_W_13_G_baseLcm_B191 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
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
        266 1 61 100 modulus_13_G_baseLcm_B191 primes_13_G_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_G_baseLcm

/-! ### `n = 14` (`k = 15`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 314.3556`, `B_target = 314.3662`, `9` intervals) -/

section Track_14_G_baseLcm

def B_scen_14_G_baseLcm : ℚ := (14146 : ℚ) / 45
def B_target_14_G_baseLcm : ℚ := (1571831 : ℚ) / 5000
theorem B_scen_le_target_14_G_baseLcm : B_scen_14_G_baseLcm ≤ B_target_14_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_15` (`62` primes, `[17..347]`). -/
def primes_14_G_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347
]
def NQ_14_G_baseLcm_p_gt_15 : ℕ := 94888317598340618612219748127041728839791006113830848158616322832705870648069068152836306024563030902619664972374342485065552390917
def modulus_14_G_baseLcm_p_gt_15 : ℕ := 34193954129738025323099508435060757404707086963180084442438978095993887546738169399556091239011533816068022469444818057918222459590850120

theorem primes_14_G_baseLcm_p_gt_15_prod_eq : (primes_14_G_baseLcm_p_gt_15.prod : ℕ) = NQ_14_G_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_G_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 315 16 396 10000 modulus_14_G_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_p_gt_15 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 315 16 396 10000 modulus_14_G_baseLcm_p_gt_15
    primes_14_G_baseLcm_p_gt_15_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B211` (`52` primes, `[211..521]`). -/
def primes_14_G_baseLcm_B211 : List ℕ := [
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521
]
def NQ_14_G_baseLcm_B211 : ℕ := 2135058050789862868232964656559710763536608584751825787295200490042224567854037603049010765018187342558504745827822056090521312664123
def modulus_14_G_baseLcm_B211 : ℕ := 769389519182634983196431143637857370748052269601167940709698448591616045271880990634741519281953990764382770206513956132780260231643364280

theorem primes_14_G_baseLcm_B211_prod_eq : (primes_14_G_baseLcm_B211.prod : ℕ) = NQ_14_G_baseLcm_B211 := by decide +kernel

theorem primes_14_G_baseLcm_B211_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 315 1 63 100 modulus_14_G_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_B211 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 315 1 63 100 modulus_14_G_baseLcm_B211
    primes_14_G_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_G_baseLcm_i0 : List CellRow := [
  ⟨4, 9, 99, (70560 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (487204 : ℚ) / 3861225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779, (14 : ℚ) / 215], (27255 : ℚ) / 88, ⟨619, 18, (19 : ℚ) / 44⟩⟩,
  ⟨4, 9, 315, (2469600 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788, (11 : ℚ) / 277, (35 : ℚ) / 661], (15765297 : ℚ) / 50176, ⟨628, 20, (10033 : ℚ) / 25088⟩⟩,
  ⟨4, 9, 366, (2869440 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (18 : ℚ) / 701, (24 : ℚ) / 701, (12 : ℚ) / 257], (15958 : ℚ) / 51, ⟨625, 18, (41 : ℚ) / 51⟩⟩,
  ⟨4, 9, 405, (3175200 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (7 : ℚ) / 411, (28 : ℚ) / 1233, (38 : ℚ) / 1255, (12 : ℚ) / 257], (35220 : ℚ) / 113, ⟨623, 18, (41 : ℚ) / 113⟩⟩,
  ⟨4, 9, 456, (3575040 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 587, (28 : ℚ) / 1761, (59 : ℚ) / 2783, (61 : ℚ) / 2158, (12 : ℚ) / 257], (36637 : ℚ) / 118, ⟨620, 18, (57 : ℚ) / 59⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941, (7 : ℚ) / 260, (12 : ℚ) / 257], (16351 : ℚ) / 53, ⟨617, 18, (1 : ℚ) / 53⟩⟩,
  ⟨4, 9, 546, (4280640 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557, (15 : ℚ) / 779, (13 : ℚ) / 487, (12 : ℚ) / 257], (8872 : ℚ) / 29, ⟨611, 18, (25 : ℚ) / 29⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779, (13 : ℚ) / 487, (12 : ℚ) / 257], (4541 : ℚ) / 15, ⟨605, 18, (7 : ℚ) / 15⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779], (75799 : ℚ) / 246, ⟨616, 18, (31 : ℚ) / 123⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779], (53858 : ℚ) / 173, ⟨622, 18, (110 : ℚ) / 173⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788, (13 : ℚ) / 283], (17235 : ℚ) / 56, ⟨615, 18, (15 : ℚ) / 28⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (18 : ℚ) / 701, (24 : ℚ) / 701], (27429 : ℚ) / 88, ⟨623, 18, (17 : ℚ) / 44⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (7 : ℚ) / 411, (28 : ℚ) / 1233, (38 : ℚ) / 1255], (29849 : ℚ) / 96, ⟨621, 18, (41 : ℚ) / 48⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 587, (28 : ℚ) / 1761, (59 : ℚ) / 2783, (61 : ℚ) / 2158], (17587 : ℚ) / 57, ⟨617, 18, (5 : ℚ) / 57⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941, (7 : ℚ) / 260], (72827 : ℚ) / 238, ⟨611, 18, (118 : ℚ) / 119⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557, (15 : ℚ) / 779, (13 : ℚ) / 487], (26707 : ℚ) / 88, ⟨606, 18, (43 : ℚ) / 44⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779, (13 : ℚ) / 487], (13243 : ℚ) / 44, ⟨601, 18, (21 : ℚ) / 22⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788], (15518 : ℚ) / 51, ⟨608, 18, (28 : ℚ) / 51⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788], (111169 : ℚ) / 364, ⟨610, 18, (149 : ℚ) / 182⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (9 : ℚ) / 271], (10767 : ℚ) / 35, ⟨615, 18, (9 : ℚ) / 35⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (7 : ℚ) / 377, (18 : ℚ) / 727], (38714 : ℚ) / 127, ⟨609, 18, (85 : ℚ) / 127⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 569, (18 : ℚ) / 1097, (24 : ℚ) / 1097], (3331 : ℚ) / 11, ⟨605, 18, (7 : ℚ) / 11⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (7 : ℚ) / 818, (14 : ℚ) / 1227, (41 : ℚ) / 2695, (67 : ℚ) / 3303], (39067 : ℚ) / 130, ⟨601, 18, (2 : ℚ) / 65⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557, (15 : ℚ) / 779], (127401 : ℚ) / 428, ⟨595, 18, (71 : ℚ) / 214⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779], (24516 : ℚ) / 83, ⟨590, 18, (62 : ℚ) / 83⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890], (40159 : ℚ) / 138, ⟨582, 18, (1 : ℚ) / 69⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890], (62619 : ℚ) / 208, ⟨602, 18, (11 : ℚ) / 104⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 374], (34149 : ℚ) / 116, ⟨588, 18, (45 : ℚ) / 58⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (13 : ℚ) / 968, (13 : ℚ) / 726], (37285 : ℚ) / 126, ⟨591, 18, (52 : ℚ) / 63⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511], (25841 : ℚ) / 88, ⟨587, 18, (13 : ℚ) / 44⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557], (20951 : ℚ) / 72, ⟨581, 18, (35 : ℚ) / 36⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788], (35703 : ℚ) / 124, ⟨575, 18, (53 : ℚ) / 62⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964], (21051 : ℚ) / 74, ⟨568, 18, (35 : ℚ) / 37⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964], (58841 : ℚ) / 206, ⟨571, 18, (28 : ℚ) / 103⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 403], (38759 : ℚ) / 136, ⟨569, 18, (67 : ℚ) / 68⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (9 : ℚ) / 944, (3 : ℚ) / 236], (37539 : ℚ) / 130, ⟨577, 18, (34 : ℚ) / 65⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1137, (11 : ℚ) / 1340, (11 : ℚ) / 1005], (20876 : ℚ) / 73, ⟨571, 18, (69 : ℚ) / 73⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890], (22877 : ℚ) / 81, ⟨564, 18, (70 : ℚ) / 81⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616], (10474 : ℚ) / 39, ⟨537, 18, (5 : ℚ) / 39⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616], (21100 : ℚ) / 77, ⟨548, 18, (4 : ℚ) / 77⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (7 : ℚ) / 577], (46019 : ℚ) / 168, ⟨547, 18, (71 : ℚ) / 84⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1075, (6 : ℚ) / 691], (35563 : ℚ) / 130, ⟨547, 18, (8 : ℚ) / 65⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574], (17224 : ℚ) / 63, ⟨546, 18, (50 : ℚ) / 63⟩⟩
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

def cells_14_G_baseLcm_i1 : List CellRow := [
  ⟨4, 9, 99, (431200 : ℚ) / 1481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (3844 : ℚ) / 30625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (9 : ℚ) / 139], (30377 : ℚ) / 98, ⟨619, 18, (46 : ℚ) / 49⟩⟩,
  ⟨4, 9, 315, (1372000 : ℚ) / 1481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (7 : ℚ) / 176, (7 : ℚ) / 132], (14146 : ℚ) / 45, ⟨628, 18, (32 : ℚ) / 45⟩⟩,
  ⟨4, 9, 366, (4782400 : ℚ) / 4443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (13 : ℚ) / 509, (11 : ℚ) / 323, (9 : ℚ) / 191], (47585 : ℚ) / 152, ⟨626, 18, (9 : ℚ) / 76⟩⟩,
  ⟨4, 9, 405, (1764000 : ℚ) / 1481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (17 : ℚ) / 1002, (34 : ℚ) / 1503, (136 : ℚ) / 4509, (9 : ℚ) / 191], (20895 : ℚ) / 67, ⟨623, 18, (49 : ℚ) / 67⟩⟩,
  ⟨4, 9, 456, (5958400 : ℚ) / 4443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (4 : ℚ) / 337, (11 : ℚ) / 695, (13 : ℚ) / 616, (13 : ℚ) / 462, (9 : ℚ) / 191], (14601 : ℚ) / 47, ⟨621, 18, (15 : ℚ) / 47⟩⟩,
  ⟨4, 9, 495, (2156000 : ℚ) / 1481, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (14 : ℚ) / 1651, (56 : ℚ) / 4953, (224 : ℚ) / 14859, (225 : ℚ) / 11194, (83 : ℚ) / 3097, (9 : ℚ) / 191], (187027 : ℚ) / 606, ⟨617, 18, (76 : ℚ) / 303⟩⟩,
  ⟨4, 9, 546, (7134400 : ℚ) / 4443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261, (3 : ℚ) / 113, (9 : ℚ) / 191], (49577 : ℚ) / 162, ⟨612, 18, (5 : ℚ) / 81⟩⟩,
  ⟨4, 9, 585, (2548000 : ℚ) / 1481, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (3 : ℚ) / 113, (9 : ℚ) / 191], (21506 : ℚ) / 71, ⟨605, 18, (57 : ℚ) / 71⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (43173 : ℚ) / 140, ⟨616, 18, (53 : ℚ) / 70⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (57329 : ℚ) / 184, ⟨623, 18, (13 : ℚ) / 92⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (17 : ℚ) / 372], (29262 : ℚ) / 95, ⟨616, 18, (4 : ℚ) / 95⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (13 : ℚ) / 509, (11 : ℚ) / 323], (19965 : ℚ) / 64, ⟨623, 18, (29 : ℚ) / 32⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (17 : ℚ) / 1002, (34 : ℚ) / 1503, (136 : ℚ) / 4509], (66911 : ℚ) / 215, ⟨622, 18, (92 : ℚ) / 215⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (4 : ℚ) / 337, (11 : ℚ) / 695, (13 : ℚ) / 616, (13 : ℚ) / 462], (61147 : ℚ) / 198, ⟨617, 18, (64 : ℚ) / 99⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (14 : ℚ) / 1651, (56 : ℚ) / 4953, (224 : ℚ) / 14859, (225 : ℚ) / 11194, (83 : ℚ) / 3097], (112687 : ℚ) / 368, ⟨612, 18, (79 : ℚ) / 184⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261, (3 : ℚ) / 113], (20651 : ℚ) / 68, ⟨607, 18, (13 : ℚ) / 34⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (3 : ℚ) / 113], (76517 : ℚ) / 254, ⟨602, 18, (63 : ℚ) / 127⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (17356 : ℚ) / 57, ⟨608, 18, (56 : ℚ) / 57⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (62959 : ℚ) / 206, ⟨611, 18, (26 : ℚ) / 103⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (19 : ℚ) / 575], (38789 : ℚ) / 126, ⟨615, 18, (44 : ℚ) / 63⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (26 : ℚ) / 1405, (19 : ℚ) / 770], (17390 : ℚ) / 57, ⟨610, 18, (10 : ℚ) / 57⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 408, (5 : ℚ) / 306, (9 : ℚ) / 413], (51519 : ℚ) / 170, ⟨606, 18, (9 : ℚ) / 85⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941], (43903 : ℚ) / 146, ⟨601, 18, (30 : ℚ) / 73⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261], (17572 : ℚ) / 59, ⟨595, 18, (39 : ℚ) / 59⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (9755 : ℚ) / 33, ⟨591, 18, (7 : ℚ) / 33⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (31740 : ℚ) / 109, ⟨582, 18, (42 : ℚ) / 109⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (6326 : ℚ) / 21, ⟨602, 18, (10 : ℚ) / 21⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 208], (43601 : ℚ) / 148, ⟨589, 18, (15 : ℚ) / 74⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (7 : ℚ) / 523, (28 : ℚ) / 1569], (109561 : ℚ) / 370, ⟨592, 18, (41 : ℚ) / 185⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (12 : ℚ) / 1369, (9 : ℚ) / 770, (6 : ℚ) / 385], (16453 : ℚ) / 56, ⟨587, 18, (17 : ℚ) / 28⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399], (17758 : ℚ) / 61, ⟨582, 18, (14 : ℚ) / 61⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799], (37168 : ℚ) / 129, ⟨576, 18, (32 : ℚ) / 129⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (39001 : ℚ) / 137, ⟨569, 18, (49 : ℚ) / 137⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (45163 : ℚ) / 158, ⟨571, 18, (54 : ℚ) / 79⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (3 : ℚ) / 173], (16539 : ℚ) / 58, ⟨570, 18, (9 : ℚ) / 29⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 316, (1 : ℚ) / 79], (17044 : ℚ) / 59, ⟨577, 18, (45 : ℚ) / 59⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 653, (5 : ℚ) / 612, (5 : ℚ) / 459], (19167 : ℚ) / 67, ⟨572, 18, (10 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493], (20347 : ℚ) / 72, ⟨565, 18, (7 : ℚ) / 36⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208], (46219 : ℚ) / 172, ⟨537, 18, (37 : ℚ) / 86⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208], (35643 : ℚ) / 130, ⟨548, 18, (23 : ℚ) / 65⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 333], (5207 : ℚ) / 19, ⟨548, 18, (2 : ℚ) / 19⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1706, (7 : ℚ) / 814], (31749 : ℚ) / 116, ⟨547, 18, (23 : ℚ) / 58⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410], (24896 : ℚ) / 91, ⟨547, 18, (15 : ℚ) / 91⟩⟩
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

def prevCells_14_G_baseLcm_i1_s4 : List CellRow := [
  ⟨4, 9, 99, (431200 : ℚ) / 1481, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (3844 : ℚ) / 30625], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (9 : ℚ) / 139], (63989 : ℚ) / 206, ⟨621, 18, (26 : ℚ) / 103⟩⟩,
  ⟨4, 9, 315, (1372000 : ℚ) / 1481, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (7 : ℚ) / 176, (7 : ℚ) / 132], (25831 : ℚ) / 82, ⟨630, 18, (1 : ℚ) / 41⟩⟩,
  ⟨4, 9, 366, (4782400 : ℚ) / 4443, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (13 : ℚ) / 509, (11 : ℚ) / 323, (9 : ℚ) / 191], (31999 : ℚ) / 102, ⟨627, 18, (22 : ℚ) / 51⟩⟩,
  ⟨4, 9, 405, (1764000 : ℚ) / 1481, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (17 : ℚ) / 1002, (34 : ℚ) / 1503, (136 : ℚ) / 4509, (9 : ℚ) / 191], (28127 : ℚ) / 90, ⟨625, 18, (2 : ℚ) / 45⟩⟩,
  ⟨4, 9, 456, (5958400 : ℚ) / 4443, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (4 : ℚ) / 337, (11 : ℚ) / 695, (13 : ℚ) / 616, (13 : ℚ) / 462, (9 : ℚ) / 191], (30509 : ℚ) / 98, ⟨622, 18, (31 : ℚ) / 49⟩⟩,
  ⟨4, 9, 495, (2156000 : ℚ) / 1481, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (14 : ℚ) / 1651, (56 : ℚ) / 4953, (224 : ℚ) / 14859, (225 : ℚ) / 11194, (83 : ℚ) / 3097, (9 : ℚ) / 191], (12062 : ℚ) / 39, ⟨618, 18, (22 : ℚ) / 39⟩⟩,
  ⟨4, 9, 546, (7134400 : ℚ) / 4443, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261, (3 : ℚ) / 113, (9 : ℚ) / 191], (4907 : ℚ) / 16, ⟨613, 18, (3 : ℚ) / 8⟩⟩,
  ⟨4, 9, 585, (2548000 : ℚ) / 1481, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (3 : ℚ) / 113, (9 : ℚ) / 191], (89606 : ℚ) / 295, ⟨607, 18, (147 : ℚ) / 295⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (43883 : ℚ) / 142, ⟨618, 18, (5 : ℚ) / 71⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (52142 : ℚ) / 167, ⟨624, 18, (76 : ℚ) / 167⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799, (17 : ℚ) / 372], (27781 : ℚ) / 90, ⟨617, 18, (16 : ℚ) / 45⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (13 : ℚ) / 509, (11 : ℚ) / 323], (31261 : ℚ) / 100, ⟨625, 18, (11 : ℚ) / 50⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (17 : ℚ) / 1002, (34 : ℚ) / 1503, (136 : ℚ) / 4509], (36177 : ℚ) / 116, ⟨623, 18, (43 : ℚ) / 58⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (4 : ℚ) / 337, (11 : ℚ) / 695, (13 : ℚ) / 616, (13 : ℚ) / 462], (7737 : ℚ) / 25, ⟨618, 18, (24 : ℚ) / 25⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (14 : ℚ) / 1651, (56 : ℚ) / 4953, (224 : ℚ) / 14859, (225 : ℚ) / 11194, (83 : ℚ) / 3097], (40507 : ℚ) / 132, ⟨613, 18, (49 : ℚ) / 66⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261, (3 : ℚ) / 113], (7000 : ℚ) / 23, ⟨608, 18, (16 : ℚ) / 23⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (3 : ℚ) / 113], (15709 : ℚ) / 52, ⟨604, 18, (5 : ℚ) / 26⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (43331 : ℚ) / 142, ⟨610, 18, (21 : ℚ) / 71⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (30322 : ℚ) / 99, ⟨612, 18, (56 : ℚ) / 99⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (19 : ℚ) / 575], (25606 : ℚ) / 83, ⟨617, 18, (1 : ℚ) / 83⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (26 : ℚ) / 1405, (19 : ℚ) / 770], (13462571 : ℚ) / 44032, ⟨611, 20, (10795 : ℚ) / 22016⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 408, (5 : ℚ) / 306, (9 : ℚ) / 413], (9415 : ℚ) / 31, ⟨607, 18, (13 : ℚ) / 31⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941], (20794 : ℚ) / 69, ⟨602, 18, (50 : ℚ) / 69⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261], (11641 : ℚ) / 39, ⟨596, 18, (38 : ℚ) / 39⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (45061 : ℚ) / 152, ⟨592, 18, (69 : ℚ) / 76⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (36773 : ℚ) / 126, ⟨583, 18, (44 : ℚ) / 63⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (5736 : ℚ) / 19, ⟨603, 18, (15 : ℚ) / 19⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 208], (37793 : ℚ) / 128, ⟨590, 18, (33 : ℚ) / 64⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (7 : ℚ) / 523, (28 : ℚ) / 1569], (42141 : ℚ) / 142, ⟨593, 18, (38 : ℚ) / 71⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (12 : ℚ) / 1369, (9 : ℚ) / 770, (6 : ℚ) / 385], (18551 : ℚ) / 63, ⟨588, 18, (58 : ℚ) / 63⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399], (10212 : ℚ) / 35, ⟨583, 18, (19 : ℚ) / 35⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799], (51437 : ℚ) / 178, ⟨577, 18, (84 : ℚ) / 89⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (45083 : ℚ) / 158, ⟨570, 18, (53 : ℚ) / 79⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (87955 : ℚ) / 307, ⟨572, 18, (306 : ℚ) / 307⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (3 : ℚ) / 173], (24294 : ℚ) / 85, ⟨571, 18, (53 : ℚ) / 85⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 316, (1 : ℚ) / 79], (38219 : ℚ) / 132, ⟨579, 18, (5 : ℚ) / 66⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (4 : ℚ) / 653, (5 : ℚ) / 612, (5 : ℚ) / 459], (19211 : ℚ) / 67, ⟨573, 18, (31 : ℚ) / 67⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493], (46485 : ℚ) / 164, ⟨566, 18, (73 : ℚ) / 82⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208], (21011 : ℚ) / 78, ⟨538, 18, (29 : ℚ) / 39⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208], (140440 : ℚ) / 511, ⟨549, 18, (341 : ℚ) / 511⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 333], (23625 : ℚ) / 86, ⟨549, 18, (18 : ℚ) / 43⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (11 : ℚ) / 1706, (7 : ℚ) / 814], (8505 : ℚ) / 31, ⟨548, 18, (22 : ℚ) / 31⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881], (21680 : ℚ) / 79, ⟨548, 18, (68 : ℚ) / 79⟩⟩
]

theorem prevCells_14_G_baseLcm_i1_s4_ok_p1 :
    (prevCells_14_G_baseLcm_i1_s4.take 21).all (checkCellRow 14 ((25831 : ℚ) / 82)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i1_s4_ok_p2 :
    (prevCells_14_G_baseLcm_i1_s4.drop 21).all (checkCellRow 14 ((25831 : ℚ) / 82)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i1_s4_ok :
    prevCells_14_G_baseLcm_i1_s4.all (checkCellRow 14 ((25831 : ℚ) / 82)) = true :=
  StagedCells.list_all_of_split 21 prevCells_14_G_baseLcm_i1_s4 (checkCellRow 14 ((25831 : ℚ) / 82)) prevCells_14_G_baseLcm_i1_s4_ok_p1 prevCells_14_G_baseLcm_i1_s4_ok_p2

def lam_14_G_baseLcm_i1_s4 : List (ℕ × ℚ) := [(4, (9328912644096735150490 : ℚ)), (5, (5134621620954230900592 : ℚ)), (6, (2207563714778132462480 : ℚ)), (7, (656510252568801132320 : ℚ)), (8, (84956694823364937300 : ℚ)), (9, (7786449197078151600 : ℚ))]

theorem lam_14_G_baseLcm_i1_s4_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i1_s4.take 21).take 10).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i1_s4.take 21).drop 10).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p1 :
    (prevCells_14_G_baseLcm_i1_s4.take 21).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 10 (prevCells_14_G_baseLcm_i1_s4.take 21) (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) lam_14_G_baseLcm_i1_s4_ok_p1_p1 lam_14_G_baseLcm_i1_s4_ok_p1_p2

theorem lam_14_G_baseLcm_i1_s4_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i1_s4.drop 21).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i1_s4.drop 21).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s4_ok_p2 :
    (prevCells_14_G_baseLcm_i1_s4.drop 21).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i1_s4.drop 21) (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) lam_14_G_baseLcm_i1_s4_ok_p2_p1 lam_14_G_baseLcm_i1_s4_ok_p2_p2

theorem lam_14_G_baseLcm_i1_s4_ok :
    prevCells_14_G_baseLcm_i1_s4.all (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 21 prevCells_14_G_baseLcm_i1_s4 (checkCellLambdaRow lam_14_G_baseLcm_i1_s4) lam_14_G_baseLcm_i1_s4_ok_p1 lam_14_G_baseLcm_i1_s4_ok_p2

def dmaxW_14_G_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨616, 18, (45 : ℚ) / 101⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨590, 18, (65 : ℚ) / 68⟩⟩
]

theorem dmaxW_14_G_baseLcm_i1_s4_ok :
    dmaxW_14_G_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i1_s4 : ℚ := (25831 : ℚ) / 82

def pdW_14_G_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 11, 177, (2 : ℚ), ⟨623, 18, (10 : ℚ) / 39⟩, 316, 1, 98, 100⟩,
  ⟨11, 2, 55, (10185 : ℚ), ⟨620, 18, (149 : ℚ) / 182⟩, 316, 1, 98, 100⟩,
  ⟨11, 3, 55, (53765 : ℚ), ⟨616, 18, (13 : ℚ) / 62⟩, 316, 1, 98, 100⟩,
  ⟨12, 2, 19, (3064 : ℚ), ⟨620, 18, (24 : ℚ) / 29⟩, 316, 1, 98, 100⟩
]

theorem pdW_14_G_baseLcm_i1_s4_ok :
    pdW_14_G_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i1_s4 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i1_s4 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_G_baseLcm_i2 : List CellRow := [
  ⟨4, 9, 99, (80850 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1943236 : ℚ) / 15563025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682, (13 : ℚ) / 202], (46493 : ℚ) / 150, ⟨619, 18, (68 : ℚ) / 75⟩⟩,
  ⟨4, 9, 315, (257250 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502, (11 : ℚ) / 276, (11 : ℚ) / 207], (55305 : ℚ) / 176, ⟨628, 18, (41 : ℚ) / 88⟩⟩,
  ⟨4, 9, 366, (298900 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 275, (11 : ℚ) / 324, (28 : ℚ) / 589], (34427 : ℚ) / 110, ⟨625, 18, (52 : ℚ) / 55⟩⟩,
  ⟨4, 9, 405, (330750 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (4 : ℚ) / 237, (16 : ℚ) / 711, (31 : ℚ) / 1033, (28 : ℚ) / 589], (31173 : ℚ) / 100, ⟨623, 18, (23 : ℚ) / 50⟩⟩,
  ⟨4, 9, 456, (372400 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (3 : ℚ) / 254, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250, (28 : ℚ) / 589], (12421 : ℚ) / 40, ⟨621, 18, (1 : ℚ) / 20⟩⟩,
  ⟨4, 9, 495, (404250 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 830, (11 : ℚ) / 978, (22 : ℚ) / 1467, (88 : ℚ) / 4401, (59 : ℚ) / 2213, (28 : ℚ) / 589], (14498 : ℚ) / 47, ⟨616, 18, (44 : ℚ) / 47⟩⟩,
  ⟨4, 9, 546, (445900 : ℚ) / 289, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773, (13 : ℚ) / 682, (8 : ℚ) / 303, (28 : ℚ) / 589], (47719 : ℚ) / 156, ⟨611, 18, (61 : ℚ) / 78⟩⟩,
  ⟨4, 9, 585, (477750 : ℚ) / 289, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682, (8 : ℚ) / 303, (28 : ℚ) / 589], (55717 : ℚ) / 184, ⟨605, 18, (57 : ℚ) / 92⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682], (105541 : ℚ) / 342, ⟨617, 18, (34 : ℚ) / 171⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682], (7483 : ℚ) / 24, ⟨623, 18, (7 : ℚ) / 12⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502, (1 : ℚ) / 22], (13871 : ℚ) / 45, ⟨616, 18, (22 : ℚ) / 45⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 275, (11 : ℚ) / 324], (7493 : ℚ) / 24, ⟨624, 18, (5 : ℚ) / 12⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (4 : ℚ) / 237, (16 : ℚ) / 711, (31 : ℚ) / 1033], (25225 : ℚ) / 81, ⟨622, 18, (68 : ℚ) / 81⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (3 : ℚ) / 254, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (30903 : ℚ) / 100, ⟨618, 18, (3 : ℚ) / 50⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 830, (11 : ℚ) / 978, (22 : ℚ) / 1467, (88 : ℚ) / 4401, (59 : ℚ) / 2213], (45347 : ℚ) / 148, ⟨612, 18, (59 : ℚ) / 74⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773, (13 : ℚ) / 682, (8 : ℚ) / 303], (82051 : ℚ) / 270, ⟨607, 18, (106 : ℚ) / 135⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682, (8 : ℚ) / 303], (129041 : ℚ) / 428, ⟨602, 18, (213 : ℚ) / 214⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502], (29249 : ℚ) / 96, ⟨609, 18, (17 : ℚ) / 48⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502], (66667 : ℚ) / 218, ⟨611, 18, (68 : ℚ) / 109⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (10 : ℚ) / 303], (22797 : ℚ) / 74, ⟨616, 18, (5 : ℚ) / 37⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (7 : ℚ) / 380, (7 : ℚ) / 285], (80891 : ℚ) / 265, ⟨610, 18, (132 : ℚ) / 265⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (18 : ℚ) / 1475, (24 : ℚ) / 1475, (32 : ℚ) / 1475], (30321 : ℚ) / 100, ⟨606, 18, (21 : ℚ) / 50⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (9 : ℚ) / 448], (33695 : ℚ) / 112, ⟨601, 18, (39 : ℚ) / 56⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773, (13 : ℚ) / 682], (44103 : ℚ) / 148, ⟨595, 18, (73 : ℚ) / 74⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682], (24257 : ℚ) / 82, ⟨591, 18, (26 : ℚ) / 41⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501], (23895 : ℚ) / 82, ⟨582, 18, (33 : ℚ) / 41⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501], (28939 : ℚ) / 96, ⟨602, 18, (43 : ℚ) / 48⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 209], (40673 : ℚ) / 138, ⟨589, 18, (32 : ℚ) / 69⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (22 : ℚ) / 1651, (11 : ℚ) / 619], (38511 : ℚ) / 130, ⟨592, 18, (31 : ℚ) / 65⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 917, (22 : ℚ) / 1891, (88 : ℚ) / 5673], (14989 : ℚ) / 51, ⟨587, 18, (41 : ℚ) / 51⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773], (39609 : ℚ) / 136, ⟨582, 18, (33 : ℚ) / 68⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502], (96004 : ℚ) / 333, ⟨576, 18, (200 : ℚ) / 333⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697], (16517 : ℚ) / 58, ⟨569, 18, (16 : ℚ) / 29⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697], (23447 : ℚ) / 82, ⟨571, 18, (36 : ℚ) / 41⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (7 : ℚ) / 408], (18259 : ℚ) / 64, ⟨570, 18, (19 : ℚ) / 32⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 958, (6 : ℚ) / 479], (30637 : ℚ) / 106, ⟨578, 18, (3 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 659, (9 : ℚ) / 1112, (3 : ℚ) / 278], (10592 : ℚ) / 37, ⟨572, 18, (20 : ℚ) / 37⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501], (20927 : ℚ) / 74, ⟨565, 18, (22 : ℚ) / 37⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210], (20965 : ℚ) / 78, ⟨537, 18, (22 : ℚ) / 39⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210], (11244 : ℚ) / 41, ⟨548, 18, (20 : ℚ) / 41⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 754], (8497 : ℚ) / 31, ⟨548, 18, (6 : ℚ) / 31⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 779, (6 : ℚ) / 701], (10403 : ℚ) / 38, ⟨547, 18, (10 : ℚ) / 19⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549], (29009 : ℚ) / 106, ⟨547, 18, (18 : ℚ) / 53⟩⟩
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
  ⟨4, 9, 99, (7761600 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (3364 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (20 : ℚ) / 313], (7136 : ℚ) / 23, ⟨620, 18, (12 : ℚ) / 23⟩⟩,
  ⟨4, 9, 315, (24696000 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (17 : ℚ) / 424, (17 : ℚ) / 318], (82975 : ℚ) / 264, ⟨628, 18, (79 : ℚ) / 132⟩⟩,
  ⟨4, 9, 366, (28694400 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (13 : ℚ) / 516, (13 : ℚ) / 387, (3 : ℚ) / 62], (28795 : ℚ) / 92, ⟨625, 18, (45 : ℚ) / 46⟩⟩,
  ⟨4, 9, 405, (31752000 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (5 : ℚ) / 299, (6 : ℚ) / 269, (8 : ℚ) / 269, (3 : ℚ) / 62], (35543 : ℚ) / 114, ⟨623, 18, (32 : ℚ) / 57⟩⟩,
  ⟨4, 9, 456, (35750400 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (2 : ℚ) / 171, (8 : ℚ) / 513, (11 : ℚ) / 529, (15 : ℚ) / 541, (3 : ℚ) / 62], (20495 : ℚ) / 66, ⟨621, 18, (2 : ℚ) / 33⟩⟩,
  ⟨4, 9, 495, (38808000 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 599, (6 : ℚ) / 539, (8 : ℚ) / 539, (32 : ℚ) / 1617, (39 : ℚ) / 1478, (3 : ℚ) / 62], (37629 : ℚ) / 122, ⟨616, 18, (53 : ℚ) / 61⟩⟩,
  ⟨4, 9, 546, (42806400 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1858, (22 : ℚ) / 2787, (88 : ℚ) / 8361, (31 : ℚ) / 2209, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (77111 : ℚ) / 252, ⟨611, 18, (125 : ℚ) / 126⟩⟩,
  ⟨4, 9, 585, (45864000 : ℚ) / 28841, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225, (484 : ℚ) / 5625, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (4 : ℚ) / 989, (5 : ℚ) / 927, (20 : ℚ) / 2781, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586, (10 : ℚ) / 379, (3 : ℚ) / 62], (46051 : ℚ) / 152, ⟨605, 18, (71 : ℚ) / 76⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (21639 : ℚ) / 70, ⟨618, 18, (9 : ℚ) / 35⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (19044 : ℚ) / 319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (11 : ℚ) / 586], (16553 : ℚ) / 53, ⟨624, 18, (34 : ℚ) / 53⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2116 : ℚ) / 207025, (3632836 : ℚ) / 210395025, (13924 : ℚ) / 511225, (5354596 : ℚ) / 130988025, (484 : ℚ) / 5625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 1283, (1 : ℚ) / 142, (3 : ℚ) / 301, (3 : ℚ) / 220, (7 : ℚ) / 155], (43837 : ℚ) / 142, ⟨617, 18, (30 : ℚ) / 71⟩⟩,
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
  ⟨4, 9, 99, (123200 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (857476 : ℚ) / 7049025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649, (14 : ℚ) / 223], (90033 : ℚ) / 290, ⟨620, 18, (133 : ℚ) / 145⟩⟩,
  ⟨4, 9, 315, (392000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516, (5 : ℚ) / 124, (5 : ℚ) / 93], (48385 : ℚ) / 154, ⟨628, 18, (29 : ℚ) / 77⟩⟩,
  ⟨4, 9, 366, (1366400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (2 : ℚ) / 81, (8 : ℚ) / 243, (51 : ℚ) / 1019], (28480 : ℚ) / 91, ⟨625, 18, (85 : ℚ) / 91⟩⟩,
  ⟨4, 9, 405, (504000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (13 : ℚ) / 794, (5 : ℚ) / 229, (20 : ℚ) / 687, (51 : ℚ) / 1019], (51751 : ℚ) / 166, ⟨623, 18, (42 : ℚ) / 83⟩⟩,
  ⟨4, 9, 456, (1702400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (4 : ℚ) / 349, (7 : ℚ) / 458, (14 : ℚ) / 687, (56 : ℚ) / 2061, (51 : ℚ) / 1019], (19564 : ℚ) / 63, ⟨621, 18, (5 : ℚ) / 63⟩⟩,
  ⟨4, 9, 495, (616000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258, (10 : ℚ) / 387, (51 : ℚ) / 1019], (23131 : ℚ) / 75, ⟨616, 18, (62 : ℚ) / 75⟩⟩,
  ⟨4, 9, 546, (2038400 : ℚ) / 1479, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795, (12 : ℚ) / 649, (7 : ℚ) / 274, (51 : ℚ) / 1019], (21112 : ℚ) / 69, ⟨611, 18, (65 : ℚ) / 69⟩⟩,
  ⟨4, 9, 585, (728000 : ℚ) / 493, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649, (7 : ℚ) / 274, (51 : ℚ) / 1019], (26363 : ℚ) / 87, ⟨606, 18, (4 : ℚ) / 87⟩⟩,
  ⟨5, 8, 945, (1852200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649], (32211 : ℚ) / 104, ⟨619, 18, (23 : ℚ) / 52⟩⟩,
  ⟨5, 8, 1491, (2922360 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649], (46937 : ℚ) / 150, ⟨625, 18, (62 : ℚ) / 75⟩⟩,
  ⟨5, 8, 2142, (4198320 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516, (7 : ℚ) / 159], (45169 : ℚ) / 146, ⟨618, 18, (55 : ℚ) / 73⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (2 : ℚ) / 81, (8 : ℚ) / 243], (70191 : ℚ) / 224, ⟨626, 18, (79 : ℚ) / 112⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (13 : ℚ) / 794, (5 : ℚ) / 229, (20 : ℚ) / 687], (26883 : ℚ) / 86, ⟨625, 18, (8 : ℚ) / 43⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (4 : ℚ) / 349, (7 : ℚ) / 458, (14 : ℚ) / 687, (56 : ℚ) / 2061], (12718 : ℚ) / 41, ⟨620, 18, (16 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258, (10 : ℚ) / 387], (26137 : ℚ) / 85, ⟨614, 18, (84 : ℚ) / 85⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795, (12 : ℚ) / 649, (7 : ℚ) / 274], (37225 : ℚ) / 122, ⟨610, 18, (15 : ℚ) / 61⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649, (7 : ℚ) / 274], (50275 : ℚ) / 166, ⟨605, 18, (60 : ℚ) / 83⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516], (21391 : ℚ) / 70, ⟨611, 18, (6 : ℚ) / 35⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516], (20857 : ℚ) / 68, ⟨613, 18, (15 : ℚ) / 34⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (5 : ℚ) / 156], (26882 : ℚ) / 87, ⟨617, 18, (85 : ℚ) / 87⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (6 : ℚ) / 335, (8 : ℚ) / 335], (11941 : ℚ) / 39, ⟨612, 18, (14 : ℚ) / 39⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 253, (4 : ℚ) / 253, (16 : ℚ) / 759], (24027 : ℚ) / 79, ⟨608, 18, (22 : ℚ) / 79⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513], (30169 : ℚ) / 100, ⟨603, 18, (19 : ℚ) / 50⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795, (12 : ℚ) / 649], (43055 : ℚ) / 144, ⟨597, 18, (71 : ℚ) / 72⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649], (35931 : ℚ) / 121, ⟨593, 18, (109 : ℚ) / 121⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514], (22201 : ℚ) / 76, ⟨584, 18, (9 : ℚ) / 38⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514], (18432 : ℚ) / 61, ⟨604, 18, (20 : ℚ) / 61⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (14 : ℚ) / 601], (39591 : ℚ) / 134, ⟨590, 18, (61 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (7 : ℚ) / 540, (7 : ℚ) / 405], (42761 : ℚ) / 144, ⟨593, 18, (65 : ℚ) / 72⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 709, (5 : ℚ) / 443, (9 : ℚ) / 598], (68333 : ℚ) / 232, ⟨589, 18, (9 : ℚ) / 116⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795], (9929 : ℚ) / 34, ⟨584, 18, (1 : ℚ) / 17⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516], (48589 : ℚ) / 168, ⟨578, 18, (37 : ℚ) / 84⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431], (4565 : ℚ) / 16, ⟨570, 18, (5 : ℚ) / 8⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431], (23491 : ℚ) / 82, ⟨572, 18, (39 : ℚ) / 41⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (12 : ℚ) / 719], (10861 : ℚ) / 38, ⟨571, 18, (12 : ℚ) / 19⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 879, (32 : ℚ) / 2637], (10421 : ℚ) / 36, ⟨578, 18, (17 : ℚ) / 18⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 847, (20 : ℚ) / 2541, (7 : ℚ) / 667], (21801 : ℚ) / 76, ⟨573, 18, (27 : ℚ) / 38⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514], (17295 : ℚ) / 61, ⟨567, 18, (3 : ℚ) / 61⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220], (17492 : ℚ) / 65, ⟨538, 18, (14 : ℚ) / 65⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220], (19769 : ℚ) / 72, ⟨549, 18, (5 : ℚ) / 36⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (10 : ℚ) / 869], (4664 : ℚ) / 17, ⟨548, 18, (12 : ℚ) / 17⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 802, (10 : ℚ) / 1203], (9596 : ℚ) / 35, ⟨548, 18, (12 : ℚ) / 35⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986], (21389 : ℚ) / 78, ⟨548, 18, (17 : ℚ) / 39⟩⟩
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

def cells_14_G_baseLcm_i5 : List CellRow := [
  ⟨4, 9, 99, (158400 : ℚ) / 703, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (850084 : ℚ) / 7209225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276, (41 : ℚ) / 676], (31111 : ℚ) / 100, ⟨622, 18, (11 : ℚ) / 50⟩⟩,
  ⟨4, 9, 315, (504000 : ℚ) / 703, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691, (31 : ℚ) / 759, (91 : ℚ) / 1671], (30799 : ℚ) / 98, ⟨628, 18, (27 : ℚ) / 49⟩⟩,
  ⟨4, 9, 366, (585600 : ℚ) / 703, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (15 : ℚ) / 622, (10 : ℚ) / 311, (14 : ℚ) / 269], (56341 : ℚ) / 180, ⟨626, 18, (1 : ℚ) / 90⟩⟩,
  ⟨4, 9, 405, (648000 : ℚ) / 703, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (11 : ℚ) / 688, (10 : ℚ) / 469, (23 : ℚ) / 809, (14 : ℚ) / 269], (82933 : ℚ) / 266, ⟨623, 18, (74 : ℚ) / 133⟩⟩,
  ⟨4, 9, 456, (38400 : ℚ) / 37, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (11 : ℚ) / 984, (11 : ℚ) / 738, (19 : ℚ) / 956, (19 : ℚ) / 717, (14 : ℚ) / 269], (20183 : ℚ) / 65, ⟨621, 18, (1 : ℚ) / 65⟩⟩,
  ⟨4, 9, 495, (792000 : ℚ) / 703, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 251, (8 : ℚ) / 753, (12 : ℚ) / 847, (16 : ℚ) / 847, (37 : ℚ) / 1469, (14 : ℚ) / 269], (30831 : ℚ) / 100, ⟨616, 18, (31 : ℚ) / 50⟩⟩,
  ⟨4, 9, 546, (873600 : ℚ) / 703, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255, (5 : ℚ) / 276, (11 : ℚ) / 438, (14 : ℚ) / 269], (39185 : ℚ) / 128, ⟨612, 18, (17 : ℚ) / 64⟩⟩,
  ⟨4, 9, 585, (936000 : ℚ) / 703, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276, (11 : ℚ) / 438, (14 : ℚ) / 269], (21534 : ℚ) / 71, ⟨606, 18, (42 : ℚ) / 71⟩⟩,
  ⟨5, 8, 945, (4939200 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276], (19580 : ℚ) / 63, ⟨621, 18, (37 : ℚ) / 63⟩⟩,
  ⟨5, 8, 1491, (7792960 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276], (21979 : ℚ) / 70, ⟨627, 18, (34 : ℚ) / 35⟩⟩,
  ⟨5, 8, 2142, (11195520 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691, (15 : ℚ) / 347], (16453 : ℚ) / 53, ⟨620, 18, (46 : ℚ) / 53⟩⟩,
  ⟨5, 8, 5145, (26891200 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (15 : ℚ) / 622, (10 : ℚ) / 311], (17288 : ℚ) / 55, ⟨628, 18, (36 : ℚ) / 55⟩⟩,
  ⟨5, 8, 6075, (31752000 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (11 : ℚ) / 688, (10 : ℚ) / 469, (23 : ℚ) / 809], (28847 : ℚ) / 92, ⟨627, 18, (5 : ℚ) / 46⟩⟩,
  ⟨5, 8, 5775, (30184000 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (11 : ℚ) / 984, (11 : ℚ) / 738, (19 : ℚ) / 956, (19 : ℚ) / 717], (31421 : ℚ) / 101, ⟨622, 18, (20 : ℚ) / 101⟩⟩,
  ⟨5, 8, 5775, (30184000 : ℚ) / 1391, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 251, (8 : ℚ) / 753, (12 : ℚ) / 847, (16 : ℚ) / 847, (37 : ℚ) / 1469], (16033 : ℚ) / 52, ⟨616, 18, (17 : ℚ) / 26⟩⟩,
  ⟨5, 8, 6435, (2587200 : ℚ) / 107, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255, (5 : ℚ) / 276, (11 : ℚ) / 438], (26335 : ℚ) / 86, ⟨612, 18, (19 : ℚ) / 43⟩⟩,
  ⟨5, 8, 7605, (3057600 : ℚ) / 107, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276, (11 : ℚ) / 438], (17332 : ℚ) / 57, ⟨608, 18, (8 : ℚ) / 57⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691], (21767 : ℚ) / 71, ⟨613, 18, (11 : ℚ) / 71⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691], (22463 : ℚ) / 73, ⟨615, 18, (31 : ℚ) / 73⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 289], (57021 : ℚ) / 184, ⟨619, 18, (73 : ℚ) / 92⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (7 : ℚ) / 402, (14 : ℚ) / 603], (27946 : ℚ) / 91, ⟨614, 18, (18 : ℚ) / 91⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 608, (7 : ℚ) / 456, (7 : ℚ) / 342], (12811 : ℚ) / 42, ⟨610, 18, (1 : ℚ) / 21⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423], (41145 : ℚ) / 136, ⟨605, 18, (5 : ℚ) / 68⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255, (5 : ℚ) / 276], (44405 : ℚ) / 148, ⟨600, 18, (5 : ℚ) / 74⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276], (32195 : ℚ) / 108, ⟨596, 18, (11 : ℚ) / 54⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211], (11713 : ℚ) / 40, ⟨585, 18, (13 : ℚ) / 20⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211], (35133 : ℚ) / 116, ⟨605, 18, (43 : ℚ) / 58⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (7 : ℚ) / 311], (22809 : ℚ) / 77, ⟨592, 18, (34 : ℚ) / 77⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 559, (9 : ℚ) / 539], (114317 : ℚ) / 384, ⟨595, 18, (77 : ℚ) / 192⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 612, (5 : ℚ) / 459, (6 : ℚ) / 413], (16831 : ℚ) / 57, ⟨590, 18, (32 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255], (12010 : ℚ) / 41, ⟨585, 18, (35 : ℚ) / 41⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691], (10158 : ℚ) / 35, ⟨580, 18, (16 : ℚ) / 35⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491], (10576 : ℚ) / 37, ⟨571, 18, (25 : ℚ) / 37⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491], (280113 : ℚ) / 976, ⟨574, 18, (1 : ℚ) / 488⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (9 : ℚ) / 556], (47525 : ℚ) / 166, ⟨572, 18, (49 : ℚ) / 83⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1021, (12 : ℚ) / 1021], (46967 : ℚ) / 162, ⟨579, 18, (68 : ℚ) / 81⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 871, (5 : ℚ) / 653, (20 : ℚ) / 1959], (25007 : ℚ) / 87, ⟨574, 18, (76 : ℚ) / 87⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211], (34394 : ℚ) / 121, ⟨568, 18, (60 : ℚ) / 121⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (33941 : ℚ) / 126, ⟨538, 18, (47 : ℚ) / 63⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (28308 : ℚ) / 103, ⟨549, 18, (69 : ℚ) / 103⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 451], (43389 : ℚ) / 158, ⟨549, 18, (18 : ℚ) / 79⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 661, (9 : ℚ) / 1115], (19221 : ℚ) / 70, ⟨549, 18, (6 : ℚ) / 35⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313], (56051 : ℚ) / 204, ⟨549, 18, (53 : ℚ) / 102⟩⟩
]

theorem cells_14_G_baseLcm_i5_ok_p1 :
    (cells_14_G_baseLcm_i5.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i5_ok_p2 :
    (cells_14_G_baseLcm_i5.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i5_ok :
    cells_14_G_baseLcm_i5.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i5 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i5_ok_p1 cells_14_G_baseLcm_i5_ok_p2

def cells_14_G_baseLcm_i6 : List CellRow := [
  ⟨4, 9, 99, (2587200 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (7606564 : ℚ) / 65853225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287, (15 : ℚ) / 251], (22391 : ℚ) / 72, ⟨621, 18, (35 : ℚ) / 36⟩⟩,
  ⟨4, 9, 315, (8232000 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701, (11 : ℚ) / 267, (44 : ℚ) / 801], (23524 : ℚ) / 75, ⟨627, 18, (23 : ℚ) / 75⟩⟩,
  ⟨4, 9, 366, (9564800 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (11 : ℚ) / 467, (25 : ℚ) / 796, (23 : ℚ) / 426], (53121 : ℚ) / 170, ⟨624, 18, (81 : ℚ) / 85⟩⟩,
  ⟨4, 9, 405, (10584000 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (18 : ℚ) / 1153, (24 : ℚ) / 1153, (32 : ℚ) / 1153, (23 : ℚ) / 426], (22721 : ℚ) / 73, ⟨622, 18, (36 : ℚ) / 73⟩⟩,
  ⟨4, 9, 456, (11916800 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (8 : ℚ) / 735, (21 : ℚ) / 1447, (28 : ℚ) / 1447, (29 : ℚ) / 1124, (23 : ℚ) / 426], (51431 : ℚ) / 166, ⟨619, 18, (54 : ℚ) / 83⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689, (2 : ℚ) / 81, (23 : ℚ) / 426], (8925 : ℚ) / 29, ⟨615, 18, (15 : ℚ) / 29⟩⟩,
  ⟨4, 9, 546, (14268800 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 906, (8 : ℚ) / 1087, (10 : ℚ) / 1019, (26 : ℚ) / 1987, (41 : ℚ) / 2350, (2 : ℚ) / 81, (23 : ℚ) / 426], (31791 : ℚ) / 104, ⟨611, 18, (19 : ℚ) / 52⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 13711, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287, (2 : ℚ) / 81, (23 : ℚ) / 426], (21211 : ℚ) / 70, ⟨606, 18, (1 : ℚ) / 35⟩⟩,
  ⟨5, 8, 945, (14817600 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287], (42569 : ℚ) / 137, ⟨621, 18, (61 : ℚ) / 137⟩⟩,
  ⟨5, 8, 1491, (23378880 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287], (25741 : ℚ) / 82, ⟨627, 18, (34 : ℚ) / 41⟩⟩,
  ⟨5, 8, 2142, (33586560 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701, (23 : ℚ) / 546], (11480 : ℚ) / 37, ⟨620, 18, (20 : ℚ) / 37⟩⟩,
  ⟨5, 8, 5145, (80673600 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (11 : ℚ) / 467, (25 : ℚ) / 796], (16339 : ℚ) / 52, ⟨628, 18, (11 : ℚ) / 26⟩⟩,
  ⟨5, 8, 6075, (95256000 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (18 : ℚ) / 1153, (24 : ℚ) / 1153, (32 : ℚ) / 1153], (29463 : ℚ) / 94, ⟨626, 18, (41 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (8 : ℚ) / 735, (21 : ℚ) / 1447, (28 : ℚ) / 1447, (29 : ℚ) / 1124], (14609 : ℚ) / 47, ⟨621, 18, (31 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5775, (8232000 : ℚ) / 443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689, (2 : ℚ) / 81], (27737 : ℚ) / 90, ⟨616, 18, (17 : ℚ) / 45⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 906, (8 : ℚ) / 1087, (10 : ℚ) / 1019, (26 : ℚ) / 1987, (41 : ℚ) / 2350, (2 : ℚ) / 81], (41641 : ℚ) / 136, ⟨612, 18, (25 : ℚ) / 68⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287, (2 : ℚ) / 81], (31637 : ℚ) / 104, ⟨608, 18, (21 : ℚ) / 52⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701], (6761 : ℚ) / 22, ⟨614, 18, (7 : ℚ) / 11⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701], (19741 : ℚ) / 64, ⟨616, 18, (29 : ℚ) / 32⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (19 : ℚ) / 628], (7147 : ℚ) / 23, ⟨621, 18, (11 : ℚ) / 23⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (12 : ℚ) / 709, (10 : ℚ) / 443], (36647 : ℚ) / 119, ⟨615, 18, (109 : ℚ) / 119⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807], (14065 : ℚ) / 46, ⟨611, 18, (12 : ℚ) / 23⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689], (21540 : ℚ) / 71, ⟨606, 18, (54 : ℚ) / 71⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 906, (8 : ℚ) / 1087, (10 : ℚ) / 1019, (26 : ℚ) / 1987, (41 : ℚ) / 2350], (40931 : ℚ) / 136, ⟨601, 18, (63 : ℚ) / 68⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287], (1496 : ℚ) / 5, ⟨598, 18, (2 : ℚ) / 5⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541], (42259 : ℚ) / 144, ⟨586, 18, (67 : ℚ) / 72⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541], (27923 : ℚ) / 92, ⟨607, 18, (1 : ℚ) / 46⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (7 : ℚ) / 317], (70049 : ℚ) / 236, ⟨593, 18, (75 : ℚ) / 118⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (8 : ℚ) / 657, (7 : ℚ) / 431], (31903 : ℚ) / 107, ⟨596, 18, (34 : ℚ) / 107⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 251, (8 : ℚ) / 753, (17 : ℚ) / 1200], (16861 : ℚ) / 57, ⟨591, 18, (35 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (8 : ℚ) / 1449, (5 : ℚ) / 679, (13 : ℚ) / 1324, (13 : ℚ) / 993], (5578 : ℚ) / 19, ⟨587, 18, (3 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701], (21829 : ℚ) / 75, ⟨582, 18, (8 : ℚ) / 75⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631], (23763 : ℚ) / 83, ⟨572, 18, (50 : ℚ) / 83⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631], (8049 : ℚ) / 28, ⟨574, 18, (13 : ℚ) / 14⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (11 : ℚ) / 706], (24077 : ℚ) / 84, ⟨573, 18, (11 : ℚ) / 42⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 703, (7 : ℚ) / 615], (7840 : ℚ) / 27, ⟨580, 18, (20 : ℚ) / 27⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1254, (3 : ℚ) / 403, (4 : ℚ) / 403], (31683 : ℚ) / 110, ⟨576, 18, (3 : ℚ) / 55⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541], (10259 : ℚ) / 36, ⟨569, 18, (17 : ℚ) / 18⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (32333 : ℚ) / 120, ⟨538, 18, (53 : ℚ) / 60⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31339 : ℚ) / 114, ⟨549, 18, (46 : ℚ) / 57⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 281], (24739 : ℚ) / 90, ⟨549, 18, (34 : ℚ) / 45⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 851, (5 : ℚ) / 638], (232649 : ℚ) / 846, ⟨549, 18, (422 : ℚ) / 423⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187], (31385 : ℚ) / 114, ⟨550, 18, (35 : ℚ) / 57⟩⟩
]

theorem cells_14_G_baseLcm_i6_ok_p1 :
    (cells_14_G_baseLcm_i6.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i6_ok_p2 :
    (cells_14_G_baseLcm_i6.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i6_ok :
    cells_14_G_baseLcm_i6.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i6 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i6_ok_p1 cells_14_G_baseLcm_i6_ok_p2

def cells_14_G_baseLcm_i7 : List CellRow := [
  ⟨4, 9, 99, (776160 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (209764 : ℚ) / 1863225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730, (7 : ℚ) / 410, (7 : ℚ) / 120], (22327 : ℚ) / 72, ⟨620, 18, (7 : ℚ) / 36⟩⟩,
  ⟨4, 9, 315, (2469600 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730, (5 : ℚ) / 122, (13 : ℚ) / 231], (41851 : ℚ) / 134, ⟨624, 18, (43 : ℚ) / 67⟩⟩,
  ⟨4, 9, 366, (2869440 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (13 : ℚ) / 569, (11 : ℚ) / 361, (13 : ℚ) / 231], (26757 : ℚ) / 86, ⟨622, 18, (11 : ℚ) / 43⟩⟩,
  ⟨4, 9, 405, (3175200 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (6 : ℚ) / 397, (8 : ℚ) / 397, (14 : ℚ) / 521, (13 : ℚ) / 231], (3408 : ℚ) / 11, ⟨619, 18, (7 : ℚ) / 11⟩⟩,
  ⟨4, 9, 456, (3575040 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (43 : ℚ) / 2296, (43 : ℚ) / 1722, (13 : ℚ) / 231], (40093 : ℚ) / 130, ⟨616, 18, (53 : ℚ) / 65⟩⟩,
  ⟨4, 9, 495, (3880800 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730, (6 : ℚ) / 251, (13 : ℚ) / 231], (40764 : ℚ) / 133, ⟨612, 18, (132 : ℚ) / 133⟩⟩,
  ⟨4, 9, 546, (4280640 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789, (7 : ℚ) / 410, (6 : ℚ) / 251, (13 : ℚ) / 231], (24979 : ℚ) / 82, ⟨609, 18, (10 : ℚ) / 41⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 5507, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730, (7 : ℚ) / 410, (6 : ℚ) / 251, (13 : ℚ) / 231], (57979 : ℚ) / 192, ⟨603, 18, (91 : ℚ) / 96⟩⟩,
  ⟨5, 8, 945, (2116800 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730, (7 : ℚ) / 410], (34815 : ℚ) / 112, ⟨621, 18, (39 : ℚ) / 56⟩⟩,
  ⟨5, 8, 1491, (3339840 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730, (7 : ℚ) / 410], (38941 : ℚ) / 124, ⟨628, 18, (5 : ℚ) / 62⟩⟩,
  ⟨5, 8, 2142, (4798080 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730, (5 : ℚ) / 122], (46567 : ℚ) / 150, ⟨620, 18, (67 : ℚ) / 75⟩⟩,
  ⟨5, 8, 5145, (11524800 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (13 : ℚ) / 569, (11 : ℚ) / 361], (27033 : ℚ) / 86, ⟨628, 18, (29 : ℚ) / 43⟩⟩,
  ⟨5, 8, 6075, (13608000 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (6 : ℚ) / 397, (8 : ℚ) / 397, (14 : ℚ) / 521], (34483 : ℚ) / 110, ⟨626, 18, (53 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5775, (12936000 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (43 : ℚ) / 2296, (43 : ℚ) / 1722], (13679 : ℚ) / 44, ⟨621, 18, (17 : ℚ) / 22⟩⟩,
  ⟨5, 8, 5775, (12936000 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730, (6 : ℚ) / 251], (74633 : ℚ) / 242, ⟨616, 18, (97 : ℚ) / 121⟩⟩,
  ⟨5, 8, 6435, (14414400 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789, (7 : ℚ) / 410, (6 : ℚ) / 251], (22075 : ℚ) / 72, ⟨613, 18, (7 : ℚ) / 36⟩⟩,
  ⟨5, 8, 7605, (17035200 : ℚ) / 787, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730, (7 : ℚ) / 410, (6 : ℚ) / 251], (35947 : ℚ) / 118, ⟨609, 18, (16 : ℚ) / 59⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730], (9553 : ℚ) / 31, ⟨616, 18, (10 : ℚ) / 31⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730], (30311 : ℚ) / 98, ⟨618, 18, (29 : ℚ) / 49⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (1 : ℚ) / 34], (39560 : ℚ) / 127, ⟨622, 18, (126 : ℚ) / 127⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (14 : ℚ) / 855, (5 : ℚ) / 229], (69137 : ℚ) / 224, ⟨617, 18, (33 : ℚ) / 112⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 278, (2 : ℚ) / 139, (8 : ℚ) / 417], (31871 : ℚ) / 104, ⟨612, 18, (47 : ℚ) / 52⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730], (20383 : ℚ) / 67, ⟨608, 18, (30 : ℚ) / 67⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789, (7 : ℚ) / 410], (34429 : ℚ) / 114, ⟨604, 18, (1 : ℚ) / 57⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730, (7 : ℚ) / 410], (28225 : ℚ) / 94, ⟨600, 18, (25 : ℚ) / 47⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227], (12055 : ℚ) / 41, ⟨588, 18, (2 : ℚ) / 41⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227], (30407 : ℚ) / 100, ⟨608, 18, (7 : ℚ) / 50⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (10 : ℚ) / 473], (14570 : ℚ) / 49, ⟨594, 18, (34 : ℚ) / 49⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 770, (6 : ℚ) / 385], (19119 : ℚ) / 64, ⟨597, 18, (15 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (13 : ℚ) / 1691, (9 : ℚ) / 878, (6 : ℚ) / 439], (24911 : ℚ) / 84, ⟨593, 18, (5 : ℚ) / 42⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789], (22381 : ℚ) / 76, ⟨588, 18, (37 : ℚ) / 38⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730], (13139 : ℚ) / 45, ⟨583, 18, (43 : ℚ) / 45⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466], (22349 : ℚ) / 78, ⟨573, 18, (2 : ℚ) / 39⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466], (30495 : ℚ) / 106, ⟨575, 18, (20 : ℚ) / 53⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 602], (39595 : ℚ) / 138, ⟨573, 18, (58 : ℚ) / 69⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 121, (4 : ℚ) / 363], (18031 : ℚ) / 62, ⟨581, 18, (20 : ℚ) / 31⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 921, (7 : ℚ) / 967, (5 : ℚ) / 518], (30593 : ℚ) / 106, ⟨577, 18, (12 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809], (40557 : ℚ) / 142, ⟨571, 18, (16 : ℚ) / 71⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (32333 : ℚ) / 120, ⟨538, 18, (53 : ℚ) / 60⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31339 : ℚ) / 114, ⟨549, 18, (46 : ℚ) / 57⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 191], (20351 : ℚ) / 74, ⟨550, 18, (1 : ℚ) / 37⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 518, (2 : ℚ) / 259], (17613 : ℚ) / 64, ⟨550, 18, (13 : ℚ) / 32⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451], (19291 : ℚ) / 70, ⟨551, 18, (6 : ℚ) / 35⟩⟩
]

theorem cells_14_G_baseLcm_i7_ok_p1 :
    (cells_14_G_baseLcm_i7.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i7_ok_p2 :
    (cells_14_G_baseLcm_i7.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i7_ok :
    cells_14_G_baseLcm_i7.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i7 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i7_ok_p1 cells_14_G_baseLcm_i7_ok_p2

def cells_14_G_baseLcm_i8 : List CellRow := [
  ⟨4, 9, 99, (2587200 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (11 : ℚ) / 207], (40289 : ℚ) / 130, ⟨619, 18, (54 : ℚ) / 65⟩⟩,
  ⟨4, 9, 315, (8232000 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242, (22 : ℚ) / 357], (13679 : ℚ) / 44, ⟨621, 18, (17 : ℚ) / 22⟩⟩,
  ⟨4, 9, 366, (9564800 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361, (22 : ℚ) / 357], (100971 : ℚ) / 326, ⟨619, 18, (74 : ℚ) / 163⟩⟩,
  ⟨4, 9, 405, (10584000 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (22 : ℚ) / 357], (17281 : ℚ) / 56, ⟨617, 18, (5 : ℚ) / 28⟩⟩,
  ⟨4, 9, 456, (11916800 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (22 : ℚ) / 357], (12301 : ℚ) / 40, ⟨615, 18, (1 : ℚ) / 20⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633, (22 : ℚ) / 357], (8873 : ℚ) / 29, ⟨611, 18, (27 : ℚ) / 29⟩⟩,
  ⟨4, 9, 546, (14268800 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185, (22 : ℚ) / 357], (11561 : ℚ) / 38, ⟨608, 18, (9 : ℚ) / 19⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 26393, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(2 : ℚ) / 3155, (5 : ℚ) / 1379, (6 : ℚ) / 1241, (8 : ℚ) / 1241, (32 : ℚ) / 3723, (35 : ℚ) / 3054, (9 : ℚ) / 578, (4 : ℚ) / 185, (22 : ℚ) / 357], (34969 : ℚ) / 116, ⟨602, 18, (53 : ℚ) / 58⟩⟩,
  ⟨5, 8, 945, (18522000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (22631 : ℚ) / 73, ⟨620, 18, (2 : ℚ) / 73⟩⟩,
  ⟨5, 8, 1491, (29223600 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (10649 : ℚ) / 34, ⟨626, 18, (7 : ℚ) / 17⟩⟩,
  ⟨5, 8, 2142, (41983200 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242], (48305 : ℚ) / 156, ⟨619, 18, (23 : ℚ) / 78⟩⟩,
  ⟨5, 8, 5145, (100842000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361], (104733 : ℚ) / 334, ⟨627, 18, (24 : ℚ) / 167⟩⟩,
  ⟨5, 8, 6075, (119070000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (41927 : ℚ) / 134, ⟨625, 18, (52 : ℚ) / 67⟩⟩,
  ⟨5, 8, 5775, (113190000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (18949 : ℚ) / 61, ⟨621, 18, (17 : ℚ) / 61⟩⟩,
  ⟨5, 8, 5775, (113190000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633], (57999 : ℚ) / 188, ⟨617, 18, (1 : ℚ) / 94⟩⟩,
  ⟨5, 8, 6435, (126126000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185], (50323 : ℚ) / 164, ⟨613, 18, (57 : ℚ) / 82⟩⟩,
  ⟨5, 8, 7605, (149058000 : ℚ) / 9901, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(2 : ℚ) / 3155, (5 : ℚ) / 1379, (6 : ℚ) / 1241, (8 : ℚ) / 1241, (32 : ℚ) / 3723, (35 : ℚ) / 3054, (9 : ℚ) / 578, (4 : ℚ) / 185], (18590 : ℚ) / 61, ⟨609, 18, (31 : ℚ) / 61⟩⟩,
  ⟨6, 7, 21875, (1715000000 : ℚ) / 19809, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (51697 : ℚ) / 168, ⟨615, 18, (37 : ℚ) / 84⟩⟩,
  ⟨6, 7, 25725, (672280000 : ℚ) / 6603, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (21311 : ℚ) / 69, ⟨617, 18, (49 : ℚ) / 69⟩⟩,
  ⟨6, 7, 84035, (6588344000 : ℚ) / 19809, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 633], (179177 : ℚ) / 576, ⟨622, 18, (41 : ℚ) / 288⟩⟩,
  ⟨6, 7, 77175, (672280000 : ℚ) / 2201, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (4 : ℚ) / 265, (16 : ℚ) / 795], (35153 : ℚ) / 114, ⟨616, 18, (41 : ℚ) / 57⟩⟩,
  ⟨6, 7, 76545, (666792000 : ℚ) / 2201, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (50259 : ℚ) / 164, ⟨612, 18, (75 : ℚ) / 82⟩⟩,
  ⟨6, 7, 77175, (672280000 : ℚ) / 2201, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1279, (7 : ℚ) / 746, (10 : ℚ) / 799, (40 : ℚ) / 2397], (14009 : ℚ) / 46, ⟨609, 18, (2 : ℚ) / 23⟩⟩,
  ⟨6, 7, 81081, (706305600 : ℚ) / 2201, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003], (11196 : ℚ) / 37, ⟨605, 18, (7 : ℚ) / 37⟩⟩,
  ⟨6, 7, 98865, (861224000 : ℚ) / 2201, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(2 : ℚ) / 3155, (5 : ℚ) / 1379, (6 : ℚ) / 1241, (8 : ℚ) / 1241, (32 : ℚ) / 3723, (35 : ℚ) / 3054, (9 : ℚ) / 578], (54731 : ℚ) / 182, ⟨601, 18, (40 : ℚ) / 91⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (53593 : ℚ) / 182, ⟨588, 18, (85 : ℚ) / 91⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (24361 : ℚ) / 80, ⟨609, 18, (1 : ℚ) / 40⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (10 : ℚ) / 509], (32773 : ℚ) / 110, ⟨595, 18, (48 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 363, (16 : ℚ) / 1089], (25163 : ℚ) / 84, ⟨599, 18, (5 : ℚ) / 42⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (24107 : ℚ) / 81, ⟨595, 18, (19 : ℚ) / 81⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661], (40817 : ℚ) / 138, ⟨591, 18, (38 : ℚ) / 69⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(2 : ℚ) / 3155, (5 : ℚ) / 1379, (6 : ℚ) / 1241, (8 : ℚ) / 1241, (32 : ℚ) / 3723, (35 : ℚ) / 3054], (43407 : ℚ) / 148, ⟨586, 18, (43 : ℚ) / 74⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (36685 : ℚ) / 128, ⟨573, 18, (13 : ℚ) / 64⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494], (4892 : ℚ) / 17, ⟨575, 18, (9 : ℚ) / 17⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (7 : ℚ) / 485], (1723 : ℚ) / 6, ⟨574, 18, (1 : ℚ) / 3⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 373, (4 : ℚ) / 373], (20093 : ℚ) / 69, ⟨582, 18, (28 : ℚ) / 69⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (2 : ℚ) / 377, (8 : ℚ) / 1131, (32 : ℚ) / 3393], (55507 : ℚ) / 192, ⟨578, 18, (19 : ℚ) / 96⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(2 : ℚ) / 3155, (4 : ℚ) / 1095, (7 : ℚ) / 1437, (24 : ℚ) / 3695, (32 : ℚ) / 3695], (43503 : ℚ) / 152, ⟨572, 18, (31 : ℚ) / 76⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (32333 : ℚ) / 120, ⟨538, 18, (53 : ℚ) / 60⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31339 : ℚ) / 114, ⟨549, 18, (46 : ℚ) / 57⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 769], (32457 : ℚ) / 118, ⟨550, 18, (7 : ℚ) / 59⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 868, (5 : ℚ) / 651], (16792 : ℚ) / 61, ⟨550, 18, (34 : ℚ) / 61⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025], [(2 : ℚ) / 3155, (2 : ℚ) / 537, (3 : ℚ) / 604, (1 : ℚ) / 151], (48519 : ℚ) / 176, ⟨551, 18, (31 : ℚ) / 88⟩⟩
]

theorem cells_14_G_baseLcm_i8_ok_p1 :
    (cells_14_G_baseLcm_i8.take 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i8_ok_p2 :
    (cells_14_G_baseLcm_i8.drop 21).all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  decide +kernel

theorem cells_14_G_baseLcm_i8_ok :
    cells_14_G_baseLcm_i8.all (checkCellRow 14 B_scen_14_G_baseLcm) = true :=
  StagedCells.list_all_of_split 21 cells_14_G_baseLcm_i8 (checkCellRow 14 B_scen_14_G_baseLcm) cells_14_G_baseLcm_i8_ok_p1 cells_14_G_baseLcm_i8_ok_p2

def tables_14_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (27 : ℚ) / 16, cells_14_G_baseLcm_i0⟩,
  ⟨(27 : ℚ) / 16, (7 : ℚ) / 4, cells_14_G_baseLcm_i1⟩,
  ⟨(7 : ℚ) / 4, (29 : ℚ) / 16, cells_14_G_baseLcm_i2⟩,
  ⟨(29 : ℚ) / 16, (31 : ℚ) / 16, cells_14_G_baseLcm_i3⟩,
  ⟨(31 : ℚ) / 16, (17 : ℚ) / 8, cells_14_G_baseLcm_i4⟩,
  ⟨(17 : ℚ) / 8, (5 : ℚ) / 2, cells_14_G_baseLcm_i5⟩,
  ⟨(5 : ℚ) / 2, (23 : ℚ) / 8, cells_14_G_baseLcm_i6⟩,
  ⟨(23 : ℚ) / 8, (27 : ℚ) / 8, cells_14_G_baseLcm_i7⟩,
  ⟨(27 : ℚ) / 8, (7 : ℚ), cells_14_G_baseLcm_i8⟩
]

theorem tables_14_G_baseLcm_cover :
    checkWCover 14 (tables_14_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_G_baseLcm_all_ok :
    ∀ t ∈ tables_14_G_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_G_baseLcm) = true := by
  intro t ht
  simp only [tables_14_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_14_G_baseLcm_i0_ok
  · exact cells_14_G_baseLcm_i1_ok
  · exact cells_14_G_baseLcm_i2_ok
  · exact cells_14_G_baseLcm_i3_ok
  · exact cells_14_G_baseLcm_i4_ok
  · exact cells_14_G_baseLcm_i5_ok
  · exact cells_14_G_baseLcm_i6_ok
  · exact cells_14_G_baseLcm_i7_ok
  · exact cells_14_G_baseLcm_i8_ok

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_15`
    (`D = 360360`, `B_scen = 314.3556`, `B_target = 314.3662`,
    `62` primes in `[17..347]`). -/
    theorem lonelyRunnerPosInt_W_14_G_baseLcm_p_gt_15 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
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
        315 16 396 10000 modulus_14_G_baseLcm_p_gt_15 primes_14_G_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/B211`
    (`D = 360360`, `B_scen = 314.3556`, `B_target = 314.3662`,
    `52` primes in `[211..521]`). -/
    theorem lonelyRunnerPosInt_W_14_G_baseLcm_B211 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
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
        315 1 63 100 modulus_14_G_baseLcm_B211 primes_14_G_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_G_baseLcm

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

theorem capAudit_11_r2_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 6 = some 15 := by
  decide +kernel

theorem capAudit_11_r2_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 8 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 9 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 10 = some 0 := by
  decide +kernel

theorem capAudit_11_r2_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 2 11 = some 0 := by
  decide +kernel

theorem capAudit_11_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 7 = some 97 := by
  decide +kernel

theorem capAudit_11_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 8 = some 105 := by
  decide +kernel

theorem capAudit_11_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 9 = some 127 := by
  decide +kernel

theorem capAudit_11_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 10 = some 135 := by
  decide +kernel

theorem capAudit_11_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 3 11 = some 157 := by
  decide +kernel

theorem capAudit_11_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps11 4 8 = some 1029 := by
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

theorem capAudit_12_r2_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 7 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 8 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 9 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 10 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 11 = some 0 := by
  decide +kernel

theorem capAudit_12_r2_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 2 12 = some 0 := by
  decide +kernel

theorem capAudit_12_r3_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 7 = some 60 := by
  decide +kernel

theorem capAudit_12_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 8 = some 63 := by
  decide +kernel

theorem capAudit_12_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 9 = some 75 := by
  decide +kernel

theorem capAudit_12_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 10 = some 81 := by
  decide +kernel

theorem capAudit_12_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 11 = some 93 := by
  decide +kernel

theorem capAudit_12_r3_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 3 12 = some 99 := by
  decide +kernel

theorem capAudit_12_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 4 9 = some 620 := by
  decide +kernel

theorem capAudit_12_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps12 5 6 = some 1785 := by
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

theorem capAudit_13_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 8 = some 63 := by
  decide +kernel

theorem capAudit_13_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 9 = some 60 := by
  decide +kernel

theorem capAudit_13_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 10 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 11 = some 63 := by
  decide +kernel

theorem capAudit_13_r3_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 12 = some 0 := by
  decide +kernel

theorem capAudit_13_r3_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 3 13 = some 0 := by
  decide +kernel

theorem capAudit_13_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 4 9 = some 516 := by
  decide +kernel

theorem capAudit_13_r4_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 4 10 = some 729 := by
  decide +kernel

theorem capAudit_13_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 5 6 = some 1345 := by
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

theorem capAudit_14_r3_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 8 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 9 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 10 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 11 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 12 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 13 = some 0 := by
  decide +kernel

theorem capAudit_14_r3_a14 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 3 14 = some 0 := by
  decide +kernel

theorem capAudit_14_r4_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 10 = some 405 := by
  decide +kernel

theorem capAudit_14_r4_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 11 = some 456 := by
  decide +kernel

theorem capAudit_14_r4_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 12 = some 495 := by
  decide +kernel

theorem capAudit_14_r4_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 13 = some 546 := by
  decide +kernel

theorem capAudit_14_r4_a14 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 4 14 = some 585 := by
  decide +kernel

theorem capAudit_14_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 5 6 = some 945 := by
  decide +kernel

theorem capAudit_14_r5_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 5 8 = some 2142 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 14`: `0`. -/
end OrbitAudits

end LonelyRunner.StagedCellsWLowG
