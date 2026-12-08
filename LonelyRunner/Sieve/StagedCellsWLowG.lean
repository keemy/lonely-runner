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

/-! ### `n = 11` (`k = 12`) Track `G` / `baseLcm` (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7118`, `9` intervals) -/

section Track_11_G_baseLcm

def B_scen_11_G_baseLcm : ℚ := (29531 : ℚ) / 170
def B_target_11_G_baseLcm : ℚ := (868559 : ℚ) / 5000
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
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 174 1 28 100 modulus_11_G_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_p_gt_12 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_p_gt_12 174 1 28 100 modulus_11_G_baseLcm_p_gt_12
    primes_11_G_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B47` (`34` primes, `[47..239]`). -/
def primes_11_G_baseLcm_B47 : List ℕ := [
  47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
  227, 239
]
def NQ_11_G_baseLcm_B47 : ℕ := 111883803498777647384936750664205739554097030596021950309939034180411481
def modulus_11_G_baseLcm_B47 : ℕ := 3101419032986116385510446728411783100439569688121728462591510027481006253320

theorem primes_11_G_baseLcm_B47_prod_eq : (primes_11_G_baseLcm_B47.prod : ℕ) = NQ_11_G_baseLcm_B47 := by decide +kernel

theorem primes_11_G_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 174 1 28 100 modulus_11_G_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B47 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B47 174 1 28 100 modulus_11_G_baseLcm_B47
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
    checkPrimeCert 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 174 1 28 100 modulus_11_G_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_G_baseLcm_B137 :
    (B_target_11_G_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_G_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_G_baseLcm primes_11_G_baseLcm_B137 174 1 28 100 modulus_11_G_baseLcm_B137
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
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (7 : ℚ) / 307, (9 : ℚ) / 296, (3 : ℚ) / 74], (8476 : ℚ) / 51, ⟨332, 18, (20 : ℚ) / 51⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 401, (8 : ℚ) / 401, (22 : ℚ) / 827, (10 : ℚ) / 257], (13352 : ℚ) / 81, ⟨329, 18, (55 : ℚ) / 81⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436, (1030225 : ℚ) / 9771876], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461, (10 : ℚ) / 257], (18431 : ℚ) / 114, ⟨323, 18, (20 : ℚ) / 57⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459], (20375 : ℚ) / 126, ⟨323, 18, (26 : ℚ) / 63⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (8 : ℚ) / 459], (12921 : ℚ) / 79, ⟨327, 18, (9 : ℚ) / 79⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145, (77 : ℚ) / 1772], (12492 : ℚ) / 77, ⟨324, 18, (36 : ℚ) / 77⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (7 : ℚ) / 298, (12 : ℚ) / 383], (32747 : ℚ) / 200, ⟨327, 18, (47 : ℚ) / 100⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 401, (8 : ℚ) / 401, (22 : ℚ) / 827], (15225 : ℚ) / 94, ⟨323, 18, (44 : ℚ) / 47⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276, (96721 : ℚ) / 1454436], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459, (12 : ℚ) / 461], (8099 : ℚ) / 51, ⟨317, 18, (31 : ℚ) / 51⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145], (9407 : ℚ) / 62, ⟨303, 18, (14 : ℚ) / 31⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (13 : ℚ) / 1145], (24378 : ℚ) / 155, ⟨314, 18, (86 : ℚ) / 155⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449, (15 : ℚ) / 521], (5818 : ℚ) / 37, ⟨314, 18, (18 : ℚ) / 37⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 329, (3 : ℚ) / 148], (21151 : ℚ) / 136, ⟨311, 18, (3 : ℚ) / 68⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604, (1225 : ℚ) / 30276], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402, (8 : ℚ) / 459], (4515 : ℚ) / 29, ⟨311, 18, (11 : ℚ) / 29⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449], (15763 : ℚ) / 106, ⟨297, 18, (22 : ℚ) / 53⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (22801 : ℚ) / 1954404], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 449], (11707 : ℚ) / 78, ⟨300, 18, (7 : ℚ) / 39⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 388], (3823 : ℚ) / 25, ⟨305, 18, (21 : ℚ) / 25⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (22801 : ℚ) / 1954404, (3721 : ℚ) / 161604], [(1 : ℚ) / 799, (5 : ℚ) / 536, (5 : ℚ) / 402], (5739 : ℚ) / 38, ⟨302, 18, (1 : ℚ) / 19⟩⟩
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
theorem cells_11_G_baseLcm_i2_ok :
            cells_11_G_baseLcm_i2.all (checkCellRow 11 B_scen_11_G_baseLcm) = true := by
          decide +kernel

def prevCells_11_G_baseLcm_i2_s2 : List CellRow := [
  ⟨2, 8, 15, (90750 : ℚ) / 2617, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (1087849 : ℚ) / 8749764, (1 : ℚ) / 4], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (10 : ℚ) / 393, (8 : ℚ) / 135, (24 : ℚ) / 191], (8245 : ℚ) / 47, ⟨350, 18, (40 : ℚ) / 47⟩⟩,
  ⟨3, 7, 97, (938960 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (9 : ℚ) / 248, (3 : ℚ) / 62], (5261 : ℚ) / 30, ⟨350, 18, (11 : ℚ) / 15⟩⟩,
  ⟨3, 7, 105, (1016400 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (9 : ℚ) / 364, (3 : ℚ) / 91, (4 : ℚ) / 91], (21673 : ℚ) / 124, ⟨349, 18, (35 : ℚ) / 62⟩⟩,
  ⟨3, 7, 127, (1229360 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (15 : ℚ) / 862, (10 : ℚ) / 431, (37 : ℚ) / 1196, (37 : ℚ) / 897], (11686 : ℚ) / 67, ⟨348, 18, (56 : ℚ) / 67⟩⟩,
  ⟨3, 7, 135, (1306800 : ℚ) / 2953, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (3 : ℚ) / 775, (5 : ℚ) / 404, (5 : ℚ) / 303, (9 : ℚ) / 409, (12 : ℚ) / 409, (16 : ℚ) / 409], (15863 : ℚ) / 92, ⟨344, 18, (39 : ℚ) / 46⟩⟩,
  ⟨3, 7, 157, (1519760 : ℚ) / 2953, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796, (1087849 : ℚ) / 8749764], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696, (9 : ℚ) / 427, (12 : ℚ) / 427, (16 : ℚ) / 427], (15458 : ℚ) / 91, ⟨339, 18, (67 : ℚ) / 91⟩⟩,
  ⟨4, 6, 55, (532400 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (10 : ℚ) / 393], (25437 : ℚ) / 160, ⟨317, 18, (77 : ℚ) / 80⟩⟩,
  ⟨4, 6, 600, (5808000 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59, (19 : ℚ) / 297], (9355 : ℚ) / 56, ⟨334, 18, (3 : ℚ) / 28⟩⟩,
  ⟨4, 6, 1029, (9960720 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (6 : ℚ) / 173, (8 : ℚ) / 173], (16451 : ℚ) / 98, ⟨335, 18, (36 : ℚ) / 49⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (3 : ℚ) / 134, (2 : ℚ) / 67, (8 : ℚ) / 201], (6181 : ℚ) / 37, ⟨334, 18, (4 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732, (19 : ℚ) / 493], (19059 : ℚ) / 115, ⟨331, 18, (53 : ℚ) / 115⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164, (64009 : ℚ) / 617796], [(1 : ℚ) / 900, (4 : ℚ) / 433, (16 : ℚ) / 1299, (1 : ℚ) / 59, (10 : ℚ) / 393, (19 : ℚ) / 493], (21811 : ℚ) / 134, ⟨325, 18, (36 : ℚ) / 67⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (25029 : ℚ) / 154, ⟨325, 18, (4 : ℚ) / 77⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (1 : ℚ) / 59], (23999 : ℚ) / 146, ⟨328, 18, (55 : ℚ) / 73⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (863041 : ℚ) / 13264164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719, (17 : ℚ) / 401], (41411 : ℚ) / 254, ⟨326, 18, (9 : ℚ) / 127⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (5 : ℚ) / 218, (10 : ℚ) / 327], (21063 : ℚ) / 128, ⟨329, 18, (7 : ℚ) / 64⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 479, (25 : ℚ) / 1283, (45 : ℚ) / 1732], (5047 : ℚ) / 31, ⟨325, 18, (19 : ℚ) / 31⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500, (863041 : ℚ) / 13264164], [(1 : ℚ) / 900, (4 : ℚ) / 433, (16 : ℚ) / 1299, (1 : ℚ) / 59, (10 : ℚ) / 393], (7193 : ℚ) / 45, ⟨319, 18, (31 : ℚ) / 45⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719], (11277 : ℚ) / 74, ⟨304, 18, (29 : ℚ) / 37⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 719], (19585 : ℚ) / 124, ⟨315, 18, (55 : ℚ) / 62⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068, (8 : ℚ) / 285], (2527 : ℚ) / 16, ⟨315, 18, (7 : ℚ) / 8⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (3 : ℚ) / 775, (8 : ℚ) / 539, (17 : ℚ) / 859], (16092 : ℚ) / 103, ⟨312, 18, (48 : ℚ) / 103⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444, (43681 : ℚ) / 1102500], [(1 : ℚ) / 900, (4 : ℚ) / 433, (16 : ℚ) / 1299, (1 : ℚ) / 59], (5951 : ℚ) / 38, ⟨313, 18, (4 : ℚ) / 19⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068], (11941 : ℚ) / 80, ⟨298, 18, (21 : ℚ) / 40⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (90601 : ℚ) / 7851204], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 1068], (11449 : ℚ) / 76, ⟨301, 18, (11 : ℚ) / 38⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (208849 : ℚ) / 41912676, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (3 : ℚ) / 775, (7 : ℚ) / 396], (4144 : ℚ) / 27, ⟨306, 18, (26 : ℚ) / 27⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (90601 : ℚ) / 7851204, (6561 : ℚ) / 289444], [(1 : ℚ) / 900, (4 : ℚ) / 433, (16 : ℚ) / 1299], (17911 : ℚ) / 118, ⟨303, 18, (34 : ℚ) / 59⟩⟩
]

theorem prevCells_11_G_baseLcm_i2_s2_ok :
    prevCells_11_G_baseLcm_i2_s2.all (checkCellRow 11 ((8245 : ℚ) / 47)) = true := by
  decide +kernel

def lam_11_G_baseLcm_i2_s2 : List (ℕ × ℚ) := [(2, (14891443614519748 : ℚ)), (3, (10390547339964762 : ℚ)), (4, (2045509104825704 : ℚ)), (5, (850003300213200 : ℚ)), (6, (191367085218750 : ℚ)), (7, (62909707975715 : ℚ))]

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
  ⟨1, 10, 141, 1, (72361 : ℚ) / 57790404, (1 : ℚ), ⟨328, 18, (9 : ℚ) / 73⟩⟩
]

theorem dmaxW_11_G_baseLcm_i2_s2_ok :
    dmaxW_11_G_baseLcm_i2_s2.all (checkDmaxWitnessCellRowQ 128 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_G_baseLcm lam_11_G_baseLcm_i2_s2) = true := by
  decide +kernel

def B_prior_11_G_baseLcm_i2_s2 : ℚ := (8245 : ℚ) / 47

def pdW_11_G_baseLcm_i2_s2 : List PddWitness := [
  ⟨1, 9, 141, (2 : ℚ), ⟨348, 18, (13 : ℚ) / 25⟩, 176, 1, 57, 100⟩,
  ⟨8, 2, 63, (206 : ℚ), ⟨341, 18, (27 : ℚ) / 35⟩, 176, 1, 57, 100⟩,
  ⟨8, 3, 63, (597 : ℚ), ⟨337, 18, (6 : ℚ) / 85⟩, 176, 1, 57, 100⟩,
  ⟨9, 2, 6, (208 : ℚ), ⟨341, 18, (51 : ℚ) / 67⟩, 176, 1, 57, 100⟩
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
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (11 : ℚ) / 497, (17 : ℚ) / 576, (17 : ℚ) / 432], (6509 : ℚ) / 39, ⟨333, 18, (31 : ℚ) / 39⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 413, (8 : ℚ) / 413, (32 : ℚ) / 1239, (15 : ℚ) / 398], (80765 : ℚ) / 488, ⟨331, 18, (1 : ℚ) / 244⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996, (255025 : ℚ) / 2490084], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771, (11 : ℚ) / 435, (15 : ℚ) / 398], (6335 : ℚ) / 39, ⟨324, 18, (34 : ℚ) / 39⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771], (8597 : ℚ) / 53, ⟨324, 18, (22 : ℚ) / 53⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (13 : ℚ) / 771], (14109 : ℚ) / 86, ⟨328, 18, (5 : ℚ) / 43⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539, (11 : ℚ) / 261], (11065 : ℚ) / 68, ⟨325, 18, (15 : ℚ) / 34⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (5 : ℚ) / 219, (13 : ℚ) / 427], (17083 : ℚ) / 104, ⟨328, 18, (27 : ℚ) / 52⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 413, (8 : ℚ) / 413, (32 : ℚ) / 1239], (28917 : ℚ) / 178, ⟨324, 18, (81 : ℚ) / 89⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436, (841 : ℚ) / 12996], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771, (11 : ℚ) / 435], (32356 : ℚ) / 203, ⟨318, 18, (158 : ℚ) / 203⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539], (17029 : ℚ) / 112, ⟨304, 18, (5 : ℚ) / 56⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (6 : ℚ) / 539], (8983 : ℚ) / 57, ⟨315, 18, (11 : ℚ) / 57⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311, (11 : ℚ) / 393], (3625 : ℚ) / 23, ⟨315, 18, (5 : ℚ) / 23⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 339, (6 : ℚ) / 305], (11533 : ℚ) / 74, ⟨311, 18, (26 : ℚ) / 37⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236, (697225 : ℚ) / 17690436], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411, (13 : ℚ) / 771], (4059 : ℚ) / 26, ⟨312, 18, (3 : ℚ) / 13⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311], (9084 : ℚ) / 61, ⟨297, 18, (51 : ℚ) / 61⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (625 : ℚ) / 54756], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (2 : ℚ) / 311], (57565 : ℚ) / 383, ⟨300, 18, (230 : ℚ) / 383⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (14 : ℚ) / 797], (34287 : ℚ) / 224, ⟨306, 18, (15 : ℚ) / 112⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (625 : ℚ) / 54756, (8281 : ℚ) / 367236], [(1 : ℚ) / 799, (5 : ℚ) / 548, (5 : ℚ) / 411], (9530 : ℚ) / 63, ⟨302, 18, (34 : ℚ) / 63⟩⟩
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
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (40 : ℚ) / 1841, (27 : ℚ) / 932, (9 : ℚ) / 233], (55213 : ℚ) / 330, ⟨334, 18, (103 : ℚ) / 165⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 771, (9 : ℚ) / 473, (12 : ℚ) / 473, (22 : ℚ) / 595], (5143 : ℚ) / 31, ⟨331, 18, (25 : ℚ) / 31⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556, (1014049 : ℚ) / 10074276], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241, (9 : ℚ) / 362, (22 : ℚ) / 595], (1629 : ℚ) / 10, ⟨325, 18, (4 : ℚ) / 5⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241], (20477 : ℚ) / 126, ⟨325, 18, (2 : ℚ) / 63⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (4 : ℚ) / 241], (38133 : ℚ) / 232, ⟨328, 18, (85 : ℚ) / 116⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917, (8 : ℚ) / 193], (9619 : ℚ) / 59, ⟨326, 18, (4 : ℚ) / 59⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (7 : ℚ) / 312, (7 : ℚ) / 234], (6747 : ℚ) / 41, ⟨329, 18, (5 : ℚ) / 41⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 771, (9 : ℚ) / 473, (12 : ℚ) / 473], (34015 : ℚ) / 209, ⟨325, 18, (105 : ℚ) / 209⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356, (855625 : ℚ) / 13439556], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241, (9 : ℚ) / 362], (37381 : ℚ) / 234, ⟨319, 18, (58 : ℚ) / 117⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917], (23449 : ℚ) / 154, ⟨304, 18, (41 : ℚ) / 77⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (10 : ℚ) / 917], (1736 : ℚ) / 11, ⟨315, 18, (7 : ℚ) / 11⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793, (11 : ℚ) / 400], (11047 : ℚ) / 70, ⟨315, 18, (22 : ℚ) / 35⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (26 : ℚ) / 1795, (9 : ℚ) / 466], (20911 : ℚ) / 134, ⟨312, 18, (7 : ℚ) / 67⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956, (169 : ℚ) / 4356], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919, (4 : ℚ) / 241], (3284 : ℚ) / 21, ⟨312, 18, (16 : ℚ) / 21⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793], (28017 : ℚ) / 188, ⟨298, 18, (5 : ℚ) / 94⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (89401 : ℚ) / 7918596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (5 : ℚ) / 793], (13988 : ℚ) / 93, ⟨300, 18, (76 : ℚ) / 93⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 523], (7659 : ℚ) / 50, ⟨306, 18, (9 : ℚ) / 25⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (89401 : ℚ) / 7918596, (525625 : ℚ) / 23677956], [(1 : ℚ) / 799, (5 : ℚ) / 557, (11 : ℚ) / 919], (11813 : ℚ) / 78, ⟨302, 18, (35 : ℚ) / 39⟩⟩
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
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 324, (7 : ℚ) / 243, (28 : ℚ) / 729], (6196 : ℚ) / 37, ⟨334, 18, (34 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 638, (6 : ℚ) / 319, (8 : ℚ) / 319, (22 : ℚ) / 593], (4484 : ℚ) / 27, ⟨332, 18, (4 : ℚ) / 27⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684, (253009 : ℚ) / 2528100], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361, (30 : ℚ) / 1231, (22 : ℚ) / 593], (19573 : ℚ) / 120, ⟨326, 18, (13 : ℚ) / 60⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361], (8783 : ℚ) / 54, ⟨325, 18, (8 : ℚ) / 27⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (6 : ℚ) / 361], (62016 : ℚ) / 377, ⟨328, 18, (376 : ℚ) / 377⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652, (18 : ℚ) / 439], (17466 : ℚ) / 107, ⟨326, 18, (50 : ℚ) / 107⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (9 : ℚ) / 406, (6 : ℚ) / 203], (15651 : ℚ) / 95, ⟨329, 18, (47 : ℚ) / 95⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 638, (6 : ℚ) / 319, (8 : ℚ) / 319], (13687 : ℚ) / 84, ⟨325, 18, (37 : ℚ) / 42⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100, (851929 : ℚ) / 13527684], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361, (30 : ℚ) / 1231], (31675 : ℚ) / 198, ⟨319, 18, (94 : ℚ) / 99⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652], (4877 : ℚ) / 32, ⟨304, 18, (13 : ℚ) / 16⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (7 : ℚ) / 652], (33803 : ℚ) / 214, ⟨315, 18, (98 : ℚ) / 107⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961, (9 : ℚ) / 329], (23053 : ℚ) / 146, ⟨315, 18, (58 : ℚ) / 73⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (7 : ℚ) / 486, (14 : ℚ) / 729], (5464 : ℚ) / 35, ⟨312, 18, (8 : ℚ) / 35⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876, (76729 : ℚ) / 1988100], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169, (6 : ℚ) / 361], (75745 : ℚ) / 484, ⟨312, 18, (241 : ℚ) / 242⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961], (9243 : ℚ) / 62, ⟨298, 18, (5 : ℚ) / 31⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (39601 : ℚ) / 3526884], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (6 : ℚ) / 961], (10081 : ℚ) / 67, ⟨300, 18, (62 : ℚ) / 67⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 471], (20689 : ℚ) / 135, ⟨306, 18, (68 : ℚ) / 135⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (39601 : ℚ) / 3526884, (58081 : ℚ) / 2643876], [(1 : ℚ) / 799, (3 : ℚ) / 338, (2 : ℚ) / 169], (11368 : ℚ) / 75, ⟨303, 18, (11 : ℚ) / 75⟩⟩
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
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (8 : ℚ) / 399, (5 : ℚ) / 187, (20 : ℚ) / 561], (46281 : ℚ) / 274, ⟨337, 18, (112 : ℚ) / 137⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 685, (12 : ℚ) / 685, (5 : ℚ) / 214, (14 : ℚ) / 407], (9892 : ℚ) / 59, ⟨335, 18, (19 : ℚ) / 59⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500, (247009 : ℚ) / 2643876], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454, (9 : ℚ) / 392, (14 : ℚ) / 407], (56759 : ℚ) / 344, ⟨329, 18, (171 : ℚ) / 172⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454], (16223 : ℚ) / 99, ⟨327, 18, (73 : ℚ) / 99⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (7 : ℚ) / 454], (9446 : ℚ) / 57, ⟨331, 18, (25 : ℚ) / 57⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311, (16 : ℚ) / 417], (21866 : ℚ) / 133, ⟨328, 18, (108 : ℚ) / 133⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (5 : ℚ) / 243, (9 : ℚ) / 328], (13097 : ℚ) / 79, ⟨331, 18, (45 : ℚ) / 79⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (9 : ℚ) / 685, (12 : ℚ) / 685, (5 : ℚ) / 214], (24945 : ℚ) / 152, ⟨328, 18, (17 : ℚ) / 76⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716, (829921 : ℚ) / 14062500], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454, (9 : ℚ) / 392], (15499 : ℚ) / 96, ⟨322, 18, (43 : ℚ) / 48⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311], (17926 : ℚ) / 117, ⟨306, 18, (50 : ℚ) / 117⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (3 : ℚ) / 311], (10161 : ℚ) / 64, ⟨317, 18, (17 : ℚ) / 32⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (10 : ℚ) / 399], (13005 : ℚ) / 82, ⟨317, 18, (8 : ℚ) / 41⟩⟩,
  ⟨6, 4, 177147, (428695740 : ℚ) / 323, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 601, (3 : ℚ) / 169], (8163 : ℚ) / 52, ⟨313, 18, (25 : ℚ) / 26⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500, (167281 : ℚ) / 4639716], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174, (7 : ℚ) / 454], (2207 : ℚ) / 14, ⟨315, 18, (2 : ℚ) / 7⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (18961 : ℚ) / 127, ⟨298, 18, (76 : ℚ) / 127⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500], (37369 : ℚ) / 248, ⟨301, 18, (45 : ℚ) / 124⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (11 : ℚ) / 703], (9837 : ℚ) / 64, ⟨307, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (6241 : ℚ) / 302500], [(1 : ℚ) / 799, (7 : ℚ) / 843, (13 : ℚ) / 1174], (14469 : ℚ) / 95, ⟨304, 18, (58 : ℚ) / 95⟩⟩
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
  ⟨4, 6, 1323, (21344400 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (351649 : ℚ) / 32012964, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (3 : ℚ) / 500, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (12098 : ℚ) / 71, ⟨340, 18, (56 : ℚ) / 71⟩⟩,
  ⟨4, 6, 1701, (27442800 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (208849 : ℚ) / 41912676, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (6 : ℚ) / 1609, (8 : ℚ) / 677, (11 : ℚ) / 698, (17 : ℚ) / 809, (2 : ℚ) / 67], (27805 : ℚ) / 164, ⟨339, 18, (7 : ℚ) / 82⟩⟩,
  ⟨4, 6, 1701, (27442800 : ℚ) / 4261, [(72361 : ℚ) / 57790404, (351649 : ℚ) / 32012964, (499849 : ℚ) / 24740676, (648025 : ℚ) / 19236996, (797449 : ℚ) / 14884164, (237169 : ℚ) / 2842596], [(1 : ℚ) / 799, (5 : ℚ) / 634, (10 : ℚ) / 951, (10 : ℚ) / 713, (7 : ℚ) / 352, (2 : ℚ) / 67], (17703 : ℚ) / 106, ⟨334, 18, (1 : ℚ) / 53⟩⟩,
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
    (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7118`,
    `38` primes in `[13..199]`). -/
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
        174 1 28 100 modulus_11_G_baseLcm_p_gt_12 primes_11_G_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B47`
    (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7118`,
    `34` primes in `[47..239]`). -/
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
        174 1 28 100 modulus_11_G_baseLcm_B47 primes_11_G_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `G/baseLcm/B137`
    (`D = 27720`, `B_scen = 173.7118`, `B_target = 173.7118`,
    `31` primes in `[137..311]`). -/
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
        174 1 28 100 modulus_11_G_baseLcm_B137 primes_11_G_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_11 tables_11_G_baseLcm_cover tables_11_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_G_baseLcm

/-! ### `n = 12` (`k = 13`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 214.5479`, `B_target = 214.5499`, `14` intervals) -/

section Track_12_G_baseLcm

def B_scen_12_G_baseLcm : ℚ := (15662 : ℚ) / 73
def B_target_12_G_baseLcm : ℚ := (2145499 : ℚ) / 10000
theorem B_scen_le_target_12_G_baseLcm : B_scen_12_G_baseLcm ≤ B_target_12_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_13` (`44` primes, `[17..241]`). -/
def primes_12_G_baseLcm_p_gt_13 : List ℕ := [
  17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 241
]
def NQ_12_G_baseLcm_p_gt_13 : ℕ := 5516373841356811790852243635052676442371945135928198897516970925202330193586547429706107
def modulus_12_G_baseLcm_p_gt_13 : ℕ := 1987880477471340696951514516327582482773154149183085754709215642605911708560848231768892718520

theorem primes_12_G_baseLcm_p_gt_13_prod_eq : (primes_12_G_baseLcm_p_gt_13.prod : ℕ) = NQ_12_G_baseLcm_p_gt_13 := by decide +kernel

theorem primes_12_G_baseLcm_p_gt_13_primeCert_ok :
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 215 1 45 100 modulus_12_G_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_p_gt_13 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_p_gt_13 215 1 45 100 modulus_12_G_baseLcm_p_gt_13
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
    checkPrimeCert 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 215 1 45 100 modulus_12_G_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_G_baseLcm_B157 :
    (B_target_12_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_G_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_G_baseLcm primes_12_G_baseLcm_B157 215 1 45 100 modulus_12_G_baseLcm_B157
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (324900 : ℚ) / 2900209], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 317, (11 : ℚ) / 523, (17 : ℚ) / 606, (13 : ℚ) / 339], (42269 : ℚ) / 202, ⟨418, 18, (51 : ℚ) / 101⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 269, (3 : ℚ) / 65], (12723 : ℚ) / 62, ⟨410, 18, (13 : ℚ) / 31⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608, (7 : ℚ) / 269, (3 : ℚ) / 65], (17397 : ℚ) / 86, ⟨404, 18, (25 : ℚ) / 43⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608], (13274 : ℚ) / 65, ⟨408, 18, (28 : ℚ) / 65⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (11 : ℚ) / 608], (18951 : ℚ) / 92, ⟨411, 18, (45 : ℚ) / 46⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481, (3 : ℚ) / 68], (16579 : ℚ) / 80, ⟨414, 18, (19 : ℚ) / 40⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (13 : ℚ) / 536, (13 : ℚ) / 402], (26905 : ℚ) / 128, ⟨420, 18, (25 : ℚ) / 64⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 317, (11 : ℚ) / 523, (17 : ℚ) / 606], (21635 : ℚ) / 104, ⟨416, 18, (3 : ℚ) / 52⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423, (7 : ℚ) / 269], (18869 : ℚ) / 92, ⟨410, 18, (9 : ℚ) / 46⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481, (1127844 : ℚ) / 15311569], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608, (7 : ℚ) / 269], (6257 : ℚ) / 31, ⟨403, 18, (21 : ℚ) / 31⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481], (27951 : ℚ) / 142, ⟨393, 18, (48 : ℚ) / 71⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (6 : ℚ) / 481], (6661 : ℚ) / 33, ⟨403, 18, (23 : ℚ) / 33⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693, (7 : ℚ) / 229], (88129 : ℚ) / 434, ⟨406, 18, (27 : ℚ) / 217⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (11 : ℚ) / 661, (15 : ℚ) / 676], (17067 : ℚ) / 85, ⟨401, 18, (49 : ℚ) / 85⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423], (14944 : ℚ) / 75, ⟨398, 18, (38 : ℚ) / 75⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881, (14884 : ℚ) / 312481], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481, (11 : ℚ) / 608], (33319 : ℚ) / 170, ⟨391, 18, (84 : ℚ) / 85⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693], (10392 : ℚ) / 55, ⟨377, 18, (49 : ℚ) / 55⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (14 : ℚ) / 1693], (10559 : ℚ) / 54, ⟨391, 18, (2 : ℚ) / 27⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817, (5 : ℚ) / 241], (22217 : ℚ) / 116, ⟨383, 18, (3 : ℚ) / 58⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 91, (4 : ℚ) / 273], (3638 : ℚ) / 19, ⟨382, 18, (18 : ℚ) / 19⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625, (770884 : ℚ) / 26101881], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089, (6 : ℚ) / 481], (45587 : ℚ) / 236, ⟨386, 18, (39 : ℚ) / 118⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817], (13697 : ℚ) / 76, ⟨360, 18, (17 : ℚ) / 38⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (396900 : ℚ) / 45171841], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 817], (19841 : ℚ) / 104, ⟨381, 18, (29 : ℚ) / 52⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (22 : ℚ) / 1671], (3907 : ℚ) / 21, ⟨372, 18, (2 : ℚ) / 21⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (396900 : ℚ) / 45171841, (145924 : ℚ) / 8555625], [(1 : ℚ) / 1015, (4 : ℚ) / 581, (10 : ℚ) / 1089], (37143 : ℚ) / 194, ⟨382, 18, (89 : ℚ) / 97⟩⟩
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (5189284 : ℚ) / 46580625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (7 : ℚ) / 446, (9 : ℚ) / 430, (6 : ℚ) / 215, (13 : ℚ) / 341], (4817 : ℚ) / 23, ⟨418, 18, (20 : ℚ) / 23⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481, (10 : ℚ) / 383, (33 : ℚ) / 709], (21355 : ℚ) / 104, ⟨410, 18, (35 : ℚ) / 52⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383, (33 : ℚ) / 709], (17005 : ℚ) / 84, ⟨404, 18, (37 : ℚ) / 42⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335], (7156 : ℚ) / 35, ⟨408, 18, (32 : ℚ) / 35⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (6 : ℚ) / 335], (43721 : ℚ) / 212, ⟨412, 18, (49 : ℚ) / 106⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059, (7 : ℚ) / 159], (10579 : ℚ) / 51, ⟨414, 18, (44 : ℚ) / 51⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (9 : ℚ) / 373, (12 : ℚ) / 373], (22717 : ℚ) / 108, ⟨420, 18, (37 : ℚ) / 54⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (7 : ℚ) / 446, (9 : ℚ) / 430, (6 : ℚ) / 215], (29561 : ℚ) / 142, ⟨416, 18, (25 : ℚ) / 71⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481, (10 : ℚ) / 383], (14164 : ℚ) / 69, ⟨410, 18, (38 : ℚ) / 69⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225, (4502884 : ℚ) / 61449921], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335, (10 : ℚ) / 383], (10304 : ℚ) / 51, ⟨404, 18, (4 : ℚ) / 51⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059], (10048 : ℚ) / 51, ⟨394, 18, (2 : ℚ) / 51⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (13 : ℚ) / 1059], (13536 : ℚ) / 67, ⟨404, 18, (4 : ℚ) / 67⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243, (15 : ℚ) / 497], (13616 : ℚ) / 67, ⟨406, 18, (30 : ℚ) / 67⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (4 : ℚ) / 243, (9 : ℚ) / 410], (24519 : ℚ) / 122, ⟨401, 18, (58 : ℚ) / 61⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1806, (7 : ℚ) / 499, (9 : ℚ) / 481], (24333 : ℚ) / 122, ⟨398, 18, (55 : ℚ) / 61⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721, (948676 : ℚ) / 20115225], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059, (6 : ℚ) / 335], (23742 : ℚ) / 121, ⟨392, 18, (52 : ℚ) / 121⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243], (18525 : ℚ) / 98, ⟨378, 18, (3 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (2 : ℚ) / 243], (8803 : ℚ) / 45, ⟨391, 18, (11 : ℚ) / 45⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031, (9 : ℚ) / 439], (26065 : ℚ) / 136, ⟨383, 18, (21 : ℚ) / 68⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (19 : ℚ) / 1749, (26 : ℚ) / 1795], (16287 : ℚ) / 85, ⟨383, 18, (19 : ℚ) / 85⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369, (191844 : ℚ) / 6558721], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219, (13 : ℚ) / 1059], (24359 : ℚ) / 126, ⟨386, 18, (41 : ℚ) / 63⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031], (10276 : ℚ) / 57, ⟨360, 18, (32 : ℚ) / 57⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1582564 : ℚ) / 181037025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 1031], (24427 : ℚ) / 128, ⟨381, 18, (43 : ℚ) / 64⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 688], (10793 : ℚ) / 58, ⟨372, 18, (5 : ℚ) / 29⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1582564 : ℚ) / 181037025, (2328676 : ℚ) / 137194369], [(1 : ℚ) / 1015, (1 : ℚ) / 146, (2 : ℚ) / 219], (34091 : ℚ) / 178, ⟨383, 18, (4 : ℚ) / 89⟩⟩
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (1295044 : ℚ) / 11689561], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (7 : ℚ) / 451, (16 : ℚ) / 773, (47 : ℚ) / 1703, (7 : ℚ) / 183], (16564 : ℚ) / 79, ⟨419, 18, (27 : ℚ) / 79⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215, (11 : ℚ) / 430, (7 : ℚ) / 148], (20957 : ℚ) / 102, ⟨410, 18, (47 : ℚ) / 51⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393, (11 : ℚ) / 430, (7 : ℚ) / 148], (21272 : ℚ) / 105, ⟨405, 18, (19 : ℚ) / 105⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393], (27417 : ℚ) / 134, ⟨409, 18, (14 : ℚ) / 67⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (7 : ℚ) / 393], (16923 : ℚ) / 82, ⟨412, 18, (31 : ℚ) / 41⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573, (21 : ℚ) / 484], (26577 : ℚ) / 128, ⟨415, 18, (17 : ℚ) / 64⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (19 : ℚ) / 797, (37 : ℚ) / 1164], (40851 : ℚ) / 194, ⟨421, 18, (14 : ℚ) / 97⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (7 : ℚ) / 451, (16 : ℚ) / 773, (47 : ℚ) / 1703], (24595 : ℚ) / 118, ⟨416, 18, (51 : ℚ) / 59⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215, (11 : ℚ) / 430], (23632 : ℚ) / 115, ⟨410, 18, (114 : ℚ) / 115⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289, (4485924 : ℚ) / 61858225], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393, (11 : ℚ) / 430], (97097 : ℚ) / 480, ⟨404, 18, (137 : ℚ) / 240⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573], (2957 : ℚ) / 15, ⟨394, 18, (4 : ℚ) / 15⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (7 : ℚ) / 573], (29513 : ℚ) / 146, ⟨404, 18, (21 : ℚ) / 73⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343, (10 : ℚ) / 333], (11997 : ℚ) / 59, ⟨406, 18, (40 : ℚ) / 59⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (17 : ℚ) / 1038, (9 : ℚ) / 412], (2212 : ℚ) / 11, ⟨402, 18, (2 : ℚ) / 11⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 860, (3 : ℚ) / 215, (4 : ℚ) / 215], (16363 : ℚ) / 82, ⟨399, 18, (4 : ℚ) / 41⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049, (3786916 : ℚ) / 80694289], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573, (7 : ℚ) / 393], (12762 : ℚ) / 65, ⟨392, 18, (44 : ℚ) / 65⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343], (4917 : ℚ) / 26, ⟨378, 18, (3 : ℚ) / 13⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (11 : ℚ) / 1343], (27399 : ℚ) / 140, ⟨391, 18, (29 : ℚ) / 70⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665, (1 : ℚ) / 49], (15339 : ℚ) / 80, ⟨383, 18, (19 : ℚ) / 40⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 833, (5 : ℚ) / 347], (7092 : ℚ) / 37, ⟨383, 18, (13 : ℚ) / 37⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769, (3062500 : ℚ) / 105206049], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761, (7 : ℚ) / 573], (19535 : ℚ) / 101, ⟨386, 18, (84 : ℚ) / 101⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665], (18755 : ℚ) / 104, ⟨360, 18, (35 : ℚ) / 52⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (98596 : ℚ) / 11336689], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 1665], (22907 : ℚ) / 120, ⟨381, 18, (47 : ℚ) / 60⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 923], (12098 : ℚ) / 65, ⟨372, 18, (16 : ℚ) / 65⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (98596 : ℚ) / 11336689, (580644 : ℚ) / 34374769], [(1 : ℚ) / 1015, (4 : ℚ) / 587, (16 : ℚ) / 1761], (19350 : ℚ) / 101, ⟨383, 18, (17 : ℚ) / 101⟩⟩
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (20164 : ℚ) / 184041], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 583, (7 : ℚ) / 340, (7 : ℚ) / 255, (11 : ℚ) / 294], (13974593 : ℚ) / 66560, ⟨419, 20, (30273 : ℚ) / 33280⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189, (10 : ℚ) / 393, (39 : ℚ) / 818], (32887 : ℚ) / 160, ⟨411, 18, (7 : ℚ) / 80⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395, (10 : ℚ) / 393, (39 : ℚ) / 818], (23515 : ℚ) / 116, ⟨405, 18, (25 : ℚ) / 58⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395], (7781 : ℚ) / 38, ⟨409, 18, (10 : ℚ) / 19⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (7 : ℚ) / 395], (11153 : ℚ) / 54, ⟨413, 18, (2 : ℚ) / 27⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572, (6 : ℚ) / 139], (36987 : ℚ) / 178, ⟨415, 18, (52 : ℚ) / 89⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (8 : ℚ) / 337, (12 : ℚ) / 379], (32457 : ℚ) / 154, ⟨421, 18, (40 : ℚ) / 77⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 583, (7 : ℚ) / 340, (7 : ℚ) / 255], (45471 : ℚ) / 218, ⟨417, 18, (18 : ℚ) / 109⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189, (10 : ℚ) / 393], (29199 : ℚ) / 142, ⟨411, 18, (18 : ℚ) / 71⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001, (1119364 : ℚ) / 15515721], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395, (10 : ℚ) / 393], (4859 : ℚ) / 24, ⟨404, 18, (11 : ℚ) / 12⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572], (21107 : ℚ) / 107, ⟨394, 18, (56 : ℚ) / 107⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (7 : ℚ) / 572], (27509 : ℚ) / 136, ⟨404, 18, (37 : ℚ) / 68⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743, (8 : ℚ) / 267], (11599 : ℚ) / 57, ⟨406, 18, (56 : ℚ) / 57⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (3 : ℚ) / 184, (1 : ℚ) / 46], (55129 : ℚ) / 274, ⟨402, 18, (55 : ℚ) / 137⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189], (17569 : ℚ) / 88, ⟨399, 18, (13 : ℚ) / 44⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225, (236196 : ℚ) / 5058001], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572, (7 : ℚ) / 395], (14343 : ℚ) / 73, ⟨392, 18, (70 : ℚ) / 73⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743], (21575 : ℚ) / 114, ⟨378, 18, (29 : ℚ) / 57⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (6 : ℚ) / 743], (57187 : ℚ) / 292, ⟨391, 18, (101 : ℚ) / 146⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 443], (64451 : ℚ) / 336, ⟨383, 18, (107 : ℚ) / 168⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (12 : ℚ) / 1117, (5 : ℚ) / 349], (33747 : ℚ) / 176, ⟨383, 18, (43 : ℚ) / 88⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961, (763876 : ℚ) / 26368225], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667, (7 : ℚ) / 572], (3677 : ℚ) / 19, ⟨387, 18, (1 : ℚ) / 19⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (7396 : ℚ) / 41, ⟨360, 18, (32 : ℚ) / 41⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (10502 : ℚ) / 55, ⟨381, 18, (49 : ℚ) / 55⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (10 : ℚ) / 779], (53253 : ℚ) / 286, ⟨372, 18, (57 : ℚ) / 143⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (36100 : ℚ) / 2157961], [(1 : ℚ) / 1015, (4 : ℚ) / 593, (6 : ℚ) / 667], (11694 : ℚ) / 61, ⟨383, 18, (25 : ℚ) / 61⟩⟩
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (5152900 : ℚ) / 47293129], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (7 : ℚ) / 456, (7 : ℚ) / 342, (14 : ℚ) / 513, (10 : ℚ) / 269], (6513 : ℚ) / 31, ⟨420, 18, (6 : ℚ) / 31⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (6 : ℚ) / 235, (11 : ℚ) / 229], (15631 : ℚ) / 76, ⟨411, 18, (13 : ℚ) / 38⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57, (6 : ℚ) / 235, (11 : ℚ) / 229], (26779 : ℚ) / 132, ⟨405, 18, (49 : ℚ) / 66⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57], (13324 : ℚ) / 65, ⟨409, 18, (63 : ℚ) / 65⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (1 : ℚ) / 57], (5996 : ℚ) / 29, ⟨413, 18, (15 : ℚ) / 29⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163, (9 : ℚ) / 209], (32027 : ℚ) / 154, ⟨415, 18, (72 : ℚ) / 77⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (3 : ℚ) / 127, (4 : ℚ) / 127], (12653 : ℚ) / 60, ⟨421, 18, (23 : ℚ) / 30⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (7 : ℚ) / 456, (7 : ℚ) / 342, (14 : ℚ) / 513], (17321 : ℚ) / 83, ⟨417, 18, (31 : ℚ) / 83⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437, (6 : ℚ) / 235], (33751 : ℚ) / 164, ⟨411, 18, (49 : ℚ) / 82⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121, (4468996 : ℚ) / 62267881], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57, (6 : ℚ) / 235], (8917 : ℚ) / 44, ⟨405, 18, (7 : ℚ) / 22⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163], (24283 : ℚ) / 123, ⟨394, 18, (104 : ℚ) / 123⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (14 : ℚ) / 1163], (6073 : ℚ) / 30, ⟨404, 18, (13 : ℚ) / 15⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001, (5 : ℚ) / 169], (34617 : ℚ) / 170, ⟨407, 18, (22 : ℚ) / 85⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (9 : ℚ) / 559, (7 : ℚ) / 326], (23558 : ℚ) / 117, ⟨402, 18, (82 : ℚ) / 117⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 777, (6 : ℚ) / 437, (8 : ℚ) / 437], (28777 : ℚ) / 144, ⟨399, 18, (49 : ℚ) / 72⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369, (940900 : ℚ) / 20349121], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163, (1 : ℚ) / 57], (87335 : ℚ) / 444, ⟨393, 18, (89 : ℚ) / 222⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001], (11359 : ℚ) / 60, ⟨378, 18, (19 : ℚ) / 30⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (8 : ℚ) / 1001], (19199 : ℚ) / 98, ⟨391, 18, (40 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210, (11 : ℚ) / 549], (25331 : ℚ) / 132, ⟨383, 18, (53 : ℚ) / 66⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (8 : ℚ) / 753, (7 : ℚ) / 494], (23409 : ℚ) / 122, ⟨383, 18, (46 : ℚ) / 61⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225, (47524 : ℚ) / 1656369], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447, (14 : ℚ) / 1163], (16076 : ℚ) / 83, ⟨387, 18, (31 : ℚ) / 83⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (7396 : ℚ) / 41, ⟨360, 18, (32 : ℚ) / 41⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1572516 : ℚ) / 181737361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 210], (10502 : ℚ) / 55, ⟨381, 18, (49 : ℚ) / 55⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 392], (22721 : ℚ) / 122, ⟨372, 18, (29 : ℚ) / 61⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1572516 : ℚ) / 181737361, (2304324 : ℚ) / 138415225], [(1 : ℚ) / 1015, (1 : ℚ) / 149, (4 : ℚ) / 447], (5753 : ℚ) / 30, ⟨383, 18, (8 : ℚ) / 15⟩⟩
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (5134756 : ℚ) / 47651409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 265, (16 : ℚ) / 795, (64 : ℚ) / 2385, (25 : ℚ) / 674], (35359 : ℚ) / 168, ⟨420, 18, (79 : ℚ) / 84⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773, (5 : ℚ) / 201, (20 : ℚ) / 407], (23059 : ℚ) / 112, ⟨411, 18, (43 : ℚ) / 56⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288, (5 : ℚ) / 201, (20 : ℚ) / 407], (26001 : ℚ) / 128, ⟨406, 18, (17 : ℚ) / 64⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288], (19293 : ℚ) / 94, ⟨410, 18, (23 : ℚ) / 47⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (5 : ℚ) / 288], (11179 : ℚ) / 54, ⟨414, 18, (1 : ℚ) / 27⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503, (22 : ℚ) / 521], (17704 : ℚ) / 85, ⟨416, 18, (48 : ℚ) / 85⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (11 : ℚ) / 474, (13 : ℚ) / 420], (19645 : ℚ) / 93, ⟨422, 18, (44 : ℚ) / 93⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 265, (16 : ℚ) / 795, (64 : ℚ) / 2385], (17769 : ℚ) / 85, ⟨418, 18, (8 : ℚ) / 85⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773, (5 : ℚ) / 201], (26387 : ℚ) / 128, ⟨412, 18, (19 : ℚ) / 64⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161, (1110916 : ℚ) / 15721225], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288, (5 : ℚ) / 201], (7107 : ℚ) / 35, ⟨406, 18, (4 : ℚ) / 35⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503], (5059097 : ℚ) / 25600, ⟨395, 20, (3097 : ℚ) / 12800⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (6 : ℚ) / 503], (9321 : ℚ) / 46, ⟨405, 18, (6 : ℚ) / 23⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650, (7 : ℚ) / 239], (36486 : ℚ) / 179, ⟨407, 18, (119 : ℚ) / 179⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 565, (12 : ℚ) / 565], (27409 : ℚ) / 136, ⟨403, 18, (5 : ℚ) / 68⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 589, (8 : ℚ) / 589, (14 : ℚ) / 773], (6001 : ℚ) / 30, ⟨400, 18, (1 : ℚ) / 15⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921, (58564 : ℚ) / 1279161], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503, (5 : ℚ) / 288], (10241 : ℚ) / 52, ⟨393, 18, (23 : ℚ) / 26⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650], (18567 : ℚ) / 98, ⟨378, 18, (45 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (13 : ℚ) / 1650], (11567 : ℚ) / 59, ⟨392, 18, (6 : ℚ) / 59⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (2 : ℚ) / 101], (13250 : ℚ) / 69, ⟨384, 18, (4 : ℚ) / 69⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (6 : ℚ) / 571, (8 : ℚ) / 571], (17281 : ℚ) / 90, ⟨384, 18, (1 : ℚ) / 45⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681, (756900 : ℚ) / 26635921], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129, (6 : ℚ) / 503], (21713 : ℚ) / 112, ⟨387, 18, (41 : ℚ) / 56⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (15338 : ℚ) / 85, ⟨360, 18, (76 : ℚ) / 85⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (77165 : ℚ) / 404, ⟨382, 18, (1 : ℚ) / 202⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 397], (16023 : ℚ) / 86, ⟨372, 18, (27 : ℚ) / 43⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2292196 : ℚ) / 139027681], [(1 : ℚ) / 1015, (7 : ℚ) / 1054, (10 : ℚ) / 1129], (10554 : ℚ) / 55, ⟨383, 18, (43 : ℚ) / 55⟩⟩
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
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (30276 : ℚ) / 284089], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75, (7 : ℚ) / 193], (26129 : ℚ) / 124, ⟨421, 18, (27 : ℚ) / 62⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111, (7 : ℚ) / 283, (5 : ℚ) / 101], (5973 : ℚ) / 29, ⟨411, 18, (27 : ℚ) / 29⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521, (7 : ℚ) / 283, (5 : ℚ) / 101], (13619 : ℚ) / 67, ⟨406, 18, (36 : ℚ) / 67⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521], (29987 : ℚ) / 146, ⟨410, 18, (57 : ℚ) / 73⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (9 : ℚ) / 521], (13880 : ℚ) / 67, ⟨414, 18, (22 : ℚ) / 67⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837, (5 : ℚ) / 119], (40435 : ℚ) / 194, ⟨416, 18, (83 : ℚ) / 97⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (4 : ℚ) / 173, (7 : ℚ) / 227], (26003 : ℚ) / 123, ⟨422, 18, (100 : ℚ) / 123⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 200, (1 : ℚ) / 50, (2 : ℚ) / 75], (40577 : ℚ) / 194, ⟨418, 18, (31 : ℚ) / 97⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111, (7 : ℚ) / 283], (33829 : ℚ) / 164, ⟨412, 18, (45 : ℚ) / 82⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721, (26244 : ℚ) / 373321], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521, (7 : ℚ) / 283], (16259 : ℚ) / 80, ⟨406, 18, (19 : ℚ) / 40⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837], (10480 : ℚ) / 53, ⟨395, 18, (25 : ℚ) / 53⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (10 : ℚ) / 837], (26357 : ℚ) / 130, ⟨405, 18, (32 : ℚ) / 65⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648, (9 : ℚ) / 308], (21621 : ℚ) / 106, ⟨407, 18, (50 : ℚ) / 53⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (6 : ℚ) / 379, (8 : ℚ) / 379], (37298 : ℚ) / 185, ⟨403, 18, (41 : ℚ) / 185⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111], (49431 : ℚ) / 247, ⟨400, 18, (62 : ℚ) / 247⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225, (3740356 : ℚ) / 82101721], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837, (9 : ℚ) / 521], (15570 : ℚ) / 79, ⟨394, 18, (14 : ℚ) / 79⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648], (14598 : ℚ) / 77, ⟨379, 18, (13 : ℚ) / 77⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (5 : ℚ) / 648], (21187 : ℚ) / 108, ⟨392, 18, (19 : ℚ) / 54⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (7 : ℚ) / 356], (48594 : ℚ) / 253, ⟨384, 18, (36 : ℚ) / 253⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 670, (9 : ℚ) / 646], (31501 : ℚ) / 164, ⟨384, 18, (13 : ℚ) / 82⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489, (3020644 : ℚ) / 106812225], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141, (10 : ℚ) / 837], (10863 : ℚ) / 56, ⟨387, 18, (27 : ℚ) / 28⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (15338 : ℚ) / 85, ⟨360, 18, (76 : ℚ) / 85⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (77165 : ℚ) / 404, ⟨382, 18, (1 : ℚ) / 202⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 402], (3355 : ℚ) / 18, ⟨372, 18, (7 : ℚ) / 9⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2280100 : ℚ) / 139641489], [(1 : ℚ) / 1015, (7 : ℚ) / 1065, (10 : ℚ) / 1141], (11521 : ℚ) / 60, ⟨384, 18, (1 : ℚ) / 30⟩⟩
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
  ⟨4, 7, 1029, (4233600 : ℚ) / 1081, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569, (12 : ℚ) / 335], (37527 : ℚ) / 178, ⟨421, 18, (58 : ℚ) / 89⟩⟩,
  ⟨4, 7, 1029, (4233600 : ℚ) / 1081, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770, (11 : ℚ) / 219], (18129 : ℚ) / 88, ⟨412, 18, (1 : ℚ) / 44⟩⟩,
  ⟨4, 7, 1089, (31363200 : ℚ) / 7567, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770, (11 : ℚ) / 219], (7931 : ℚ) / 39, ⟨406, 18, (28 : ℚ) / 39⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (25099 : ℚ) / 122, ⟨411, 18, (28 : ℚ) / 61⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (62251 : ℚ) / 300, ⟨415, 18, (1 : ℚ) / 150⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (50 : ℚ) / 1199], (14819 : ℚ) / 71, ⟨417, 18, (31 : ℚ) / 71⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (10 : ℚ) / 437, (13 : ℚ) / 426], (24975 : ℚ) / 118, ⟨423, 18, (18 : ℚ) / 59⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569], (22193 : ℚ) / 106, ⟨418, 18, (39 : ℚ) / 53⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770], (20245 : ℚ) / 98, ⟨413, 18, (8 : ℚ) / 49⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770], (11401 : ℚ) / 56, ⟨407, 18, (5 : ℚ) / 28⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (10493 : ℚ) / 53, ⟨395, 18, (51 : ℚ) / 53⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (23547 : ℚ) / 116, ⟨405, 18, (57 : ℚ) / 58⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529, (6 : ℚ) / 209], (52275 : ℚ) / 256, ⟨408, 18, (51 : ℚ) / 128⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (3 : ℚ) / 193, (4 : ℚ) / 193], (11908 : ℚ) / 59, ⟨403, 18, (39 : ℚ) / 59⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241], (11023 : ℚ) / 55, ⟨400, 18, (46 : ℚ) / 55⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769, (5 : ℚ) / 294], (10661 : ℚ) / 54, ⟨394, 18, (23 : ℚ) / 27⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529], (47047 : ℚ) / 248, ⟨379, 18, (51 : ℚ) / 124⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 529], (31015 : ℚ) / 158, ⟨392, 18, (47 : ℚ) / 79⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 571], (12877 : ℚ) / 67, ⟨384, 18, (26 : ℚ) / 67⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 292, (1 : ℚ) / 73], (6153 : ℚ) / 32, ⟨384, 18, (9 : ℚ) / 16⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461, (9 : ℚ) / 769], (28357 : ℚ) / 146, ⟨388, 18, (33 : ℚ) / 73⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (15338 : ℚ) / 85, ⟨360, 18, (76 : ℚ) / 85⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (77165 : ℚ) / 404, ⟨382, 18, (1 : ℚ) / 202⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (9 : ℚ) / 733], (33191 : ℚ) / 178, ⟨372, 18, (83 : ℚ) / 89⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1015, (3 : ℚ) / 461, (4 : ℚ) / 461], (40733 : ℚ) / 212, ⟨384, 18, (29 : ℚ) / 106⟩⟩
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
  ⟨4, 7, 1029, (4233600 : ℚ) / 1081, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (5098564 : ℚ) / 48372025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569, (12 : ℚ) / 335], (66311 : ℚ) / 314, ⟨422, 18, (57 : ℚ) / 157⟩⟩,
  ⟨4, 7, 1029, (4233600 : ℚ) / 1081, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770, (11 : ℚ) / 219], (16303 : ℚ) / 79, ⟨412, 18, (58 : ℚ) / 79⟩⟩,
  ⟨4, 7, 1089, (31363200 : ℚ) / 7567, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770, (11 : ℚ) / 219], (43209 : ℚ) / 212, ⟨407, 18, (67 : ℚ) / 106⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (9686 : ℚ) / 47, ⟨412, 18, (8 : ℚ) / 47⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (5 : ℚ) / 294], (16213 : ℚ) / 78, ⟨415, 18, (28 : ℚ) / 39⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769, (50 : ℚ) / 1199], (5645 : ℚ) / 27, ⟨418, 18, (4 : ℚ) / 27⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (10 : ℚ) / 437, (13 : ℚ) / 426], (25017 : ℚ) / 118, ⟨424, 18, (1 : ℚ) / 59⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (9 : ℚ) / 607, (12 : ℚ) / 607, (15 : ℚ) / 569], (15939 : ℚ) / 76, ⟨419, 18, (17 : ℚ) / 38⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241, (19 : ℚ) / 770], (88983 : ℚ) / 430, ⟨413, 18, (188 : ℚ) / 215⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625, (4418404 : ℚ) / 63504961], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (5 : ℚ) / 294, (19 : ℚ) / 770], (22037 : ℚ) / 108, ⟨408, 18, (5 : ℚ) / 54⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (19437 : ℚ) / 98, ⟨396, 18, (33 : ℚ) / 49⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (9 : ℚ) / 769], (14641 : ℚ) / 72, ⟨406, 18, (25 : ℚ) / 36⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529, (6 : ℚ) / 209], (37229 : ℚ) / 182, ⟨409, 18, (10 : ℚ) / 91⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (3 : ℚ) / 193, (4 : ℚ) / 193], (20623 : ℚ) / 102, ⟨404, 18, (19 : ℚ) / 51⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (7 : ℚ) / 702, (14 : ℚ) / 1053, (22 : ℚ) / 1241], (16865 : ℚ) / 84, ⟨401, 18, (23 : ℚ) / 42⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969, (232324 : ℚ) / 5175625], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769, (5 : ℚ) / 294], (25329 : ℚ) / 128, ⟨395, 18, (49 : ℚ) / 64⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529], (21667 : ℚ) / 114, ⟨380, 18, (7 : ℚ) / 57⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (4 : ℚ) / 529], (9636 : ℚ) / 49, ⟨393, 18, (15 : ℚ) / 49⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212, (11 : ℚ) / 571], (32926 : ℚ) / 171, ⟨385, 18, (17 : ℚ) / 171⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 292, (1 : ℚ) / 73], (32363 : ℚ) / 168, ⟨385, 18, (23 : ℚ) / 84⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649, (749956 : ℚ) / 26904969], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261, (9 : ℚ) / 769], (7982 : ℚ) / 41, ⟨389, 18, (15 : ℚ) / 41⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (12837 : ℚ) / 71, ⟨361, 18, (43 : ℚ) / 71⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 212], (28321 : ℚ) / 148, ⟨382, 18, (53 : ℚ) / 74⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (9 : ℚ) / 733], (8407 : ℚ) / 45, ⟨373, 18, (29 : ℚ) / 45⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (391876 : ℚ) / 45522009, (2268036 : ℚ) / 140256649], [(1 : ℚ) / 1107, (7 : ℚ) / 1070, (11 : ℚ) / 1261], (41215 : ℚ) / 214, ⟨385, 18, (20 : ℚ) / 107⟩⟩
]

theorem prevCells_12_G_baseLcm_i8_s3_ok :
    prevCells_12_G_baseLcm_i8_s3.all (checkCellRow 12 ((4588 : ℚ) / 21)) = true := by
  decide +kernel

def lam_12_G_baseLcm_i8_s3 : List (ℕ × ℚ) := [(3, (1717570939413769686 : ℚ)), (4, (405826481220193197 : ℚ)), (5, (250242951313540066 : ℚ)), (6, (54783744699688043 : ℚ)), (7, (11009173576013865 : ℚ)), (8, (4158122131884742 : ℚ))]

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
  ⟨9, 2, 51, (731 : ℚ), ⟨429, 18, (8 : ℚ) / 95⟩, 219, 1, 52, 100⟩,
  ⟨9, 3, 51, (2272 : ℚ), ⟨423, 18, (4 : ℚ) / 21⟩, 219, 1, 52, 100⟩,
  ⟨10, 2, 18, (426 : ℚ), ⟨430, 18, (79 : ℚ) / 184⟩, 219, 1, 52, 100⟩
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
  ⟨4, 7, 1029, (823200 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (5080516 : ℚ) / 48734361], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 273, (11 : ℚ) / 563, (13 : ℚ) / 499, (15 : ℚ) / 424], (33283 : ℚ) / 158, ⟨421, 18, (24 : ℚ) / 79⟩⟩,
  ⟨4, 7, 1029, (823200 : ℚ) / 227, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540, (26 : ℚ) / 1065, (8 : ℚ) / 157], (26333 : ℚ) / 128, ⟨411, 18, (29 : ℚ) / 64⟩⟩,
  ⟨4, 7, 1089, (871200 : ℚ) / 227, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065, (8 : ℚ) / 157], (45703 : ℚ) / 225, ⟨406, 18, (56 : ℚ) / 225⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297], (8857 : ℚ) / 43, ⟨411, 18, (41 : ℚ) / 43⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (5 : ℚ) / 297], (93280 : ℚ) / 449, ⟨415, 18, (225 : ℚ) / 449⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604, (4 : ℚ) / 97], (14837 : ℚ) / 71, ⟨417, 18, (67 : ℚ) / 71⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (6 : ℚ) / 265, (8 : ℚ) / 265], (39415 : ℚ) / 186, ⟨423, 18, (76 : ℚ) / 93⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (4 : ℚ) / 273, (11 : ℚ) / 563, (13 : ℚ) / 499], (6497 : ℚ) / 31, ⟨419, 18, (5 : ℚ) / 31⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540, (26 : ℚ) / 1065], (11997 : ℚ) / 58, ⟨413, 18, (20 : ℚ) / 29⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201, (4401604 : ℚ) / 63920025], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297, (26 : ℚ) / 1065], (31401 : ℚ) / 154, ⟨407, 18, (62 : ℚ) / 77⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604], (42606 : ℚ) / 215, ⟨396, 18, (72 : ℚ) / 215⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (7 : ℚ) / 604], (9143 : ℚ) / 45, ⟨406, 18, (16 : ℚ) / 45⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486, (11 : ℚ) / 387], (15329 : ℚ) / 75, ⟨408, 18, (58 : ℚ) / 75⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (8 : ℚ) / 521, (6 : ℚ) / 293], (42011 : ℚ) / 208, ⟨403, 18, (99 : ℚ) / 104⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 507, (20 : ℚ) / 1521, (27 : ℚ) / 1540], (25679 : ℚ) / 128, ⟨401, 18, (15 : ℚ) / 64⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625, (5476 : ℚ) / 123201], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604, (5 : ℚ) / 297], (7907 : ℚ) / 40, ⟨395, 18, (7 : ℚ) / 20⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486], (1139 : ℚ) / 6, ⟨379, 18, (2 : ℚ) / 3⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 1486], (7857 : ℚ) / 40, ⟨392, 18, (17 : ℚ) / 20⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212, (11 : ℚ) / 579], (69989 : ℚ) / 364, ⟨384, 18, (101 : ℚ) / 182⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 492, (5 : ℚ) / 369], (41561 : ℚ) / 216, ⟨384, 18, (89 : ℚ) / 108⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161, (2916 : ℚ) / 105625], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233, (7 : ℚ) / 604], (13609 : ℚ) / 70, ⟨388, 18, (29 : ℚ) / 35⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (15338 : ℚ) / 85, ⟨360, 18, (76 : ℚ) / 85⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (391876 : ℚ) / 45522009], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 212], (77165 : ℚ) / 404, ⟨382, 18, (1 : ℚ) / 202⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 165], (29847 : ℚ) / 160, ⟨373, 18, (7 : ℚ) / 80⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (391876 : ℚ) / 45522009, (2256004 : ℚ) / 140873161], [(1 : ℚ) / 1015, (3 : ℚ) / 466, (2 : ℚ) / 233], (23841 : ℚ) / 124, ⟨384, 18, (33 : ℚ) / 62⟩⟩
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
  ⟨4, 7, 1029, (59270400 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (5062500 : ℚ) / 49098049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (1 : ℚ) / 69, (4 : ℚ) / 207, (16 : ℚ) / 621, (13 : ℚ) / 372], (51373 : ℚ) / 244, ⟨421, 18, (11 : ℚ) / 122⟩⟩,
  ⟨4, 7, 1029, (59270400 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (7 : ℚ) / 290, (11 : ℚ) / 213], (3493 : ℚ) / 17, ⟨410, 18, (16 : ℚ) / 17⟩⟩,
  ⟨4, 7, 1089, (62726400 : ℚ) / 17573, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60, (7 : ℚ) / 290, (11 : ℚ) / 213], (11769 : ℚ) / 58, ⟨405, 18, (24 : ℚ) / 29⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60], (18768 : ℚ) / 91, ⟨412, 18, (44 : ℚ) / 91⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (1 : ℚ) / 60], (13313 : ℚ) / 64, ⟨416, 18, (1 : ℚ) / 32⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697, (35 : ℚ) / 858], (25109 : ℚ) / 120, ⟨418, 18, (29 : ℚ) / 60⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 357, (15 : ℚ) / 502], (14216 : ℚ) / 67, ⟨424, 18, (24 : ℚ) / 67⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (1 : ℚ) / 69, (4 : ℚ) / 207, (16 : ℚ) / 621], (31895 : ℚ) / 152, ⟨419, 18, (51 : ℚ) / 76⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807, (7 : ℚ) / 290], (9941 : ℚ) / 48, ⟨414, 18, (5 : ℚ) / 24⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449, (4384836 : ℚ) / 64336441], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60, (7 : ℚ) / 290], (16745 : ℚ) / 82, ⟨408, 18, (17 : ℚ) / 41⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697], (8530 : ℚ) / 43, ⟨396, 18, (32 : ℚ) / 43⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (8 : ℚ) / 697], (39863 : ℚ) / 196, ⟨406, 18, (75 : ℚ) / 98⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960, (13 : ℚ) / 462], (27211 : ℚ) / 133, ⟨409, 18, (25 : ℚ) / 133⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (6 : ℚ) / 395, (8 : ℚ) / 395], (21025 : ℚ) / 104, ⟨404, 18, (17 : ℚ) / 52⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 205, (7 : ℚ) / 538, (14 : ℚ) / 807], (32531 : ℚ) / 162, ⟨401, 18, (50 : ℚ) / 81⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369, (900 : ℚ) / 20449], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697, (1 : ℚ) / 60], (6729 : ℚ) / 34, ⟨395, 18, (14 : ℚ) / 17⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960], (9499 : ℚ) / 50, ⟨379, 18, (24 : ℚ) / 25⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 960], (65655 : ℚ) / 334, ⟨393, 18, (24 : ℚ) / 167⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (11 : ℚ) / 586], (19433 : ℚ) / 101, ⟨384, 18, (82 : ℚ) / 101⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (2 : ℚ) / 199, (8 : ℚ) / 597], (2118 : ℚ) / 11, ⟨385, 18, (1 : ℚ) / 11⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025, (743044 : ℚ) / 27175369], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059, (8 : ℚ) / 697], (45145 : ℚ) / 232, ⟨389, 18, (21 : ℚ) / 116⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (25090 : ℚ) / 139, ⟨361, 18, (1 : ℚ) / 139⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (48911 : ℚ) / 256, ⟨382, 18, (15 : ℚ) / 128⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 585], (23141 : ℚ) / 124, ⟨373, 18, (15 : ℚ) / 62⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2244004 : ℚ) / 141491025], [(1 : ℚ) / 1015, (8 : ℚ) / 1255, (26 : ℚ) / 3059], (2501 : ℚ) / 13, ⟨384, 18, (10 : ℚ) / 13⟩⟩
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
  ⟨4, 7, 1029, (3150 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (1258884 : ℚ) / 12411529], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159, (7 : ℚ) / 202], (58551 : ℚ) / 278, ⟨421, 18, (32 : ℚ) / 139⟩⟩,
  ⟨4, 7, 1029, (3150 : ℚ), [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589, (11 : ℚ) / 466, (7 : ℚ) / 132], (13969 : ℚ) / 68, ⟨410, 18, (29 : ℚ) / 34⟩⟩,
  ⟨4, 7, 1089, (163350 : ℚ) / 49, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245, (11 : ℚ) / 466, (7 : ℚ) / 132], (10756 : ℚ) / 53, ⟨405, 18, (47 : ℚ) / 53⟩⟩,
  ⟨5, 6, 1785, (10281600 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245], (3307 : ℚ) / 16, ⟨413, 18, (3 : ℚ) / 8⟩⟩,
  ⟨5, 6, 2399, (13818240 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (4 : ℚ) / 245], (64623 : ℚ) / 310, ⟨416, 18, (143 : ℚ) / 155⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90, (22 : ℚ) / 551], (62069 : ℚ) / 296, ⟨419, 18, (57 : ℚ) / 148⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (7 : ℚ) / 320, (7 : ℚ) / 240], (11055 : ℚ) / 52, ⟨425, 18, (5 : ℚ) / 26⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159], (27755 : ℚ) / 132, ⟨420, 18, (35 : ℚ) / 66⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589, (11 : ℚ) / 466], (12873 : ℚ) / 62, ⟨415, 18, (8 : ℚ) / 31⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601, (4351396 : ℚ) / 65173329], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245, (11 : ℚ) / 466], (20071 : ℚ) / 98, ⟨409, 18, (30 : ℚ) / 49⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90], (40931 : ℚ) / 206, ⟨397, 18, (40 : ℚ) / 103⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (1 : ℚ) / 90], (8963 : ℚ) / 44, ⟨407, 18, (9 : ℚ) / 22⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681, (9 : ℚ) / 328], (17619 : ℚ) / 86, ⟨409, 18, (32 : ℚ) / 43⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (13 : ℚ) / 877, (32 : ℚ) / 1619], (32393 : ℚ) / 160, ⟨404, 18, (73 : ℚ) / 80⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 419, (9 : ℚ) / 707, (10 : ℚ) / 589], (71627 : ℚ) / 356, ⟨402, 18, (71 : ℚ) / 178⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409, (228484 : ℚ) / 5294601], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985, (4 : ℚ) / 245], (28963 : ℚ) / 146, ⟨396, 18, (55 : ℚ) / 73⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681], (23003 : ℚ) / 121, ⟨380, 18, (26 : ℚ) / 121⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (12 : ℚ) / 1681], (18293 : ℚ) / 93, ⟨393, 18, (37 : ℚ) / 93⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 274], (33123 : ℚ) / 172, ⟨385, 18, (13 : ℚ) / 86⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (5 : ℚ) / 509, (3 : ℚ) / 229], (2121 : ℚ) / 11, ⟨385, 18, (7 : ℚ) / 11⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241, (4356 : ℚ) / 162409], [(1 : ℚ) / 1015, (5 : ℚ) / 796, (5 : ℚ) / 597, (11 : ℚ) / 985], (8577 : ℚ) / 44, ⟨389, 18, (19 : ℚ) / 22⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (25090 : ℚ) / 139, ⟨361, 18, (1 : ℚ) / 139⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (48911 : ℚ) / 256, ⟨382, 18, (15 : ℚ) / 128⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (3 : ℚ) / 254], (40327 : ℚ) / 216, ⟨373, 18, (43 : ℚ) / 108⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2232036 : ℚ) / 142110241], [(1 : ℚ) / 1015, (7 : ℚ) / 1110, (9 : ℚ) / 1070], (8278 : ℚ) / 43, ⟨385, 18, (1 : ℚ) / 43⟩⟩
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
  ⟨4, 7, 1029, (6585600 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (311364 : ℚ) / 3171961], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911, (11 : ℚ) / 326], (14753 : ℚ) / 70, ⟨421, 18, (18 : ℚ) / 35⟩⟩,
  ⟨4, 7, 1029, (6585600 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141, (24 : ℚ) / 1057, (18 : ℚ) / 325], (39011 : ℚ) / 190, ⟨410, 18, (61 : ℚ) / 95⟩⟩,
  ⟨4, 7, 1089, (6969600 : ℚ) / 2371, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681, (81 : ℚ) / 676], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057, (18 : ℚ) / 325], (38163 : ℚ) / 188, ⟨405, 18, (93 : ℚ) / 94⟩⟩,
  ⟨5, 6, 1785, (102816000 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571], (12831 : ℚ) / 62, ⟨413, 18, (28 : ℚ) / 31⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (9 : ℚ) / 571], (10645 : ℚ) / 51, ⟨417, 18, (23 : ℚ) / 51⟩⟩,
  ⟨5, 6, 7203, (414892800 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482, (1 : ℚ) / 26], (6929 : ℚ) / 33, ⟨419, 18, (31 : ℚ) / 33⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (9 : ℚ) / 430, (6 : ℚ) / 215], (6383 : ℚ) / 30, ⟨425, 18, (8 : ℚ) / 15⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 589, (14 : ℚ) / 773, (22 : ℚ) / 911], (15157 : ℚ) / 72, ⟨421, 18, (1 : ℚ) / 36⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141, (24 : ℚ) / 1057], (8114 : ℚ) / 39, ⟨416, 18, (4 : ℚ) / 39⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 12247, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225, (268324 : ℚ) / 4165681], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571, (24 : ℚ) / 1057], (51757 : ℚ) / 252, ⟨410, 18, (97 : ℚ) / 126⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482], (3387 : ℚ) / 17, ⟨398, 18, (8 : ℚ) / 17⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (5 : ℚ) / 482], (11642 : ℚ) / 57, ⟨408, 18, (28 : ℚ) / 57⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145, (15 : ℚ) / 574], (32847 : ℚ) / 160, ⟨410, 18, (47 : ℚ) / 80⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (7 : ℚ) / 493, (28 : ℚ) / 1479], (22733 : ℚ) / 112, ⟨405, 18, (53 : ℚ) / 56⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141], (13122 : ℚ) / 65, ⟨403, 18, (49 : ℚ) / 65⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761, (21316 : ℚ) / 511225], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927, (9 : ℚ) / 571], (3785 : ℚ) / 19, ⟨398, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145], (13697 : ℚ) / 72, ⟨380, 18, (17 : ℚ) / 36⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (8 : ℚ) / 1145], (24013 : ℚ) / 122, ⟨393, 18, (40 : ℚ) / 61⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214, (5 : ℚ) / 288], (96823 : ℚ) / 502, ⟨385, 18, (188 : ℚ) / 251⟩⟩,
  ⟨7, 4, 2139291, (2053719360 : ℚ) / 107, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (7 : ℚ) / 741, (23 : ℚ) / 1826], (10051 : ℚ) / 52, ⟨386, 18, (15 : ℚ) / 26⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2896804 : ℚ) / 111703761], [(1 : ℚ) / 1015, (5 : ℚ) / 824, (5 : ℚ) / 618, (10 : ℚ) / 927], (17991 : ℚ) / 92, ⟨391, 18, (5 : ℚ) / 46⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (25090 : ℚ) / 139, ⟨361, 18, (1 : ℚ) / 139⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (1 : ℚ) / 214], (48911 : ℚ) / 256, ⟨382, 18, (15 : ℚ) / 128⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(79524 : ℚ) / 80694289, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (3 : ℚ) / 1033, (4 : ℚ) / 343], (9152 : ℚ) / 49, ⟨373, 18, (27 : ℚ) / 49⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(79524 : ℚ) / 80694289, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809], [(1 : ℚ) / 1015, (5 : ℚ) / 801, (7 : ℚ) / 841], (39683 : ℚ) / 206, ⟨385, 18, (28 : ℚ) / 103⟩⟩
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
  ⟨4, 7, 1029, (19756800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (4866436 : ℚ) / 53187849], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489, (11 : ℚ) / 356], (13497 : ℚ) / 64, ⟨421, 18, (25 : ℚ) / 32⟩⟩,
  ⟨4, 7, 1029, (19756800 : ℚ) / 9977, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929, (9 : ℚ) / 152], (8597 : ℚ) / 42, ⟨409, 18, (8 : ℚ) / 21⟩⟩,
  ⟨4, 7, 1089, (1900800 : ℚ) / 907, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225, (81 : ℚ) / 676], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244, (9 : ℚ) / 152], (17403 : ℚ) / 86, ⟨404, 18, (31 : ℚ) / 43⟩⟩,
  ⟨5, 6, 1785, (102816000 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486], (10753 : ℚ) / 52, ⟨413, 18, (15 : ℚ) / 26⟩⟩,
  ⟨5, 6, 2399, (138182400 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (7 : ℚ) / 486], (41921 : ℚ) / 201, ⟨417, 18, (25 : ℚ) / 201⟩⟩,
  ⟨5, 6, 7203, (414892800 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395, (20 : ℚ) / 573], (23503 : ℚ) / 112, ⟨419, 18, (39 : ℚ) / 56⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (6 : ℚ) / 311, (7 : ℚ) / 272], (61739 : ℚ) / 290, ⟨425, 18, (114 : ℚ) / 145⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (18 : ℚ) / 1423, (7 : ℚ) / 415, (11 : ℚ) / 489], (34595 : ℚ) / 164, ⟨421, 18, (73 : ℚ) / 82⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (3 : ℚ) / 343, (4 : ℚ) / 343, (10 : ℚ) / 643, (40 : ℚ) / 1929], (46737 : ℚ) / 224, ⟨417, 18, (33 : ℚ) / 112⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 14969, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486, (5 : ℚ) / 244], (9063 : ℚ) / 44, ⟨411, 18, (21 : ℚ) / 22⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (17377 : ℚ) / 87, ⟨399, 18, (41 : ℚ) / 87⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (4 : ℚ) / 395], (24979 : ℚ) / 122, ⟨409, 18, (30 : ℚ) / 61⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (8 : ℚ) / 1145, (13 : ℚ) / 530], (20809 : ℚ) / 101, ⟨412, 18, (6 : ℚ) / 101⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (1562500 : ℚ) / 182439049, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (1 : ℚ) / 214, (24 : ℚ) / 1777, (17 : ℚ) / 944], (54653 : ℚ) / 268, ⟨407, 18, (115 : ℚ) / 134⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (900 : ℚ) / 231361, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (1 : ℚ) / 335, (5 : ℚ) / 568, (5 : ℚ) / 426, (8 : ℚ) / 511], (12993 : ℚ) / 64, ⟨406, 18, (1 : ℚ) / 32⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1562500 : ℚ) / 182439049, (2220100 : ℚ) / 142730809, (2883204 : ℚ) / 112254025, (3541924 : ℚ) / 88341201], [(1 : ℚ) / 1107, (10 : ℚ) / 1659, (33 : ℚ) / 4106, (22 : ℚ) / 2053, (7 : ℚ) / 486], (33265 : ℚ) / 166, ⟨400, 18, (65 : ℚ) / 83⟩⟩,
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
    `44` primes in `[17..241]`). -/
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
    `37` primes in `[157..389]`). -/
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
    `37` primes in `[167..401]`). -/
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

/-! ### `n = 13` (`k = 14`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 265.371`, `B_target = 265.3735`, `16` intervals) -/

section Track_13_G_baseLcm

def B_scen_13_G_baseLcm : ℚ := (16453 : ℚ) / 62
def B_target_13_G_baseLcm : ℚ := (530747 : ℚ) / 2000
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
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 266 1 62 100 modulus_13_G_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_p_gt_14 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_p_gt_14 266 1 62 100 modulus_13_G_baseLcm_p_gt_14
    primes_13_G_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `B191` (`44` primes, `[191..461]`). -/
def primes_13_G_baseLcm_B191 : List ℕ := [
  191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 431, 433, 439, 443, 457, 461
]
def NQ_13_G_baseLcm_B191 : ℕ := 50264009509244615865587186874542809433966314507896774282345640030495900762748084799802770346031450753850857881
def modulus_13_G_baseLcm_B191 : ℕ := 18113138466751389773322998662110246807624101096065681580386074841389502798863899838456926321895893593657695145997160

theorem primes_13_G_baseLcm_B191_prod_eq : (primes_13_G_baseLcm_B191.prod : ℕ) = NQ_13_G_baseLcm_B191 := by decide +kernel

theorem primes_13_G_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 266 16 39 1000 modulus_13_G_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_G_baseLcm_B191 :
    (B_target_13_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_G_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_G_baseLcm primes_13_G_baseLcm_B191 266 16 39 1000 modulus_13_G_baseLcm_B191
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
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513, (11 : ℚ) / 401, (9 : ℚ) / 206], (32549 : ℚ) / 128, ⟨508, 18, (37 : ℚ) / 64⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729, (8 : ℚ) / 411, (11 : ℚ) / 401, (9 : ℚ) / 206], (48723 : ℚ) / 194, ⟨502, 18, (29 : ℚ) / 97⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411], (24537 : ℚ) / 97, ⟨505, 18, (89 : ℚ) / 97⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (8 : ℚ) / 411], (18445 : ℚ) / 72, ⟨512, 18, (13 : ℚ) / 36⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729, (25 : ℚ) / 533], (20087 : ℚ) / 79, ⟨508, 18, (42 : ℚ) / 79⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (2 : ℚ) / 77, (8 : ℚ) / 231], (10961 : ℚ) / 43, ⟨509, 18, (35 : ℚ) / 43⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (11 : ℚ) / 643, (25 : ℚ) / 1096, (25 : ℚ) / 822], (88428 : ℚ) / 349, ⟨506, 18, (262 : ℚ) / 349⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (8 : ℚ) / 675, (11 : ℚ) / 696, (9 : ℚ) / 427, (12 : ℚ) / 427], (19429 : ℚ) / 77, ⟨504, 18, (50 : ℚ) / 77⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513, (11 : ℚ) / 401], (33157 : ℚ) / 132, ⟨502, 18, (25 : ℚ) / 66⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521, (5625 : ℚ) / 67081], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729, (8 : ℚ) / 411, (11 : ℚ) / 401], (21921 : ℚ) / 88, ⟨498, 18, (9 : ℚ) / 44⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729], (31923 : ℚ) / 130, ⟨491, 18, (8 : ℚ) / 65⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (10 : ℚ) / 729], (20153 : ℚ) / 81, ⟨497, 18, (49 : ℚ) / 81⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544, (7 : ℚ) / 211], (66327 : ℚ) / 266, ⟨498, 18, (93 : ℚ) / 133⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (5 : ℚ) / 272, (5 : ℚ) / 204], (7168 : ℚ) / 29, ⟨494, 18, (10 : ℚ) / 29⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (5 : ℚ) / 416, (5 : ℚ) / 312, (5 : ℚ) / 234], (37555 : ℚ) / 152, ⟨494, 18, (11 : ℚ) / 76⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513], (15725 : ℚ) / 64, ⟨491, 18, (13 : ℚ) / 32⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569, (1252161 : ℚ) / 22193521], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729, (8 : ℚ) / 411], (28215 : ℚ) / 116, ⟨486, 18, (27 : ℚ) / 58⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544], (59321 : ℚ) / 252, ⟨470, 18, (101 : ℚ) / 126⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (15 : ℚ) / 1544], (18977 : ℚ) / 78, ⟨486, 18, (23 : ℚ) / 39⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461, (13 : ℚ) / 555], (11166 : ℚ) / 47, ⟨475, 18, (7 : ℚ) / 47⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (13 : ℚ) / 1013, (34 : ℚ) / 1987], (16011 : ℚ) / 67, ⟨477, 18, (63 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 243, (8 : ℚ) / 729, (32 : ℚ) / 2187], (6987 : ℚ) / 29, ⟨481, 18, (25 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761, (66049 : ℚ) / 1787569], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029, (10 : ℚ) / 729], (16147 : ℚ) / 68, ⟨474, 18, (31 : ℚ) / 34⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461], (7743 : ℚ) / 34, ⟨455, 18, (8 : ℚ) / 17⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (3 : ℚ) / 461], (13989 : ℚ) / 61, ⟨458, 18, (40 : ℚ) / 61⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (109561 : ℚ) / 15642025, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (3 : ℚ) / 770, (11 : ℚ) / 678], (12337 : ℚ) / 54, ⟨456, 18, (25 : ℚ) / 27⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (1 : ℚ) / 116, (1 : ℚ) / 87], (22235 : ℚ) / 96, ⟨463, 18, (11 : ℚ) / 48⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (109561 : ℚ) / 15642025, (40401 : ℚ) / 2989441, (855625 : ℚ) / 36832761], [(2 : ℚ) / 2651, (1 : ℚ) / 183, (4 : ℚ) / 549, (10 : ℚ) / 1029], (17435 : ℚ) / 76, ⟨458, 18, (31 : ℚ) / 38⟩⟩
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
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157, (7 : ℚ) / 257, (4 : ℚ) / 89], (42253 : ℚ) / 166, ⟨509, 18, (6 : ℚ) / 83⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257, (4 : ℚ) / 89], (39723 : ℚ) / 158, ⟨502, 18, (65 : ℚ) / 79⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476], (3041 : ℚ) / 12, ⟨506, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (9 : ℚ) / 476], (30540 : ℚ) / 119, ⟨513, 18, (33 : ℚ) / 119⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367, (28 : ℚ) / 607], (47873 : ℚ) / 188, ⟨509, 18, (27 : ℚ) / 94⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (19 : ℚ) / 742, (7 : ℚ) / 205], (25021 : ℚ) / 98, ⟨510, 18, (31 : ℚ) / 49⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 416, (7 : ℚ) / 312, (7 : ℚ) / 234], (16492 : ℚ) / 65, ⟨507, 18, (29 : ℚ) / 65⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (10 : ℚ) / 857, (11 : ℚ) / 707, (5 : ℚ) / 241, (7 : ℚ) / 253], (19711 : ℚ) / 78, ⟨505, 18, (16 : ℚ) / 39⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157, (7 : ℚ) / 257], (27175 : ℚ) / 108, ⟨503, 18, (13 : ℚ) / 54⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121, (29241 : ℚ) / 354025], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476, (7 : ℚ) / 257], (41425 : ℚ) / 166, ⟨499, 18, (8 : ℚ) / 83⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367], (15979 : ℚ) / 65, ⟨491, 18, (43 : ℚ) / 65⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (5 : ℚ) / 367], (38108 : ℚ) / 153, ⟨498, 18, (22 : ℚ) / 153⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743, (15 : ℚ) / 461], (60927 : ℚ) / 244, ⟨499, 18, (49 : ℚ) / 122⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (8 : ℚ) / 445, (7 : ℚ) / 292], (9157 : ℚ) / 37, ⟨494, 18, (36 : ℚ) / 37⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 934, (22 : ℚ) / 1401, (25 : ℚ) / 1194], (29693 : ℚ) / 120, ⟨494, 18, (53 : ℚ) / 60⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (10 : ℚ) / 1241, (14 : ℚ) / 1303, (5 : ℚ) / 349, (3 : ℚ) / 157], (22394 : ℚ) / 91, ⟨492, 18, (16 : ℚ) / 91⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161, (1243225 : ℚ) / 22458121], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367, (9 : ℚ) / 476], (11938 : ℚ) / 49, ⟨487, 18, (13 : ℚ) / 49⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743], (42177 : ℚ) / 179, ⟨471, 18, (45 : ℚ) / 179⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (7 : ℚ) / 743], (24839 : ℚ) / 102, ⟨487, 18, (2 : ℚ) / 51⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704, (13 : ℚ) / 564], (16877 : ℚ) / 71, ⟨475, 18, (29 : ℚ) / 71⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (10 : ℚ) / 791, (13 : ℚ) / 771], (5261 : ℚ) / 22, ⟨478, 18, (3 : ℚ) / 11⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 370, (2 : ℚ) / 185, (8 : ℚ) / 555], (17599 : ℚ) / 73, ⟨482, 18, (12 : ℚ) / 73⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409, (1050625 : ℚ) / 28826161], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043, (5 : ℚ) / 367], (267613 : ℚ) / 1126, ⟨475, 18, (188 : ℚ) / 563⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704], (42819 : ℚ) / 188, ⟨455, 18, (49 : ℚ) / 94⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (11 : ℚ) / 1704], (57797 : ℚ) / 252, ⟨458, 18, (89 : ℚ) / 126⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (27225 : ℚ) / 3924361, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 1306, (32 : ℚ) / 2015], (48915 : ℚ) / 214, ⟨457, 18, (16 : ℚ) / 107⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 592, (5 : ℚ) / 444], (11587 : ℚ) / 50, ⟨463, 18, (12 : ℚ) / 25⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (27225 : ℚ) / 3924361, (160801 : ℚ) / 12006225, (848241 : ℚ) / 37173409], [(1 : ℚ) / 1283, (5 : ℚ) / 933, (11 : ℚ) / 1539, (29 : ℚ) / 3043], (10790 : ℚ) / 47, ⟨459, 18, (7 : ℚ) / 47⟩⟩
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
  ⟨4, 8, 999, (2251080 : ℚ) / 623, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263, (2 : ℚ) / 75, (13 : ℚ) / 284], (34637 : ℚ) / 136, ⟨509, 18, (25 : ℚ) / 68⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75, (13 : ℚ) / 284], (25161 : ℚ) / 100, ⟨503, 18, (11 : ℚ) / 50⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369], (40075 : ℚ) / 158, ⟨507, 18, (22 : ℚ) / 79⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (7 : ℚ) / 369], (9247 : ℚ) / 36, ⟨513, 18, (13 : ℚ) / 18⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224, (11 : ℚ) / 241], (29065 : ℚ) / 114, ⟨509, 18, (52 : ℚ) / 57⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (17 : ℚ) / 672, (11 : ℚ) / 326], (9713 : ℚ) / 38, ⟨511, 18, (4 : ℚ) / 19⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (21 : ℚ) / 1261, (28 : ℚ) / 1261, (13 : ℚ) / 439], (28202 : ℚ) / 111, ⟨508, 18, (16 : ℚ) / 111⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (5 : ℚ) / 433, (15 : ℚ) / 974, (10 : ℚ) / 487, (40 : ℚ) / 1461], (23785 : ℚ) / 94, ⟨506, 18, (3 : ℚ) / 47⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263, (2 : ℚ) / 75], (15617 : ℚ) / 62, ⟨503, 18, (24 : ℚ) / 31⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129, (1428025 : ℚ) / 17464041], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369, (2 : ℚ) / 75], (20489 : ℚ) / 82, ⟨499, 18, (30 : ℚ) / 41⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224], (42817 : ℚ) / 174, ⟨492, 18, (13 : ℚ) / 87⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (3 : ℚ) / 224], (4737 : ℚ) / 19, ⟨498, 18, (12 : ℚ) / 19⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953, (9 : ℚ) / 278], (35481 : ℚ) / 142, ⟨499, 18, (52 : ℚ) / 71⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (5 : ℚ) / 279, (13 : ℚ) / 544], (9164 : ℚ) / 37, ⟨495, 18, (13 : ℚ) / 37⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48], (36149 : ℚ) / 146, ⟨495, 18, (14 : ℚ) / 73⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 873, (15 : ℚ) / 1403, (7 : ℚ) / 491, (5 : ℚ) / 263], (37425 : ℚ) / 152, ⟨492, 18, (33 : ℚ) / 76⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689, (310249 : ℚ) / 5631129], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224, (7 : ℚ) / 369], (3901 : ℚ) / 16, ⟨487, 18, (5 : ℚ) / 8⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953], (28291 : ℚ) / 120, ⟨471, 18, (31 : ℚ) / 60⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 953], (39959 : ℚ) / 164, ⟨487, 18, (25 : ℚ) / 82⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571, (9 : ℚ) / 394], (10706 : ℚ) / 45, ⟨475, 18, (37 : ℚ) / 45⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (9 : ℚ) / 719, (11 : ℚ) / 659], (55523 : ℚ) / 232, ⟨478, 18, (75 : ℚ) / 116⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 623, (7 : ℚ) / 654, (14 : ℚ) / 981], (33779 : ℚ) / 140, ⟨482, 18, (39 : ℚ) / 70⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169, (1046529 : ℚ) / 28976689], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738, (3 : ℚ) / 224], (9039 : ℚ) / 38, ⟨475, 18, (14 : ℚ) / 19⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571], (2507 : ℚ) / 11, ⟨455, 18, (9 : ℚ) / 11⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (10 : ℚ) / 1571], (156979 : ℚ) / 684, ⟨459, 18, (1 : ℚ) / 342⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (434281 : ℚ) / 62900761, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (2 : ℚ) / 527, (4 : ℚ) / 253], (12805 : ℚ) / 56, ⟨457, 18, (9 : ℚ) / 28⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 119, (4 : ℚ) / 357], (23876 : ℚ) / 103, ⟨463, 18, (63 : ℚ) / 103⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (434281 : ℚ) / 62900761, (625 : ℚ) / 47089, (13225 : ℚ) / 582169], [(1 : ℚ) / 1283, (7 : ℚ) / 1312, (7 : ℚ) / 984, (7 : ℚ) / 738], (39043 : ℚ) / 170, ⟨459, 18, (28 : ℚ) / 85⟩⟩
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
  ⟨4, 8, 999, (11255400 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (5 : ℚ) / 646, (7 : ℚ) / 678, (14 : ℚ) / 1017, (25 : ℚ) / 1362, (5 : ℚ) / 192, (4 : ℚ) / 83], (2041 : ℚ) / 8, ⟨510, 18, (1 : ℚ) / 4⟩⟩,
  ⟨4, 8, 1053, (11863800 : ℚ) / 3329, [(83521 : ℚ) / 110691441, (2209 : ℚ) / 321489, (157609 : ℚ) / 12201049, (833569 : ℚ) / 37859409, (16129 : ℚ) / 461041, (1225449 : ℚ) / 22992025, (1413721 : ℚ) / 17816841, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 967, (20 : ℚ) / 2901, (9 : ℚ) / 979, (7 : ℚ) / 540, (8 : ℚ) / 437, (5 : ℚ) / 192, (4 : ℚ) / 83], (18163 : ℚ) / 72, ⟨504, 18, (19 : ℚ) / 36⟩⟩,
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

theorem prevCells_13_G_baseLcm_i8_s4_ok :
    prevCells_13_G_baseLcm_i8_s4.all (checkCellRow 13 ((22303 : ℚ) / 84)) = true := by
  decide +kernel

def lam_13_G_baseLcm_i8_s4 : List (ℕ × ℚ) := [(3, (185906539984028358903 : ℚ)), (4, (56040076213033591776 : ℚ)), (5, (25319864184432944445 : ℚ)), (6, (6388051402666079758 : ℚ)), (7, (1798395702803353833 : ℚ)), (8, (212598401487797030 : ℚ))]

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
  ⟨4, 8, 999, (67532400 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588, (5 : ℚ) / 196, (12 : ℚ) / 245], (19371 : ℚ) / 76, ⟨509, 18, (29 : ℚ) / 38⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 20791, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196, (12 : ℚ) / 245], (28727 : ℚ) / 114, ⟨503, 18, (56 : ℚ) / 57⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494], (59645 : ℚ) / 234, ⟨509, 18, (92 : ℚ) / 117⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (9 : ℚ) / 494], (51623 : ℚ) / 200, ⟨516, 18, (23 : ℚ) / 100⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155, (8 : ℚ) / 183], (20242 : ℚ) / 79, ⟨512, 18, (36 : ℚ) / 79⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (5 : ℚ) / 206, (10 : ℚ) / 309], (4881 : ℚ) / 19, ⟨513, 18, (15 : ℚ) / 19⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 313, (15 : ℚ) / 704, (5 : ℚ) / 176], (13534 : ℚ) / 53, ⟨510, 18, (38 : ℚ) / 53⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 452, (5 : ℚ) / 339, (13 : ℚ) / 661, (15 : ℚ) / 572], (39157 : ℚ) / 154, ⟨508, 18, (41 : ℚ) / 77⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588, (5 : ℚ) / 196], (38489 : ℚ) / 152, ⟨506, 18, (33 : ℚ) / 76⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649, (1408969 : ℚ) / 17935225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494, (5 : ℚ) / 196], (41729 : ℚ) / 166, ⟨502, 18, (63 : ℚ) / 83⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155], (26189 : ℚ) / 106, ⟨494, 18, (7 : ℚ) / 53⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (2 : ℚ) / 155], (22027 : ℚ) / 88, ⟨500, 18, (27 : ℚ) / 44⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552, (15 : ℚ) / 482], (21575 : ℚ) / 86, ⟨501, 18, (32 : ℚ) / 43⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (12 : ℚ) / 697, (9 : ℚ) / 392], (10693 : ℚ) / 43, ⟨497, 18, (15 : ℚ) / 43⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 89, (4 : ℚ) / 267, (16 : ℚ) / 801], (16403 : ℚ) / 66, ⟨497, 18, (2 : ℚ) / 33⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 649, (20 : ℚ) / 1947, (80 : ℚ) / 5841, (29 : ℚ) / 1588], (27693 : ℚ) / 112, ⟨494, 18, (29 : ℚ) / 56⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729, (6241 : ℚ) / 117649], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155, (9 : ℚ) / 494], (19358 : ℚ) / 79, ⟨490, 18, (6 : ℚ) / 79⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552], (15846 : ℚ) / 67, ⟨473, 18, (1 : ℚ) / 67⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (5 : ℚ) / 552], (32261 : ℚ) / 132, ⟨488, 18, (53 : ℚ) / 66⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163, (11 : ℚ) / 501], (19569 : ℚ) / 82, ⟨477, 18, (12 : ℚ) / 41⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 417, (11 : ℚ) / 688], (76319 : ℚ) / 318, ⟨479, 18, (158 : ℚ) / 159⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 389, (4 : ℚ) / 389, (12 : ℚ) / 875], (21301 : ℚ) / 88, ⟨484, 18, (5 : ℚ) / 44⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225, (21025 : ℚ) / 603729], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063, (2 : ℚ) / 155], (32481 : ℚ) / 136, ⟨477, 18, (45 : ℚ) / 68⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163], (24209 : ℚ) / 106, ⟨456, 18, (41 : ℚ) / 53⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 1163], (11039 : ℚ) / 48, ⟨459, 18, (23 : ℚ) / 24⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (3 : ℚ) / 199], (19014 : ℚ) / 83, ⟨458, 18, (14 : ℚ) / 83⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (11 : ℚ) / 1365, (15 : ℚ) / 1396], (36479 : ℚ) / 157, ⟨464, 18, (110 : ℚ) / 157⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (628849 : ℚ) / 48902049, (3249 : ℚ) / 148225], [(1 : ℚ) / 1283, (2 : ℚ) / 389, (7 : ℚ) / 1021, (28 : ℚ) / 3063], (22117 : ℚ) / 96, ⟨460, 18, (37 : ℚ) / 48⟩⟩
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
  ⟨4, 8, 999, (4220775 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 261, (6 : ℚ) / 587, (8 : ℚ) / 587, (32 : ℚ) / 1761, (7 : ℚ) / 276, (4 : ℚ) / 81], (24469 : ℚ) / 96, ⟨509, 18, (37 : ℚ) / 48⟩⟩,
  ⟨4, 8, 1053, (4448925 : ℚ) / 1351, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276, (4 : ℚ) / 81], (7310 : ℚ) / 29, ⟨504, 18, (4 : ℚ) / 29⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331], (31388 : ℚ) / 123, ⟨510, 18, (46 : ℚ) / 123⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (6 : ℚ) / 331], (5685 : ℚ) / 22, ⟨516, 18, (9 : ℚ) / 11⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545, (86 : ℚ) / 1977], (18213 : ℚ) / 71, ⟨513, 18, (3 : ℚ) / 71⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 290, (14 : ℚ) / 435], (24691 : ℚ) / 96, ⟨514, 18, (19 : ℚ) / 48⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (10 : ℚ) / 629, (23 : ℚ) / 1085, (29 : ℚ) / 1026], (11249 : ℚ) / 44, ⟨511, 18, (7 : ℚ) / 22⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (8 : ℚ) / 727, (13 : ℚ) / 886, (26 : ℚ) / 1329, (104 : ℚ) / 3987], (14509 : ℚ) / 57, ⟨509, 18, (5 : ℚ) / 57⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 261, (6 : ℚ) / 587, (8 : ℚ) / 587, (32 : ℚ) / 1761, (7 : ℚ) / 276], (37015 : ℚ) / 146, ⟨507, 18, (4 : ℚ) / 73⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481, (351649 : ℚ) / 4498641], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545, (6 : ℚ) / 331, (7 : ℚ) / 276], (37261 : ℚ) / 148, ⟨503, 18, (39 : ℚ) / 74⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545], (13603 : ℚ) / 55, ⟨494, 18, (36 : ℚ) / 55⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 545], (11025 : ℚ) / 44, ⟨501, 18, (3 : ℚ) / 22⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887, (7 : ℚ) / 226], (20593 : ℚ) / 82, ⟨502, 18, (11 : ℚ) / 41⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (11 : ℚ) / 642, (13 : ℚ) / 569], (46303 : ℚ) / 186, ⟨497, 18, (82 : ℚ) / 93⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (11 : ℚ) / 984, (11 : ℚ) / 738, (22 : ℚ) / 1107], (15175 : ℚ) / 61, ⟨497, 18, (33 : ℚ) / 61⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (2 : ℚ) / 261, (6 : ℚ) / 587, (8 : ℚ) / 587, (32 : ℚ) / 1761], (27476 : ℚ) / 111, ⟨495, 18, (7 : ℚ) / 111⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729, (1221025 : ℚ) / 23126481], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545, (6 : ℚ) / 331], (33863 : ℚ) / 138, ⟨490, 18, (53 : ℚ) / 69⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887], (20833 : ℚ) / 88, ⟨473, 18, (21 : ℚ) / 44⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (8 : ℚ) / 887], (31313 : ℚ) / 128, ⟨489, 18, (17 : ℚ) / 64⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671, (4 : ℚ) / 183], (7883 : ℚ) / 33, ⟨477, 18, (25 : ℚ) / 33⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (7 : ℚ) / 587, (9 : ℚ) / 566], (16094 : ℚ) / 67, ⟨480, 18, (28 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 912, (7 : ℚ) / 684, (7 : ℚ) / 513], (25683 : ℚ) / 106, ⟨484, 18, (31 : ℚ) / 53⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889, (257049 : ℚ) / 7414729], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549, (7 : ℚ) / 545], (21523 : ℚ) / 90, ⟨478, 18, (13 : ℚ) / 45⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671], (13944 : ℚ) / 61, ⟨457, 18, (11 : ℚ) / 61⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 671], (23939 : ℚ) / 104, ⟨460, 18, (19 : ℚ) / 52⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (4 : ℚ) / 267], (18112 : ℚ) / 79, ⟨458, 18, (42 : ℚ) / 79⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 873, (15 : ℚ) / 1403], (37209 : ℚ) / 160, ⟨465, 18, (9 : ℚ) / 80⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (9801 : ℚ) / 765625, (829921 : ℚ) / 38031889], [(2 : ℚ) / 2651, (5 : ℚ) / 976, (5 : ℚ) / 732, (5 : ℚ) / 549], (34139 : ℚ) / 148, ⟨461, 18, (25 : ℚ) / 74⟩⟩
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
  ⟨4, 8, 999, (22510800 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 927, (16 : ℚ) / 1589, (31 : ℚ) / 2309, (51 : ℚ) / 2849, (17 : ℚ) / 671, (16 : ℚ) / 319], (20893 : ℚ) / 82, ⟨509, 18, (24 : ℚ) / 41⟩⟩,
  ⟨4, 8, 1053, (23727600 : ℚ) / 7483, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671, (16 : ℚ) / 319], (15368 : ℚ) / 61, ⟨503, 18, (53 : ℚ) / 61⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113], (26569 : ℚ) / 104, ⟨510, 18, (49 : ℚ) / 52⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (2 : ℚ) / 113], (22765 : ℚ) / 88, ⟨517, 18, (17 : ℚ) / 44⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393, (17 : ℚ) / 395], (21051 : ℚ) / 82, ⟨513, 18, (18 : ℚ) / 41⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (7 : ℚ) / 293, (13 : ℚ) / 408], (18790 : ℚ) / 73, ⟨514, 18, (58 : ℚ) / 73⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (16889 : ℚ) / 66, ⟨511, 18, (26 : ℚ) / 33⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (8 : ℚ) / 735, (10 : ℚ) / 689, (40 : ℚ) / 2067, (41 : ℚ) / 1589], (30053 : ℚ) / 118, ⟨509, 18, (22 : ℚ) / 59⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 927, (16 : ℚ) / 1589, (31 : ℚ) / 2309, (51 : ℚ) / 2849, (17 : ℚ) / 671], (8121 : ℚ) / 32, ⟨507, 18, (9 : ℚ) / 16⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225, (1369 : ℚ) / 17689], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113, (17 : ℚ) / 671], (31245 : ℚ) / 124, ⟨503, 18, (59 : ℚ) / 62⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393], (14105 : ℚ) / 57, ⟨494, 18, (52 : ℚ) / 57⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (5 : ℚ) / 393], (8273 : ℚ) / 33, ⟨501, 18, (13 : ℚ) / 33⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667, (8 : ℚ) / 263], (17341 : ℚ) / 69, ⟨502, 18, (44 : ℚ) / 69⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (5 : ℚ) / 296, (5 : ℚ) / 222], (4236 : ℚ) / 17, ⟨498, 18, (6 : ℚ) / 17⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (13 : ℚ) / 1182, (21 : ℚ) / 1432, (7 : ℚ) / 358], (23401 : ℚ) / 94, ⟨497, 18, (42 : ℚ) / 47⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 927, (16 : ℚ) / 1589, (31 : ℚ) / 2309, (51 : ℚ) / 2849], (34689 : ℚ) / 140, ⟨495, 18, (39 : ℚ) / 70⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225, (303601 : ℚ) / 5832225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393, (2 : ℚ) / 113], (9578 : ℚ) / 39, ⟨491, 18, (7 : ℚ) / 39⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667], (40257 : ℚ) / 170, ⟨473, 18, (52 : ℚ) / 85⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (6 : ℚ) / 667], (2447 : ℚ) / 10, ⟨489, 18, (2 : ℚ) / 5⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691, (20 : ℚ) / 921], (8364 : ℚ) / 35, ⟨477, 18, (33 : ℚ) / 35⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (6 : ℚ) / 509, (8 : ℚ) / 509], (25223 : ℚ) / 105, ⟨480, 18, (46 : ℚ) / 105⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (5 : ℚ) / 658, (10 : ℚ) / 987, (40 : ℚ) / 2961], (17449 : ℚ) / 72, ⟨484, 18, (25 : ℚ) / 36⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761, (64009 : ℚ) / 1863225], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442, (5 : ℚ) / 393], (8611 : ℚ) / 36, ⟨478, 18, (7 : ℚ) / 18⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691], (26065 : ℚ) / 114, ⟨457, 18, (16 : ℚ) / 57⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 691], (26707 : ℚ) / 116, ⟨460, 18, (27 : ℚ) / 58⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (8 : ℚ) / 541], (14211 : ℚ) / 62, ⟨458, 18, (13 : ℚ) / 31⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (1 : ℚ) / 126, (2 : ℚ) / 189], (19069 : ℚ) / 82, ⟨465, 18, (4 : ℚ) / 41⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (622521 : ℚ) / 49294441, (826281 : ℚ) / 38204761], [(1 : ℚ) / 1283, (4 : ℚ) / 789, (10 : ℚ) / 1479, (13 : ℚ) / 1442], (24911 : ℚ) / 108, ⟨461, 18, (17 : ℚ) / 54⟩⟩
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
  ⟨4, 8, 999, (7503600 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 941, (11 : ℚ) / 1109, (31 : ℚ) / 2344, (31 : ℚ) / 1758, (7 : ℚ) / 281, (2 : ℚ) / 39], (6367 : ℚ) / 25, ⟨509, 18, (9 : ℚ) / 25⟩⟩,
  ⟨4, 8, 1053, (7909200 : ℚ) / 2681, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881, (7 : ℚ) / 398, (7 : ℚ) / 281, (2 : ℚ) / 39], (16377 : ℚ) / 65, ⟨503, 18, (59 : ℚ) / 65⟩⟩,
  ⟨5, 7, 1345, (4546100 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398], (15103 : ℚ) / 59, ⟨511, 18, (57 : ℚ) / 59⟩⟩,
  ⟨5, 7, 2208, (2487680 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (7 : ℚ) / 398], (31623 : ℚ) / 122, ⟨518, 18, (25 : ℚ) / 61⟩⟩,
  ⟨5, 7, 3963, (4464980 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881, (15 : ℚ) / 353], (49911 : ℚ) / 194, ⟨514, 18, (53 : ℚ) / 97⟩⟩,
  ⟨5, 7, 6115, (20668700 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (7 : ℚ) / 297, (11 : ℚ) / 350], (70671 : ℚ) / 274, ⟨515, 18, (116 : ℚ) / 137⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (11 : ℚ) / 709, (44 : ℚ) / 2127, (47 : ℚ) / 1704], (23587 : ℚ) / 92, ⟨512, 18, (35 : ℚ) / 46⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 467, (20 : ℚ) / 1401, (15 : ℚ) / 788, (5 : ℚ) / 197], (6633 : ℚ) / 26, ⟨510, 18, (3 : ℚ) / 13⟩⟩,
  ⟨5, 7, 10981, (37115780 : ℚ) / 723, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 941, (11 : ℚ) / 1109, (31 : ℚ) / 2344, (31 : ℚ) / 1758, (7 : ℚ) / 281], (9917 : ℚ) / 39, ⟨508, 18, (22 : ℚ) / 39⟩⟩,
  ⟨5, 7, 13609, (45998420 : ℚ) / 723, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249, (1394761 : ℚ) / 18292729], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881, (7 : ℚ) / 398, (7 : ℚ) / 281], (41933 : ℚ) / 166, ⟨505, 18, (18 : ℚ) / 83⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881], (10165 : ℚ) / 41, ⟨495, 18, (35 : ℚ) / 41⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (11 : ℚ) / 881], (70327 : ℚ) / 280, ⟨502, 18, (47 : ℚ) / 140⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683, (4 : ℚ) / 133], (21398 : ℚ) / 85, ⟨503, 18, (41 : ℚ) / 85⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (16 : ℚ) / 961, (22 : ℚ) / 991], (31694 : ℚ) / 127, ⟨499, 18, (15 : ℚ) / 127⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 647, (16 : ℚ) / 1109, (54 : ℚ) / 2807], (40381 : ℚ) / 162, ⟨498, 18, (43 : ℚ) / 81⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (7 : ℚ) / 941, (11 : ℚ) / 1109, (31 : ℚ) / 2344, (31 : ℚ) / 1758], (30773 : ℚ) / 124, ⟨496, 18, (21 : ℚ) / 62⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401, (24649 : ℚ) / 480249], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881, (7 : ℚ) / 398], (19689 : ℚ) / 80, ⟨492, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683], (26087 : ℚ) / 110, ⟨474, 18, (17 : ℚ) / 55⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (6 : ℚ) / 683], (35287 : ℚ) / 144, ⟨490, 18, (7 : ℚ) / 72⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178, (1 : ℚ) / 47], (18426 : ℚ) / 77, ⟨478, 18, (46 : ℚ) / 77⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 347, (16 : ℚ) / 1041], (12747 : ℚ) / 53, ⟨481, 18, (1 : ℚ) / 53⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (4 : ℚ) / 537, (16 : ℚ) / 1611, (33 : ℚ) / 2492], (17477 : ℚ) / 72, ⟨485, 18, (17 : ℚ) / 36⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681, (81 : ℚ) / 2401], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113, (11 : ℚ) / 881], (8149 : ℚ) / 34, ⟨479, 18, (6 : ℚ) / 17⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178], (22197 : ℚ) / 97, ⟨457, 18, (65 : ℚ) / 97⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 178], (25347 : ℚ) / 110, ⟨460, 18, (47 : ℚ) / 55⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 486], (40371 : ℚ) / 176, ⟨458, 18, (67 : ℚ) / 88⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 386, (2 : ℚ) / 193], (37717 : ℚ) / 162, ⟨465, 18, (52 : ℚ) / 81⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (154449 : ℚ) / 12397441, (819025 : ℚ) / 38551681], [(1 : ℚ) / 1283, (9 : ℚ) / 1808, (3 : ℚ) / 452, (1 : ℚ) / 113], (13399 : ℚ) / 58, ⟨462, 18, (1 : ℚ) / 29⟩⟩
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
  ⟨4, 8, 999, (67532400 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 827, (8 : ℚ) / 827, (17 : ℚ) / 1318, (34 : ℚ) / 1977, (4 : ℚ) / 165, (16 : ℚ) / 301], (31318 : ℚ) / 123, ⟨509, 18, (29 : ℚ) / 123⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 26693, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121, (25 : ℚ) / 196], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393, (10 : ℚ) / 583, (4 : ℚ) / 165, (16 : ℚ) / 301], (26209 : ℚ) / 104, ⟨504, 18, (1 : ℚ) / 52⟩⟩,
  ⟨5, 7, 1345, (45461000 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583], (17161 : ℚ) / 67, ⟨512, 18, (18 : ℚ) / 67⟩⟩,
  ⟨5, 7, 2208, (24876800 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (10 : ℚ) / 583], (41497 : ℚ) / 160, ⟨518, 18, (57 : ℚ) / 80⟩⟩,
  ⟨5, 7, 3963, (44649800 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393, (19 : ℚ) / 459], (11327 : ℚ) / 44, ⟨514, 18, (19 : ℚ) / 22⟩⟩,
  ⟨5, 7, 6115, (206687000 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (11 : ℚ) / 479, (17 : ℚ) / 555], (33811 : ℚ) / 131, ⟨516, 18, (26 : ℚ) / 131⟩⟩,
  ⟨5, 7, 6561, (73920600 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (7 : ℚ) / 464, (7 : ℚ) / 348, (7 : ℚ) / 261], (69767 : ℚ) / 272, ⟨512, 18, (135 : ℚ) / 136⟩⟩,
  ⟨5, 7, 8019, (90347400 : ℚ) / 2627, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54, (2 : ℚ) / 81], (16082 : ℚ) / 63, ⟨510, 18, (34 : ℚ) / 63⟩⟩,
  ⟨5, 7, 10981, (371157800 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 827, (8 : ℚ) / 827, (17 : ℚ) / 1318, (34 : ℚ) / 1977, (4 : ℚ) / 165], (31055 : ℚ) / 122, ⟨509, 18, (6 : ℚ) / 61⟩⟩,
  ⟨5, 7, 13609, (459984200 : ℚ) / 7881, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249, (9 : ℚ) / 121], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393, (10 : ℚ) / 583, (4 : ℚ) / 165], (38455 : ℚ) / 152, ⟨505, 18, (75 : ℚ) / 76⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393], (30811 : ℚ) / 124, ⟨496, 18, (59 : ℚ) / 62⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (17 : ℚ) / 1393], (15103 : ℚ) / 60, ⟨503, 18, (13 : ℚ) / 30⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356, (13 : ℚ) / 443], (18418 : ℚ) / 73, ⟨504, 18, (44 : ℚ) / 73⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (4 : ℚ) / 247, (16 : ℚ) / 741], (45509 : ℚ) / 182, ⟨500, 18, (9 : ℚ) / 91⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (1 : ℚ) / 95, (4 : ℚ) / 285, (7 : ℚ) / 374], (31475 : ℚ) / 126, ⟨499, 18, (38 : ℚ) / 63⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 827, (8 : ℚ) / 827, (17 : ℚ) / 1318, (34 : ℚ) / 1977], (12441 : ℚ) / 50, ⟨497, 18, (16 : ℚ) / 25⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529, (299209 : ℚ) / 5968249], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393, (10 : ℚ) / 583], (24935 : ℚ) / 101, ⟨493, 18, (77 : ℚ) / 101⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356], (38959 : ℚ) / 164, ⟨475, 18, (9 : ℚ) / 82⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (3 : ℚ) / 356], (12027 : ℚ) / 49, ⟨490, 18, (44 : ℚ) / 49⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908, (15 : ℚ) / 727], (8387 : ℚ) / 35, ⟨479, 18, (9 : ℚ) / 35⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (7 : ℚ) / 625, (18 : ℚ) / 1205], (34687 : ℚ) / 144, ⟨481, 18, (55 : ℚ) / 72⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (3 : ℚ) / 413, (4 : ℚ) / 413, (7 : ℚ) / 542], (24809 : ℚ) / 102, ⟨486, 18, (23 : ℚ) / 51⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721, (1006009 : ℚ) / 30503529], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347, (17 : ℚ) / 1393], (9371 : ℚ) / 39, ⟨480, 18, (22 : ℚ) / 39⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (19691 : ℚ) / 86, ⟨457, 18, (40 : ℚ) / 43⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (1 : ℚ) / 81], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (5 : ℚ) / 908], (14064 : ℚ) / 61, ⟨461, 18, (7 : ℚ) / 61⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (6 : ℚ) / 1609, (4 : ℚ) / 287], (8495 : ℚ) / 37, ⟨459, 18, (7 : ℚ) / 37⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(85849 : ℚ) / 110103049, (253009 : ℚ) / 81414529, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 1289, (8 : ℚ) / 1057, (11 : ℚ) / 1090], (35208 : ℚ) / 151, ⟨466, 18, (50 : ℚ) / 151⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(85849 : ℚ) / 110103049, (431649 : ℚ) / 63123025, (1 : ℚ) / 81, (50625 : ℚ) / 2436721], [(1 : ℚ) / 1283, (3 : ℚ) / 617, (4 : ℚ) / 617, (3 : ℚ) / 347], (18055 : ℚ) / 78, ⟨462, 18, (37 : ℚ) / 39⟩⟩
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
  ⟨4, 8, 999, (22510800 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 571, (16 : ℚ) / 1713, (17 : ℚ) / 1365, (32 : ℚ) / 1927, (9 : ℚ) / 380, (13 : ℚ) / 235], (35335 : ℚ) / 139, ⟨508, 18, (58 : ℚ) / 139⟩⟩,
  ⟨4, 8, 1053, (23727600 : ℚ) / 10957, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329, (25 : ℚ) / 196], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380, (13 : ℚ) / 235], (71011 : ℚ) / 282, ⟨503, 18, (88 : ℚ) / 141⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302], (26415 : ℚ) / 103, ⟨512, 18, (94 : ℚ) / 103⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (5 : ℚ) / 302], (29863 : ℚ) / 115, ⟨519, 18, (41 : ℚ) / 115⟩⟩,
  ⟨5, 7, 3963, (53579760 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254, (13 : ℚ) / 323], (23709 : ℚ) / 92, ⟨515, 18, (19 : ℚ) / 46⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (11 : ℚ) / 493, (18 : ℚ) / 605], (35653 : ℚ) / 138, ⟨516, 18, (49 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (8 : ℚ) / 549, (13 : ℚ) / 669, (32 : ℚ) / 1235], (142147 : ℚ) / 554, ⟨513, 18, (46 : ℚ) / 277⟩⟩,
  ⟨5, 7, 8019, (108416880 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (6 : ℚ) / 595, (8 : ℚ) / 595, (9 : ℚ) / 502, (6 : ℚ) / 251], (36275 : ℚ) / 142, ⟨510, 18, (65 : ℚ) / 71⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 571, (16 : ℚ) / 1713, (17 : ℚ) / 1365, (32 : ℚ) / 1927, (9 : ℚ) / 380], (5864 : ℚ) / 23, ⟨509, 18, (21 : ℚ) / 23⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 3563, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225, (342225 : ℚ) / 4739329], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302, (9 : ℚ) / 380], (36013 : ℚ) / 142, ⟨507, 18, (16 : ℚ) / 71⟩⟩,
  ⟨6, 6, 16952, (114595520 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254], (2743 : ℚ) / 11, ⟨498, 18, (8 : ℚ) / 11⟩⟩,
  ⟨6, 6, 27910, (188671600 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (3 : ℚ) / 254], (33849 : ℚ) / 134, ⟨505, 18, (14 : ℚ) / 67⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255, (4 : ℚ) / 141], (14179 : ℚ) / 56, ⟨506, 18, (11 : ℚ) / 28⟩⟩,
  ⟨6, 6, 73429, (496380040 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (7 : ℚ) / 451, (13 : ℚ) / 628], (18309 : ℚ) / 73, ⟨501, 18, (45 : ℚ) / 73⟩⟩,
  ⟨6, 6, 101500, (686140000 : ℚ) / 1107, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (3 : ℚ) / 296, (1 : ℚ) / 74, (2 : ℚ) / 111], (5515 : ℚ) / 22, ⟨501, 18, (4 : ℚ) / 11⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (4 : ℚ) / 571, (16 : ℚ) / 1713, (17 : ℚ) / 1365, (32 : ℚ) / 1927], (9745 : ℚ) / 39, ⟨499, 18, (29 : ℚ) / 39⟩⟩,
  ⟨6, 6, 153954, (38545520 : ℚ) / 41, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449, (1181569 : ℚ) / 24354225], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254, (5 : ℚ) / 302], (18859 : ℚ) / 76, ⟨496, 18, (11 : ℚ) / 38⟩⟩,
  ⟨7, 5, 196186, (1326217360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255], (23823 : ℚ) / 100, ⟨476, 18, (23 : ℚ) / 50⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 255], (69407 : ℚ) / 282, ⟨492, 18, (35 : ℚ) / 141⟩⟩,
  ⟨7, 5, 660861, (4467420360 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367, (8 : ℚ) / 407], (39385 : ℚ) / 164, ⟨480, 18, (25 : ℚ) / 82⟩⟩,
  ⟨7, 5, 1180090, (7977408400 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (12 : ℚ) / 1115, (16 : ℚ) / 1115], (28019 : ℚ) / 116, ⟨483, 18, (5 : ℚ) / 58⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (7 : ℚ) / 998, (10 : ℚ) / 1069, (23 : ℚ) / 1844], (15863 : ℚ) / 65, ⟨488, 18, (6 : ℚ) / 65⟩⟩,
  ⟨7, 5, 2464727, (16661554520 : ℚ) / 839, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849, (62001 : ℚ) / 1940449], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358, (3 : ℚ) / 254], (4585 : ℚ) / 19, ⟨482, 18, (12 : ℚ) / 19⟩⟩,
  ⟨8, 4, 4655428, (31470693280 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (22459 : ℚ) / 98, ⟨458, 18, (17 : ℚ) / 49⟩⟩,
  ⟨8, 4, 5947748, (40206776480 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (2 : ℚ) / 367], (10846 : ℚ) / 47, ⟨461, 18, (25 : ℚ) / 47⟩⟩,
  ⟨8, 4, 12980984, (87751451840 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (6 : ℚ) / 1609, (5 : ℚ) / 376], (17023 : ℚ) / 74, ⟨460, 18, (3 : ℚ) / 37⟩⟩,
  ⟨8, 4, 33046166, (223392082160 : ℚ) / 629, [(83521 : ℚ) / 110691441, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (1 : ℚ) / 425, (12 : ℚ) / 1645, (5 : ℚ) / 514], (33665 : ℚ) / 144, ⟨467, 18, (41 : ℚ) / 72⟩⟩,
  ⟨8, 4, 39054560, (264008825600 : ℚ) / 629, [(83521 : ℚ) / 110691441, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (797449 : ℚ) / 39601849], [(2 : ℚ) / 2651, (5 : ℚ) / 1061, (7 : ℚ) / 1114, (3 : ℚ) / 358], (24391 : ℚ) / 105, ⟨464, 18, (62 : ℚ) / 105⟩⟩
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
  ⟨4, 8, 999, (5194800 : ℚ) / 3743, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330, (11 : ℚ) / 182], (18498 : ℚ) / 73, ⟨506, 18, (58 : ℚ) / 73⟩⟩,
  ⟨4, 8, 1053, (5475600 : ℚ) / 3743, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330, (11 : ℚ) / 182], (18312 : ℚ) / 73, ⟨501, 18, (51 : ℚ) / 73⟩⟩,
  ⟨5, 7, 1345, (18184400 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (1023 : ℚ) / 4, ⟨511, 18, (1 : ℚ) / 2⟩⟩,
  ⟨5, 7, 2208, (29852160 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 465], (46097 : ℚ) / 178, ⟨517, 18, (84 : ℚ) / 89⟩⟩,
  ⟨5, 7, 3963, (53579760 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650, (7 : ℚ) / 193], (22107 : ℚ) / 86, ⟨514, 18, (5 : ℚ) / 43⟩⟩,
  ⟨5, 7, 6115, (82674800 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (5 : ℚ) / 248, (5 : ℚ) / 186], (80933 : ℚ) / 314, ⟨515, 18, (78 : ℚ) / 157⟩⟩,
  ⟨5, 7, 6561, (88704720 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (20 : ℚ) / 1501, (7 : ℚ) / 394, (5 : ℚ) / 211], (37937 : ℚ) / 148, ⟨512, 18, (49 : ℚ) / 74⟩⟩,
  ⟨5, 7, 8019, (9856080 : ℚ) / 443, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (5 : ℚ) / 538, (10 : ℚ) / 807, (21 : ℚ) / 1271, (13 : ℚ) / 590], (43449 : ℚ) / 170, ⟨511, 18, (14 : ℚ) / 85⟩⟩,
  ⟨5, 7, 10981, (148463120 : ℚ) / 4873, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023, (7 : ℚ) / 330], (59725 : ℚ) / 234, ⟨510, 18, (55 : ℚ) / 117⟩⟩,
  ⟨5, 7, 13609, (183993680 : ℚ) / 4873, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361, (27225 : ℚ) / 405769], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465, (7 : ℚ) / 330], (18523 : ℚ) / 73, ⟨507, 18, (35 : ℚ) / 73⟩⟩,
  ⟨6, 6, 16952, (229191040 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (14716 : ℚ) / 59, ⟨498, 18, (50 : ℚ) / 59⟩⟩,
  ⟨6, 6, 27910, (377343200 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (7 : ℚ) / 650], (38405 : ℚ) / 152, ⟨505, 18, (25 : ℚ) / 76⟩⟩,
  ⟨6, 6, 73429, (992760080 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (12 : ℚ) / 1547, (11 : ℚ) / 426], (14183 : ℚ) / 56, ⟨506, 18, (15 : ℚ) / 28⟩⟩,
  ⟨6, 6, 73429, (992760080 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (2 : ℚ) / 367, (2 : ℚ) / 139, (8 : ℚ) / 417], (20597 : ℚ) / 82, ⟨502, 18, (15 : ℚ) / 41⟩⟩,
  ⟨6, 6, 101500, (1372280000 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (431649 : ℚ) / 63123025, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (6 : ℚ) / 1609, (3 : ℚ) / 316, (1 : ℚ) / 79, (4 : ℚ) / 237], (7289 : ℚ) / 29, ⟨502, 18, (20 : ℚ) / 29⟩⟩,
  ⟨6, 6, 131769, (1781516880 : ℚ) / 2447, [(81 : ℚ) / 108241, (253009 : ℚ) / 81414529, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (1 : ℚ) / 424, (5 : ℚ) / 758, (3 : ℚ) / 341, (4 : ℚ) / 341, (16 : ℚ) / 1023], (40131 : ℚ) / 160, ⟨501, 18, (51 : ℚ) / 80⟩⟩,
  ⟨6, 6, 153954, (2081458080 : ℚ) / 2447, [(81 : ℚ) / 108241, (431649 : ℚ) / 63123025, (613089 : ℚ) / 49885969, (49729 : ℚ) / 2480625, (61009 : ℚ) / 1979649, (1155625 : ℚ) / 25190361], [(2 : ℚ) / 2673, (5 : ℚ) / 1078, (3 : ℚ) / 485, (4 : ℚ) / 485, (16 : ℚ) / 1455, (7 : ℚ) / 465], (12447 : ℚ) / 50, ⟨497, 18, (22 : ℚ) / 25⟩⟩,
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
    (`D = 360360`, `B_scen = 265.371`, `B_target = 265.3735`,
    `53` primes in `[19..307]`). -/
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
        266 1 62 100 modulus_13_G_baseLcm_p_gt_14 primes_13_G_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `G/baseLcm/B191`
    (`D = 360360`, `B_scen = 265.371`, `B_target = 265.3735`,
    `44` primes in `[191..461]`). -/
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
        266 16 39 1000 modulus_13_G_baseLcm_B191 primes_13_G_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_13 tables_13_G_baseLcm_cover tables_13_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_G_baseLcm

/-! ### `n = 14` (`k = 15`) Track `G` / `baseLcm` (`D = 360360`, `B_scen = 314.3556`, `B_target = 314.3562`, `9` intervals) -/

section Track_14_G_baseLcm

def B_scen_14_G_baseLcm : ℚ := (14146 : ℚ) / 45
def B_target_14_G_baseLcm : ℚ := (1571781 : ℚ) / 5000
theorem B_scen_le_target_14_G_baseLcm : B_scen_14_G_baseLcm ≤ B_target_14_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_15` (`62` primes, `[17..373]`). -/
def primes_14_G_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 353, 359, 373
]
def NQ_14_G_baseLcm_p_gt_15 : ℕ := 96139055047623540492619026032429541582930911633491324364277519793361449326474642949447106959037583682466104684946655947034289698197
def modulus_14_G_baseLcm_p_gt_15 : ℕ := 34644669876961619051920192221046309604824983316244933647911047032735731879288402333262759463758783655813485484267376937073276635642270920

theorem primes_14_G_baseLcm_p_gt_15_prod_eq : (primes_14_G_baseLcm_p_gt_15.prod : ℕ) = NQ_14_G_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_G_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 315 16 4 100 modulus_14_G_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_p_gt_15 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_p_gt_15 315 16 4 100 modulus_14_G_baseLcm_p_gt_15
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
    checkPrimeCert 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 315 1 64 100 modulus_14_G_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_G_baseLcm_B211 :
    (B_target_14_G_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_G_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_G_baseLcm primes_14_G_baseLcm_B211 315 1 64 100 modulus_14_G_baseLcm_B211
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
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (18 : ℚ) / 701, (24 : ℚ) / 701], (46129 : ℚ) / 148, ⟨623, 18, (27 : ℚ) / 74⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (7 : ℚ) / 411, (28 : ℚ) / 1233, (38 : ℚ) / 1255], (12112 : ℚ) / 39, ⟨621, 18, (5 : ℚ) / 39⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 587, (28 : ℚ) / 1761, (59 : ℚ) / 2783, (61 : ℚ) / 2158], (69729 : ℚ) / 226, ⟨617, 18, (8 : ℚ) / 113⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941, (7 : ℚ) / 260], (24479 : ℚ) / 80, ⟨611, 18, (39 : ℚ) / 40⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557, (15 : ℚ) / 779, (13 : ℚ) / 487], (26707 : ℚ) / 88, ⟨606, 18, (43 : ℚ) / 44⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025, (438244 : ℚ) / 4995225], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779, (13 : ℚ) / 487], (13243 : ℚ) / 44, ⟨601, 18, (21 : ℚ) / 22⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788], (29039 : ℚ) / 96, ⟨604, 18, (47 : ℚ) / 48⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (11 : ℚ) / 788], (16122 : ℚ) / 53, ⟨608, 18, (20 : ℚ) / 53⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890, (9 : ℚ) / 271], (56085 : ℚ) / 184, ⟨609, 18, (57 : ℚ) / 92⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (7 : ℚ) / 377, (18 : ℚ) / 727], (44455 : ℚ) / 146, ⟨608, 18, (71 : ℚ) / 73⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 569, (18 : ℚ) / 1097, (24 : ℚ) / 1097], (16639 : ℚ) / 55, ⟨605, 18, (3 : ℚ) / 55⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (7 : ℚ) / 818, (14 : ℚ) / 1227, (41 : ℚ) / 2695, (67 : ℚ) / 3303], (16528 : ℚ) / 55, ⟨601, 18, (1 : ℚ) / 55⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557, (15 : ℚ) / 779], (38099 : ℚ) / 128, ⟨595, 18, (19 : ℚ) / 64⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225, (6220036 : ℚ) / 101909025], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788, (15 : ℚ) / 779], (24516 : ℚ) / 83, ⟨590, 18, (62 : ℚ) / 83⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890], (10457 : ℚ) / 36, ⟨580, 18, (17 : ℚ) / 18⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 890], (28049 : ℚ) / 94, ⟨596, 18, (37 : ℚ) / 47⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964, (9 : ℚ) / 374], (37049 : ℚ) / 126, ⟨588, 18, (5 : ℚ) / 63⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (13 : ℚ) / 968, (13 : ℚ) / 726], (9917953 : ℚ) / 33792, ⟨586, 20, (16897 : ℚ) / 16896⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511], (29947 : ℚ) / 102, ⟨587, 18, (10 : ℚ) / 51⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (9 : ℚ) / 1486, (5 : ℚ) / 619, (6 : ℚ) / 557, (8 : ℚ) / 557], (30237 : ℚ) / 104, ⟨581, 18, (25 : ℚ) / 52⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025, (1350244 : ℚ) / 32319225], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890, (11 : ℚ) / 788], (35657 : ℚ) / 124, ⟨575, 18, (7 : ℚ) / 62⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964], (27223 : ℚ) / 96, ⟨567, 18, (7 : ℚ) / 48⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 964], (20826 : ℚ) / 73, ⟨570, 18, (42 : ℚ) / 73⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616, (7 : ℚ) / 403], (11009 : ℚ) / 39, ⟨564, 18, (22 : ℚ) / 39⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (9 : ℚ) / 944, (3 : ℚ) / 236], (13503 : ℚ) / 47, ⟨574, 18, (28 : ℚ) / 47⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1137, (11 : ℚ) / 1340, (11 : ℚ) / 1005], (31865 : ℚ) / 112, ⟨569, 18, (1 : ℚ) / 56⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225, (4553956 : ℚ) / 163712025], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574, (9 : ℚ) / 890], (38963 : ℚ) / 138, ⟨564, 18, (47 : ℚ) / 69⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616], (23603 : ℚ) / 88, ⟨536, 18, (19 : ℚ) / 44⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (3 : ℚ) / 616], (35271 : ℚ) / 130, ⟨542, 18, (41 : ℚ) / 65⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (1898884 : ℚ) / 340956225, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 979, (7 : ℚ) / 577], (6025 : ℚ) / 22, ⟨547, 18, (8 : ℚ) / 11⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1075, (6 : ℚ) / 691], (58817 : ℚ) / 216, ⟨544, 18, (65 : ℚ) / 108⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (1898884 : ℚ) / 340956225, (2775556 : ℚ) / 265853025, (3678724 : ℚ) / 207792225], [(2 : ℚ) / 3155, (7 : ℚ) / 1686, (11 : ℚ) / 1987, (19 : ℚ) / 2574], (20021 : ℚ) / 74, ⟨541, 18, (4 : ℚ) / 37⟩⟩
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
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (13 : ℚ) / 509, (11 : ℚ) / 323], (16221 : ℚ) / 52, ⟨623, 18, (23 : ℚ) / 26⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (17 : ℚ) / 1002, (34 : ℚ) / 1503, (136 : ℚ) / 4509], (14610 : ℚ) / 47, ⟨621, 18, (33 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (4 : ℚ) / 337, (11 : ℚ) / 695, (13 : ℚ) / 616, (13 : ℚ) / 462], (8338 : ℚ) / 27, ⟨617, 18, (17 : ℚ) / 27⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (14 : ℚ) / 1651, (56 : ℚ) / 4953, (224 : ℚ) / 14859, (225 : ℚ) / 11194, (83 : ℚ) / 3097], (29702 : ℚ) / 97, ⟨612, 18, (40 : ℚ) / 97⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261, (3 : ℚ) / 113], (20651 : ℚ) / 68, ⟨607, 18, (13 : ℚ) / 34⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (3 : ℚ) / 113], (76517 : ℚ) / 254, ⟨602, 18, (63 : ℚ) / 127⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (27849 : ℚ) / 92, ⟨605, 18, (19 : ℚ) / 46⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (32267 : ℚ) / 106, ⟨608, 18, (43 : ℚ) / 53⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (19 : ℚ) / 575], (10066 : ℚ) / 33, ⟨610, 18, (2 : ℚ) / 33⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (26 : ℚ) / 1405, (19 : ℚ) / 770], (43273 : ℚ) / 142, ⟨609, 18, (34 : ℚ) / 71⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 408, (5 : ℚ) / 306, (9 : ℚ) / 413], (6358 : ℚ) / 21, ⟨605, 18, (11 : ℚ) / 21⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941], (33979 : ℚ) / 113, ⟨601, 18, (45 : ℚ) / 113⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261], (78027 : ℚ) / 262, ⟨595, 18, (82 : ℚ) / 131⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (9755 : ℚ) / 33, ⟨591, 18, (7 : ℚ) / 33⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (21218 : ℚ) / 73, ⟨581, 18, (23 : ℚ) / 73⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (5673 : ℚ) / 19, ⟨597, 18, (3 : ℚ) / 19⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 208], (24423 : ℚ) / 83, ⟨588, 18, (42 : ℚ) / 83⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (7 : ℚ) / 523, (28 : ℚ) / 1569], (22321 : ℚ) / 76, ⟨587, 18, (15 : ℚ) / 38⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (12 : ℚ) / 1369, (9 : ℚ) / 770, (6 : ℚ) / 385], (37013 : ℚ) / 126, ⟨587, 18, (32 : ℚ) / 63⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399], (24433 : ℚ) / 84, ⟨581, 18, (31 : ℚ) / 42⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493, (25 : ℚ) / 1799], (45465 : ℚ) / 158, ⟨575, 18, (40 : ℚ) / 79⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (34621 : ℚ) / 122, ⟨567, 18, (34 : ℚ) / 61⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (43395 : ℚ) / 152, ⟨570, 18, (75 : ℚ) / 76⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208, (3 : ℚ) / 173], (127665 : ℚ) / 452, ⟨564, 18, (201 : ℚ) / 226⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 316, (1 : ℚ) / 79], (48861 : ℚ) / 170, ⟨574, 18, (71 : ℚ) / 85⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 653, (5 : ℚ) / 612, (5 : ℚ) / 459], (89937 : ℚ) / 316, ⟨569, 18, (35 : ℚ) / 158⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410, (5 : ℚ) / 493], (48591 : ℚ) / 172, ⟨565, 18, (1 : ℚ) / 86⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208], (8051 : ℚ) / 30, ⟨536, 18, (11 : ℚ) / 15⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 208], (40177 : ℚ) / 148, ⟨542, 18, (69 : ℚ) / 74⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 333], (42195 : ℚ) / 154, ⟨547, 18, (76 : ℚ) / 77⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1706, (7 : ℚ) / 814], (4359 : ℚ) / 16, ⟨544, 18, (7 : ℚ) / 8⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(2 : ℚ) / 3155, (1 : ℚ) / 243, (4 : ℚ) / 729, (3 : ℚ) / 410], (19764 : ℚ) / 73, ⟨541, 18, (35 : ℚ) / 73⟩⟩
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

def prevCells_14_G_baseLcm_i1_s3 : List CellRow := [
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
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (13 : ℚ) / 509, (11 : ℚ) / 323], (56893 : ℚ) / 182, ⟨625, 18, (18 : ℚ) / 91⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (17 : ℚ) / 1002, (34 : ℚ) / 1503, (136 : ℚ) / 4509], (39873 : ℚ) / 128, ⟨623, 18, (1 : ℚ) / 64⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (4 : ℚ) / 337, (11 : ℚ) / 695, (13 : ℚ) / 616, (13 : ℚ) / 462], (21663 : ℚ) / 70, ⟨618, 18, (33 : ℚ) / 35⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (14 : ℚ) / 1651, (56 : ℚ) / 4953, (224 : ℚ) / 14859, (225 : ℚ) / 11194, (83 : ℚ) / 3097], (15650 : ℚ) / 51, ⟨613, 18, (37 : ℚ) / 51⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261, (3 : ℚ) / 113], (7000 : ℚ) / 23, ⟨608, 18, (16 : ℚ) / 23⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025, (86436 : ℚ) / 990025], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261, (3 : ℚ) / 113], (15709 : ℚ) / 52, ⟨604, 18, (5 : ℚ) / 26⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (57639 : ℚ) / 190, ⟨606, 18, (69 : ℚ) / 95⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (25 : ℚ) / 1799], (58877 : ℚ) / 193, ⟨610, 18, (24 : ℚ) / 193⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493, (19 : ℚ) / 575], (30263 : ℚ) / 99, ⟨611, 18, (37 : ℚ) / 99⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (26 : ℚ) / 1405, (19 : ℚ) / 770], (47031 : ℚ) / 154, ⟨610, 18, (61 : ℚ) / 77⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 408, (5 : ℚ) / 306, (9 : ℚ) / 413], (13047 : ℚ) / 43, ⟨606, 18, (36 : ℚ) / 43⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 587, (20 : ℚ) / 1761, (27 : ℚ) / 1783, (19 : ℚ) / 941], (17780 : ℚ) / 59, ⟨602, 18, (42 : ℚ) / 59⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399, (5 : ℚ) / 261], (48949 : ℚ) / 164, ⟨596, 18, (77 : ℚ) / 82⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225, (1552516 : ℚ) / 25553025], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799, (5 : ℚ) / 261], (45061 : ℚ) / 152, ⟨592, 18, (69 : ℚ) / 76⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (10196 : ℚ) / 35, ⟨582, 18, (22 : ℚ) / 35⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 493], (52067 : ℚ) / 174, ⟨598, 18, (41 : ℚ) / 87⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694, (5 : ℚ) / 208], (42467 : ℚ) / 144, ⟨589, 18, (59 : ℚ) / 72⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (7 : ℚ) / 523, (28 : ℚ) / 1569], (14129 : ℚ) / 48, ⟨588, 18, (17 : ℚ) / 24⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (12 : ℚ) / 1369, (9 : ℚ) / 770, (6 : ℚ) / 385], (39451 : ℚ) / 134, ⟨588, 18, (55 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 995, (8 : ℚ) / 995, (11 : ℚ) / 1026, (20 : ℚ) / 1399], (22739 : ℚ) / 78, ⟨583, 18, (2 : ℚ) / 39⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025, (66564 : ℚ) / 1600225], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493, (25 : ℚ) / 1799], (54257 : ℚ) / 188, ⟨577, 18, (19 : ℚ) / 94⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (24177 : ℚ) / 85, ⟨568, 18, (74 : ℚ) / 85⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (5 : ℚ) / 694], (93285 : ℚ) / 326, ⟨572, 18, (49 : ℚ) / 163⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208, (3 : ℚ) / 173], (41899 : ℚ) / 148, ⟨566, 18, (15 : ℚ) / 74⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (3 : ℚ) / 316, (1 : ℚ) / 79], (42635 : ℚ) / 148, ⟨576, 18, (11 : ℚ) / 74⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (4 : ℚ) / 653, (5 : ℚ) / 612, (5 : ℚ) / 459], (24533 : ℚ) / 86, ⟨570, 18, (23 : ℚ) / 43⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225, (1136356 : ℚ) / 41024025], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881, (5 : ℚ) / 493], (23235 : ℚ) / 82, ⟨566, 18, (29 : ℚ) / 41⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208], (34435 : ℚ) / 128, ⟨538, 18, (3 : ℚ) / 64⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (1 : ℚ) / 208], (33199 : ℚ) / 122, ⟨544, 18, (15 : ℚ) / 61⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 333], (39275 : ℚ) / 143, ⟨549, 18, (43 : ℚ) / 143⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (11 : ℚ) / 1706, (7 : ℚ) / 814], (23213 : ℚ) / 85, ⟨546, 18, (16 : ℚ) / 85⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (306916 : ℚ) / 29648025, (407044 : ℚ) / 23184225], [(1 : ℚ) / 1807, (5 : ℚ) / 1209, (20 : ℚ) / 3627, (80 : ℚ) / 10881], (30961 : ℚ) / 114, ⟨543, 18, (10 : ℚ) / 57⟩⟩
]

theorem prevCells_14_G_baseLcm_i1_s3_ok_p1 :
    (prevCells_14_G_baseLcm_i1_s3.take 21).all (checkCellRow 14 ((25831 : ℚ) / 82)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i1_s3_ok_p2 :
    (prevCells_14_G_baseLcm_i1_s3.drop 21).all (checkCellRow 14 ((25831 : ℚ) / 82)) = true := by
  decide +kernel

theorem prevCells_14_G_baseLcm_i1_s3_ok :
    prevCells_14_G_baseLcm_i1_s3.all (checkCellRow 14 ((25831 : ℚ) / 82)) = true :=
  StagedCells.list_all_of_split 21 prevCells_14_G_baseLcm_i1_s3 (checkCellRow 14 ((25831 : ℚ) / 82)) prevCells_14_G_baseLcm_i1_s3_ok_p1 prevCells_14_G_baseLcm_i1_s3_ok_p2

def lam_14_G_baseLcm_i1_s3 : List (ℕ × ℚ) := [(4, (9328912644096735150490 : ℚ)), (5, (5126637758375487684420 : ℚ)), (6, (1475772170747973171622 : ℚ)), (7, (449010079591524380338 : ℚ)), (8, (68926142348916690019 : ℚ)), (9, (7585216443702609482 : ℚ))]

theorem lam_14_G_baseLcm_i1_s3_ok_p1_p1 :
    ((prevCells_14_G_baseLcm_i1_s3.take 21).take 10).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s3_ok_p1_p2 :
    ((prevCells_14_G_baseLcm_i1_s3.take 21).drop 10).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s3_ok_p1 :
    (prevCells_14_G_baseLcm_i1_s3.take 21).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 10 (prevCells_14_G_baseLcm_i1_s3.take 21) (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) lam_14_G_baseLcm_i1_s3_ok_p1_p1 lam_14_G_baseLcm_i1_s3_ok_p1_p2

theorem lam_14_G_baseLcm_i1_s3_ok_p2_p1 :
    ((prevCells_14_G_baseLcm_i1_s3.drop 21).take 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s3_ok_p2_p2 :
    ((prevCells_14_G_baseLcm_i1_s3.drop 21).drop 11).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_14_G_baseLcm_i1_s3_ok_p2 :
    (prevCells_14_G_baseLcm_i1_s3.drop 21).all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 11 (prevCells_14_G_baseLcm_i1_s3.drop 21) (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) lam_14_G_baseLcm_i1_s3_ok_p2_p1 lam_14_G_baseLcm_i1_s3_ok_p2_p2

theorem lam_14_G_baseLcm_i1_s3_ok :
    prevCells_14_G_baseLcm_i1_s3.all (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 21 prevCells_14_G_baseLcm_i1_s3 (checkCellLambdaRow lam_14_G_baseLcm_i1_s3) lam_14_G_baseLcm_i1_s3_ok_p1 lam_14_G_baseLcm_i1_s3_ok_p2

def dmaxW_14_G_baseLcm_i1_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 12, 177, 2, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨616, 18, (45 : ℚ) / 101⟩⟩,
  ⟨1, 13, 177, 1, (14884 : ℚ) / 23474025, (1 : ℚ), ⟨590, 18, (65 : ℚ) / 68⟩⟩
]

theorem dmaxW_14_G_baseLcm_i1_s3_ok :
    dmaxW_14_G_baseLcm_i1_s3.all (checkDmaxWitnessCellRowQ 128 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_G_baseLcm lam_14_G_baseLcm_i1_s3) = true := by
  decide +kernel

def B_prior_14_G_baseLcm_i1_s3 : ℚ := (25831 : ℚ) / 82

def pdW_14_G_baseLcm_i1_s3 : List PddWitness := [
  ⟨1, 11, 177, (2 : ℚ), ⟨623, 18, (10 : ℚ) / 39⟩, 316, 1, 98, 100⟩,
  ⟨11, 2, 55, (10185 : ℚ), ⟨620, 18, (149 : ℚ) / 182⟩, 316, 1, 98, 100⟩,
  ⟨11, 3, 55, (53765 : ℚ), ⟨616, 18, (13 : ℚ) / 62⟩, 316, 1, 98, 100⟩,
  ⟨12, 2, 19, (3064 : ℚ), ⟨620, 18, (24 : ℚ) / 29⟩, 316, 1, 98, 100⟩
]

theorem pdW_14_G_baseLcm_i1_s3_ok :
    pdW_14_G_baseLcm_i1_s3.all (checkPddWitnessRowQ 128 14 B_prior_14_G_baseLcm_i1_s3 StagedCellsLow.sharpM_14 lam_14_G_baseLcm_i1_s3 NQ_14_G_baseLcm_p_gt_15 facsBase_14) = true := by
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
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 275, (11 : ℚ) / 324], (23727 : ℚ) / 76, ⟨624, 18, (15 : ℚ) / 38⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (4 : ℚ) / 237, (16 : ℚ) / 711, (31 : ℚ) / 1033], (27373 : ℚ) / 88, ⟨622, 18, (5 : ℚ) / 44⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (3 : ℚ) / 254, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (43263 : ℚ) / 140, ⟨618, 18, (3 : ℚ) / 70⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 830, (11 : ℚ) / 978, (22 : ℚ) / 1467, (88 : ℚ) / 4401, (59 : ℚ) / 2213], (12562 : ℚ) / 41, ⟨612, 18, (32 : ℚ) / 41⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773, (13 : ℚ) / 682, (8 : ℚ) / 303], (82051 : ℚ) / 270, ⟨607, 18, (106 : ℚ) / 135⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625, (1747684 : ℚ) / 20115225], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682, (8 : ℚ) / 303], (129041 : ℚ) / 428, ⟨602, 18, (213 : ℚ) / 214⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502], (47857 : ℚ) / 158, ⟨605, 18, (62 : ℚ) / 79⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (7 : ℚ) / 502], (36551 : ℚ) / 120, ⟨609, 18, (11 : ℚ) / 60⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501, (10 : ℚ) / 303], (104395 : ℚ) / 342, ⟨610, 18, (85 : ℚ) / 171⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (7 : ℚ) / 380, (7 : ℚ) / 285], (30795 : ℚ) / 101, ⟨609, 18, (81 : ℚ) / 101⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (18 : ℚ) / 1475, (24 : ℚ) / 1475, (32 : ℚ) / 1475], (41197 : ℚ) / 136, ⟨605, 18, (57 : ℚ) / 68⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (9 : ℚ) / 448], (47533 : ℚ) / 158, ⟨601, 18, (54 : ℚ) / 79⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773, (13 : ℚ) / 682], (12217 : ℚ) / 41, ⟨595, 18, (39 : ℚ) / 41⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225, (27556 : ℚ) / 455625], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502, (13 : ℚ) / 682], (24257 : ℚ) / 82, ⟨591, 18, (26 : ℚ) / 41⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501], (28505 : ℚ) / 98, ⟨581, 18, (36 : ℚ) / 49⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 501], (21214 : ℚ) / 71, ⟨597, 18, (41 : ℚ) / 71⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697, (5 : ℚ) / 209], (25317 : ℚ) / 86, ⟨588, 18, (33 : ℚ) / 43⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (22 : ℚ) / 1651, (11 : ℚ) / 619], (11753 : ℚ) / 40, ⟨587, 18, (13 : ℚ) / 20⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 917, (22 : ℚ) / 1891, (88 : ℚ) / 5673], (25859 : ℚ) / 88, ⟨587, 18, (31 : ℚ) / 44⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 833, (15 : ℚ) / 1874, (10 : ℚ) / 937, (11 : ℚ) / 773], (91955 : ℚ) / 316, ⟨581, 18, (157 : ℚ) / 158⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025, (3364 : ℚ) / 81225], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501, (7 : ℚ) / 502], (61041 : ℚ) / 212, ⟨575, 18, (91 : ℚ) / 106⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697], (36620 : ℚ) / 129, ⟨567, 18, (97 : ℚ) / 129⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (5 : ℚ) / 697], (42553 : ℚ) / 149, ⟨571, 18, (27 : ℚ) / 149⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210, (7 : ℚ) / 408], (8195 : ℚ) / 29, ⟨565, 18, (5 : ℚ) / 29⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 958, (6 : ℚ) / 479], (17829 : ℚ) / 62, ⟨575, 18, (4 : ℚ) / 31⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 659, (9 : ℚ) / 1112, (3 : ℚ) / 278], (8829 : ℚ) / 31, ⟨569, 18, (19 : ℚ) / 31⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225, (70756 : ℚ) / 2576025], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549, (5 : ℚ) / 501], (60499 : ℚ) / 214, ⟨565, 18, (44 : ℚ) / 107⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210], (36507 : ℚ) / 136, ⟨536, 18, (59 : ℚ) / 68⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 210], (4073 : ℚ) / 15, ⟨543, 18, (1 : ℚ) / 15⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 754], (14524 : ℚ) / 53, ⟨548, 18, (4 : ℚ) / 53⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 779, (6 : ℚ) / 701], (58043 : ℚ) / 213, ⟨545, 18, (1 : ℚ) / 213⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (27556 : ℚ) / 2673225, (228484 : ℚ) / 13068225], [(2 : ℚ) / 3155, (1 : ℚ) / 244, (1 : ℚ) / 183, (4 : ℚ) / 549], (21937 : ℚ) / 81, ⟨541, 18, (53 : ℚ) / 81⟩⟩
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
  ⟨5, 8, 5137, (915320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (2 : ℚ) / 81, (8 : ℚ) / 243], (24754 : ℚ) / 79, ⟨626, 18, (54 : ℚ) / 79⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (13 : ℚ) / 794, (5 : ℚ) / 229, (20 : ℚ) / 687], (31223 : ℚ) / 100, ⟨624, 18, (23 : ℚ) / 50⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (4 : ℚ) / 349, (7 : ℚ) / 458, (14 : ℚ) / 687, (56 : ℚ) / 2061], (23264 : ℚ) / 75, ⟨620, 18, (28 : ℚ) / 75⟩⟩,
  ⟨5, 8, 5768, (11305280 : ℚ) / 517, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258, (10 : ℚ) / 387], (10762 : ℚ) / 35, ⟨614, 18, (34 : ℚ) / 35⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795, (12 : ℚ) / 649, (7 : ℚ) / 274], (37225 : ℚ) / 122, ⟨610, 18, (15 : ℚ) / 61⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025, (432964 : ℚ) / 5130225], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649, (7 : ℚ) / 274], (50275 : ℚ) / 166, ⟨605, 18, (60 : ℚ) / 83⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516], (53469 : ℚ) / 176, ⟨607, 18, (53 : ℚ) / 88⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (7 : ℚ) / 516], (611 : ℚ) / 2, ⟨610, 18, (1 : ℚ)⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514, (5 : ℚ) / 156], (34291 : ℚ) / 112, ⟨612, 18, (19 : ℚ) / 56⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (6 : ℚ) / 335, (8 : ℚ) / 335], (21714 : ℚ) / 71, ⟨611, 18, (47 : ℚ) / 71⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 253, (4 : ℚ) / 253, (16 : ℚ) / 759], (34031 : ℚ) / 112, ⟨607, 18, (39 : ℚ) / 56⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 608, (5 : ℚ) / 456, (5 : ℚ) / 342, (10 : ℚ) / 513], (29565 : ℚ) / 98, ⟨603, 18, (18 : ℚ) / 49⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795, (12 : ℚ) / 649], (36475 : ℚ) / 122, ⟨597, 18, (58 : ℚ) / 61⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025, (682276 : ℚ) / 11594025], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516, (12 : ℚ) / 649], (35931 : ℚ) / 121, ⟨593, 18, (109 : ℚ) / 121⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514], (3499 : ℚ) / 12, ⟨583, 18, (1 : ℚ) / 6⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (5 : ℚ) / 514], (30849 : ℚ) / 103, ⟨599, 18, (1 : ℚ) / 103⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431, (14 : ℚ) / 601], (52529 : ℚ) / 178, ⟨590, 18, (19 : ℚ) / 89⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (7 : ℚ) / 540, (7 : ℚ) / 405], (38879 : ℚ) / 132, ⟨589, 18, (5 : ℚ) / 66⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 709, (5 : ℚ) / 443, (9 : ℚ) / 598], (13252 : ℚ) / 45, ⟨588, 18, (44 : ℚ) / 45⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 514, (2 : ℚ) / 257, (8 : ℚ) / 771, (11 : ℚ) / 795], (39099 : ℚ) / 134, ⟨583, 18, (38 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225, (1331716 : ℚ) / 33005025], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514, (7 : ℚ) / 516], (15309 : ℚ) / 53, ⟨577, 18, (37 : ℚ) / 53⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431], (22753 : ℚ) / 80, ⟨568, 18, (33 : ℚ) / 40⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (3 : ℚ) / 431], (29185 : ℚ) / 102, ⟨572, 18, (13 : ℚ) / 51⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220, (12 : ℚ) / 719], (67379 : ℚ) / 238, ⟨566, 18, (25 : ℚ) / 119⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (8 : ℚ) / 879, (32 : ℚ) / 2637], (33409 : ℚ) / 116, ⟨576, 18, (1 : ℚ) / 58⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 847, (20 : ℚ) / 2541, (7 : ℚ) / 667], (34247 : ℚ) / 120, ⟨570, 18, (47 : ℚ) / 60⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681, (1119364 : ℚ) / 41796225], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986, (5 : ℚ) / 514], (63489 : ℚ) / 224, ⟨566, 18, (97 : ℚ) / 112⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220], (14513 : ℚ) / 54, ⟨537, 18, (14 : ℚ) / 27⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 220], (21205 : ℚ) / 78, ⟨543, 18, (28 : ℚ) / 39⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (10 : ℚ) / 869], (62539 : ℚ) / 228, ⟨548, 18, (67 : ℚ) / 114⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 802, (10 : ℚ) / 1203], (15283 : ℚ) / 56, ⟨545, 18, (23 : ℚ) / 28⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (484 : ℚ) / 47961, (1444 : ℚ) / 84681], [(2 : ℚ) / 3155, (2 : ℚ) / 501, (6 : ℚ) / 1127, (7 : ℚ) / 986], (99052 : ℚ) / 365, ⟨542, 18, (274 : ℚ) / 365⟩⟩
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
  ⟨5, 8, 5137, (80548160 : ℚ) / 4173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (15 : ℚ) / 622, (10 : ℚ) / 311], (24831 : ℚ) / 79, ⟨628, 18, (50 : ℚ) / 79⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (11 : ℚ) / 688, (10 : ℚ) / 469, (23 : ℚ) / 809], (21297 : ℚ) / 68, ⟨626, 18, (13 : ℚ) / 34⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (11 : ℚ) / 984, (11 : ℚ) / 738, (19 : ℚ) / 956, (19 : ℚ) / 717], (72173 : ℚ) / 232, ⟨622, 18, (21 : ℚ) / 116⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 251, (8 : ℚ) / 753, (12 : ℚ) / 847, (16 : ℚ) / 847, (37 : ℚ) / 1469], (34840 : ℚ) / 113, ⟨616, 18, (72 : ℚ) / 113⟩⟩,
  ⟨5, 8, 6435, (2587200 : ℚ) / 107, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255, (5 : ℚ) / 276, (11 : ℚ) / 438], (26335 : ℚ) / 86, ⟨612, 18, (19 : ℚ) / 43⟩⟩,
  ⟨5, 8, 7605, (3057600 : ℚ) / 107, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025, (763876 : ℚ) / 9272025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276, (11 : ℚ) / 438], (17332 : ℚ) / 57, ⟨608, 18, (8 : ℚ) / 57⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691], (24993 : ℚ) / 82, ⟨609, 18, (24 : ℚ) / 41⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 691], (18696 : ℚ) / 61, ⟨612, 18, (60 : ℚ) / 61⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211, (9 : ℚ) / 289], (27637 : ℚ) / 90, ⟨614, 18, (7 : ℚ) / 45⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (7 : ℚ) / 402, (14 : ℚ) / 603], (185891 : ℚ) / 606, ⟨613, 18, (152 : ℚ) / 303⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 608, (7 : ℚ) / 456, (7 : ℚ) / 342], (35349 : ℚ) / 116, ⟨609, 18, (27 : ℚ) / 58⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 376, (1 : ℚ) / 94, (2 : ℚ) / 141, (8 : ℚ) / 423], (49615 : ℚ) / 164, ⟨605, 18, (5 : ℚ) / 82⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255, (5 : ℚ) / 276], (18601 : ℚ) / 62, ⟨600, 18, (1 : ℚ) / 31⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025, (75076 : ℚ) / 1311025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691, (5 : ℚ) / 276], (32195 : ℚ) / 108, ⟨596, 18, (11 : ℚ) / 54⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211], (29229 : ℚ) / 100, ⟨584, 18, (29 : ℚ) / 50⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (2 : ℚ) / 211], (15611 : ℚ) / 52, ⟨600, 18, (11 : ℚ) / 26⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491, (7 : ℚ) / 311], (30179 : ℚ) / 102, ⟨591, 18, (38 : ℚ) / 51⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (7 : ℚ) / 559, (9 : ℚ) / 539], (31891 : ℚ) / 108, ⟨590, 18, (31 : ℚ) / 54⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 612, (5 : ℚ) / 459, (6 : ℚ) / 413], (62589 : ℚ) / 212, ⟨590, 18, (49 : ℚ) / 106⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 1946, (22 : ℚ) / 2919, (88 : ℚ) / 8757, (191 : ℚ) / 14255], (33951 : ℚ) / 116, ⟨585, 18, (21 : ℚ) / 58⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025, (5262436 : ℚ) / 134444025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211, (9 : ℚ) / 691], (79421 : ℚ) / 274, ⟨579, 18, (98 : ℚ) / 137⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491], (96309 : ℚ) / 338, ⟨569, 18, (148 : ℚ) / 169⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (10 : ℚ) / 1491], (33825 : ℚ) / 118, ⟨573, 18, (18 : ℚ) / 59⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457, (9 : ℚ) / 556], (18433 : ℚ) / 65, ⟨567, 18, (11 : ℚ) / 65⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (9 : ℚ) / 1021, (12 : ℚ) / 1021], (16442 : ℚ) / 57, ⟨576, 18, (52 : ℚ) / 57⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 871, (5 : ℚ) / 653, (20 : ℚ) / 1959], (32029 : ℚ) / 112, ⟨571, 18, (53 : ℚ) / 56⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225, (276676 : ℚ) / 10595025], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313, (2 : ℚ) / 211], (23585 : ℚ) / 83, ⟨568, 18, (26 : ℚ) / 83⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (21791 : ℚ) / 81, ⟨538, 18, (4 : ℚ) / 81⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 457], (39458 : ℚ) / 145, ⟨544, 18, (36 : ℚ) / 145⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 451], (40085 : ℚ) / 146, ⟨549, 18, (8 : ℚ) / 73⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (4 : ℚ) / 661, (9 : ℚ) / 1115], (10933 : ℚ) / 40, ⟨546, 18, (13 : ℚ) / 20⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (2696164 : ℚ) / 271755225, (13924 : ℚ) / 837225], [(2 : ℚ) / 3155, (1 : ℚ) / 257, (4 : ℚ) / 771, (16 : ℚ) / 2313], (36165 : ℚ) / 133, ⟨543, 18, (111 : ℚ) / 133⟩⟩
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
  ⟨5, 8, 5137, (7322560 : ℚ) / 443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (11 : ℚ) / 467, (25 : ℚ) / 796], (89233 : ℚ) / 284, ⟨628, 18, (57 : ℚ) / 142⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (18 : ℚ) / 1153, (24 : ℚ) / 1153, (32 : ℚ) / 1153], (12836 : ℚ) / 41, ⟨626, 18, (6 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (8 : ℚ) / 735, (21 : ℚ) / 1447, (28 : ℚ) / 1447, (29 : ℚ) / 1124], (8703 : ℚ) / 28, ⟨621, 18, (9 : ℚ) / 14⟩⟩,
  ⟨5, 8, 5768, (90442240 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689, (2 : ℚ) / 81], (18799 : ℚ) / 61, ⟨616, 18, (22 : ℚ) / 61⟩⟩,
  ⟨5, 8, 6435, (9172800 : ℚ) / 443, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 906, (8 : ℚ) / 1087, (10 : ℚ) / 1019, (26 : ℚ) / 1987, (41 : ℚ) / 2350, (2 : ℚ) / 81], (41641 : ℚ) / 136, ⟨612, 18, (25 : ℚ) / 68⟩⟩,
  ⟨5, 8, 7605, (119246400 : ℚ) / 4873, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225, (1705636 : ℚ) / 21206025], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287, (2 : ℚ) / 81], (31637 : ℚ) / 104, ⟨608, 18, (21 : ℚ) / 52⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701], (63551 : ℚ) / 208, ⟨611, 18, (7 : ℚ) / 104⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (9 : ℚ) / 701], (13211 : ℚ) / 43, ⟨614, 18, (20 : ℚ) / 43⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541, (19 : ℚ) / 628], (42493 : ℚ) / 138, ⟨615, 18, (58 : ℚ) / 69⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (12 : ℚ) / 709, (10 : ℚ) / 443], (12612 : ℚ) / 41, ⟨615, 18, (9 : ℚ) / 41⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 269, (4 : ℚ) / 269, (16 : ℚ) / 807], (30547 : ℚ) / 100, ⟨610, 18, (47 : ℚ) / 50⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (5 : ℚ) / 646, (8 : ℚ) / 775, (17 : ℚ) / 1235, (31 : ℚ) / 1689], (62495 : ℚ) / 206, ⟨606, 18, (77 : ℚ) / 103⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 906, (8 : ℚ) / 1087, (10 : ℚ) / 1019, (26 : ℚ) / 1987, (41 : ℚ) / 2350], (27687 : ℚ) / 92, ⟨601, 18, (41 : ℚ) / 46⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225, (669124 : ℚ) / 12006225], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701, (5 : ℚ) / 287], (1496 : ℚ) / 5, ⟨598, 18, (2 : ℚ) / 5⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541], (12596 : ℚ) / 43, ⟨585, 18, (37 : ℚ) / 43⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (5 : ℚ) / 541], (38509 : ℚ) / 128, ⟨601, 18, (45 : ℚ) / 64⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631, (7 : ℚ) / 317], (19567 : ℚ) / 66, ⟨592, 18, (31 : ℚ) / 33⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (8 : ℚ) / 657, (7 : ℚ) / 431], (16266 : ℚ) / 55, ⟨591, 18, (27 : ℚ) / 55⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 251, (8 : ℚ) / 753, (17 : ℚ) / 1200], (40223 : ℚ) / 136, ⟨591, 18, (35 : ℚ) / 68⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (8 : ℚ) / 1449, (5 : ℚ) / 679, (13 : ℚ) / 1324, (13 : ℚ) / 993], (880 : ℚ) / 3, ⟨586, 18, (2 : ℚ) / 3⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025, (1304164 : ℚ) / 34047225], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541, (9 : ℚ) / 701], (24708 : ℚ) / 85, ⟨581, 18, (31 : ℚ) / 85⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631], (49089 : ℚ) / 172, ⟨570, 18, (69 : ℚ) / 86⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 631], (32157 : ℚ) / 112, ⟨574, 18, (13 : ℚ) / 56⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (11 : ℚ) / 706], (24985 : ℚ) / 88, ⟨567, 18, (37 : ℚ) / 44⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (6 : ℚ) / 703, (7 : ℚ) / 615], (34091 : ℚ) / 118, ⟨577, 18, (48 : ℚ) / 59⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (7 : ℚ) / 1254, (3 : ℚ) / 403, (4 : ℚ) / 403], (15761 : ℚ) / 55, ⟨573, 18, (7 : ℚ) / 55⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225, (1094116 : ℚ) / 42968025], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187, (5 : ℚ) / 541], (19087 : ℚ) / 67, ⟨569, 18, (51 : ℚ) / 67⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31753 : ℚ) / 118, ⟨538, 18, (11 : ℚ) / 59⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (38107 : ℚ) / 140, ⟨544, 18, (27 : ℚ) / 70⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (3 : ℚ) / 281], (31879 : ℚ) / 116, ⟨549, 18, (37 : ℚ) / 58⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 851, (5 : ℚ) / 638], (11497 : ℚ) / 42, ⟨547, 18, (10 : ℚ) / 21⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (879844 : ℚ) / 54243225], [(2 : ℚ) / 3155, (5 : ℚ) / 1319, (6 : ℚ) / 1187, (8 : ℚ) / 1187], (42232 : ℚ) / 155, ⟨544, 18, (144 : ℚ) / 155⟩⟩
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
  ⟨5, 8, 5137, (11506880 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (13 : ℚ) / 569, (11 : ℚ) / 361], (45263 : ℚ) / 144, ⟨628, 18, (47 : ℚ) / 72⟩⟩,
  ⟨5, 8, 5768, (12920320 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (6 : ℚ) / 397, (8 : ℚ) / 397, (14 : ℚ) / 521], (50099 : ℚ) / 160, ⟨626, 18, (19 : ℚ) / 80⟩⟩,
  ⟨5, 8, 5768, (12920320 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (14 : ℚ) / 1329, (36 : ℚ) / 2563, (43 : ℚ) / 2296, (43 : ℚ) / 1722], (12746 : ℚ) / 41, ⟨621, 18, (31 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5768, (12920320 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730, (6 : ℚ) / 251], (15728 : ℚ) / 51, ⟨616, 18, (40 : ℚ) / 51⟩⟩,
  ⟨5, 8, 6435, (14414400 : ℚ) / 787, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789, (7 : ℚ) / 410, (6 : ℚ) / 251], (22075 : ℚ) / 72, ⟨613, 18, (7 : ℚ) / 36⟩⟩,
  ⟨5, 8, 7605, (17035200 : ℚ) / 787, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025, (676 : ℚ) / 8649], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730, (7 : ℚ) / 410, (6 : ℚ) / 251], (35947 : ℚ) / 118, ⟨609, 18, (16 : ℚ) / 59⟩⟩,
  ⟨6, 7, 16952, (66451840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730], (49633 : ℚ) / 162, ⟨612, 18, (61 : ℚ) / 81⟩⟩,
  ⟨6, 7, 21609, (84707280 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (9 : ℚ) / 730], (16328 : ℚ) / 53, ⟨616, 18, (8 : ℚ) / 53⟩⟩,
  ⟨6, 7, 56178, (220217760 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227, (1 : ℚ) / 34], (48771 : ℚ) / 158, ⟨617, 18, (28 : ℚ) / 79⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (14 : ℚ) / 855, (5 : ℚ) / 229], (26822 : ℚ) / 87, ⟨616, 18, (52 : ℚ) / 87⟩⟩,
  ⟨6, 7, 73429, (287841680 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 278, (2 : ℚ) / 139, (8 : ℚ) / 417], (36127 : ℚ) / 118, ⟨612, 18, (19 : ℚ) / 59⟩⟩,
  ⟨6, 7, 77105, (302251600 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (7 : ℚ) / 932, (6 : ℚ) / 599, (8 : ℚ) / 599, (13 : ℚ) / 730], (37723 : ℚ) / 124, ⟨608, 18, (27 : ℚ) / 62⟩⟩,
  ⟨6, 7, 80877, (317037840 : ℚ) / 799, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789, (7 : ℚ) / 410], (33823 : ℚ) / 112, ⟨603, 18, (55 : ℚ) / 56⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025, (662596 : ℚ) / 12215025], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730, (7 : ℚ) / 410], (28225 : ℚ) / 94, ⟨600, 18, (25 : ℚ) / 47⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227], (28175 : ℚ) / 96, ⟨586, 18, (47 : ℚ) / 48⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (2 : ℚ) / 227], (16879 : ℚ) / 56, ⟨602, 18, (23 : ℚ) / 28⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466, (10 : ℚ) / 473], (198395 : ℚ) / 668, ⟨593, 18, (333 : ℚ) / 334⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 770, (6 : ℚ) / 385], (39707 : ℚ) / 134, ⟨592, 18, (43 : ℚ) / 67⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (13 : ℚ) / 1691, (9 : ℚ) / 878, (6 : ℚ) / 439], (15122 : ℚ) / 51, ⟨593, 18, (1 : ℚ) / 51⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (11 : ℚ) / 2058, (7 : ℚ) / 982, (5 : ℚ) / 526, (10 : ℚ) / 789], (32955 : ℚ) / 112, ⟨588, 18, (27 : ℚ) / 56⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225, (206116 : ℚ) / 5546025], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809, (9 : ℚ) / 730], (17788 : ℚ) / 61, ⟨583, 18, (13 : ℚ) / 61⟩⟩,
  ⟨8, 5, 4655428, (1303519840 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466], (57982 : ℚ) / 203, ⟨571, 18, (51 : ℚ) / 203⟩⟩,
  ⟨8, 5, 5947748, (1665369440 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 1466], (13505 : ℚ) / 47, ⟨574, 18, (32 : ℚ) / 47⟩⟩,
  ⟨8, 5, 9260904, (864351040 : ℚ) / 11, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923, (9 : ℚ) / 602], (17621 : ℚ) / 62, ⟨568, 18, (13 : ℚ) / 31⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (1 : ℚ) / 121, (4 : ℚ) / 363], (26621 : ℚ) / 92, ⟨578, 18, (33 : ℚ) / 46⟩⟩,
  ⟨8, 5, 27163265, (7605714200 : ℚ) / 33, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (5 : ℚ) / 921, (7 : ℚ) / 967, (5 : ℚ) / 518], (24982 : ℚ) / 87, ⟨574, 18, (26 : ℚ) / 87⟩⟩,
  ⟨8, 5, 33046166, (9252926480 : ℚ) / 33, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025, (676 : ℚ) / 27225], [(2 : ℚ) / 3155, (1 : ℚ) / 268, (1 : ℚ) / 201, (4 : ℚ) / 603, (16 : ℚ) / 1809], (26839 : ℚ) / 94, ⟨571, 18, (2 : ℚ) / 47⟩⟩,
  ⟨9, 4, 53529732, (104918274720 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (31753 : ℚ) / 118, ⟨538, 18, (11 : ℚ) / 59⟩⟩,
  ⟨9, 4, 83348129, (163362332840 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (4 : ℚ) / 923], (38107 : ℚ) / 140, ⟨544, 18, (27 : ℚ) / 70⟩⟩,
  ⟨9, 4, 298795913, (585639989480 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (6 : ℚ) / 1975, (2 : ℚ) / 191], (6049 : ℚ) / 22, ⟨549, 18, (10 : ℚ) / 11⟩⟩,
  ⟨9, 4, 363507819, (712475325240 : ℚ) / 173, [(14884 : ℚ) / 23474025, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 1604, (3 : ℚ) / 518, (2 : ℚ) / 259], (14245 : ℚ) / 52, ⟨547, 18, (23 : ℚ) / 26⟩⟩,
  ⟨9, 4, 454412005, (890647529800 : ℚ) / 173, [(14884 : ℚ) / 23474025, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (139876 : ℚ) / 8732025], [(2 : ℚ) / 3155, (3 : ℚ) / 802, (2 : ℚ) / 401, (3 : ℚ) / 451], (39275 : ℚ) / 144, ⟨545, 18, (35 : ℚ) / 72⟩⟩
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
  ⟨4, 9, 99, (2587200 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (91204 : ℚ) / 874225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578, (11 : ℚ) / 207], (51555 : ℚ) / 166, ⟨621, 18, (12 : ℚ) / 83⟩⟩,
  ⟨4, 9, 315, (8232000 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242, (22 : ℚ) / 357], (10904 : ℚ) / 35, ⟨623, 18, (3 : ℚ) / 35⟩⟩,
  ⟨4, 9, 366, (9564800 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361, (22 : ℚ) / 357], (26693 : ℚ) / 86, ⟨620, 18, (33 : ℚ) / 43⟩⟩,
  ⟨4, 9, 405, (10584000 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651, (22 : ℚ) / 357], (36491 : ℚ) / 118, ⟨618, 18, (29 : ℚ) / 59⟩⟩,
  ⟨4, 9, 456, (11916800 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043, (22 : ℚ) / 357], (103549 : ℚ) / 336, ⟨616, 18, (61 : ℚ) / 168⟩⟩,
  ⟨4, 9, 495, (12936000 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633, (22 : ℚ) / 357], (13798 : ℚ) / 45, ⟨613, 18, (11 : ℚ) / 45⟩⟩,
  ⟨4, 9, 546, (14268800 : ℚ) / 26393, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185, (22 : ℚ) / 357], (37197 : ℚ) / 122, ⟨609, 18, (48 : ℚ) / 61⟩⟩,
  ⟨4, 9, 585, (15288000 : ℚ) / 26393, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578, (4 : ℚ) / 185, (22 : ℚ) / 357], (67723 : ℚ) / 224, ⟨604, 18, (75 : ℚ) / 112⟩⟩,
  ⟨5, 8, 945, (18522000 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (29203 : ℚ) / 94, ⟨621, 18, (16 : ℚ) / 47⟩⟩,
  ⟨5, 8, 1491, (29223600 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 578], (25109 : ℚ) / 80, ⟨627, 18, (29 : ℚ) / 40⟩⟩,
  ⟨5, 8, 2142, (41983200 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709, (9 : ℚ) / 242], (31651 : ℚ) / 102, ⟨620, 18, (31 : ℚ) / 51⟩⟩,
  ⟨5, 8, 5137, (100685200 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (7 : ℚ) / 337, (10 : ℚ) / 361], (67871 : ℚ) / 216, ⟨628, 18, (47 : ℚ) / 108⟩⟩,
  ⟨5, 8, 5768, (113052800 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (3 : ℚ) / 217, (4 : ℚ) / 217, (16 : ℚ) / 651], (3445 : ℚ) / 11, ⟨626, 18, (4 : ℚ) / 11⟩⟩,
  ⟨5, 8, 5768, (113052800 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (17 : ℚ) / 1752, (7 : ℚ) / 541, (18 : ℚ) / 1043, (24 : ℚ) / 1043], (24903 : ℚ) / 80, ⟨622, 18, (23 : ℚ) / 40⟩⟩,
  ⟨5, 8, 5768, (113052800 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 717, (11 : ℚ) / 1183, (14 : ℚ) / 1129, (27 : ℚ) / 1633, (36 : ℚ) / 1633], (46373 : ℚ) / 150, ⟨618, 18, (23 : ℚ) / 75⟩⟩,
  ⟨5, 8, 6435, (126126000 : ℚ) / 9901, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003, (4 : ℚ) / 185], (34748 : ℚ) / 113, ⟨615, 18, (1 : ℚ) / 113⟩⟩,
  ⟨5, 8, 7605, (149058000 : ℚ) / 9901, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225, (264196 : ℚ) / 3629025], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578, (4 : ℚ) / 185], (32397 : ℚ) / 106, ⟨611, 18, (14 : ℚ) / 53⟩⟩,
  ⟨6, 7, 16952, (1329036800 : ℚ) / 19809, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (23301 : ℚ) / 76, ⟨613, 18, (7 : ℚ) / 38⟩⟩,
  ⟨6, 7, 21609, (188238400 : ℚ) / 2201, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (8 : ℚ) / 709], (24355 : ℚ) / 79, ⟨616, 18, (46 : ℚ) / 79⟩⟩,
  ⟨6, 7, 56178, (489372800 : ℚ) / 2201, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598, (17 : ℚ) / 633], (3398 : ℚ) / 11, ⟨617, 18, (9 : ℚ) / 11⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 19809, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (4 : ℚ) / 265, (16 : ℚ) / 795], (69759 : ℚ) / 226, ⟨617, 18, (38 : ℚ) / 113⟩⟩,
  ⟨6, 7, 73429, (5756833600 : ℚ) / 19809, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (5 : ℚ) / 498, (3 : ℚ) / 224, (1 : ℚ) / 56], (39887 : ℚ) / 130, ⟨613, 18, (42 : ℚ) / 65⟩⟩,
  ⟨6, 7, 77105, (6045032000 : ℚ) / 19809, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (9 : ℚ) / 1279, (7 : ℚ) / 746, (10 : ℚ) / 799, (40 : ℚ) / 2397], (29909 : ℚ) / 98, ⟨610, 18, (19 : ℚ) / 49⟩⟩,
  ⟨6, 7, 80877, (2113585600 : ℚ) / 6603, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (5 : ℚ) / 991, (5 : ℚ) / 743, (9 : ℚ) / 1003, (12 : ℚ) / 1003, (16 : ℚ) / 1003], (23349 : ℚ) / 77, ⟨606, 18, (36 : ℚ) / 77⟩⟩,
  ⟨6, 7, 98865, (861224000 : ℚ) / 2201, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809, (91204 : ℚ) / 1782225], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (9 : ℚ) / 578], (27747 : ℚ) / 92, ⟨603, 18, (9 : ℚ) / 46⟩⟩,
  ⟨7, 6, 166825, (653954000 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (36529 : ℚ) / 124, ⟨589, 18, (11 : ℚ) / 62⟩⟩,
  ⟨7, 6, 517270, (155976800 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (5 : ℚ) / 598], (30251 : ℚ) / 100, ⟨605, 18, (1 : ℚ) / 50⟩⟩,
  ⟨7, 6, 660861, (2590575120 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (3 : ℚ) / 494, (10 : ℚ) / 509], (28035 : ℚ) / 94, ⟨596, 18, (23 : ℚ) / 47⟩⟩,
  ⟨7, 6, 841901, (3300251920 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (4 : ℚ) / 923, (4 : ℚ) / 363, (16 : ℚ) / 1089], (21144 : ℚ) / 71, ⟨595, 18, (43 : ℚ) / 71⟩⟩,
  ⟨7, 6, 1180090, (4625952800 : ℚ) / 611, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (7396 : ℚ) / 1334025, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (6 : ℚ) / 1975, (5 : ℚ) / 684, (5 : ℚ) / 513, (17 : ℚ) / 1308], (46523 : ℚ) / 156, ⟨596, 18, (35 : ℚ) / 78⟩⟩,
  ⟨7, 6, 1197248, (361016320 : ℚ) / 47, [(4 : ℚ) / 7225, (68644 : ℚ) / 27405225, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (3 : ℚ) / 1538, (7 : ℚ) / 1371, (9 : ℚ) / 1322, (6 : ℚ) / 661, (8 : ℚ) / 661], (30211 : ℚ) / 102, ⟨592, 18, (19 : ℚ) / 51⟩⟩,
  ⟨7, 6, 1285245, (387550800 : ℚ) / 47, [(4 : ℚ) / 7225, (7396 : ℚ) / 1334025, (6724 : ℚ) / 680625, (872356 : ℚ) / 54686025, (2116 : ℚ) / 87025, (100 : ℚ) / 2809], [(1 : ℚ) / 1807, (4 : ℚ) / 1101, (5 : ℚ) / 1032, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219], (21741 : ℚ) / 74, ⟨587, 18, (22 : ℚ) / 37⟩⟩,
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
    (`D = 360360`, `B_scen = 314.3556`, `B_target = 314.3562`,
    `62` primes in `[17..373]`). -/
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
        315 16 4 100 modulus_14_G_baseLcm_p_gt_15 primes_14_G_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
        StagedCellsLow.strictDmaxCells_ok_14 tables_14_G_baseLcm_cover tables_14_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `G/baseLcm/B211`
    (`D = 360360`, `B_scen = 314.3556`, `B_target = 314.3562`,
    `52` primes in `[211..523]`). -/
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
        315 1 64 100 modulus_14_G_baseLcm_B211 primes_14_G_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_G_baseLcm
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
