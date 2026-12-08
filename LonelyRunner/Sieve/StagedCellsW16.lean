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
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.GenumCapsLow

@[expose] public section

/-!
# W-Sliced Staged Cell Certificates & PDD-Sharp PD Verification (`k = 16`, `n = 15`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Generated deterministically from `scripts/staged_cells_w_low_data.json` by
`scripts/emit_staged_cells_w_low_lean.py`.

Contains purely kernel-checked (`decide +kernel`, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.StagedCellsW16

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
    (cells₁ : List CellRow)
    (tables₂ : List WIntervalCells)
    (B_PB B_target B_scen : ℚ)
    (D : ℕ) (B_cert : ℚ) (primes : List ℕ) (m_c k_c c_c d_c N_c : ℕ)
    (hp : checkPrimeCert D B_cert primes m_c k_c c_c d_c N_c = true)
    (hB_tgt : B_target ≤ B_cert)
    (hscen_le : B_scen ≤ B_target)
    (hfinal₁ : cells₁.all (checkCellRow n B_PB) = true)
    (hcover₂ : checkWCover n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (hfinal₂ : ∀ t ∈ tables₂, t.rows.all (checkCellRow n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₁ }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : CellRow // c ∈ cells₁ }) (tSum : Fin c.1.m → ℝ),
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
  have hfin₁ := forall_checkCellFinal_of_all hfinal₁
  have hfin₂ := forall_checkCellFinal_of_all (hfinal₂ t ht_mem)
  have hPB_lt : Real.log (speedProd v : ℝ) < (B_PB : ℝ) := by
    have hlogp : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior := by
      simpa [Staged.cast_speedProd_eq_prod] using hprior v hv hprim
    have hc₁ := hcell₁ v hv hprim (by simpa [Staged.cast_speedProd_eq_prod] using hlogp)
    have hlt := Staged.staged_cells_speedProd_log_prod_lt v
      (fun c : { c : CellRow // c ∈ cells₁ } => c.1.r)
      (fun c : { c : CellRow // c ∈ cells₁ } => c.1.m)
      (fun c : { c : CellRow // c ∈ cells₁ } => c.1.X)
      F₁_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_PB (fun c => c.1.cert)
      (by
        rcases hc₁ with ⟨c, tSum, h1, h2, h3⟩
        exact ⟨c, tSum, h1, h2, fun s hs hb => h3 s hs (by simpa [Staged.cast_speedProd_eq_prod] using hb)⟩)
      (fun c => by rw [hF₁_end c]; exact hfin₁ c.1 c.2)
    simpa [Staged.cast_speedProd_eq_prod, Staged.speedProd_eq_prod] using hlt
  exact staged_pd_closure_of_table t.rows B_PB B_target B_scen D B_cert primes m_c k_c c_c d_c N_c
    hp hB_tgt hscen_le (hfinal₂ t ht_mem) v hv.1 hD_prod hPB_lt
    (F₂_stage t) (hF₂_end t)
    (hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi)

end Infra

/-! ## §2  Divisor Prime-Power Factorizations (`PddWaste.checkDvdFacs`) -/

section Factorizations_15

def facsBase_15 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
theorem checkDvdFacs_base_15 : PddWaste.checkDvdFacs 720720 facsBase_15 = true := by decide +kernel

end Factorizations_15

/-! ## §3  W-Sliced Stage-2 Tables, Witnesses & `LonelyRunnerPosInt 15` Endpoints -/

/-! ### `n = 15` (`k = 16`) Track `P` / `baseLcm` (`D = 720720`, `B_scen = 386.2568`, `B_target = 386.2614`, `1` intervals) -/

section Track_15_P_baseLcm

def B_scen_15_P_baseLcm : ℚ := (28583 : ℚ) / 74
def B_target_15_P_baseLcm : ℚ := (1931307 : ℚ) / 5000
theorem B_scen_le_target_15_P_baseLcm : B_scen_15_P_baseLcm ≤ B_target_15_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_16` (`74` primes, `[17..463]`). -/
def primes_15_P_baseLcm_p_gt_16 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  359, 367, 373, 379, 383, 389, 397, 409, 431, 463
]
def NQ_15_P_baseLcm_p_gt_16 : ℕ := 783110284988075192301842588469089460789282167224569739620240864113838375272772391736964810060747034011630816496654344121962429750470568400065676130910550853605487
def modulus_15_P_baseLcm_p_gt_16 : ℕ := 564403244596605552595783990361442156180051443562091902739099995584125593826592518172665277906981602352862562065468718895580762369759148057295334101069852211210546590640

theorem primes_15_P_baseLcm_p_gt_16_prod_eq : (primes_15_P_baseLcm_p_gt_16.prod : ℕ) = NQ_15_P_baseLcm_p_gt_16 := by decide +kernel

theorem primes_15_P_baseLcm_p_gt_16_primeCert_ok :
    checkPrimeCert 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_gt_16 387 512 3693 2560000 modulus_15_P_baseLcm_p_gt_16 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_P_baseLcm_p_gt_16 :
    (B_target_15_P_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_P_baseLcm_p_gt_16.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_gt_16 387 512 3693 2560000 modulus_15_P_baseLcm_p_gt_16
    primes_15_P_baseLcm_p_gt_16_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `p_ge_181` (`64` primes, `[181..587]`). -/
def primes_15_P_baseLcm_p_ge_181 : List ℕ := [
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 569, 571, 587
]
def NQ_15_P_baseLcm_p_ge_181 : ℕ := 9181765414640310508502205328364180478824592119395859560049302196066570853780772933269415901307332553709833344615983726641470498606866765803360653486338491859673027
def modulus_15_P_baseLcm_p_ge_181 : ℕ := 6617481969639564589687709424258632154698460032290983902118733078749098945736878668465933428390220718109751088131631791465040617755941015449798090180673877853103544019440

theorem primes_15_P_baseLcm_p_ge_181_prod_eq : (primes_15_P_baseLcm_p_ge_181.prod : ℕ) = NQ_15_P_baseLcm_p_ge_181 := by decide +kernel

theorem primes_15_P_baseLcm_p_ge_181_primeCert_ok :
    checkPrimeCert 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_ge_181 387 1 73 100 modulus_15_P_baseLcm_p_ge_181 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_P_baseLcm_p_ge_181 :
    (B_target_15_P_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_P_baseLcm_p_ge_181.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_ge_181 387 1 73 100 modulus_15_P_baseLcm_p_ge_181
    primes_15_P_baseLcm_p_ge_181_primeCert_ok).2.2.2

def cells_15_P_baseLcm_i0 : List CellRow := [
  ⟨4, 10, 100, (225000 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (11 : ℚ) / 130], (55447 : ℚ) / 146, ⟨759, 18, (40 : ℚ) / 73⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (11 : ℚ) / 130], (45531 : ℚ) / 118, ⟨771, 18, (42 : ℚ) / 59⟩⟩,
  ⟨4, 10, 48, (108000 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (43 : ℚ) / 1977], (73047 : ℚ) / 190, ⟨768, 18, (87 : ℚ) / 95⟩⟩,
  ⟨4, 10, 64, (144000 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (21 : ℚ) / 125], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (14 : ℚ) / 125], (40427 : ℚ) / 108, ⟨748, 18, (35 : ℚ) / 54⟩⟩,
  ⟨4, 10, 72, (162000 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1149 : ℚ) / 10000], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (33 : ℚ) / 560], (15961 : ℚ) / 42, ⟨760, 18, (1 : ℚ) / 21⟩⟩,
  ⟨4, 10, 120, (270000 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (731 : ℚ) / 5000], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (12 : ℚ) / 133], (19033 : ℚ) / 50, ⟨761, 18, (8 : ℚ) / 25⟩⟩,
  ⟨4, 10, 147, (330750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1093 : ℚ) / 10000], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (25 : ℚ) / 469], (44791 : ℚ) / 116, ⟨772, 18, (15 : ℚ) / 58⟩⟩,
  ⟨4, 10, 174, (391500 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (319 : ℚ) / 2500], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (26 : ℚ) / 363], (28118 : ℚ) / 73, ⟨770, 18, (26 : ℚ) / 73⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1409 : ℚ) / 10000], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (9 : ℚ) / 106], (43213 : ℚ) / 112, ⟨771, 18, (37 : ℚ) / 56⟩⟩,
  ⟨4, 10, 225, (50625 : ℚ) / 91, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (161 : ℚ) / 1250], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (15 : ℚ) / 206], (8882 : ℚ) / 23, ⟨772, 18, (8 : ℚ) / 23⟩⟩,
  ⟨4, 10, 225, (50625 : ℚ) / 94, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (629 : ℚ) / 5000], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (28 : ℚ) / 401], (39397 : ℚ) / 102, ⟨772, 18, (25 : ℚ) / 51⟩⟩,
  ⟨4, 10, 225, (1125 : ℚ) / 2, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (161 : ℚ) / 1250], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (15 : ℚ) / 206], (28583 : ℚ) / 74, ⟨772, 18, (19 : ℚ) / 37⟩⟩,
  ⟨4, 10, 193, (434250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (629 : ℚ) / 5000], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (28 : ℚ) / 401], (15832 : ℚ) / 41, ⟨772, 18, (12 : ℚ) / 41⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (11 : ℚ) / 130], (45531 : ℚ) / 118, ⟨771, 18, (42 : ℚ) / 59⟩⟩,
  ⟨4, 10, 126, (9450 : ℚ) / 29, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (2211169 : ℚ) / 20142144], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (17 : ℚ) / 316], (39981 : ℚ) / 104, ⟨768, 18, (45 : ℚ) / 52⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556, (10 : ℚ) / 159], (29281 : ℚ) / 76, ⟨770, 18, (21 : ℚ) / 38⟩⟩,
  ⟨4, 10, 285, (33750 : ℚ) / 43, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556, (10 : ℚ) / 159], (48311 : ℚ) / 126, ⟨766, 18, (53 : ℚ) / 63⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (9 : ℚ) / 425, (12 : ℚ) / 425, (10 : ℚ) / 159], (19531 : ℚ) / 51, ⟨765, 18, (47 : ℚ) / 51⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159, (10 : ℚ) / 159], (105949 : ℚ) / 278, ⟨762, 18, (31 : ℚ) / 139⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (9 : ℚ) / 901, (12 : ℚ) / 901, (10 : ℚ) / 563, (9 : ℚ) / 380, (10 : ℚ) / 159], (62969 : ℚ) / 166, ⟨758, 18, (55 : ℚ) / 83⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 277, (7 : ℚ) / 727, (28 : ℚ) / 2181, (31 : ℚ) / 1811, (43 : ℚ) / 1884, (10 : ℚ) / 159], (12079 : ℚ) / 32, ⟨754, 18, (15 : ℚ) / 16⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 947, (20 : ℚ) / 2841, (15 : ℚ) / 1598, (10 : ℚ) / 799, (13 : ℚ) / 779, (17 : ℚ) / 764, (10 : ℚ) / 159], (15392 : ℚ) / 41, ⟨750, 18, (34 : ℚ) / 41⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 515, (8 : ℚ) / 1545, (5 : ℚ) / 724, (5 : ℚ) / 543, (20 : ℚ) / 1629, (23 : ℚ) / 1405, (27 : ℚ) / 1237, (10 : ℚ) / 159], (6713 : ℚ) / 18, ⟨745, 18, (8 : ℚ) / 9⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417, (7 : ℚ) / 437, (43 : ℚ) / 1977, (10 : ℚ) / 159], (14408 : ℚ) / 39, ⟨738, 18, (34 : ℚ) / 39⟩⟩,
  ⟨5, 9, 1280, (11520000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (11853 : ℚ) / 31, ⟨764, 18, (22 : ℚ) / 31⟩⟩,
  ⟨5, 9, 1531, (13779000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (16499 : ℚ) / 43, ⟨767, 18, (17 : ℚ) / 43⟩⟩,
  ⟨5, 9, 2667, (24003000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556], (36617 : ℚ) / 96, ⟨762, 18, (41 : ℚ) / 48⟩⟩,
  ⟨5, 9, 3963, (35667000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (9 : ℚ) / 425, (12 : ℚ) / 425], (23307 : ℚ) / 61, ⟨764, 18, (10 : ℚ) / 61⟩⟩,
  ⟨5, 9, 3963, (35667000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159], (16350 : ℚ) / 43, ⟨760, 18, (20 : ℚ) / 43⟩⟩,
  ⟨5, 9, 4191, (37719000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (9 : ℚ) / 901, (12 : ℚ) / 901, (10 : ℚ) / 563, (9 : ℚ) / 380], (32583 : ℚ) / 86, ⟨757, 18, (32 : ℚ) / 43⟩⟩,
  ⟨5, 9, 4191, (37719000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 277, (7 : ℚ) / 727, (28 : ℚ) / 2181, (31 : ℚ) / 1811, (43 : ℚ) / 1884], (39209 : ℚ) / 104, ⟨754, 18, (1 : ℚ) / 52⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 947, (20 : ℚ) / 2841, (15 : ℚ) / 1598, (10 : ℚ) / 799, (13 : ℚ) / 779, (17 : ℚ) / 764], (56383 : ℚ) / 150, ⟨751, 18, (58 : ℚ) / 75⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 515, (8 : ℚ) / 1545, (5 : ℚ) / 724, (5 : ℚ) / 543, (20 : ℚ) / 1629, (23 : ℚ) / 1405, (27 : ℚ) / 1237], (142645 : ℚ) / 382, ⟨746, 18, (159 : ℚ) / 191⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417, (7 : ℚ) / 437, (43 : ℚ) / 1977], (19662 : ℚ) / 53, ⟨741, 18, (51 : ℚ) / 53⟩⟩,
  ⟨6, 8, 13528, (24350400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (30798 : ℚ) / 83, ⟨742, 18, (10 : ℚ) / 83⟩⟩,
  ⟨6, 8, 18666, (33598800 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (59009 : ℚ) / 158, ⟨746, 18, (75 : ℚ) / 79⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (13 : ℚ) / 470], (26501 : ℚ) / 71, ⟨746, 18, (36 : ℚ) / 71⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (18 : ℚ) / 1153, (24 : ℚ) / 1153], (30755 : ℚ) / 82, ⟨750, 18, (5 : ℚ) / 41⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 478, (10 : ℚ) / 717, (13 : ℚ) / 699], (49271 : ℚ) / 132, ⟨746, 18, (35 : ℚ) / 66⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 677, (11 : ℚ) / 1117, (13 : ℚ) / 990, (9 : ℚ) / 514], (45321 : ℚ) / 122, ⟨742, 18, (59 : ℚ) / 61⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 938, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (31412 : ℚ) / 85, ⟨739, 18, (9 : ℚ) / 85⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (6 : ℚ) / 1543, (5 : ℚ) / 964, (5 : ℚ) / 723, (9 : ℚ) / 976, (3 : ℚ) / 244, (1 : ℚ) / 61], (21667 : ℚ) / 59, ⟨734, 18, (28 : ℚ) / 59⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417, (7 : ℚ) / 437], (42197 : ℚ) / 116, ⟨727, 18, (31 : ℚ) / 58⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253], (31036 : ℚ) / 87, ⟨713, 18, (41 : ℚ) / 87⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253], (43075 : ℚ) / 118, ⟨730, 18, (5 : ℚ) / 59⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (29 : ℚ) / 1420], (23929 : ℚ) / 66, ⟨725, 18, (4 : ℚ) / 33⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 605, (28 : ℚ) / 1815], (34745 : ℚ) / 96, ⟨723, 18, (41 : ℚ) / 48⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (10 : ℚ) / 1291, (5 : ℚ) / 484, (5 : ℚ) / 363], (14519 : ℚ) / 40, ⟨725, 18, (19 : ℚ) / 20⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541], (124949 : ℚ) / 346, ⟨722, 18, (43 : ℚ) / 173⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1273, (9 : ℚ) / 1718, (6 : ℚ) / 859, (8 : ℚ) / 859, (17 : ℚ) / 1369], (27997 : ℚ) / 78, ⟨717, 18, (34 : ℚ) / 39⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417], (96741 : ℚ) / 272, ⟨711, 18, (45 : ℚ) / 136⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (33785 : ℚ) / 97, ⟨696, 18, (58 : ℚ) / 97⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (26047 : ℚ) / 74, ⟨703, 18, (36 : ℚ) / 37⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 456], (24299 : ℚ) / 70, ⟨694, 18, (9 : ℚ) / 35⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (7 : ℚ) / 808, (7 : ℚ) / 606], (54996 : ℚ) / 155, ⟨709, 18, (97 : ℚ) / 155⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (6 : ℚ) / 1039, (6 : ℚ) / 779, (8 : ℚ) / 779], (38113 : ℚ) / 108, ⟨705, 18, (43 : ℚ) / 54⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (8 : ℚ) / 1977, (3 : ℚ) / 556, (1 : ℚ) / 139, (4 : ℚ) / 417], (47356 : ℚ) / 135, ⟨701, 18, (77 : ℚ) / 135⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (6 : ℚ) / 2083, (3 : ℚ) / 781, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549], (34767 : ℚ) / 100, ⟨695, 18, (17 : ℚ) / 50⟩⟩
]

theorem cells_15_P_baseLcm_i0_ok_p1 :
    (cells_15_P_baseLcm_i0.take 29).all (checkCellRow 15 B_scen_15_P_baseLcm) = true := by
  decide +kernel

theorem cells_15_P_baseLcm_i0_ok_p2 :
    (cells_15_P_baseLcm_i0.drop 29).all (checkCellRow 15 B_scen_15_P_baseLcm) = true := by
  decide +kernel

theorem cells_15_P_baseLcm_i0_ok :
    cells_15_P_baseLcm_i0.all (checkCellRow 15 B_scen_15_P_baseLcm) = true :=
  StagedCells.list_all_of_split 29 cells_15_P_baseLcm_i0 (checkCellRow 15 B_scen_15_P_baseLcm) cells_15_P_baseLcm_i0_ok_p1 cells_15_P_baseLcm_i0_ok_p2

def prevCells_15_P_baseLcm_i0_s2 : List CellRow := [
  ⟨4, 10, 100, (225000 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (11 : ℚ) / 130], (46329 : ℚ) / 121, ⟨765, 18, (93 : ℚ) / 121⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (11 : ℚ) / 130], (34618 : ℚ) / 89, ⟨777, 18, (83 : ℚ) / 89⟩⟩,
  ⟨4, 10, 48, (108000 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (19 : ℚ) / 250], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (1 : ℚ) / 153, (4 : ℚ) / 459, (16 : ℚ) / 1377, (11 : ℚ) / 710, (5 : ℚ) / 242], (30676 : ℚ) / 79, ⟨776, 18, (48 : ℚ) / 79⟩⟩,
  ⟨4, 10, 64, (144000 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (21 : ℚ) / 125], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (14 : ℚ) / 125], (46047 : ℚ) / 122, ⟨754, 18, (53 : ℚ) / 61⟩⟩,
  ⟨4, 10, 72, (162000 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1149 : ℚ) / 10000], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (33 : ℚ) / 560], (31417 : ℚ) / 82, ⟨766, 18, (11 : ℚ) / 41⟩⟩,
  ⟨4, 10, 120, (270000 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (731 : ℚ) / 5000], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (12 : ℚ) / 133], (28399 : ℚ) / 74, ⟨767, 18, (20 : ℚ) / 37⟩⟩,
  ⟨4, 10, 147, (330750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1093 : ℚ) / 10000], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (25 : ℚ) / 469], (37367 : ℚ) / 96, ⟨778, 18, (23 : ℚ) / 48⟩⟩,
  ⟨4, 10, 174, (391500 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (319 : ℚ) / 2500], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (26 : ℚ) / 363], (20191 : ℚ) / 52, ⟨776, 18, (15 : ℚ) / 26⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1409 : ℚ) / 10000], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (9 : ℚ) / 106], (45895 : ℚ) / 118, ⟨777, 18, (52 : ℚ) / 59⟩⟩,
  ⟨4, 10, 225, (50625 : ℚ) / 91, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (161 : ℚ) / 1250], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (15 : ℚ) / 206], (39707 : ℚ) / 102, ⟨778, 18, (29 : ℚ) / 51⟩⟩,
  ⟨4, 10, 225, (50625 : ℚ) / 94, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (629 : ℚ) / 5000], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (28 : ℚ) / 401], (17521 : ℚ) / 45, ⟨778, 18, (32 : ℚ) / 45⟩⟩,
  ⟨4, 10, 225, (1125 : ℚ) / 2, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (161 : ℚ) / 1250], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (15 : ℚ) / 206], (49839 : ℚ) / 128, ⟨778, 18, (47 : ℚ) / 64⟩⟩,
  ⟨4, 10, 193, (434250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (629 : ℚ) / 5000], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (28 : ℚ) / 401], (28805 : ℚ) / 74, ⟨778, 18, (19 : ℚ) / 37⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (11 : ℚ) / 130], (34618 : ℚ) / 89, ⟨777, 18, (83 : ℚ) / 89⟩⟩,
  ⟨4, 10, 126, (9450 : ℚ) / 29, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (529 : ℚ) / 5184], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437, (7 : ℚ) / 152], (30708 : ℚ) / 79, ⟨777, 18, (33 : ℚ) / 79⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565, (23 : ℚ) / 326], (38923 : ℚ) / 100, ⟨778, 18, (23 : ℚ) / 50⟩⟩,
  ⟨4, 10, 285, (33750 : ℚ) / 43, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565, (23 : ℚ) / 326], (141779 : ℚ) / 366, ⟨774, 18, (137 : ℚ) / 183⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (12 : ℚ) / 671, (15 : ℚ) / 629, (23 : ℚ) / 326], (58937 : ℚ) / 152, ⟨775, 18, (37 : ℚ) / 76⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (5 : ℚ) / 407, (20 : ℚ) / 1221, (14 : ℚ) / 641, (23 : ℚ) / 326], (23579 : ℚ) / 61, ⟨773, 18, (5 : ℚ) / 61⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511, (10 : ℚ) / 479, (23 : ℚ) / 326], (62429 : ℚ) / 162, ⟨770, 18, (59 : ℚ) / 81⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 788, (3 : ℚ) / 197, (4 : ℚ) / 197, (23 : ℚ) / 326], (16515 : ℚ) / 43, ⟨768, 18, (6 : ℚ) / 43⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657, (23 : ℚ) / 326], (25630 : ℚ) / 67, ⟨765, 18, (5 : ℚ) / 67⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 854, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (26 : ℚ) / 1317, (23 : ℚ) / 326], (18698 : ℚ) / 49, ⟨763, 18, (9 : ℚ) / 49⟩⟩,
  ⟨4, 10, 365, (821250 : ℚ) / 817, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (5 : ℚ) / 1936, (3 : ℚ) / 871, (4 : ℚ) / 871, (7 : ℚ) / 1143, (13 : ℚ) / 1592, (13 : ℚ) / 1194, (26 : ℚ) / 1791, (104 : ℚ) / 5373, (23 : ℚ) / 326], (19235 : ℚ) / 51, ⟨754, 18, (16 : ℚ) / 51⟩⟩,
  ⟨5, 9, 1280, (11520000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (16575 : ℚ) / 43, ⟨770, 18, (40 : ℚ) / 43⟩⟩,
  ⟨5, 9, 1531, (13779000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (28237 : ℚ) / 73, ⟨773, 18, (45 : ℚ) / 73⟩⟩,
  ⟨5, 9, 2667, (24003000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565], (27037 : ℚ) / 70, ⟨772, 18, (17 : ℚ) / 35⟩⟩,
  ⟨5, 9, 3963, (35667000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (12 : ℚ) / 671, (15 : ℚ) / 629], (41099 : ℚ) / 106, ⟨775, 18, (24 : ℚ) / 53⟩⟩,
  ⟨5, 9, 3963, (35667000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (5 : ℚ) / 407, (20 : ℚ) / 1221, (14 : ℚ) / 641], (47929 : ℚ) / 124, ⟨773, 18, (3 : ℚ) / 62⟩⟩,
  ⟨5, 9, 4191, (37719000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511, (10 : ℚ) / 479], (11573 : ℚ) / 30, ⟨771, 18, (8 : ℚ) / 15⟩⟩,
  ⟨5, 9, 4191, (37719000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 788, (3 : ℚ) / 197, (4 : ℚ) / 197], (83815 : ℚ) / 218, ⟨768, 18, (103 : ℚ) / 109⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657], (11900 : ℚ) / 31, ⟨767, 18, (23 : ℚ) / 31⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 854, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (26 : ℚ) / 1317], (56673 : ℚ) / 148, ⟨765, 18, (63 : ℚ) / 74⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (5 : ℚ) / 1936, (3 : ℚ) / 871, (4 : ℚ) / 871, (7 : ℚ) / 1143, (13 : ℚ) / 1592, (13 : ℚ) / 1194, (26 : ℚ) / 1791, (104 : ℚ) / 5373], (35679 : ℚ) / 94, ⟨759, 18, (6 : ℚ) / 47⟩⟩,
  ⟨6, 8, 13528, (24350400 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (32927 : ℚ) / 88, ⟨748, 18, (15 : ℚ) / 44⟩⟩,
  ⟨6, 8, 18666, (33598800 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (35399 : ℚ) / 94, ⟨753, 18, (8 : ℚ) / 47⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (13 : ℚ) / 470], (135491 : ℚ) / 360, ⟨752, 18, (131 : ℚ) / 180⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (18 : ℚ) / 1153, (24 : ℚ) / 1153], (55213 : ℚ) / 146, ⟨756, 18, (25 : ℚ) / 73⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (5 : ℚ) / 478, (10 : ℚ) / 717, (13 : ℚ) / 699], (157325 : ℚ) / 418, ⟨752, 18, (157 : ℚ) / 209⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (5 : ℚ) / 677, (11 : ℚ) / 1117, (13 : ℚ) / 990, (9 : ℚ) / 514], (36707 : ℚ) / 98, ⟨749, 18, (6 : ℚ) / 49⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (5 : ℚ) / 938, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (23470 : ℚ) / 63, ⟨745, 18, (5 : ℚ) / 63⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (1 : ℚ) / 255, (4 : ℚ) / 765, (5 : ℚ) / 717, (11 : ℚ) / 1183, (26 : ℚ) / 2097, (49 : ℚ) / 2964], (15215 : ℚ) / 41, ⟨742, 18, (8 : ℚ) / 41⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (3 : ℚ) / 1051, (4 : ℚ) / 1051, (16 : ℚ) / 3153, (9 : ℚ) / 1330, (6 : ℚ) / 665, (8 : ℚ) / 665, (32 : ℚ) / 1995], (23439 : ℚ) / 64, ⟨732, 18, (15 : ℚ) / 32⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253], (67651 : ℚ) / 188, ⟨719, 18, (65 : ℚ) / 94⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253], (26507 : ℚ) / 72, ⟨736, 18, (11 : ℚ) / 36⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (29 : ℚ) / 1420], (27791 : ℚ) / 76, ⟨731, 18, (13 : ℚ) / 38⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 605, (28 : ℚ) / 1815], (29203 : ℚ) / 80, ⟨730, 18, (3 : ℚ) / 40⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (10 : ℚ) / 1291, (5 : ℚ) / 484, (5 : ℚ) / 363], (6955 : ℚ) / 19, ⟨732, 18, (2 : ℚ) / 19⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541], (3277 : ℚ) / 9, ⟨728, 18, (2 : ℚ) / 9⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1258, (3 : ℚ) / 566, (2 : ℚ) / 283, (8 : ℚ) / 849, (12 : ℚ) / 955], (13421 : ℚ) / 37, ⟨725, 18, (17 : ℚ) / 37⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (5 : ℚ) / 1751, (5 : ℚ) / 1313, (11 : ℚ) / 2166, (22 : ℚ) / 3249, (25 : ℚ) / 2769, (29 : ℚ) / 2409], (31156 : ℚ) / 87, ⟨716, 18, (20 : ℚ) / 87⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913], (81527 : ℚ) / 232, ⟨702, 18, (95 : ℚ) / 116⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913], (11008 : ℚ) / 31, ⟨710, 18, (6 : ℚ) / 31⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 456], (63043 : ℚ) / 180, ⟨700, 18, (43 : ℚ) / 90⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (7 : ℚ) / 808, (7 : ℚ) / 606], (26126 : ℚ) / 73, ⟨715, 18, (57 : ℚ) / 73⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (6 : ℚ) / 1039, (6 : ℚ) / 779, (8 : ℚ) / 779], (30962 : ℚ) / 87, ⟨711, 18, (67 : ℚ) / 87⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (6 : ℚ) / 1457, (8 : ℚ) / 1457, (17 : ℚ) / 2322, (34 : ℚ) / 3483], (37222 : ℚ) / 105, ⟨708, 18, (104 : ℚ) / 105⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (4 : ℚ) / 1381, (6 : ℚ) / 1553, (8 : ℚ) / 1553, (32 : ℚ) / 4659, (128 : ℚ) / 13977], (29057 : ℚ) / 83, ⟨700, 18, (14 : ℚ) / 83⟩⟩
]

theorem prevCells_15_P_baseLcm_i0_s2_ok_p1 :
    (prevCells_15_P_baseLcm_i0_s2.take 29).all (checkCellRow 15 ((49839 : ℚ) / 128)) = true := by
  decide +kernel

theorem prevCells_15_P_baseLcm_i0_s2_ok_p2 :
    (prevCells_15_P_baseLcm_i0_s2.drop 29).all (checkCellRow 15 ((49839 : ℚ) / 128)) = true := by
  decide +kernel

theorem prevCells_15_P_baseLcm_i0_s2_ok :
    prevCells_15_P_baseLcm_i0_s2.all (checkCellRow 15 ((49839 : ℚ) / 128)) = true :=
  StagedCells.list_all_of_split 29 prevCells_15_P_baseLcm_i0_s2 (checkCellRow 15 ((49839 : ℚ) / 128)) prevCells_15_P_baseLcm_i0_s2_ok_p1 prevCells_15_P_baseLcm_i0_s2_ok_p2

def lam_15_P_baseLcm_i0_s2 : List (ℕ × ℚ) := [(4, (13218146711344746043688817 : ℚ)), (5, (7098358585509529683548075 : ℚ)), (6, (1515365158066162383181358 : ℚ)), (7, (302123968094269193241600 : ℚ)), (8, (57888006516678401304487 : ℚ))]

theorem lam_15_P_baseLcm_i0_s2_ok_p1_p1 :
    ((prevCells_15_P_baseLcm_i0_s2.take 29).take 14).all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true := by
  decide +kernel

theorem lam_15_P_baseLcm_i0_s2_ok_p1_p2 :
    ((prevCells_15_P_baseLcm_i0_s2.take 29).drop 14).all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true := by
  decide +kernel

theorem lam_15_P_baseLcm_i0_s2_ok_p1 :
    (prevCells_15_P_baseLcm_i0_s2.take 29).all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true :=
  StagedCells.list_all_of_split 14 (prevCells_15_P_baseLcm_i0_s2.take 29) (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) lam_15_P_baseLcm_i0_s2_ok_p1_p1 lam_15_P_baseLcm_i0_s2_ok_p1_p2

theorem lam_15_P_baseLcm_i0_s2_ok_p2_p1 :
    ((prevCells_15_P_baseLcm_i0_s2.drop 29).take 14).all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true := by
  decide +kernel

theorem lam_15_P_baseLcm_i0_s2_ok_p2_p2 :
    ((prevCells_15_P_baseLcm_i0_s2.drop 29).drop 14).all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true := by
  decide +kernel

theorem lam_15_P_baseLcm_i0_s2_ok_p2 :
    (prevCells_15_P_baseLcm_i0_s2.drop 29).all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true :=
  StagedCells.list_all_of_split 14 (prevCells_15_P_baseLcm_i0_s2.drop 29) (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) lam_15_P_baseLcm_i0_s2_ok_p2_p1 lam_15_P_baseLcm_i0_s2_ok_p2_p2

theorem lam_15_P_baseLcm_i0_s2_ok :
    prevCells_15_P_baseLcm_i0_s2.all (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) = true :=
  StagedCells.list_all_of_split 29 prevCells_15_P_baseLcm_i0_s2 (checkCellLambdaRow lam_15_P_baseLcm_i0_s2) lam_15_P_baseLcm_i0_s2_ok_p1 lam_15_P_baseLcm_i0_s2_ok_p2

def dmaxW_15_P_baseLcm_i0_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 13, 188, 2, (6241 : ℚ) / 11999296, (1 : ℚ), ⟨764, 18, (16 : ℚ) / 33⟩⟩,
  ⟨1, 14, 188, 1, (6241 : ℚ) / 11999296, (1 : ℚ), ⟨737, 18, (21 : ℚ) / 62⟩⟩,
  ⟨2, 11, 290, 24, (74529 : ℚ) / 36096064, (1 : ℚ), ⟨772, 18, (91 : ℚ) / 212⟩⟩,
  ⟨2, 12, 290, 6, (74529 : ℚ) / 36096064, (1 : ℚ), ⟨731, 18, (67 : ℚ) / 72⟩⟩,
  ⟨2, 13, 290, 2, (74529 : ℚ) / 36096064, (1 : ℚ), ⟨692, 18, (59 : ℚ) / 61⟩⟩
]

theorem dmaxW_15_P_baseLcm_i0_s2_ok :
    dmaxW_15_P_baseLcm_i0_s2.all (checkDmaxWitnessCellRowQ 128 15 (GcdShiftGen.dmaxTable 15) sharpM_15 B_target_15_P_baseLcm lam_15_P_baseLcm_i0_s2) = true := by
  decide +kernel

def B_prior_15_P_baseLcm_i0_s2 : ℚ := (49839 : ℚ) / 128

def pdW_15_P_baseLcm_i0_s2 : List PddWitness := [
  ⟨1, 12, 188, (2 : ℚ), ⟨771, 18, (48 : ℚ) / 83⟩, 390, 1, 63, 100⟩,
  ⟨2, 10, 290, (5 : ℚ), ⟨747, 18, (8 : ℚ) / 9⟩, 390, 1, 63, 100⟩,
  ⟨10, 3, 134, (255385 : ℚ), ⟨764, 18, (57 : ℚ) / 62⟩, 390, 1, 63, 100⟩,
  ⟨10, 4, 134, (684231 : ℚ), ⟨760, 18, (16 : ℚ) / 51⟩, 390, 1, 63, 100⟩,
  ⟨10, 5, 134, (1267574 : ℚ), ⟨755, 18, (17 : ℚ) / 24⟩, 390, 1, 63, 100⟩,
  ⟨11, 3, 79, (517833 : ℚ), ⟨764, 18, (57 : ℚ) / 62⟩, 390, 1, 63, 100⟩,
  ⟨11, 4, 79, (1387418 : ℚ), ⟨760, 18, (16 : ℚ) / 51⟩, 390, 1, 63, 100⟩
]

theorem pdW_15_P_baseLcm_i0_s2_ok :
    pdW_15_P_baseLcm_i0_s2.all (checkPddWitnessRowQ 128 15 B_prior_15_P_baseLcm_i0_s2 sharpM_15 lam_15_P_baseLcm_i0_s2 NQ_15_P_baseLcm_p_gt_16 facsBase_15) = true := by
  decide +kernel

def tables_15_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (15 : ℚ) / 2, cells_15_P_baseLcm_i0⟩
]

theorem tables_15_P_baseLcm_cover :
    checkWCover 15 (tables_15_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_15_P_baseLcm_all_ok :
    ∀ t ∈ tables_15_P_baseLcm, t.rows.all (checkCellRow 15 B_scen_15_P_baseLcm) = true := by
  intro t ht
  simp only [tables_15_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact cells_15_P_baseLcm_i0_ok

/-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_16`
(`D = 720720`, `B_scen = 386.2568`, `B_target = 386.2614`,
`74` primes in `[17..463]`). -/
theorem lonelyRunnerPosInt_W_15_P_baseLcm_p_gt_16 {S₁ : ℕ}
    (hD : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 720720 ∣ speedProd v)
    (hq : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_15_P_baseLcm_p_gt_16.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ strictDmaxCells_15 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : CellRow // c ∈ strictDmaxCells_15 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_strictDmax_15 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_15_P_baseLcm, ∀ v : Fin 15 → ℕ, ∀ k₀ : Fin 15, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (B_strictDmax_15 : ℝ) →
      (∀ q ∈ primes_15_P_baseLcm_p_gt_16.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_15_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) strictDmaxCells_15 tables_15_P_baseLcm
    B_strictDmax_15 B_target_15_P_baseLcm B_scen_15_P_baseLcm 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_gt_16
    387 512 3693 2560000 modulus_15_P_baseLcm_p_gt_16 primes_15_P_baseLcm_p_gt_16_primeCert_ok le_rfl B_scen_le_target_15_P_baseLcm
    strictDmaxCells_ok_15 tables_15_P_baseLcm_cover tables_15_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `P/baseLcm/p_ge_181`
(`D = 720720`, `B_scen = 386.2568`, `B_target = 386.2614`,
`64` primes in `[181..587]`). -/
theorem lonelyRunnerPosInt_W_15_P_baseLcm_p_ge_181 {S₁ : ℕ}
    (hD : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 720720 ∣ speedProd v)
    (hq : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes_15_P_baseLcm_p_ge_181.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ strictDmaxCells_15 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 15 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : CellRow // c ∈ strictDmaxCells_15 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_strictDmax_15 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : WIntervalCells → ℕ)
    (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables_15_P_baseLcm, ∀ v : Fin 15 → ℕ, ∀ k₀ : Fin 15, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (B_strictDmax_15 : ℝ) →
      (∀ q ∈ primes_15_P_baseLcm_p_ge_181.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target_15_P_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
  let _ := ();
  lonelyRunnerPosInt_of_w_sliced_tables (by omega) strictDmaxCells_15 tables_15_P_baseLcm
    B_strictDmax_15 B_target_15_P_baseLcm B_scen_15_P_baseLcm 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_ge_181
    387 1 73 100 modulus_15_P_baseLcm_p_ge_181 primes_15_P_baseLcm_p_ge_181_primeCert_ok le_rfl B_scen_le_target_15_P_baseLcm
    strictDmaxCells_ok_15 tables_15_P_baseLcm_cover tables_15_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_15_P_baseLcm

/-! ### `n = 15` (`k = 16`) Track `G` / `baseLcm` (`D = 720720`, `B_scen = 375.3073`, `B_target = 375.3093`, `10` intervals) -/

section Track_15_G_baseLcm

def B_scen_15_G_baseLcm : ℚ := (72059 : ℚ) / 192
def B_target_15_G_baseLcm : ℚ := (3753093 : ℚ) / 10000
theorem B_scen_le_target_15_G_baseLcm : B_scen_15_G_baseLcm ≤ B_target_15_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_16` (`72` primes, `[17..431]`). -/
def primes_15_G_baseLcm_p_gt_16 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 431
]
def NQ_15_G_baseLcm_p_gt_16 : ℕ := 15049483665073778510955050721592244441648304534835406776855710390987627661276107899309499758334519851301978894706067864786679577572361977373624611991988308489
def modulus_15_G_baseLcm_p_gt_16 : ℕ := 10846463867091973648415524156065962413984766044346574372215447592992603008034916485190342665826855147230362228992557231509055705147952724332718730354865813694192080

theorem primes_15_G_baseLcm_p_gt_16_prod_eq : (primes_15_G_baseLcm_p_gt_16.prod : ℕ) = NQ_15_G_baseLcm_p_gt_16 := by decide +kernel

theorem primes_15_G_baseLcm_p_gt_16_primeCert_ok :
    checkPrimeCert 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_gt_16 376 4 17 100 modulus_15_G_baseLcm_p_gt_16 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_G_baseLcm_p_gt_16 :
    (B_target_15_G_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_G_baseLcm_p_gt_16.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_gt_16 376 4 17 100 modulus_15_G_baseLcm_p_gt_16
    primes_15_G_baseLcm_p_gt_16_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `p_ge_181` (`62` primes, `[181..571]`). -/
def primes_15_G_baseLcm_p_ge_181 : List ℕ := [
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 557, 569, 571
]
def NQ_15_G_baseLcm_p_ge_181 : ℕ := 28595702171797571727783279179181412252754196249002175596327816262988052701216089412186078941686985707108724822762485562076154893524433306040881666722741955843
def modulus_15_G_baseLcm_p_ge_181 : ℕ := 20609494469257945895647964970019627438805004320580847995785383737060749342820459961150750814852644338827400154261378594299526354860929572329784234840414582415166960

theorem primes_15_G_baseLcm_p_ge_181_prod_eq : (primes_15_G_baseLcm_p_ge_181.prod : ℕ) = NQ_15_G_baseLcm_p_ge_181 := by decide +kernel

theorem primes_15_G_baseLcm_p_ge_181_primeCert_ok :
    checkPrimeCert 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_ge_181 376 1 69 100 modulus_15_G_baseLcm_p_ge_181 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_G_baseLcm_p_ge_181 :
    (B_target_15_G_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_G_baseLcm_p_ge_181.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_ge_181 376 1 69 100 modulus_15_G_baseLcm_p_ge_181
    primes_15_G_baseLcm_p_ge_181_primeCert_ok).2.2.2

def cells_15_G_baseLcm_i0 : List CellRow := [
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (2128681 : ℚ) / 22202944, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (4 : ℚ) / 101, (16 : ℚ) / 303], (19889 : ℚ) / 53, ⟨750, 18, (28 : ℚ) / 53⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (2128681 : ℚ) / 22202944, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (4 : ℚ) / 101, (16 : ℚ) / 303], (19889 : ℚ) / 53, ⟨750, 18, (28 : ℚ) / 53⟩⟩,
  ⟨4, 10, 135, (303750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363, (5 : ℚ) / 192, (5 : ℚ) / 144, (5 : ℚ) / 108], (7013 : ℚ) / 19, ⟨738, 18, (4 : ℚ) / 19⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493], (38717 : ℚ) / 108, ⟨716, 18, (53 : ℚ) / 54⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493], (29277 : ℚ) / 79, ⟨741, 18, (15 : ℚ) / 79⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (43 : ℚ) / 902], (48599 : ℚ) / 132, ⟨736, 18, (23 : ℚ) / 66⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363, (7 : ℚ) / 262, (14 : ℚ) / 393], (16516 : ℚ) / 45, ⟨734, 18, (2 : ℚ) / 45⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (20 : ℚ) / 1121, (27 : ℚ) / 1135, (19 : ℚ) / 599], (33853 : ℚ) / 92, ⟨735, 18, (43 : ℚ) / 46⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (7 : ℚ) / 557, (3 : ℚ) / 179, (4 : ℚ) / 179, (16 : ℚ) / 537], (41063 : ℚ) / 112, ⟨733, 18, (15 : ℚ) / 56⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (7 : ℚ) / 773, (28 : ℚ) / 2319, (26 : ℚ) / 1615, (29 : ℚ) / 1351, (33 : ℚ) / 1153], (40829 : ℚ) / 112, ⟨729, 18, (5 : ℚ) / 56⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (5 : ℚ) / 759, (6 : ℚ) / 683, (8 : ℚ) / 683, (32 : ℚ) / 2049, (43 : ℚ) / 2065, (58 : ℚ) / 2089], (15562 : ℚ) / 43, ⟨723, 18, (35 : ℚ) / 43⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 209, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529, (10 : ℚ) / 493, (15 : ℚ) / 548], (11231 : ℚ) / 31, ⟨724, 18, (18 : ℚ) / 31⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493, (15 : ℚ) / 548], (47419 : ℚ) / 132, ⟨718, 18, (31 : ℚ) / 66⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681], (54613 : ℚ) / 152, ⟨718, 18, (45 : ℚ) / 76⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681], (7269 : ℚ) / 20, ⟨726, 18, (9 : ℚ) / 10⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363, (5 : ℚ) / 143], (34395 : ℚ) / 94, ⟨731, 18, (38 : ℚ) / 47⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 203, (16 : ℚ) / 609], (75007 : ℚ) / 204, ⟨735, 18, (37 : ℚ) / 102⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (1 : ℚ) / 76, (1 : ℚ) / 57, (4 : ℚ) / 171], (45357 : ℚ) / 124, ⟨731, 18, (35 : ℚ) / 62⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (6 : ℚ) / 649, (8 : ℚ) / 649, (6 : ℚ) / 365, (8 : ℚ) / 365], (45111 : ℚ) / 124, ⟨727, 18, (37 : ℚ) / 62⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1056, (7 : ℚ) / 792, (7 : ℚ) / 594, (14 : ℚ) / 891, (26 : ℚ) / 1241], (36494 : ℚ) / 101, ⟨722, 18, (66 : ℚ) / 101⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 209, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529, (10 : ℚ) / 493], (99489 : ℚ) / 278, ⟨715, 18, (104 : ℚ) / 139⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493], (19456 : ℚ) / 55, ⟨707, 18, (27 : ℚ) / 55⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363], (41435 : ℚ) / 118, ⟨702, 18, (17 : ℚ) / 59⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363], (18332 : ℚ) / 51, ⟨718, 18, (46 : ℚ) / 51⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (10 : ℚ) / 389], (34267 : ℚ) / 96, ⟨713, 18, (43 : ℚ) / 48⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (20 : ℚ) / 1381, (9 : ℚ) / 466], (55573 : ℚ) / 156, ⟨712, 18, (37 : ℚ) / 78⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (7 : ℚ) / 726, (9 : ℚ) / 700, (3 : ℚ) / 175], (13927 : ℚ) / 39, ⟨714, 18, (8 : ℚ) / 39⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (5 : ℚ) / 743, (7 : ℚ) / 780, (7 : ℚ) / 585, (28 : ℚ) / 1755], (19513 : ℚ) / 55, ⟨709, 18, (31 : ℚ) / 55⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 209, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529], (28475 : ℚ) / 81, ⟨703, 18, (7 : ℚ) / 81⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681], (52807 : ℚ) / 152, ⟨694, 18, (63 : ℚ) / 76⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247], (39263 : ℚ) / 114, ⟨688, 18, (47 : ℚ) / 57⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247], (90854 : ℚ) / 261, ⟨696, 18, (52 : ℚ) / 261⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (3 : ℚ) / 157], (72751 : ℚ) / 212, ⟨686, 18, (35 : ℚ) / 106⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (11 : ℚ) / 1029, (7 : ℚ) / 491], (10872 : ℚ) / 31, ⟨701, 18, (13 : ℚ) / 31⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (8 : ℚ) / 1137, (7 : ℚ) / 746, (12 : ℚ) / 959], (43201 : ℚ) / 124, ⟨696, 18, (49 : ℚ) / 62⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1031, (5 : ℚ) / 773, (16 : ℚ) / 1855, (21 : ℚ) / 1826], (8979 : ℚ) / 26, ⟨690, 18, (9 : ℚ) / 13⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (4 : ℚ) / 363], (39603 : ℚ) / 116, ⟨682, 18, (47 : ℚ) / 58⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 13/8]` (`B ≤ 375.2642`). -/
theorem cells_15_G_baseLcm_i0_ok :
            cells_15_G_baseLcm_i0.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i1 : List CellRow := [
  ⟨4, 10, 225, (20250000 : ℚ) / 33283, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (531441 : ℚ) / 5569600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (5 : ℚ) / 126, (10 : ℚ) / 189], (72059 : ℚ) / 192, ⟨750, 18, (59 : ℚ) / 96⟩⟩,
  ⟨4, 10, 225, (20250000 : ℚ) / 33283, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (531441 : ℚ) / 5569600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (5 : ℚ) / 126, (10 : ℚ) / 189], (72059 : ℚ) / 192, ⟨750, 18, (59 : ℚ) / 96⟩⟩,
  ⟨4, 10, 135, (12150000 : ℚ) / 33283, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (7 : ℚ) / 268, (7 : ℚ) / 201, (28 : ℚ) / 603], (46513 : ℚ) / 126, ⟨738, 18, (19 : ℚ) / 63⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (26555 : ℚ) / 74, ⟨717, 18, (26 : ℚ) / 37⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (16693 : ℚ) / 45, ⟨741, 18, (41 : ℚ) / 45⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (11 : ℚ) / 232], (14737 : ℚ) / 40, ⟨736, 18, (17 : ℚ) / 20⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (11 : ℚ) / 413, (13 : ℚ) / 366], (38201 : ℚ) / 104, ⟨734, 18, (33 : ℚ) / 52⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (3 : ℚ) / 169, (4 : ℚ) / 169, (16 : ℚ) / 507], (14360 : ℚ) / 39, ⟨736, 18, (16 : ℚ) / 39⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (17 : ℚ) / 1359, (22 : ℚ) / 1319, (88 : ℚ) / 3957, (127 : ℚ) / 4283], (31184 : ℚ) / 85, ⟨733, 18, (63 : ℚ) / 85⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 111, (4 : ℚ) / 333, (7 : ℚ) / 437, (11 : ℚ) / 515, (9 : ℚ) / 316], (41587 : ℚ) / 114, ⟨729, 18, (34 : ℚ) / 57⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1068, (5 : ℚ) / 572, (5 : ℚ) / 429, (20 : ℚ) / 1287, (23 : ℚ) / 1110, (41 : ℚ) / 1484], (47077 : ℚ) / 130, ⟨724, 18, (17 : ℚ) / 65⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1053, (10 : ℚ) / 1579, (19 : ℚ) / 2250, (27 : ℚ) / 2398, (18 : ℚ) / 1199, (24 : ℚ) / 1199, (3 : ℚ) / 109], (115315 : ℚ) / 318, ⟨725, 18, (40 : ℚ) / 159⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503, (3 : ℚ) / 109], (59687 : ℚ) / 166, ⟨719, 18, (10 : ℚ) / 83⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (29120 : ℚ) / 81, ⟨719, 18, (1 : ℚ) / 81⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (18183 : ℚ) / 50, ⟨727, 18, (8 : ℚ) / 25⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (8 : ℚ) / 231], (37355 : ℚ) / 102, ⟨732, 18, (23 : ℚ) / 51⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (13 : ℚ) / 667, (25 : ℚ) / 962], (23918 : ℚ) / 65, ⟨735, 18, (61 : ℚ) / 65⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (5 : ℚ) / 384, (5 : ℚ) / 288, (5 : ℚ) / 216], (95189 : ℚ) / 260, ⟨732, 18, (29 : ℚ) / 130⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (5 : ℚ) / 546, (10 : ℚ) / 819, (19 : ℚ) / 1167, (31 : ℚ) / 1428], (31681 : ℚ) / 87, ⟨728, 18, (26 : ℚ) / 87⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 457, (4 : ℚ) / 457, (16 : ℚ) / 1371, (19 : ℚ) / 1221, (21 : ℚ) / 1012], (15191 : ℚ) / 42, ⟨723, 18, (8 : ℚ) / 21⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1053, (10 : ℚ) / 1579, (19 : ℚ) / 2250, (27 : ℚ) / 2398, (18 : ℚ) / 1199, (24 : ℚ) / 1199], (247193 : ℚ) / 690, ⟨716, 18, (173 : ℚ) / 345⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (53825 : ℚ) / 152, ⟨708, 18, (17 : ℚ) / 76⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (56223 : ℚ) / 160, ⟨702, 18, (63 : ℚ) / 80⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (49279 : ℚ) / 137, ⟨719, 18, (55 : ℚ) / 137⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (12 : ℚ) / 469], (103561 : ℚ) / 290, ⟨714, 18, (31 : ℚ) / 145⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (3 : ℚ) / 208, (1 : ℚ) / 52], (21740 : ℚ) / 61, ⟨712, 18, (48 : ℚ) / 61⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (6 : ℚ) / 625, (8 : ℚ) / 625, (12 : ℚ) / 703], (47159 : ℚ) / 132, ⟨714, 18, (35 : ℚ) / 66⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1045, (18 : ℚ) / 2015, (23 : ℚ) / 1931, (61 : ℚ) / 3841], (8873 : ℚ) / 25, ⟨709, 18, (21 : ℚ) / 25⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 210, (2 : ℚ) / 315, (8 : ℚ) / 945, (7 : ℚ) / 620, (7 : ℚ) / 465], (64013 : ℚ) / 182, ⟨703, 18, (40 : ℚ) / 91⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (66745 : ℚ) / 192, ⟨695, 18, (25 : ℚ) / 96⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (23773 : ℚ) / 69, ⟨689, 18, (5 : ℚ) / 69⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (26465 : ℚ) / 76, ⟨696, 18, (17 : ℚ) / 38⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (11 : ℚ) / 582], (15107 : ℚ) / 44, ⟨686, 18, (15 : ℚ) / 22⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (5 : ℚ) / 472, (5 : ℚ) / 354], (20002 : ℚ) / 57, ⟨701, 18, (47 : ℚ) / 57⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242], (18476 : ℚ) / 53, ⟨697, 18, (11 : ℚ) / 53⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (10 : ℚ) / 2079, (13 : ℚ) / 2027, (17 : ℚ) / 1988, (17 : ℚ) / 1491], (61517 : ℚ) / 178, ⟨691, 18, (18 : ℚ) / 89⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646], (19133 : ℚ) / 56, ⟨683, 18, (9 : ℚ) / 28⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 27/16]` (`B ≤ 375.3073`). -/
theorem cells_15_G_baseLcm_i1_ok :
            cells_15_G_baseLcm_i1.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def prevCells_15_G_baseLcm_i1_s3 : List CellRow := [
  ⟨4, 10, 225, (20250000 : ℚ) / 33283, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (8 : ℚ) / 363, (23 : ℚ) / 326], (39958 : ℚ) / 105, ⟨761, 18, (11 : ℚ) / 105⟩⟩,
  ⟨4, 10, 225, (20250000 : ℚ) / 33283, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (8 : ℚ) / 363, (23 : ℚ) / 326], (39958 : ℚ) / 105, ⟨761, 18, (11 : ℚ) / 105⟩⟩,
  ⟨4, 10, 135, (12150000 : ℚ) / 33283, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (7 : ℚ) / 444, (7 : ℚ) / 333, (23 : ℚ) / 326], (38411 : ℚ) / 102, ⟨753, 18, (8 : ℚ) / 51⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (11579 : ℚ) / 32, ⟨723, 18, (11 : ℚ) / 16⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (35899 : ℚ) / 96, ⟨747, 18, (43 : ℚ) / 48⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (8 : ℚ) / 363], (18481 : ℚ) / 49, ⟨754, 18, (16 : ℚ) / 49⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (7 : ℚ) / 444, (7 : ℚ) / 333], (6429 : ℚ) / 17, ⟨756, 18, (6 : ℚ) / 17⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (3 : ℚ) / 259, (4 : ℚ) / 259, (9 : ℚ) / 437], (30845 : ℚ) / 81, ⟨761, 18, (49 : ℚ) / 81⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (5 : ℚ) / 582, (7 : ℚ) / 611, (11 : ℚ) / 720, (11 : ℚ) / 540], (29347 : ℚ) / 77, ⟨762, 18, (20 : ℚ) / 77⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529, (27 : ℚ) / 1339], (33124 : ℚ) / 87, ⟨761, 18, (41 : ℚ) / 87⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (17 : ℚ) / 1518, (31 : ℚ) / 2076, (31 : ℚ) / 1557], (86609 : ℚ) / 228, ⟨759, 18, (83 : ℚ) / 114⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 854, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (26 : ℚ) / 1317], (56673 : ℚ) / 148, ⟨765, 18, (63 : ℚ) / 74⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(289 : ℚ) / 788544, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (5 : ℚ) / 1936, (3 : ℚ) / 871, (4 : ℚ) / 871, (7 : ℚ) / 1143, (13 : ℚ) / 1592, (13 : ℚ) / 1194, (26 : ℚ) / 1791, (104 : ℚ) / 5373], (35679 : ℚ) / 94, ⟨759, 18, (6 : ℚ) / 47⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (226199 : ℚ) / 624, ⟨724, 18, (311 : ℚ) / 312⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (43265 : ℚ) / 118, ⟨733, 18, (18 : ℚ) / 59⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (8 : ℚ) / 231], (28799 : ℚ) / 78, ⟨738, 18, (17 : ℚ) / 39⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (13 : ℚ) / 667, (25 : ℚ) / 962], (9645 : ℚ) / 26, ⟨741, 18, (12 : ℚ) / 13⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (5 : ℚ) / 384, (5 : ℚ) / 288, (5 : ℚ) / 216], (39125 : ℚ) / 106, ⟨738, 18, (11 : ℚ) / 53⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (5 : ℚ) / 546, (10 : ℚ) / 819, (19 : ℚ) / 1167, (31 : ℚ) / 1428], (54337 : ℚ) / 148, ⟨734, 18, (21 : ℚ) / 74⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 457, (4 : ℚ) / 457, (16 : ℚ) / 1371, (19 : ℚ) / 1221, (21 : ℚ) / 1012], (14952 : ℚ) / 41, ⟨729, 18, (15 : ℚ) / 41⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (6 : ℚ) / 1255, (6 : ℚ) / 941, (8 : ℚ) / 941, (14 : ℚ) / 1235, (19 : ℚ) / 1257, (34 : ℚ) / 1687], (14125 : ℚ) / 39, ⟨724, 18, (14 : ℚ) / 39⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(289 : ℚ) / 788544, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2729, (3 : ℚ) / 883, (4 : ℚ) / 883, (9 : ℚ) / 1490, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (47769 : ℚ) / 134, ⟨712, 18, (65 : ℚ) / 67⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (55993 : ℚ) / 158, ⟨708, 18, (61 : ℚ) / 79⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (41347 : ℚ) / 114, ⟨725, 18, (22 : ℚ) / 57⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (12 : ℚ) / 469], (105149 : ℚ) / 292, ⟨720, 18, (29 : ℚ) / 146⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (3 : ℚ) / 208, (1 : ℚ) / 52], (20485 : ℚ) / 57, ⟨718, 18, (44 : ℚ) / 57⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (6 : ℚ) / 625, (8 : ℚ) / 625, (12 : ℚ) / 703], (23777 : ℚ) / 66, ⟨720, 18, (17 : ℚ) / 33⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (7 : ℚ) / 1045, (18 : ℚ) / 2015, (23 : ℚ) / 1931, (61 : ℚ) / 3841], (28633 : ℚ) / 80, ⟨715, 18, (33 : ℚ) / 40⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (8 : ℚ) / 1663, (10 : ℚ) / 1559, (40 : ℚ) / 4677, (62 : ℚ) / 5437, (87 : ℚ) / 5722], (56181 : ℚ) / 158, ⟨711, 18, (12 : ℚ) / 79⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(289 : ℚ) / 788544, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2729, (3 : ℚ) / 883, (4 : ℚ) / 883, (9 : ℚ) / 1490, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (93101 : ℚ) / 266, ⟨700, 18, (1 : ℚ) / 133⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (24327 : ℚ) / 70, ⟨695, 18, (2 : ℚ) / 35⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (30907 : ℚ) / 88, ⟨702, 18, (19 : ℚ) / 44⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (1 : ℚ) / 172, (11 : ℚ) / 582], (1039 : ℚ) / 3, ⟨692, 18, (2 : ℚ) / 3⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (3 : ℚ) / 760, (5 : ℚ) / 472, (5 : ℚ) / 354], (62995 : ℚ) / 178, ⟨707, 18, (72 : ℚ) / 89⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1689, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242], (18283 : ℚ) / 52, ⟨703, 18, (5 : ℚ) / 26⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (1 : ℚ) / 205, (4 : ℚ) / 615, (7 : ℚ) / 807, (11 : ℚ) / 951], (19567 : ℚ) / 56, ⟨698, 18, (23 : ℚ) / 28⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(289 : ℚ) / 788544, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2729, (3 : ℚ) / 883, (4 : ℚ) / 883, (9 : ℚ) / 1490, (1 : ℚ) / 124, (7 : ℚ) / 646], (30275 : ℚ) / 88, ⟨688, 18, (3 : ℚ) / 44⟩⟩
]

theorem prevCells_15_G_baseLcm_i1_s3_ok :
    prevCells_15_G_baseLcm_i1_s3.all (checkCellRow 15 ((56673 : ℚ) / 148)) = true := by
  decide +kernel

def lam_15_G_baseLcm_i1_s3 : List (ℕ × ℚ) := [(4, (3617940459325096058773417 : ℚ)), (5, (3742494834668551463394162 : ℚ)), (6, (579476529366166043840487 : ℚ)), (7, (145893904684375025511772 : ℚ)), (8, (34024188993717675722688 : ℚ))]

theorem lam_15_G_baseLcm_i1_s3_ok_p1 :
    (prevCells_15_G_baseLcm_i1_s3.take 18).all (checkCellLambdaRow lam_15_G_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_15_G_baseLcm_i1_s3_ok_p2 :
    (prevCells_15_G_baseLcm_i1_s3.drop 18).all (checkCellLambdaRow lam_15_G_baseLcm_i1_s3) = true := by
  decide +kernel

theorem lam_15_G_baseLcm_i1_s3_ok :
    prevCells_15_G_baseLcm_i1_s3.all (checkCellLambdaRow lam_15_G_baseLcm_i1_s3) = true :=
  StagedCells.list_all_of_split 18 prevCells_15_G_baseLcm_i1_s3 (checkCellLambdaRow lam_15_G_baseLcm_i1_s3) lam_15_G_baseLcm_i1_s3_ok_p1 lam_15_G_baseLcm_i1_s3_ok_p2

def dmaxW_15_G_baseLcm_i1_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 13, 188, 2, (6241 : ℚ) / 11999296, (1 : ℚ), ⟨746, 18, (1 : ℚ) / 4⟩⟩,
  ⟨1, 14, 188, 1, (6241 : ℚ) / 11999296, (1 : ℚ), ⟨719, 18, (5 : ℚ) / 48⟩⟩,
  ⟨2, 12, 290, 6, (74529 : ℚ) / 36096064, (1 : ℚ), ⟨713, 18, (39 : ℚ) / 56⟩⟩,
  ⟨2, 13, 290, 2, (74529 : ℚ) / 36096064, (1 : ℚ), ⟨674, 18, (63 : ℚ) / 86⟩⟩
]

theorem dmaxW_15_G_baseLcm_i1_s3_ok :
    dmaxW_15_G_baseLcm_i1_s3.all (checkDmaxWitnessCellRowQ 128 15 (GcdShiftGen.dmaxTable 15) sharpM_15 B_target_15_G_baseLcm lam_15_G_baseLcm_i1_s3) = true := by
  decide +kernel

def B_prior_15_G_baseLcm_i1_s3 : ℚ := (56673 : ℚ) / 148

def pdW_15_G_baseLcm_i1_s3 : List PddWitness := [
  ⟨1, 12, 188, (3 : ℚ), ⟨763, 18, (4 : ℚ) / 29⟩, 383, 1, 7, 100⟩,
  ⟨2, 10, 290, (7 : ℚ), ⟨736, 18, (42 : ℚ) / 109⟩, 383, 1, 7, 100⟩,
  ⟨2, 11, 290, (7 : ℚ), ⟨727, 18, (1 : ℚ) / 16⟩, 383, 1, 7, 100⟩,
  ⟨10, 3, 178, (75755 : ℚ), ⟨752, 18, (2 : ℚ) / 43⟩, 383, 1, 7, 100⟩,
  ⟨10, 4, 178, (212571 : ℚ), ⟨747, 18, (19 : ℚ) / 44⟩, 383, 1, 7, 100⟩,
  ⟨10, 5, 178, (405221 : ℚ), ⟨742, 18, (52 : ℚ) / 63⟩, 383, 1, 7, 100⟩,
  ⟨11, 3, 119, (141686 : ℚ), ⟨752, 18, (1 : ℚ) / 24⟩, 383, 1, 7, 100⟩,
  ⟨11, 4, 119, (397877 : ℚ), ⟨747, 18, (22 : ℚ) / 51⟩, 383, 1, 7, 100⟩
]

theorem pdW_15_G_baseLcm_i1_s3_ok :
    pdW_15_G_baseLcm_i1_s3.all (checkPddWitnessRowQ 128 15 B_prior_15_G_baseLcm_i1_s3 sharpM_15 lam_15_G_baseLcm_i1_s3 NQ_15_G_baseLcm_p_gt_16 facsBase_15) = true := by
  decide +kernel

def cells_15_G_baseLcm_i2 : List CellRow := [
  ⟨4, 10, 225, (3375000 : ℚ) / 5779, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (2122849 : ℚ) / 22353984, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (7 : ℚ) / 176, (7 : ℚ) / 132], (53281 : ℚ) / 142, ⟨750, 18, (31 : ℚ) / 71⟩⟩,
  ⟨4, 10, 225, (3375000 : ℚ) / 5779, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (2122849 : ℚ) / 22353984, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (7 : ℚ) / 176, (7 : ℚ) / 132], (53281 : ℚ) / 142, ⟨750, 18, (31 : ℚ) / 71⟩⟩,
  ⟨4, 10, 135, (2025000 : ℚ) / 5779, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (4 : ℚ) / 153, (16 : ℚ) / 459, (33 : ℚ) / 710], (19559 : ℚ) / 53, ⟨738, 18, (4 : ℚ) / 53⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455], (38069 : ℚ) / 106, ⟨718, 18, (15 : ℚ) / 53⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455], (21161 : ℚ) / 57, ⟨742, 18, (28 : ℚ) / 57⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (19 : ℚ) / 403], (30235 : ℚ) / 82, ⟨737, 18, (18 : ℚ) / 41⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (11 : ℚ) / 415, (17 : ℚ) / 481], (12131 : ℚ) / 33, ⟨735, 18, (7 : ℚ) / 33⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (11 : ℚ) / 622, (5 : ℚ) / 212, (5 : ℚ) / 159], (17321 : ℚ) / 47, ⟨737, 18, (3 : ℚ) / 47⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (7 : ℚ) / 562, (14 : ℚ) / 843, (19 : ℚ) / 858, (38 : ℚ) / 1287], (13953 : ℚ) / 38, ⟨734, 18, (7 : ℚ) / 19⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (2 : ℚ) / 223, (5 : ℚ) / 418, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529], (20445 : ℚ) / 56, ⟨730, 18, (5 : ℚ) / 28⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 460, (1 : ℚ) / 115, (4 : ℚ) / 345, (16 : ℚ) / 1035, (33 : ℚ) / 1601, (13 : ℚ) / 473], (42759 : ℚ) / 118, ⟨724, 18, (43 : ℚ) / 59⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 423, (8 : ℚ) / 1269, (28 : ℚ) / 3331, (112 : ℚ) / 9993, (121 : ℚ) / 8097, (133 : ℚ) / 6675, (15 : ℚ) / 548], (42093 : ℚ) / 116, ⟨725, 18, (43 : ℚ) / 58⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455, (15 : ℚ) / 548], (15475 : ℚ) / 43, ⟨719, 18, (33 : ℚ) / 43⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613], (32738 : ℚ) / 91, ⟨719, 18, (47 : ℚ) / 91⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613], (20743 : ℚ) / 57, ⟨727, 18, (47 : ℚ) / 57⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (45 : ℚ) / 1306], (17591 : ℚ) / 48, ⟨732, 18, (23 : ℚ) / 24⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (11 : ℚ) / 566, (17 : ℚ) / 656], (53029 : ℚ) / 144, ⟨736, 18, (37 : ℚ) / 72⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (11 : ℚ) / 848, (5 : ℚ) / 289, (20 : ℚ) / 867], (47629 : ℚ) / 130, ⟨732, 18, (49 : ℚ) / 65⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 329, (4 : ℚ) / 329, (3 : ℚ) / 185, (4 : ℚ) / 185], (84541 : ℚ) / 232, ⟨728, 18, (93 : ℚ) / 116⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (10 : ℚ) / 1531, (5 : ℚ) / 574, (10 : ℚ) / 861, (7 : ℚ) / 452, (7 : ℚ) / 339], (22798 : ℚ) / 63, ⟨723, 18, (47 : ℚ) / 63⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 423, (8 : ℚ) / 1269, (28 : ℚ) / 3331, (112 : ℚ) / 9993, (121 : ℚ) / 8097, (133 : ℚ) / 6675], (3943 : ℚ) / 11, ⟨716, 18, (10 : ℚ) / 11⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455], (36857 : ℚ) / 104, ⟨708, 18, (41 : ℚ) / 52⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103], (38677 : ℚ) / 110, ⟨703, 18, (12 : ℚ) / 55⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103], (72703 : ℚ) / 202, ⟨719, 18, (84 : ℚ) / 101⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (8 : ℚ) / 313], (30733 : ℚ) / 86, ⟨714, 18, (31 : ℚ) / 43⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (13 : ℚ) / 904, (7 : ℚ) / 365], (23537 : ℚ) / 66, ⟨713, 18, (8 : ℚ) / 33⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (2 : ℚ) / 209, (8 : ℚ) / 627, (32 : ℚ) / 1881], (20733 : ℚ) / 58, ⟨714, 18, (27 : ℚ) / 29⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696], (5326 : ℚ) / 15, ⟨710, 18, (2 : ℚ) / 15⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (7 : ℚ) / 1476, (7 : ℚ) / 1107, (5 : ℚ) / 593, (19 : ℚ) / 1690, (38 : ℚ) / 2535], (81283 : ℚ) / 231, ⟨703, 18, (173 : ℚ) / 231⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613], (180199 : ℚ) / 518, ⟨695, 18, (194 : ℚ) / 259⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125], (71025 : ℚ) / 206, ⟨689, 18, (58 : ℚ) / 103⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125], (67603 : ℚ) / 194, ⟨696, 18, (91 : ℚ) / 97⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (28 : ℚ) / 1483], (50843 : ℚ) / 148, ⟨687, 18, (5 : ℚ) / 74⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 284, (1 : ℚ) / 71], (17203 : ℚ) / 49, ⟨702, 18, (8 : ℚ) / 49⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1009, (10 : ℚ) / 1081, (14 : ℚ) / 1135], (45333 : ℚ) / 130, ⟨697, 18, (28 : ℚ) / 65⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1044, (5 : ℚ) / 783, (20 : ℚ) / 2349, (23 : ℚ) / 2026], (41142 : ℚ) / 119, ⟨691, 18, (55 : ℚ) / 119⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103], (75211 : ℚ) / 220, ⟨683, 18, (81 : ℚ) / 110⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[27/16, 7/4]` (`B ≤ 375.2183`). -/
theorem cells_15_G_baseLcm_i2_ok :
            cells_15_G_baseLcm_i2.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i3 : List CellRow := [
  ⟨4, 10, 225, (2250000 : ℚ) / 4009, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (2117025 : ℚ) / 22505536, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (25 : ℚ) / 626, (9 : ℚ) / 169], (42019 : ℚ) / 112, ⟨750, 18, (19 : ℚ) / 56⟩⟩,
  ⟨4, 10, 225, (2250000 : ℚ) / 4009, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (2117025 : ℚ) / 22505536, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (25 : ℚ) / 626, (9 : ℚ) / 169], (42019 : ℚ) / 112, ⟨750, 18, (19 : ℚ) / 56⟩⟩,
  ⟨4, 10, 135, (1350000 : ℚ) / 4009, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277, (5 : ℚ) / 191, (17 : ℚ) / 487, (25 : ℚ) / 537], (15862 : ℚ) / 43, ⟨737, 18, (33 : ℚ) / 43⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (10 : ℚ) / 503], (23362 : ℚ) / 65, ⟨718, 18, (54 : ℚ) / 65⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (10 : ℚ) / 503], (37895 : ℚ) / 102, ⟨743, 18, (2 : ℚ) / 51⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (7 : ℚ) / 150], (13657 : ℚ) / 37, ⟨738, 18, (8 : ℚ) / 37⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277, (5 : ℚ) / 191, (17 : ℚ) / 487], (23918 : ℚ) / 65, ⟨735, 18, (61 : ℚ) / 65⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (6 : ℚ) / 343, (8 : ℚ) / 343, (13 : ℚ) / 418], (81901 : ℚ) / 222, ⟨737, 18, (94 : ℚ) / 111⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (7 : ℚ) / 568, (7 : ℚ) / 426, (11 : ℚ) / 502, (22 : ℚ) / 753], (35291 : ℚ) / 96, ⟨735, 18, (11 : ℚ) / 48⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (5 : ℚ) / 563, (9 : ℚ) / 760, (3 : ℚ) / 190, (2 : ℚ) / 95, (8 : ℚ) / 285], (13891 : ℚ) / 38, ⟨731, 18, (2 : ℚ) / 19⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (56 : ℚ) / 3657, (89 : ℚ) / 4359, (206 : ℚ) / 7567], (24311 : ℚ) / 67, ⟨725, 18, (47 : ℚ) / 67⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 851, (9 : ℚ) / 1436, (3 : ℚ) / 359, (4 : ℚ) / 359, (13 : ℚ) / 875, (10 : ℚ) / 503, (3 : ℚ) / 112], (36327 : ℚ) / 100, ⟨726, 18, (27 : ℚ) / 50⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (10 : ℚ) / 503, (3 : ℚ) / 112], (42515 : ℚ) / 118, ⟨720, 18, (35 : ℚ) / 59⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693], (20524 : ℚ) / 57, ⟨720, 18, (8 : ℚ) / 57⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693], (21125 : ℚ) / 58, ⟨728, 18, (13 : ℚ) / 29⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277, (13 : ℚ) / 379], (57937 : ℚ) / 158, ⟨733, 18, (30 : ℚ) / 79⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (7 : ℚ) / 362, (9 : ℚ) / 349], (28741 : ℚ) / 78, ⟨736, 18, (37 : ℚ) / 39⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (7 : ℚ) / 542, (14 : ℚ) / 813, (11 : ℚ) / 479], (26028 : ℚ) / 71, ⟨733, 18, (13 : ℚ) / 71⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (6 : ℚ) / 661, (5 : ℚ) / 413, (18 : ℚ) / 1115, (24 : ℚ) / 1115], (29899 : ℚ) / 82, ⟨729, 18, (10 : ℚ) / 41⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 615, (10 : ℚ) / 1153, (15 : ℚ) / 1297, (20 : ℚ) / 1297, (11 : ℚ) / 535], (23536 : ℚ) / 65, ⟨724, 18, (12 : ℚ) / 65⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 851, (9 : ℚ) / 1436, (3 : ℚ) / 359, (4 : ℚ) / 359, (13 : ℚ) / 875, (10 : ℚ) / 503], (24391 : ℚ) / 68, ⟨717, 18, (13 : ℚ) / 34⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (10 : ℚ) / 503], (26953 : ℚ) / 76, ⟨709, 18, (11 : ℚ) / 38⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277], (166043 : ℚ) / 472, ⟨703, 18, (135 : ℚ) / 236⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277], (50413 : ℚ) / 140, ⟨720, 18, (13 : ℚ) / 70⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 198], (11443 : ℚ) / 32, ⟨715, 18, (3 : ℚ) / 16⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (4 : ℚ) / 281, (16 : ℚ) / 843], (92791 : ℚ) / 260, ⟨713, 18, (101 : ℚ) / 130⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (50803 : ℚ) / 142, ⟨715, 18, (38 : ℚ) / 71⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 454, (2 : ℚ) / 227, (8 : ℚ) / 681, (6 : ℚ) / 383], (22745 : ℚ) / 64, ⟨710, 18, (25 : ℚ) / 32⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 851, (9 : ℚ) / 1436, (3 : ℚ) / 359, (4 : ℚ) / 359, (13 : ℚ) / 875], (21837 : ℚ) / 62, ⟨704, 18, (13 : ℚ) / 31⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693], (32031 : ℚ) / 92, ⟨696, 18, (15 : ℚ) / 46⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251], (59327 : ℚ) / 172, ⟨689, 18, (73 : ℚ) / 86⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251], (23357 : ℚ) / 67, ⟨697, 18, (15 : ℚ) / 67⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (5 : ℚ) / 266], (8592 : ℚ) / 25, ⟨687, 18, (9 : ℚ) / 25⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (13 : ℚ) / 1236, (7 : ℚ) / 499], (24235 : ℚ) / 69, ⟨702, 18, (32 : ℚ) / 69⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 434, (2 : ℚ) / 217, (8 : ℚ) / 651], (168149 : ℚ) / 482, ⟨697, 18, (172 : ℚ) / 241⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 839, (7 : ℚ) / 1101, (22 : ℚ) / 2595, (58 : ℚ) / 5131], (10030 : ℚ) / 29, ⟨691, 18, (21 : ℚ) / 29⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (3 : ℚ) / 277], (47883 : ℚ) / 140, ⟨684, 18, (3 : ℚ) / 70⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/4, 29/16]` (`B ≤ 375.1696`). -/
theorem cells_15_G_baseLcm_i3_ok :
            cells_15_G_baseLcm_i3.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i4 : List CellRow := [
  ⟨4, 10, 225, (20250000 : ℚ) / 37501, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (2111209 : ℚ) / 22657600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (13 : ℚ) / 324, (13 : ℚ) / 243], (36025 : ℚ) / 96, ⟨750, 18, (25 : ℚ) / 48⟩⟩,
  ⟨4, 10, 225, (20250000 : ℚ) / 37501, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (2111209 : ℚ) / 22657600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (13 : ℚ) / 324, (13 : ℚ) / 243], (36025 : ℚ) / 96, ⟨750, 18, (25 : ℚ) / 48⟩⟩,
  ⟨4, 10, 135, (12150000 : ℚ) / 37501, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (25 : ℚ) / 963, (9 : ℚ) / 260, (12 : ℚ) / 253], (41331 : ℚ) / 112, ⟨738, 18, (3 : ℚ) / 56⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (7 : ℚ) / 361], (34565 : ℚ) / 96, ⟨720, 18, (5 : ℚ) / 48⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (7 : ℚ) / 361], (42798 : ℚ) / 115, ⟨744, 18, (36 : ℚ) / 115⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (26 : ℚ) / 563], (92409 : ℚ) / 250, ⟨739, 18, (34 : ℚ) / 125⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (25 : ℚ) / 963, (9 : ℚ) / 260], (8845 : ℚ) / 24, ⟨737, 18, (1 : ℚ) / 12⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (3 : ℚ) / 173, (4 : ℚ) / 173, (16 : ℚ) / 519], (33622 : ℚ) / 91, ⟨738, 18, (86 : ℚ) / 91⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (8 : ℚ) / 655, (5 : ℚ) / 307, (20 : ℚ) / 921, (54 : ℚ) / 1865], (57431 : ℚ) / 156, ⟨736, 18, (23 : ℚ) / 78⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (7 : ℚ) / 796, (7 : ℚ) / 597, (17 : ℚ) / 1087, (22 : ℚ) / 1055, (88 : ℚ) / 3165], (38801 : ℚ) / 106, ⟨732, 18, (5 : ℚ) / 53⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 782, (7 : ℚ) / 821, (18 : ℚ) / 1583, (24 : ℚ) / 1583, (32 : ℚ) / 1583, (69 : ℚ) / 2560], (44323 : ℚ) / 122, ⟨726, 18, (37 : ℚ) / 61⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 606, (9 : ℚ) / 818, (6 : ℚ) / 409, (8 : ℚ) / 409, (3 : ℚ) / 112], (22196 : ℚ) / 61, ⟨727, 18, (45 : ℚ) / 61⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (7 : ℚ) / 361, (3 : ℚ) / 112], (33929 : ℚ) / 94, ⟨721, 18, (42 : ℚ) / 47⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555], (54799 : ℚ) / 152, ⟨721, 18, (3 : ℚ) / 76⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555], (52513 : ℚ) / 144, ⟨729, 18, (25 : ℚ) / 72⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (12 : ℚ) / 355], (49211 : ℚ) / 134, ⟨734, 18, (33 : ℚ) / 67⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (7 : ℚ) / 367, (25 : ℚ) / 983], (32475 : ℚ) / 88, ⟨738, 18, (3 : ℚ) / 44⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (2 : ℚ) / 157, (8 : ℚ) / 471, (13 : ℚ) / 574], (40021 : ℚ) / 109, ⟨734, 18, (36 : ℚ) / 109⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (7 : ℚ) / 782, (9 : ℚ) / 754, (6 : ℚ) / 377, (8 : ℚ) / 377], (26658 : ℚ) / 73, ⟨730, 18, (26 : ℚ) / 73⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (5 : ℚ) / 329, (20 : ℚ) / 987], (9066 : ℚ) / 25, ⟨725, 18, (7 : ℚ) / 25⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 606, (9 : ℚ) / 818, (6 : ℚ) / 409, (8 : ℚ) / 409], (58205 : ℚ) / 162, ⟨718, 18, (47 : ℚ) / 81⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (7 : ℚ) / 361], (27713 : ℚ) / 78, ⟨710, 18, (23 : ℚ) / 39⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187], (40859 : ℚ) / 116, ⟨704, 18, (27 : ℚ) / 58⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187], (27401 : ℚ) / 76, ⟨721, 18, (3 : ℚ) / 38⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (6 : ℚ) / 239], (37231 : ℚ) / 104, ⟨715, 18, (51 : ℚ) / 52⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (4 : ℚ) / 283, (16 : ℚ) / 849], (31796 : ℚ) / 89, ⟨714, 18, (46 : ℚ) / 89⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (5 : ℚ) / 532, (5 : ℚ) / 399, (13 : ℚ) / 778], (35809 : ℚ) / 100, ⟨716, 18, (9 : ℚ) / 50⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 611, (9 : ℚ) / 1031, (10 : ℚ) / 859, (33 : ℚ) / 2126], (306585 : ℚ) / 862, ⟨711, 18, (144 : ℚ) / 431⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (10 : ℚ) / 679], (47241 : ℚ) / 134, ⟨705, 18, (6 : ℚ) / 67⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555], (71817 : ℚ) / 206, ⟨697, 18, (26 : ℚ) / 103⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127], (22443 : ℚ) / 65, ⟨690, 18, (36 : ℚ) / 65⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127], (39433 : ℚ) / 113, ⟨697, 18, (105 : ℚ) / 113⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (7 : ℚ) / 377], (9633 : ℚ) / 28, ⟨688, 18, (1 : ℚ) / 14⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (3 : ℚ) / 289, (4 : ℚ) / 289], (78047 : ℚ) / 222, ⟨703, 18, (14 : ℚ) / 111⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 587, (16 : ℚ) / 1761, (11 : ℚ) / 908], (9777 : ℚ) / 28, ⟨698, 18, (5 : ℚ) / 14⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 425, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 717], (78253 : ℚ) / 226, ⟨692, 18, (57 : ℚ) / 113⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187], (37673 : ℚ) / 110, ⟨684, 18, (53 : ℚ) / 55⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[29/16, 31/16]` (`B ≤ 375.2604`). -/
theorem cells_15_G_baseLcm_i4_ok :
            cells_15_G_baseLcm_i4.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i5 : List CellRow := [
  ⟨4, 10, 225, (20250000 : ℚ) / 40373, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (525625 : ℚ) / 5721664, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (18 : ℚ) / 445, (13 : ℚ) / 241], (21017 : ℚ) / 56, ⟨750, 18, (17 : ℚ) / 28⟩⟩,
  ⟨4, 10, 225, (20250000 : ℚ) / 40373, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (525625 : ℚ) / 5721664, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (18 : ℚ) / 445, (13 : ℚ) / 241], (21017 : ℚ) / 56, ⟨750, 18, (17 : ℚ) / 28⟩⟩,
  ⟨4, 10, 135, (12150000 : ℚ) / 40373, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (33 : ℚ) / 1288, (11 : ℚ) / 322, (27 : ℚ) / 554], (21405 : ℚ) / 58, ⟨738, 18, (3 : ℚ) / 29⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (6 : ℚ) / 311], (7577 : ℚ) / 21, ⟨721, 18, (13 : ℚ) / 21⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (6 : ℚ) / 311], (21629 : ℚ) / 58, ⟨745, 18, (24 : ℚ) / 29⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (11 : ℚ) / 241], (39267 : ℚ) / 106, ⟨740, 18, (47 : ℚ) / 53⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (33 : ℚ) / 1288, (11 : ℚ) / 322], (12557 : ℚ) / 34, ⟨738, 18, (11 : ℚ) / 17⟩⟩,
  ⟨5, 9, 2599, (23391000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (9 : ℚ) / 527, (10 : ℚ) / 439, (13 : ℚ) / 428], (34059 : ℚ) / 92, ⟨740, 18, (19 : ℚ) / 46⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (9 : ℚ) / 748, (3 : ℚ) / 187, (4 : ℚ) / 187, (16 : ℚ) / 561], (11436 : ℚ) / 31, ⟨737, 18, (25 : ℚ) / 31⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (7 : ℚ) / 807, (13 : ℚ) / 1124, (13 : ℚ) / 843, (19 : ℚ) / 924, (19 : ℚ) / 693], (108583 : ℚ) / 296, ⟨733, 18, (99 : ℚ) / 148⟩⟩,
  ⟨5, 9, 2799, (25191000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657, (44 : ℚ) / 1657], (16015 : ℚ) / 44, ⟨727, 18, (21 : ℚ) / 22⟩⟩,
  ⟨5, 9, 4745, (3285000 : ℚ) / 193, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 437, (5 : ℚ) / 819, (20 : ℚ) / 2457, (22 : ℚ) / 2027, (88 : ℚ) / 6081, (17 : ℚ) / 881, (19 : ℚ) / 721], (56149 : ℚ) / 154, ⟨729, 18, (16 : ℚ) / 77⟩⟩,
  ⟨5, 9, 5475, (49275000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (6 : ℚ) / 311, (19 : ℚ) / 721], (17728 : ℚ) / 49, ⟨723, 18, (29 : ℚ) / 49⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777], (16617 : ℚ) / 46, ⟨722, 18, (11 : ℚ) / 23⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777], (32520 : ℚ) / 89, ⟨730, 18, (70 : ℚ) / 89⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (10 : ℚ) / 299], (24650 : ℚ) / 67, ⟨735, 18, (55 : ℚ) / 67⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (6 : ℚ) / 319, (8 : ℚ) / 319], (60621 : ℚ) / 164, ⟨739, 18, (23 : ℚ) / 82⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (5 : ℚ) / 398, (10 : ℚ) / 597, (13 : ℚ) / 582], (20228 : ℚ) / 55, ⟨735, 18, (31 : ℚ) / 55⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (6 : ℚ) / 679, (7 : ℚ) / 594, (14 : ℚ) / 891, (26 : ℚ) / 1241], (53411 : ℚ) / 146, ⟨731, 18, (48 : ℚ) / 73⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 633, (3 : ℚ) / 356, (1 : ℚ) / 89, (4 : ℚ) / 267, (16 : ℚ) / 801], (22880 : ℚ) / 63, ⟨726, 18, (22 : ℚ) / 63⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 437, (5 : ℚ) / 819, (20 : ℚ) / 2457, (22 : ℚ) / 2027, (88 : ℚ) / 6081, (17 : ℚ) / 881], (48227 : ℚ) / 134, ⟨719, 18, (54 : ℚ) / 67⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (6 : ℚ) / 311], (16377 : ℚ) / 46, ⟨712, 18, (1 : ℚ) / 23⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767], (28931 : ℚ) / 82, ⟨705, 18, (26 : ℚ) / 41⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767], (72947 : ℚ) / 202, ⟨722, 18, (25 : ℚ) / 101⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (16 : ℚ) / 651], (78163 : ℚ) / 218, ⟨717, 18, (10 : ℚ) / 109⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (9 : ℚ) / 649, (12 : ℚ) / 649], (40079 : ℚ) / 112, ⟨715, 18, (39 : ℚ) / 56⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (4 : ℚ) / 433, (6 : ℚ) / 487, (8 : ℚ) / 487], (37309 : ℚ) / 104, ⟨717, 18, (25 : ℚ) / 52⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 778, (10 : ℚ) / 1167, (21 : ℚ) / 1838, (11 : ℚ) / 722], (14249 : ℚ) / 40, ⟨712, 18, (9 : ℚ) / 20⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 437, (5 : ℚ) / 819, (20 : ℚ) / 2457, (22 : ℚ) / 2027, (88 : ℚ) / 6081], (30375 : ℚ) / 86, ⟨706, 18, (17 : ℚ) / 43⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777], (18863 : ℚ) / 54, ⟨698, 18, (17 : ℚ) / 27⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900], (17975 : ℚ) / 52, ⟨691, 18, (9 : ℚ) / 26⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900], (21311 : ℚ) / 61, ⟨698, 18, (44 : ℚ) / 61⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (11 : ℚ) / 604], (44783 : ℚ) / 130, ⟨688, 18, (63 : ℚ) / 65⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (11 : ℚ) / 1077, (7 : ℚ) / 514], (44009 : ℚ) / 125, ⟨704, 18, (18 : ℚ) / 125⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (2 : ℚ) / 299, (8 : ℚ) / 897, (11 : ℚ) / 925], (18179 : ℚ) / 52, ⟨699, 18, (5 : ℚ) / 26⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1081, (7 : ℚ) / 1135, (5 : ℚ) / 608, (5 : ℚ) / 456], (50629 : ℚ) / 146, ⟨693, 18, (40 : ℚ) / 73⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767], (67921 : ℚ) / 198, ⟨686, 18, (7 : ℚ) / 99⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[31/16, 17/8]` (`B ≤ 375.3036`). -/
theorem cells_15_G_baseLcm_i5_ok :
            cells_15_G_baseLcm_i5.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i6 : List CellRow := [
  ⟨4, 10, 225, (10125000 : ℚ) / 22381, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (522729 : ℚ) / 5798464, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (19 : ℚ) / 466, (18 : ℚ) / 331], (54025 : ℚ) / 144, ⟨750, 18, (25 : ℚ) / 72⟩⟩,
  ⟨4, 10, 225, (10125000 : ℚ) / 22381, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (522729 : ℚ) / 5798464, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (19 : ℚ) / 466, (18 : ℚ) / 331], (54025 : ℚ) / 144, ⟨750, 18, (25 : ℚ) / 72⟩⟩,
  ⟨4, 10, 135, (6075000 : ℚ) / 22381, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (11 : ℚ) / 438, (22 : ℚ) / 657, (11 : ℚ) / 218], (73789 : ℚ) / 200, ⟨737, 18, (89 : ℚ) / 100⟩⟩,
  ⟨5, 9, 179, (335625 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (3 : ℚ) / 161], (22387 : ℚ) / 62, ⟨722, 18, (5 : ℚ) / 31⟩⟩,
  ⟨5, 9, 899, (1685625 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (3 : ℚ) / 161], (34333 : ℚ) / 92, ⟨746, 18, (17 : ℚ) / 46⟩⟩,
  ⟨5, 9, 1530, (84375 : ℚ) / 17, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (8 : ℚ) / 179], (83017 : ℚ) / 224, ⟨741, 18, (25 : ℚ) / 112⟩⟩,
  ⟨5, 9, 1785, (196875 : ℚ) / 34, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (11 : ℚ) / 438, (22 : ℚ) / 657], (63923 : ℚ) / 173, ⟨738, 18, (172 : ℚ) / 173⟩⟩,
  ⟨5, 9, 2599, (4873125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (11 : ℚ) / 656, (11 : ℚ) / 492, (11 : ℚ) / 369], (37043 : ℚ) / 100, ⟨740, 18, (43 : ℚ) / 50⟩⟩,
  ⟨5, 9, 2799, (5248125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (3 : ℚ) / 254, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (35066 : ℚ) / 95, ⟨738, 18, (22 : ℚ) / 95⟩⟩,
  ⟨5, 9, 2799, (5248125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 588, (5 : ℚ) / 441, (20 : ℚ) / 1323, (18 : ℚ) / 893, (24 : ℚ) / 893], (46971 : ℚ) / 128, ⟨733, 18, (59 : ℚ) / 64⟩⟩,
  ⟨5, 9, 2799, (5248125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 162, (2 : ℚ) / 243, (8 : ℚ) / 729, (32 : ℚ) / 2187, (35 : ℚ) / 1794, (8 : ℚ) / 307], (53163 : ℚ) / 146, ⟨728, 18, (19 : ℚ) / 73⟩⟩,
  ⟨5, 9, 4745, (8896875 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 447, (5 : ℚ) / 838, (10 : ℚ) / 1257, (11 : ℚ) / 1037, (10 : ℚ) / 707, (40 : ℚ) / 2121, (8 : ℚ) / 307], (9854 : ℚ) / 27, ⟨729, 18, (25 : ℚ) / 27⟩⟩,
  ⟨5, 9, 5475, (10265625 : ℚ) / 578, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (3 : ℚ) / 161, (8 : ℚ) / 307], (22094 : ℚ) / 61, ⟨724, 18, (24 : ℚ) / 61⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079], (99189 : ℚ) / 274, ⟨724, 18, (1 : ℚ) / 137⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079], (39545 : ℚ) / 108, ⟨732, 18, (17 : ℚ) / 54⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (19 : ℚ) / 584], (20281 : ℚ) / 55, ⟨737, 18, (27 : ℚ) / 55⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (7 : ℚ) / 381, (11 : ℚ) / 449], (28903 : ℚ) / 78, ⟨741, 18, (4 : ℚ) / 39⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 570, (14 : ℚ) / 855, (5 : ℚ) / 229], (68579 : ℚ) / 186, ⟨737, 18, (38 : ℚ) / 93⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (10 : ℚ) / 1159, (40 : ℚ) / 3477, (31 : ℚ) / 2021, (19 : ℚ) / 929], (35935 : ℚ) / 98, ⟨733, 18, (18 : ℚ) / 49⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 162, (2 : ℚ) / 243, (8 : ℚ) / 729, (32 : ℚ) / 2187, (35 : ℚ) / 1794], (25120 : ℚ) / 69, ⟨728, 18, (8 : ℚ) / 69⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 447, (5 : ℚ) / 838, (10 : ℚ) / 1257, (11 : ℚ) / 1037, (10 : ℚ) / 707, (40 : ℚ) / 2121], (15881 : ℚ) / 44, ⟨721, 18, (19 : ℚ) / 22⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (3 : ℚ) / 161], (19283 : ℚ) / 54, ⟨714, 18, (5 : ℚ) / 27⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387], (70689 : ℚ) / 200, ⟨706, 18, (89 : ℚ) / 100⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387], (48113 : ℚ) / 133, ⟨723, 18, (67 : ℚ) / 133⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (15 : ℚ) / 619], (18679 : ℚ) / 52, ⟨718, 18, (11 : ℚ) / 26⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (4 : ℚ) / 293, (12 : ℚ) / 659], (43019 : ℚ) / 120, ⟨716, 18, (59 : ℚ) / 60⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969], (35929 : ℚ) / 100, ⟨718, 18, (29 : ℚ) / 50⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535], (96689 : ℚ) / 271, ⟨713, 18, (155 : ℚ) / 271⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 667, (4 : ℚ) / 667, (16 : ℚ) / 2001, (9 : ℚ) / 844, (3 : ℚ) / 211], (43171 : ℚ) / 122, ⟨707, 18, (44 : ℚ) / 61⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079], (276599 : ℚ) / 790, ⟨700, 18, (99 : ℚ) / 395⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918], (25275 : ℚ) / 73, ⟨692, 18, (34 : ℚ) / 73⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918], (30793 : ℚ) / 88, ⟨699, 18, (37 : ℚ) / 44⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (3 : ℚ) / 167], (238049 : ℚ) / 690, ⟨689, 18, (344 : ℚ) / 345⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 499, (6 : ℚ) / 449], (40889 : ℚ) / 116, ⟨704, 18, (57 : ℚ) / 58⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 457, (4 : ℚ) / 457, (16 : ℚ) / 1371], (18551 : ℚ) / 53, ⟨700, 18, (2 : ℚ) / 53⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (9 : ℚ) / 1979, (12 : ℚ) / 1979, (16 : ℚ) / 1979, (17 : ℚ) / 1577], (20837 : ℚ) / 60, ⟨694, 18, (17 : ℚ) / 30⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387], (29559 : ℚ) / 86, ⟨687, 18, (18 : ℚ) / 43⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[17/8, 19/8]` (`B ≤ 375.1736`). -/
theorem cells_15_G_baseLcm_i6_ok :
            cells_15_G_baseLcm_i6.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i7 : List CellRow := [
  ⟨4, 10, 225, (16200 : ℚ) / 41, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (2025 : ℚ) / 23104, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 266, (22 : ℚ) / 399], (28139 : ℚ) / 75, ⟨750, 18, (28 : ℚ) / 75⟩⟩,
  ⟨4, 10, 225, (16200 : ℚ) / 41, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (2025 : ℚ) / 23104, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 266, (22 : ℚ) / 399], (28139 : ℚ) / 75, ⟨750, 18, (28 : ℚ) / 75⟩⟩,
  ⟨4, 10, 135, (9720 : ℚ) / 41, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (20 : ℚ) / 819, (66 : ℚ) / 2027, (17 : ℚ) / 321], (69369 : ℚ) / 188, ⟨737, 18, (91 : ℚ) / 94⟩⟩,
  ⟨5, 9, 179, (16110000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 602], (58567 : ℚ) / 162, ⟨723, 18, (4 : ℚ) / 81⟩⟩,
  ⟨5, 9, 899, (80910000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 602], (23165 : ℚ) / 62, ⟨747, 18, (8 : ℚ) / 31⟩⟩,
  ⟨5, 9, 1530, (137700000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (53 : ℚ) / 1218], (23751 : ℚ) / 64, ⟨742, 18, (7 : ℚ) / 32⟩⟩,
  ⟨5, 9, 1785, (22950000 : ℚ) / 4493, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (20 : ℚ) / 819, (66 : ℚ) / 2027], (14059 : ℚ) / 38, ⟨739, 18, (18 : ℚ) / 19⟩⟩,
  ⟨5, 9, 2599, (233910000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (11 : ℚ) / 675, (44 : ℚ) / 2025, (31 : ℚ) / 1070], (27447 : ℚ) / 74, ⟨741, 18, (30 : ℚ) / 37⟩⟩,
  ⟨5, 9, 2799, (251910000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (9 : ℚ) / 784, (3 : ℚ) / 196, (1 : ℚ) / 49, (4 : ℚ) / 147], (30307 : ℚ) / 82, ⟨739, 18, (8 : ℚ) / 41⟩⟩,
  ⟨5, 9, 2799, (251910000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 485, (10 : ℚ) / 909, (23 : ℚ) / 1568, (23 : ℚ) / 1176, (23 : ℚ) / 882], (8815 : ℚ) / 24, ⟨734, 18, (7 : ℚ) / 12⟩⟩,
  ⟨5, 9, 2799, (251910000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 834, (10 : ℚ) / 1251, (5 : ℚ) / 469, (20 : ℚ) / 1407, (21 : ℚ) / 1108, (7 : ℚ) / 277], (40825 : ℚ) / 112, ⟨729, 18, (1 : ℚ) / 56⟩⟩,
  ⟨5, 9, 4745, (427050000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 689, (4 : ℚ) / 689, (6 : ℚ) / 775, (8 : ℚ) / 775, (26 : ℚ) / 1889, (47 : ℚ) / 2561, (8 : ℚ) / 317], (33625 : ℚ) / 92, ⟨730, 18, (45 : ℚ) / 46⟩⟩,
  ⟨5, 9, 5475, (492750000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 602, (8 : ℚ) / 317], (45007 : ℚ) / 124, ⟨725, 18, (57 : ℚ) / 62⟩⟩,
  ⟨6, 8, 7499, (37495000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520], (13435 : ℚ) / 37, ⟨726, 18, (8 : ℚ) / 37⟩⟩,
  ⟨6, 8, 13048, (65240000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520], (37828 : ℚ) / 103, ⟨734, 18, (54 : ℚ) / 103⟩⟩,
  ⟨6, 8, 43119, (71865000 : ℚ) / 361, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (27 : ℚ) / 851], (23667 : ℚ) / 64, ⟨739, 18, (19 : ℚ) / 32⟩⟩,
  ⟨6, 8, 73429, (367145000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (7 : ℚ) / 391, (9 : ℚ) / 377], (30098 : ℚ) / 81, ⟨743, 18, (13 : ℚ) / 81⟩⟩,
  ⟨6, 8, 73429, (367145000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (7 : ℚ) / 585, (28 : ℚ) / 1755, (112 : ℚ) / 5265], (62853 : ℚ) / 170, ⟨739, 18, (38 : ℚ) / 85⟩⟩,
  ⟨6, 8, 73429, (367145000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611], (26097 : ℚ) / 71, ⟨735, 18, (9 : ℚ) / 71⟩⟩,
  ⟨6, 8, 73429, (367145000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 500, (1 : ℚ) / 125, (4 : ℚ) / 375, (16 : ℚ) / 1125, (15 : ℚ) / 791], (34309 : ℚ) / 94, ⟨729, 18, (46 : ℚ) / 47⟩⟩,
  ⟨6, 8, 73429, (367145000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 689, (4 : ℚ) / 689, (6 : ℚ) / 775, (8 : ℚ) / 775, (26 : ℚ) / 1889, (47 : ℚ) / 2561], (29324 : ℚ) / 81, ⟨724, 18, (4 : ℚ) / 81⟩⟩,
  ⟨6, 8, 73429, (367145000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 602], (16129 : ℚ) / 45, ⟨716, 18, (38 : ℚ) / 45⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299], (42533 : ℚ) / 120, ⟨708, 18, (53 : ℚ) / 60⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299], (54775 : ℚ) / 151, ⟨725, 18, (75 : ℚ) / 151⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (9 : ℚ) / 383], (13328 : ℚ) / 37, ⟨720, 18, (16 : ℚ) / 37⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (11 : ℚ) / 830, (17 : ℚ) / 962], (53207 : ℚ) / 148, ⟨719, 18, (1 : ℚ) / 74⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (9 : ℚ) / 1027, (7 : ℚ) / 599, (6 : ℚ) / 385], (45385 : ℚ) / 126, ⟨720, 18, (25 : ℚ) / 63⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 819, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760], (13595 : ℚ) / 38, ⟨715, 18, (10 : ℚ) / 19⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 917, (10 : ℚ) / 1719, (40 : ℚ) / 5157, (62 : ℚ) / 5995, (25 : ℚ) / 1813], (58221 : ℚ) / 164, ⟨710, 18, (1 : ℚ) / 82⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520], (27061 : ℚ) / 77, ⟨702, 18, (68 : ℚ) / 77⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674], (49969 : ℚ) / 144, ⟨694, 18, (1 : ℚ) / 72⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674], (12625 : ℚ) / 36, ⟨701, 18, (7 : ℚ) / 18⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (7 : ℚ) / 401], (11065 : ℚ) / 32, ⟨691, 18, (9 : ℚ) / 16⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 517, (11 : ℚ) / 853], (24015 : ℚ) / 68, ⟨706, 18, (11 : ℚ) / 34⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (2 : ℚ) / 315, (8 : ℚ) / 945, (7 : ℚ) / 620], (15083 : ℚ) / 43, ⟨701, 18, (23 : ℚ) / 43⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 680, (1 : ℚ) / 170, (2 : ℚ) / 255, (8 : ℚ) / 765], (23329 : ℚ) / 67, ⟨696, 18, (26 : ℚ) / 67⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299], (17584 : ℚ) / 51, ⟨689, 18, (29 : ℚ) / 51⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/8, 45/16]` (`B ≤ 375.1867`). -/
theorem cells_15_G_baseLcm_i7_ok :
            cells_15_G_baseLcm_i7.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i8 : List CellRow := [
  ⟨4, 10, 225, (3375000 : ℚ) / 12253, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (2036329 : ℚ) / 24681024, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315, (8 : ℚ) / 195, (14 : ℚ) / 241], (88383 : ℚ) / 236, ⟨749, 18, (1 : ℚ) / 118⟩⟩,
  ⟨4, 10, 225, (3375000 : ℚ) / 12253, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (2036329 : ℚ) / 24681024, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315, (8 : ℚ) / 195, (14 : ℚ) / 241], (88383 : ℚ) / 236, ⟨749, 18, (1 : ℚ) / 118⟩⟩,
  ⟨4, 10, 135, (2025000 : ℚ) / 12253, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (7 : ℚ) / 304, (7 : ℚ) / 228, (14 : ℚ) / 241], (22103 : ℚ) / 60, ⟨736, 18, (23 : ℚ) / 30⟩⟩,
  ⟨5, 9, 179, (16110000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315, (30 : ℚ) / 1741], (22152 : ℚ) / 61, ⟨726, 18, (18 : ℚ) / 61⟩⟩,
  ⟨5, 9, 899, (80910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315, (30 : ℚ) / 1741], (53661 : ℚ) / 143, ⟨750, 18, (72 : ℚ) / 143⟩⟩,
  ⟨5, 9, 1530, (137700000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315, (8 : ℚ) / 195], (46219 : ℚ) / 124, ⟨745, 18, (29 : ℚ) / 62⟩⟩,
  ⟨5, 9, 1785, (160650000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (7 : ℚ) / 304, (7 : ℚ) / 228], (196205 : ℚ) / 528, ⟨743, 18, (53 : ℚ) / 264⟩⟩,
  ⟨5, 9, 2599, (233910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (7 : ℚ) / 457, (24 : ℚ) / 1175, (32 : ℚ) / 1175], (63311 : ℚ) / 170, ⟨744, 18, (71 : ℚ) / 85⟩⟩,
  ⟨5, 9, 2799, (251910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 466, (10 : ℚ) / 699, (19 : ℚ) / 996, (19 : ℚ) / 747], (136467 : ℚ) / 368, ⟨741, 18, (123 : ℚ) / 184⟩⟩,
  ⟨5, 9, 2799, (251910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 648, (5 : ℚ) / 486, (9 : ℚ) / 656, (3 : ℚ) / 164, (1 : ℚ) / 41], (87733 : ℚ) / 238, ⟨737, 18, (30 : ℚ) / 119⟩⟩,
  ⟨5, 9, 2799, (251910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (7 : ℚ) / 1247, (5 : ℚ) / 668, (5 : ℚ) / 501, (7 : ℚ) / 526, (14 : ℚ) / 789, (30 : ℚ) / 1261], (9889 : ℚ) / 27, ⟨732, 18, (14 : ℚ) / 27⟩⟩,
  ⟨5, 9, 4745, (427050000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 979, (9 : ℚ) / 1652, (3 : ℚ) / 413, (4 : ℚ) / 413, (16 : ℚ) / 1239, (30 : ℚ) / 1741, (30 : ℚ) / 1261], (26101 : ℚ) / 71, ⟨735, 18, (17 : ℚ) / 71⟩⟩,
  ⟨5, 9, 5475, (492750000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776, (2036329 : ℚ) / 24681024], [(1 : ℚ) / 1923, (2 : ℚ) / 683, (8 : ℚ) / 2049, (11 : ℚ) / 2113, (15 : ℚ) / 2161, (20 : ℚ) / 2161, (4 : ℚ) / 315, (30 : ℚ) / 1741, (30 : ℚ) / 1261], (40923 : ℚ) / 112, ⟨730, 18, (43 : ℚ) / 56⟩⟩,
  ⟨6, 8, 7499, (674910000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315], (31387 : ℚ) / 86, ⟨729, 18, (40 : ℚ) / 43⟩⟩,
  ⟨6, 8, 13048, (1174320000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (4 : ℚ) / 315], (15503 : ℚ) / 42, ⟨738, 18, (5 : ℚ) / 21⟩⟩,
  ⟨6, 8, 43119, (3880710000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325, (5 : ℚ) / 167], (15981 : ℚ) / 43, ⟨743, 18, (13 : ℚ) / 43⟩⟩,
  ⟨6, 8, 73429, (6608610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (7 : ℚ) / 417, (28 : ℚ) / 1251], (17547 : ℚ) / 47, ⟨746, 18, (32 : ℚ) / 47⟩⟩,
  ⟨6, 8, 73429, (6608610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 629, (28 : ℚ) / 1887, (90 : ℚ) / 4549], (57171 : ℚ) / 154, ⟨742, 18, (37 : ℚ) / 77⟩⟩,
  ⟨6, 8, 73429, (6608610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (9 : ℚ) / 1153, (12 : ℚ) / 1153, (16 : ℚ) / 1153, (22 : ℚ) / 1189], (62763 : ℚ) / 170, ⟨738, 18, (33 : ℚ) / 85⟩⟩,
  ⟨6, 8, 73429, (6608610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (7 : ℚ) / 1247, (5 : ℚ) / 668, (5 : ℚ) / 501, (7 : ℚ) / 526, (14 : ℚ) / 789], (24955 : ℚ) / 68, ⟨733, 18, (33 : ℚ) / 34⟩⟩,
  ⟨6, 8, 73429, (6608610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 979, (9 : ℚ) / 1652, (3 : ℚ) / 413, (4 : ℚ) / 413, (16 : ℚ) / 1239, (30 : ℚ) / 1741], (11296 : ℚ) / 31, ⟨728, 18, (24 : ℚ) / 31⟩⟩,
  ⟨6, 8, 73429, (6608610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824, (1825201 : ℚ) / 31091776], [(1 : ℚ) / 1923, (2 : ℚ) / 683, (8 : ℚ) / 2049, (11 : ℚ) / 2113, (15 : ℚ) / 2161, (20 : ℚ) / 2161, (4 : ℚ) / 315, (30 : ℚ) / 1741], (23109 : ℚ) / 64, ⟨722, 18, (5 : ℚ) / 32⟩⟩,
  ⟨7, 7, 130658, (8908500 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325], (50603 : ℚ) / 142, ⟨712, 18, (51 : ℚ) / 71⟩⟩,
  ⟨7, 7, 395505, (26966250 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 325], (149513 : ℚ) / 410, ⟨729, 18, (68 : ℚ) / 205⟩⟩,
  ⟨7, 7, 660861, (495645750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (5 : ℚ) / 228], (68061 : ℚ) / 188, ⟨724, 18, (5 : ℚ) / 94⟩⟩,
  ⟨7, 7, 807719, (55071750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 573, (13 : ℚ) / 798], (140111 : ℚ) / 388, ⟨722, 18, (43 : ℚ) / 194⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 616, (5 : ℚ) / 462, (10 : ℚ) / 693], (44155 : ℚ) / 122, ⟨723, 18, (52 : ℚ) / 61⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 527, (4 : ℚ) / 527, (5 : ℚ) / 494, (10 : ℚ) / 741], (44623 : ℚ) / 124, ⟨719, 18, (45 : ℚ) / 62⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 979, (9 : ℚ) / 1652, (3 : ℚ) / 413, (4 : ℚ) / 413, (16 : ℚ) / 1239], (40751 : ℚ) / 114, ⟨714, 18, (53 : ℚ) / 57⟩⟩,
  ⟨7, 7, 1180090, (885067500 : ℚ) / 121, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304, (1610361 : ℚ) / 38837824], [(1 : ℚ) / 1923, (2 : ℚ) / 683, (8 : ℚ) / 2049, (11 : ℚ) / 2113, (15 : ℚ) / 2161, (20 : ℚ) / 2161, (4 : ℚ) / 315], (43207 : ℚ) / 122, ⟨708, 18, (19 : ℚ) / 61⟩⟩,
  ⟨8, 6, 3637695, (32739255000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (33785 : ℚ) / 97, ⟨696, 18, (58 : ℚ) / 97⟩⟩,
  ⟨8, 6, 5947748, (53529732000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (26047 : ℚ) / 74, ⟨703, 18, (36 : ℚ) / 37⟩⟩,
  ⟨8, 6, 7269470, (65425230000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (11 : ℚ) / 696], (27059 : ℚ) / 78, ⟨693, 18, (32 : ℚ) / 39⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (9 : ℚ) / 1016, (3 : ℚ) / 254], (17015 : ℚ) / 48, ⟨708, 18, (23 : ℚ) / 24⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (6 : ℚ) / 1019, (8 : ℚ) / 1019, (17 : ℚ) / 1624], (20443 : ℚ) / 58, ⟨704, 18, (27 : ℚ) / 29⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1214, (10 : ℚ) / 1821, (7 : ℚ) / 956, (7 : ℚ) / 717], (13660 : ℚ) / 39, ⟨700, 18, (20 : ℚ) / 39⟩⟩,
  ⟨8, 6, 27163265, (244469385000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1390041 : ℚ) / 48330304], [(1 : ℚ) / 1923, (2 : ℚ) / 683, (8 : ℚ) / 2049, (11 : ℚ) / 2113, (15 : ℚ) / 2161, (20 : ℚ) / 2161], (28459 : ℚ) / 82, ⟨694, 18, (5 : ℚ) / 41⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[45/16, 65/16]` (`B ≤ 375.2517`). -/
theorem cells_15_G_baseLcm_i8_ok :
            cells_15_G_baseLcm_i8.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i9 : List CellRow := [
  ⟨4, 10, 225, (337500 : ℚ) / 3061, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565, (23 : ℚ) / 326], (39874 : ℚ) / 107, ⟨745, 18, (33 : ℚ) / 107⟩⟩,
  ⟨4, 10, 225, (337500 : ℚ) / 3061, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565, (23 : ℚ) / 326], (39874 : ℚ) / 107, ⟨745, 18, (33 : ℚ) / 107⟩⟩,
  ⟨4, 10, 135, (202500 : ℚ) / 3061, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (12 : ℚ) / 671, (15 : ℚ) / 629, (23 : ℚ) / 326], (40407 : ℚ) / 110, ⟨734, 18, (37 : ℚ) / 55⟩⟩,
  ⟨5, 9, 179, (3222000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (46927 : ℚ) / 130, ⟨721, 18, (62 : ℚ) / 65⟩⟩,
  ⟨5, 9, 899, (16182000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (32085 : ℚ) / 86, ⟨746, 18, (7 : ℚ) / 43⟩⟩,
  ⟨5, 9, 1530, (27540000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565], (46915 : ℚ) / 126, ⟨744, 18, (43 : ℚ) / 63⟩⟩,
  ⟨5, 9, 1785, (32130000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (12 : ℚ) / 671, (15 : ℚ) / 629], (34225 : ℚ) / 92, ⟨744, 18, (1 : ℚ) / 46⟩⟩,
  ⟨5, 9, 2599, (46782000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (5 : ℚ) / 407, (20 : ℚ) / 1221, (14 : ℚ) / 641], (34000 : ℚ) / 91, ⟨747, 18, (23 : ℚ) / 91⟩⟩,
  ⟨5, 9, 2799, (50382000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511, (10 : ℚ) / 479], (68633 : ℚ) / 184, ⟨746, 18, (1 : ℚ) / 92⟩⟩,
  ⟨5, 9, 2799, (50382000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 788, (3 : ℚ) / 197, (4 : ℚ) / 197], (47579 : ℚ) / 128, ⟨743, 18, (27 : ℚ) / 64⟩⟩,
  ⟨5, 9, 2799, (50382000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657], (47753 : ℚ) / 129, ⟨740, 18, (46 : ℚ) / 129⟩⟩,
  ⟨5, 9, 4745, (85410000 : ℚ) / 18373, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 854, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (26 : ℚ) / 1317], (27243 : ℚ) / 73, ⟨746, 18, (28 : ℚ) / 73⟩⟩,
  ⟨5, 9, 5475, (98550000 : ℚ) / 18373, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (5 : ℚ) / 1936, (3 : ℚ) / 871, (4 : ℚ) / 871, (7 : ℚ) / 1143, (13 : ℚ) / 1592, (13 : ℚ) / 1194, (26 : ℚ) / 1791, (104 : ℚ) / 5373], (36983 : ℚ) / 100, ⟨739, 18, (33 : ℚ) / 50⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (50119 : ℚ) / 138, ⟨726, 18, (25 : ℚ) / 69⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (64651 : ℚ) / 176, ⟨734, 18, (59 : ℚ) / 88⟩⟩,
  ⟨6, 8, 43119, (77614200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (13 : ℚ) / 470], (101325 : ℚ) / 274, ⟨739, 18, (82 : ℚ) / 137⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (18 : ℚ) / 1153, (24 : ℚ) / 1153], (33073 : ℚ) / 89, ⟨743, 18, (19 : ℚ) / 89⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (5 : ℚ) / 478, (10 : ℚ) / 717, (13 : ℚ) / 699], (33283 : ℚ) / 90, ⟨739, 18, (28 : ℚ) / 45⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (5 : ℚ) / 677, (11 : ℚ) / 1117, (13 : ℚ) / 990, (9 : ℚ) / 514], (112607 : ℚ) / 306, ⟨735, 18, (152 : ℚ) / 153⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (5 : ℚ) / 938, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (29644 : ℚ) / 81, ⟨731, 18, (77 : ℚ) / 81⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 919, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (1 : ℚ) / 255, (4 : ℚ) / 765, (5 : ℚ) / 717, (11 : ℚ) / 1183, (26 : ℚ) / 2097, (49 : ℚ) / 2964], (66345 : ℚ) / 182, ⟨729, 18, (6 : ℚ) / 91⟩⟩,
  ⟨6, 8, 73429, (132172200 : ℚ) / 919, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (3 : ℚ) / 1051, (4 : ℚ) / 1051, (16 : ℚ) / 3153, (9 : ℚ) / 1330, (6 : ℚ) / 665, (8 : ℚ) / 665, (32 : ℚ) / 1995], (35967 : ℚ) / 100, ⟨719, 18, (17 : ℚ) / 50⟩⟩,
  ⟨7, 7, 130658, (1469902500 : ℚ) / 2873, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253], (50609 : ℚ) / 142, ⟨712, 18, (57 : ℚ) / 71⟩⟩,
  ⟨7, 7, 395505, (261731250 : ℚ) / 169, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253], (58718 : ℚ) / 161, ⟨729, 18, (67 : ℚ) / 161⟩⟩,
  ⟨7, 7, 660861, (7434686250 : ℚ) / 2873, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (29 : ℚ) / 1420], (19198 : ℚ) / 53, ⟨724, 18, (24 : ℚ) / 53⟩⟩,
  ⟨7, 7, 807719, (9086838750 : ℚ) / 2873, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 605, (28 : ℚ) / 1815], (50623 : ℚ) / 140, ⟨723, 18, (13 : ℚ) / 70⟩⟩,
  ⟨7, 7, 1180090, (13276012500 : ℚ) / 2873, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (10 : ℚ) / 1291, (5 : ℚ) / 484, (5 : ℚ) / 363], (26833 : ℚ) / 74, ⟨725, 18, (8 : ℚ) / 37⟩⟩,
  ⟨7, 7, 1180090, (13276012500 : ℚ) / 2873, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541], (1082 : ℚ) / 3, ⟨721, 18, (1 : ℚ) / 3⟩⟩,
  ⟨7, 7, 1180090, (13276012500 : ℚ) / 2873, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1258, (3 : ℚ) / 566, (2 : ℚ) / 283, (8 : ℚ) / 849, (12 : ℚ) / 955], (91977 : ℚ) / 256, ⟨718, 18, (73 : ℚ) / 128⟩⟩,
  ⟨7, 7, 1180090, (13276012500 : ℚ) / 2873, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (5 : ℚ) / 1751, (5 : ℚ) / 1313, (11 : ℚ) / 2166, (22 : ℚ) / 3249, (25 : ℚ) / 2769, (29 : ℚ) / 2409], (31211 : ℚ) / 88, ⟨709, 18, (15 : ℚ) / 44⟩⟩,
  ⟨8, 6, 3637695, (8184813750 : ℚ) / 289, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913], (32291 : ℚ) / 92, ⟨701, 18, (45 : ℚ) / 46⟩⟩,
  ⟨8, 6, 5947748, (13382433000 : ℚ) / 289, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913], (12059 : ℚ) / 34, ⟨709, 18, (6 : ℚ) / 17⟩⟩,
  ⟨8, 6, 7269470, (16356307500 : ℚ) / 289, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 456], (55971 : ℚ) / 160, ⟨699, 18, (51 : ℚ) / 80⟩⟩,
  ⟨8, 6, 27163265, (61117346250 : ℚ) / 289, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (7 : ℚ) / 808, (7 : ℚ) / 606], (35747 : ℚ) / 100, ⟨714, 18, (47 : ℚ) / 50⟩⟩,
  ⟨8, 6, 27163265, (61117346250 : ℚ) / 289, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (6 : ℚ) / 1039, (6 : ℚ) / 779, (8 : ℚ) / 779], (60429 : ℚ) / 170, ⟨710, 18, (79 : ℚ) / 85⟩⟩,
  ⟨8, 6, 27163265, (61117346250 : ℚ) / 289, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (6 : ℚ) / 1457, (8 : ℚ) / 1457, (17 : ℚ) / 2322, (34 : ℚ) / 3483], (14163 : ℚ) / 40, ⟨708, 18, (3 : ℚ) / 20⟩⟩,
  ⟨8, 6, 27163265, (61117346250 : ℚ) / 289, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (4 : ℚ) / 1381, (6 : ℚ) / 1553, (8 : ℚ) / 1553, (32 : ℚ) / 4659, (128 : ℚ) / 13977], (42659 : ℚ) / 122, ⟨699, 18, (20 : ℚ) / 61⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[65/16, 15/2]` (`B ≤ 373.6264`). -/
theorem cells_15_G_baseLcm_i9_ok :
            cells_15_G_baseLcm_i9.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def tables_15_G_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (13 : ℚ) / 8, cells_15_G_baseLcm_i0⟩,
  ⟨(13 : ℚ) / 8, (27 : ℚ) / 16, cells_15_G_baseLcm_i1⟩,
  ⟨(27 : ℚ) / 16, (7 : ℚ) / 4, cells_15_G_baseLcm_i2⟩,
  ⟨(7 : ℚ) / 4, (29 : ℚ) / 16, cells_15_G_baseLcm_i3⟩,
  ⟨(29 : ℚ) / 16, (31 : ℚ) / 16, cells_15_G_baseLcm_i4⟩,
  ⟨(31 : ℚ) / 16, (17 : ℚ) / 8, cells_15_G_baseLcm_i5⟩,
  ⟨(17 : ℚ) / 8, (19 : ℚ) / 8, cells_15_G_baseLcm_i6⟩,
  ⟨(19 : ℚ) / 8, (45 : ℚ) / 16, cells_15_G_baseLcm_i7⟩,
  ⟨(45 : ℚ) / 16, (65 : ℚ) / 16, cells_15_G_baseLcm_i8⟩,
  ⟨(65 : ℚ) / 16, (15 : ℚ) / 2, cells_15_G_baseLcm_i9⟩
]

theorem tables_15_G_baseLcm_cover :
    checkWCover 15 (tables_15_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_15_G_baseLcm_all_ok :
    ∀ t ∈ tables_15_G_baseLcm, t.rows.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
  intro t ht
  simp only [tables_15_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_15_G_baseLcm_i0_ok
  · exact cells_15_G_baseLcm_i1_ok
  · exact cells_15_G_baseLcm_i2_ok
  · exact cells_15_G_baseLcm_i3_ok
  · exact cells_15_G_baseLcm_i4_ok
  · exact cells_15_G_baseLcm_i5_ok
  · exact cells_15_G_baseLcm_i6_ok
  · exact cells_15_G_baseLcm_i7_ok
  · exact cells_15_G_baseLcm_i8_ok
  · exact cells_15_G_baseLcm_i9_ok

    /-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_16`
    (`D = 720720`, `B_scen = 375.3073`, `B_target = 375.3093`,
    `72` primes in `[17..431]`). -/
    theorem lonelyRunnerPosInt_W_15_G_baseLcm_p_gt_16 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
(hD : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 720720 ∣ speedProd v)
        (hq : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_15_G_baseLcm_p_gt_16.toFinset, q ∣ speedProd v)
        (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ strictDmaxCells_15 }, Fin c.1.m → ℚ)
        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
        (B_prior : ℝ)
        (hprior : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            Real.log (speedProd v : ℝ) < B_prior)
        (hcell₁ : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          Real.log (speedProd v : ℝ) < B_prior →
          ∃ (c : { c : CellRow // c ∈ strictDmaxCells_15 }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₁, (B_strictDmax_15 : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
        (S₂ : WIntervalCells → ℕ)
        (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
        (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
        (hcell₂ : ∀ t ∈ tables_15_G_baseLcm, ∀ v : Fin 15 → ℕ, ∀ k₀ : Fin 15, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (B_strictDmax_15 : ℝ) →
          (∀ q ∈ primes_15_G_baseLcm_p_gt_16.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_15_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) strictDmaxCells_15 tables_15_G_baseLcm
        B_strictDmax_15 B_target_15_G_baseLcm B_scen_15_G_baseLcm 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_gt_16
        376 4 17 100 modulus_15_G_baseLcm_p_gt_16 primes_15_G_baseLcm_p_gt_16_primeCert_ok le_rfl B_scen_le_target_15_G_baseLcm
        strictDmaxCells_ok_15 tables_15_G_baseLcm_cover tables_15_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `G/baseLcm/p_ge_181`
    (`D = 720720`, `B_scen = 375.3073`, `B_target = 375.3093`,
    `62` primes in `[181..571]`). -/
    theorem lonelyRunnerPosInt_W_15_G_baseLcm_p_ge_181 {S₁ : ℕ}
        (hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
(hD : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 720720 ∣ speedProd v)
        (hq : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes_15_G_baseLcm_p_ge_181.toFinset, q ∣ speedProd v)
        (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ strictDmaxCells_15 }, Fin c.1.m → ℚ)
        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
        (B_prior : ℝ)
        (hprior : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            Real.log (speedProd v : ℝ) < B_prior)
        (hcell₁ : ∀ v : Fin 15 → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          Real.log (speedProd v : ℝ) < B_prior →
          ∃ (c : { c : CellRow // c ∈ strictDmaxCells_15 }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₁, (B_strictDmax_15 : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
        (S₂ : WIntervalCells → ℕ)
        (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
        (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
        (hcell₂ : ∀ t ∈ tables_15_G_baseLcm, ∀ v : Fin 15 → ℕ, ∀ k₀ : Fin 15, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (B_strictDmax_15 : ℝ) →
          (∀ q ∈ primes_15_G_baseLcm_p_ge_181.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target_15_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
      let _ := hgen;
      lonelyRunnerPosInt_of_w_sliced_tables (by omega) strictDmaxCells_15 tables_15_G_baseLcm
        B_strictDmax_15 B_target_15_G_baseLcm B_scen_15_G_baseLcm 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_ge_181
        376 1 69 100 modulus_15_G_baseLcm_p_ge_181 primes_15_G_baseLcm_p_ge_181_primeCert_ok le_rfl B_scen_le_target_15_G_baseLcm
        strictDmaxCells_ok_15 tables_15_G_baseLcm_cover tables_15_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_15_G_baseLcm

/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCapsLow` Audits (`n15`) -/

section OrbitAudits

theorem capAudit_15_r4_a5 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 5 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 6 = some 0 := by
  decide +kernel

def thmkOrbit_15_r4_a6_0_rows : List (List ℤ) := [[1, 1, 1, 0, 0, 0], [1, -1, 0, 1, 0, 0], [0, 1, 0, 1, 1, 0], [0, 1, 0, 0, -1, 1]]
def thmkOrbit_15_r4_a6_0 : Fin 4 → Fin 6 → ℤ := fun i j => (thmkOrbit_15_r4_a6_0_rows.getD i.1 []).getD j.1 0
theorem thmkOrbit_15_r4_a6_0_pivotInv_ok :
    RelationCaps.checkPivotInvQ thmkOrbit_15_r4_a6_0 [0, 1, 2, 3] [[(0 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ), (1 : ℚ), (-3 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (-1 : ℚ)]] = true := by
  decide +kernel

def thmkOrbit_15_r4_a6_1_rows : List (List ℤ) := [[1, 1, 1, 0, 0, 0], [1, -1, 0, 1, 0, 0], [1, -1, -1, -1, 1, 0], [1, -1, 1, 0, 1, 1]]
def thmkOrbit_15_r4_a6_1 : Fin 4 → Fin 6 → ℤ := fun i j => (thmkOrbit_15_r4_a6_1_rows.getD i.1 []).getD j.1 0
theorem thmkOrbit_15_r4_a6_1_pivotInv_ok :
    RelationCaps.checkPivotInvQ thmkOrbit_15_r4_a6_1 [0, 1, 2, 3] [[(1 : ℚ) / 2, (1 : ℚ) / 3, (1 : ℚ) / 3, (-1 : ℚ) / 6], [(1 : ℚ) / 2, (0 : ℚ), (0 : ℚ), (-1 : ℚ) / 2], [(0 : ℚ), (-1 : ℚ) / 3, (-1 : ℚ) / 3, (2 : ℚ) / 3], [(0 : ℚ), (2 : ℚ) / 3, (-1 : ℚ) / 3, (-1 : ℚ) / 3]] = true := by
  decide +kernel

theorem capAudit_15_r4_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 7 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 8 = some 225 := by
  decide +kernel

theorem capAudit_15_r4_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 9 = some 135 := by
  decide +kernel

theorem capAudit_15_r4_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 10 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 11 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 12 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 13 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a14 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 14 = some 0 := by
  decide +kernel

theorem capAudit_15_r4_a15 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 4 15 = some 0 := by
  decide +kernel

theorem capAudit_15_r5_a6 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 6 = some 179 := by
  decide +kernel

def thmkOrbit_15_r5_a6_0_rows : List (List ℤ) := [[1, 1, 1, 0, 0, 0], [1, -1, 0, 1, 0, 0], [0, 1, 0, 1, 1, 0], [0, 1, 0, 0, -1, 1], [1, 1, 0, 1, -1, -1]]
def thmkOrbit_15_r5_a6_0 : Fin 5 → Fin 6 → ℤ := fun i j => (thmkOrbit_15_r5_a6_0_rows.getD i.1 []).getD j.1 0
theorem thmkOrbit_15_r5_a6_0_pivotInv_ok :
    RelationCaps.checkPivotInvQ thmkOrbit_15_r5_a6_0 [0, 1, 2, 3, 4] [[(0 : ℚ), (-2 : ℚ), (-1 : ℚ), (-4 : ℚ), (3 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(1 : ℚ), (3 : ℚ), (1 : ℚ), (5 : ℚ), (-4 : ℚ)], [(0 : ℚ), (2 : ℚ), (1 : ℚ), (3 : ℚ), (-2 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (-2 : ℚ), (1 : ℚ)]] = true := by
  decide +kernel

def thmkOrbit_15_r5_a6_1_rows : List (List ℤ) := [[1, 1, 1, 0, 0, 0], [1, -1, 0, 1, 0, 0], [0, 1, -1, 0, 1, 0], [1, -1, -1, -1, 1, 0], [1, 1, 0, 1, -1, 1]]
def thmkOrbit_15_r5_a6_1 : Fin 5 → Fin 6 → ℤ := fun i j => (thmkOrbit_15_r5_a6_1_rows.getD i.1 []).getD j.1 0
theorem thmkOrbit_15_r5_a6_1_pivotInv_ok :
    RelationCaps.checkPivotInvQ thmkOrbit_15_r5_a6_1 [0, 1, 2, 3, 4] [[(3 : ℚ) / 11, (1 : ℚ) / 11, (-1 : ℚ) / 11, (4 : ℚ) / 11, (3 : ℚ) / 11], [(2 : ℚ) / 11, (-3 : ℚ) / 11, (3 : ℚ) / 11, (-1 : ℚ) / 11, (2 : ℚ) / 11], [(6 : ℚ) / 11, (2 : ℚ) / 11, (-2 : ℚ) / 11, (-3 : ℚ) / 11, (-5 : ℚ) / 11], [(-1 : ℚ) / 11, (7 : ℚ) / 11, (4 : ℚ) / 11, (-5 : ℚ) / 11, (-1 : ℚ) / 11], [(4 : ℚ) / 11, (5 : ℚ) / 11, (6 : ℚ) / 11, (-2 : ℚ) / 11, (-7 : ℚ) / 11]] = true := by
  decide +kernel

theorem capAudit_15_r5_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 7 = some 899 := by
  decide +kernel

def thmkOrbit_15_r5_a7_0_rows : List (List ℤ) := [[1, 1, 1, 0, 0, 0, 0], [1, -1, 0, 1, 0, 0, 0], [1, 0, -1, 0, 1, 1, 1], [1, -1, 1, -1, 0, 0, -1], [1, 1, -1, -1, 1, -1, -1]]
def thmkOrbit_15_r5_a7_0 : Fin 5 → Fin 7 → ℤ := fun i j => (thmkOrbit_15_r5_a7_0_rows.getD i.1 []).getD j.1 0
theorem thmkOrbit_15_r5_a7_0_pivotInv_ok :
    RelationCaps.checkPivotInvQ thmkOrbit_15_r5_a7_0 [0, 1, 2, 3, 4] [[(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)], [(1 : ℚ) / 3, (0 : ℚ), (-1 : ℚ) / 3, (-1 : ℚ) / 3, (1 : ℚ) / 3], [(2 : ℚ) / 3, (-1 : ℚ), (4 : ℚ) / 3, (1 : ℚ) / 3, (-4 : ℚ) / 3], [(1 : ℚ) / 3, (0 : ℚ), (2 : ℚ) / 3, (-1 : ℚ) / 3, (-2 : ℚ) / 3], [(2 : ℚ) / 3, (-2 : ℚ), (10 : ℚ) / 3, (1 : ℚ) / 3, (-7 : ℚ) / 3]] = true := by
  decide +kernel

def thmkOrbit_15_r5_a7_1_rows : List (List ℤ) := [[1, 1, 1, 0, 0, 0, 0], [1, 1, -1, 1, 1, 0, 0], [1, -1, -1, 1, 0, 1, 0], [0, 1, -1, -1, -1, 1, 0], [1, -1, -1, 0, 0, -1, 1]]
def thmkOrbit_15_r5_a7_1 : Fin 5 → Fin 7 → ℤ := fun i j => (thmkOrbit_15_r5_a7_1_rows.getD i.1 []).getD j.1 0
theorem thmkOrbit_15_r5_a7_1_pivotInv_ok :
    RelationCaps.checkPivotInvQ thmkOrbit_15_r5_a7_1 [0, 1, 2, 3, 4] [[(1 : ℚ) / 2, (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ) / 2], [(1 : ℚ) / 8, (1 : ℚ) / 4, (0 : ℚ), (1 : ℚ) / 4, (-3 : ℚ) / 8], [(3 : ℚ) / 8, (-1 : ℚ) / 4, (0 : ℚ), (-1 : ℚ) / 4, (-1 : ℚ) / 8], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)], [(-1 : ℚ) / 4, (1 : ℚ) / 2, (-1 : ℚ), (-1 : ℚ) / 2, (3 : ℚ) / 4]] = true := by
  decide +kernel

theorem capAudit_15_r5_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 8 = some 1530 := by
  decide +kernel

theorem capAudit_15_r5_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 9 = some 1785 := by
  decide +kernel

theorem capAudit_15_r5_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 10 = some 2599 := by
  decide +kernel

theorem capAudit_15_r5_a11 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 11 = some 2799 := by
  decide +kernel

theorem capAudit_15_r5_a12 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 12 = some 2799 := by
  decide +kernel

theorem capAudit_15_r5_a13 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 13 = some 2799 := by
  decide +kernel

theorem capAudit_15_r6_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 6 7 = some 7499 := by
  decide +kernel

theorem capAudit_15_r6_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 6 8 = some 13048 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 15`: `6`. -/
end OrbitAudits

end LonelyRunner.StagedCellsW16
