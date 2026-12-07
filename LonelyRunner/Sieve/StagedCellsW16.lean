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

/-! ### `n = 15` (`k = 16`) Track `P` / `baseLcm` (`D = 720720`, `B_scen = 386.2568`, `B_target = 386.2714`, `1` intervals) -/

section Track_15_P_baseLcm

def B_scen_15_P_baseLcm : ℚ := (28583 : ℚ) / 74
def B_target_15_P_baseLcm : ℚ := (1931357 : ℚ) / 5000
theorem B_scen_le_target_15_P_baseLcm : B_scen_15_P_baseLcm ≤ B_target_15_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_16` (`74` primes, `[17..419]`). -/
def primes_15_P_baseLcm_p_gt_16 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419
]
def NQ_15_P_baseLcm_p_gt_16 : ℕ := 794383376224945111104602768840435909507939722422642917974273134600587988576985747514300962973467877076988399266966316209815728869693440513605144661412614272879321
def modulus_15_P_baseLcm_p_gt_16 : ℕ := 572527986912842440475309307558678968700562316744447203842418133569335775127205167948506990034237768366927079119687963418738392110965456446965499860373299358749584231120

theorem primes_15_P_baseLcm_p_gt_16_prod_eq : (primes_15_P_baseLcm_p_gt_16.prod : ℕ) = NQ_15_P_baseLcm_p_gt_16 := by decide +kernel

theorem primes_15_P_baseLcm_p_gt_16_primeCert_ok :
    checkPrimeCert 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_gt_16 387 64 3643 320000 modulus_15_P_baseLcm_p_gt_16 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_P_baseLcm_p_gt_16 :
    (B_target_15_P_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_P_baseLcm_p_gt_16.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_gt_16 387 64 3643 320000 modulus_15_P_baseLcm_p_gt_16
    primes_15_P_baseLcm_p_gt_16_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `p_ge_181` (`64` primes, `[181..571]`). -/
def primes_15_P_baseLcm_p_ge_181 : List ℕ := [
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571
]
def NQ_15_P_baseLcm_p_ge_181 : ℕ := 8806361036528951986859866439299886898770435031038958998820710624166063697919208111466237056960865805346910005142757816182534737164678005361655958965602335463366123
def modulus_15_P_baseLcm_p_ge_181 : ℕ := 6346920526247146275969642940132214485681827935570398529630062561048965428364331670095946371692835203229624978906488413279076435769326732024252682745688915215157232168560

theorem primes_15_P_baseLcm_p_ge_181_prod_eq : (primes_15_P_baseLcm_p_ge_181.prod : ℕ) = NQ_15_P_baseLcm_p_ge_181 := by decide +kernel

theorem primes_15_P_baseLcm_p_ge_181_primeCert_ok :
    checkPrimeCert 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_ge_181 387 1 72 100 modulus_15_P_baseLcm_p_ge_181 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_P_baseLcm_p_ge_181 :
    (B_target_15_P_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_P_baseLcm_p_ge_181.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_P_baseLcm primes_15_P_baseLcm_p_ge_181 387 1 72 100 modulus_15_P_baseLcm_p_ge_181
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
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556, (10 : ℚ) / 159], (73241 : ℚ) / 190, ⟨770, 18, (91 : ℚ) / 95⟩⟩,
  ⟨4, 10, 285, (33750 : ℚ) / 43, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556, (10 : ℚ) / 159], (48311 : ℚ) / 126, ⟨766, 18, (53 : ℚ) / 63⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (9 : ℚ) / 425, (12 : ℚ) / 425, (10 : ℚ) / 159], (39849 : ℚ) / 104, ⟨766, 18, (17 : ℚ) / 52⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159, (10 : ℚ) / 159], (59485 : ℚ) / 156, ⟨762, 18, (49 : ℚ) / 78⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (9 : ℚ) / 901, (12 : ℚ) / 901, (10 : ℚ) / 563, (9 : ℚ) / 380, (10 : ℚ) / 159], (33399 : ℚ) / 88, ⟨759, 18, (3 : ℚ) / 44⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 277, (7 : ℚ) / 727, (28 : ℚ) / 2181, (31 : ℚ) / 1811, (43 : ℚ) / 1884, (10 : ℚ) / 159], (26437 : ℚ) / 70, ⟨755, 18, (12 : ℚ) / 35⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 947, (20 : ℚ) / 2841, (15 : ℚ) / 1598, (10 : ℚ) / 799, (13 : ℚ) / 779, (17 : ℚ) / 764, (10 : ℚ) / 159], (30425 : ℚ) / 81, ⟨751, 18, (19 : ℚ) / 81⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 515, (8 : ℚ) / 1545, (5 : ℚ) / 724, (5 : ℚ) / 543, (20 : ℚ) / 1629, (23 : ℚ) / 1405, (27 : ℚ) / 1237, (10 : ℚ) / 159], (12687 : ℚ) / 34, ⟨746, 18, (5 : ℚ) / 17⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417, (7 : ℚ) / 437, (43 : ℚ) / 1977, (10 : ℚ) / 159], (48053 : ℚ) / 130, ⟨739, 18, (18 : ℚ) / 65⟩⟩,
  ⟨5, 9, 1531, (13779000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (16499 : ℚ) / 43, ⟨767, 18, (17 : ℚ) / 43⟩⟩,
  ⟨5, 9, 1531, (13779000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (16499 : ℚ) / 43, ⟨767, 18, (17 : ℚ) / 43⟩⟩,
  ⟨5, 9, 3087, (27783000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556], (63499 : ℚ) / 166, ⟨765, 18, (4 : ℚ) / 83⟩⟩,
  ⟨5, 9, 3969, (35721000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (9 : ℚ) / 425, (12 : ℚ) / 425], (45087 : ℚ) / 118, ⟨764, 18, (11 : ℚ) / 59⟩⟩,
  ⟨5, 9, 3969, (35721000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159], (15590 : ℚ) / 41, ⟨760, 18, (20 : ℚ) / 41⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (9 : ℚ) / 901, (12 : ℚ) / 901, (10 : ℚ) / 563, (9 : ℚ) / 380], (13651 : ℚ) / 36, ⟨758, 18, (7 : ℚ) / 18⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 277, (7 : ℚ) / 727, (28 : ℚ) / 2181, (31 : ℚ) / 1811, (43 : ℚ) / 1884], (73957 : ℚ) / 196, ⟨754, 18, (65 : ℚ) / 98⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 947, (20 : ℚ) / 2841, (15 : ℚ) / 1598, (10 : ℚ) / 799, (13 : ℚ) / 779, (17 : ℚ) / 764], (50391 : ℚ) / 134, ⟨752, 18, (7 : ℚ) / 67⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 515, (8 : ℚ) / 1545, (5 : ℚ) / 724, (5 : ℚ) / 543, (20 : ℚ) / 1629, (23 : ℚ) / 1405, (27 : ℚ) / 1237], (45577 : ℚ) / 122, ⟨747, 18, (10 : ℚ) / 61⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417, (7 : ℚ) / 437, (43 : ℚ) / 1977], (18188 : ℚ) / 49, ⟨742, 18, (18 : ℚ) / 49⟩⟩,
  ⟨6, 8, 21875, (39375000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (56949 : ℚ) / 152, ⟨749, 18, (25 : ℚ) / 76⟩⟩,
  ⟨6, 8, 21609, (38896200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (41203 : ℚ) / 110, ⟨749, 18, (8 : ℚ) / 55⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (13 : ℚ) / 470], (11726 : ℚ) / 31, ⟨756, 18, (16 : ℚ) / 31⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (18 : ℚ) / 1153, (24 : ℚ) / 1153], (20684 : ℚ) / 55, ⟨752, 18, (8 : ℚ) / 55⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 478, (10 : ℚ) / 717, (13 : ℚ) / 699], (24328 : ℚ) / 65, ⟨748, 18, (36 : ℚ) / 65⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 677, (11 : ℚ) / 1117, (13 : ℚ) / 990, (9 : ℚ) / 514], (16355 : ℚ) / 44, ⟨743, 18, (9 : ℚ) / 22⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 938, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (31061 : ℚ) / 84, ⟨739, 18, (23 : ℚ) / 42⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (6 : ℚ) / 1543, (5 : ℚ) / 964, (5 : ℚ) / 723, (9 : ℚ) / 976, (3 : ℚ) / 244, (1 : ℚ) / 61], (15796 : ℚ) / 43, ⟨734, 18, (30 : ℚ) / 43⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417, (7 : ℚ) / 437], (70773 : ℚ) / 194, ⟨729, 18, (60 : ℚ) / 97⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253], (101267 : ℚ) / 283, ⟨715, 18, (189 : ℚ) / 283⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253], (65843 : ℚ) / 178, ⟨739, 18, (72 : ℚ) / 89⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (29 : ℚ) / 1420], (50173 : ℚ) / 138, ⟨727, 18, (10 : ℚ) / 69⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 605, (28 : ℚ) / 1815], (64265 : ℚ) / 176, ⟨730, 18, (25 : ℚ) / 88⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (10 : ℚ) / 1291, (5 : ℚ) / 484, (5 : ℚ) / 363], (63949 : ℚ) / 176, ⟨726, 18, (61 : ℚ) / 88⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541], (43741 : ℚ) / 121, ⟨722, 18, (120 : ℚ) / 121⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1273, (9 : ℚ) / 1718, (6 : ℚ) / 859, (8 : ℚ) / 859, (17 : ℚ) / 1369], (68987 : ℚ) / 192, ⟨718, 18, (59 : ℚ) / 96⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 1923, (2 : ℚ) / 703, (5 : ℚ) / 1318, (10 : ℚ) / 1977, (11 : ℚ) / 1631, (5 : ℚ) / 556, (5 : ℚ) / 417], (11383 : ℚ) / 32, ⟨711, 18, (7 : ℚ) / 16⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (15449 : ℚ) / 44, ⟨702, 18, (5 : ℚ) / 22⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (203327 : ℚ) / 576, ⟨705, 18, (287 : ℚ) / 288⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 456], (53481 : ℚ) / 152, ⟨703, 18, (53 : ℚ) / 76⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (7 : ℚ) / 808, (7 : ℚ) / 606], (71989 : ℚ) / 202, ⟨712, 18, (77 : ℚ) / 101⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (6 : ℚ) / 1039, (6 : ℚ) / 779, (8 : ℚ) / 779], (73729 : ℚ) / 208, ⟨708, 18, (97 : ℚ) / 104⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (8 : ℚ) / 1977, (3 : ℚ) / 556, (1 : ℚ) / 139, (4 : ℚ) / 417], (28893 : ℚ) / 82, ⟨704, 18, (29 : ℚ) / 41⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 1923, (6 : ℚ) / 2083, (3 : ℚ) / 781, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549], (7334 : ℚ) / 21, ⟨698, 18, (10 : ℚ) / 21⟩⟩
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
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565, (23 : ℚ) / 326], (40501 : ℚ) / 104, ⟨778, 18, (45 : ℚ) / 52⟩⟩,
  ⟨4, 10, 285, (33750 : ℚ) / 43, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565, (23 : ℚ) / 326], (141779 : ℚ) / 366, ⟨774, 18, (137 : ℚ) / 183⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (12 : ℚ) / 671, (15 : ℚ) / 629, (23 : ℚ) / 326], (50433 : ℚ) / 130, ⟨775, 18, (58 : ℚ) / 65⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (5 : ℚ) / 407, (20 : ℚ) / 1221, (14 : ℚ) / 641, (23 : ℚ) / 326], (31713 : ℚ) / 82, ⟨773, 18, (20 : ℚ) / 41⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511, (10 : ℚ) / 479, (23 : ℚ) / 326], (48967 : ℚ) / 127, ⟨771, 18, (17 : ℚ) / 127⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 788, (3 : ℚ) / 197, (4 : ℚ) / 197, (23 : ℚ) / 326], (86077 : ℚ) / 224, ⟨768, 18, (61 : ℚ) / 112⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657, (23 : ℚ) / 326], (19137 : ℚ) / 50, ⟨765, 18, (12 : ℚ) / 25⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 854, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (26 : ℚ) / 1317, (23 : ℚ) / 326], (42761 : ℚ) / 112, ⟨763, 18, (33 : ℚ) / 56⟩⟩,
  ⟨4, 10, 375, (843750 : ℚ) / 817, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536, (9 : ℚ) / 64], [(1 : ℚ) / 2729, (5 : ℚ) / 1936, (3 : ℚ) / 871, (4 : ℚ) / 871, (7 : ℚ) / 1143, (13 : ℚ) / 1592, (13 : ℚ) / 1194, (26 : ℚ) / 1791, (104 : ℚ) / 5373, (23 : ℚ) / 326], (43019 : ℚ) / 114, ⟨754, 18, (41 : ℚ) / 57⟩⟩,
  ⟨5, 9, 1531, (13779000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (28237 : ℚ) / 73, ⟨773, 18, (45 : ℚ) / 73⟩⟩,
  ⟨5, 9, 1531, (13779000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (28237 : ℚ) / 73, ⟨773, 18, (45 : ℚ) / 73⟩⟩,
  ⟨5, 9, 3087, (27783000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (17 : ℚ) / 565], (20529 : ℚ) / 53, ⟨774, 18, (36 : ℚ) / 53⟩⟩,
  ⟨5, 9, 3969, (35721000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (12 : ℚ) / 671, (15 : ℚ) / 629], (63589 : ℚ) / 164, ⟨775, 18, (39 : ℚ) / 82⟩⟩,
  ⟨5, 9, 3969, (35721000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (5 : ℚ) / 407, (20 : ℚ) / 1221, (14 : ℚ) / 641], (109003 : ℚ) / 282, ⟨773, 18, (10 : ℚ) / 141⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 795, (6 : ℚ) / 511, (8 : ℚ) / 511, (10 : ℚ) / 479], (56369 : ℚ) / 146, ⟨772, 18, (13 : ℚ) / 73⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (3 : ℚ) / 467, (4 : ℚ) / 467, (9 : ℚ) / 788, (3 : ℚ) / 197, (4 : ℚ) / 197], (43097 : ℚ) / 112, ⟨769, 18, (33 : ℚ) / 56⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (3 : ℚ) / 635, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657], (31491 : ℚ) / 82, ⟨768, 18, (3 : ℚ) / 41⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 854, (2 : ℚ) / 427, (8 : ℚ) / 1281, (11 : ℚ) / 1321, (15 : ℚ) / 1351, (11 : ℚ) / 743, (26 : ℚ) / 1317], (62827 : ℚ) / 164, ⟨766, 18, (15 : ℚ) / 82⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (1934881 : ℚ) / 27625536], [(1 : ℚ) / 2729, (5 : ℚ) / 1936, (3 : ℚ) / 871, (4 : ℚ) / 871, (7 : ℚ) / 1143, (13 : ℚ) / 1592, (13 : ℚ) / 1194, (26 : ℚ) / 1791, (104 : ℚ) / 5373], (11393 : ℚ) / 30, ⟨759, 18, (8 : ℚ) / 15⟩⟩,
  ⟨6, 8, 21875, (39375000 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (41933 : ℚ) / 111, ⟨755, 18, (61 : ℚ) / 111⟩⟩,
  ⟨6, 8, 21609, (38896200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (53631 : ℚ) / 142, ⟨755, 18, (26 : ℚ) / 71⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253, (13 : ℚ) / 470], (7246 : ℚ) / 19, ⟨762, 18, (14 : ℚ) / 19⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (18 : ℚ) / 1153, (24 : ℚ) / 1153], (26922 : ℚ) / 71, ⟨758, 18, (26 : ℚ) / 71⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (5 : ℚ) / 478, (10 : ℚ) / 717, (13 : ℚ) / 699], (53589 : ℚ) / 142, ⟨754, 18, (55 : ℚ) / 71⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (5 : ℚ) / 677, (11 : ℚ) / 1117, (13 : ℚ) / 990, (9 : ℚ) / 514], (46473 : ℚ) / 124, ⟨749, 18, (35 : ℚ) / 62⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (5 : ℚ) / 938, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (26466 : ℚ) / 71, ⟨745, 18, (37 : ℚ) / 71⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (1 : ℚ) / 255, (4 : ℚ) / 765, (5 : ℚ) / 717, (11 : ℚ) / 1183, (26 : ℚ) / 2097, (49 : ℚ) / 2964], (40833 : ℚ) / 110, ⟨742, 18, (23 : ℚ) / 55⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2729, (3 : ℚ) / 1051, (4 : ℚ) / 1051, (16 : ℚ) / 3153, (9 : ℚ) / 1330, (6 : ℚ) / 665, (8 : ℚ) / 665, (32 : ℚ) / 1995], (17262 : ℚ) / 47, ⟨734, 18, (26 : ℚ) / 47⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253], (96733 : ℚ) / 268, ⟨721, 18, (119 : ℚ) / 134⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (11 : ℚ) / 1253], (24992 : ℚ) / 67, ⟨746, 18, (2 : ℚ) / 67⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913, (29 : ℚ) / 1420], (38135 : ℚ) / 104, ⟨733, 18, (19 : ℚ) / 52⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 605, (28 : ℚ) / 1815], (71441 : ℚ) / 194, ⟨736, 18, (49 : ℚ) / 97⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (10 : ℚ) / 1291, (5 : ℚ) / 484, (5 : ℚ) / 363], (57895 : ℚ) / 158, ⟨732, 18, (67 : ℚ) / 79⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541], (10570 : ℚ) / 29, ⟨728, 18, (28 : ℚ) / 29⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1258, (3 : ℚ) / 566, (2 : ℚ) / 283, (8 : ℚ) / 849, (12 : ℚ) / 955], (25054 : ℚ) / 69, ⟨726, 18, (14 : ℚ) / 69⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2729, (5 : ℚ) / 1751, (5 : ℚ) / 1313, (11 : ℚ) / 2166, (22 : ℚ) / 3249, (25 : ℚ) / 2769, (29 : ℚ) / 2409], (70201 : ℚ) / 196, ⟨716, 18, (33 : ℚ) / 98⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913], (23733 : ℚ) / 67, ⟨708, 18, (30 : ℚ) / 67⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (6 : ℚ) / 913], (16381 : ℚ) / 46, ⟨712, 18, (5 : ℚ) / 23⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1088, (1 : ℚ) / 272, (1 : ℚ) / 204, (7 : ℚ) / 456], (43305 : ℚ) / 122, ⟨709, 18, (56 : ℚ) / 61⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (3 : ℚ) / 1081, (4 : ℚ) / 1081, (7 : ℚ) / 808, (7 : ℚ) / 606], (69735 : ℚ) / 194, ⟨718, 18, (89 : ℚ) / 97⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (5 : ℚ) / 1701, (6 : ℚ) / 1039, (6 : ℚ) / 779, (8 : ℚ) / 779], (26809 : ℚ) / 75, ⟨714, 18, (68 : ℚ) / 75⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(289 : ℚ) / 788544, (62001 : ℚ) / 38440000, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (2 : ℚ) / 1605, (6 : ℚ) / 1457, (8 : ℚ) / 1457, (17 : ℚ) / 2322, (34 : ℚ) / 3483], (39167 : ℚ) / 110, ⟨712, 18, (7 : ℚ) / 55⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(289 : ℚ) / 788544, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2729, (4 : ℚ) / 1381, (6 : ℚ) / 1553, (8 : ℚ) / 1553, (32 : ℚ) / 4659, (128 : ℚ) / 13977], (41495 : ℚ) / 118, ⟨703, 18, (18 : ℚ) / 59⟩⟩
]

theorem prevCells_15_P_baseLcm_i0_s2_ok_p1 :
    (prevCells_15_P_baseLcm_i0_s2.take 29).all (checkCellRow 15 ((40501 : ℚ) / 104)) = true := by
  decide +kernel

theorem prevCells_15_P_baseLcm_i0_s2_ok_p2 :
    (prevCells_15_P_baseLcm_i0_s2.drop 29).all (checkCellRow 15 ((40501 : ℚ) / 104)) = true := by
  decide +kernel

theorem prevCells_15_P_baseLcm_i0_s2_ok :
    prevCells_15_P_baseLcm_i0_s2.all (checkCellRow 15 ((40501 : ℚ) / 104)) = true :=
  StagedCells.list_all_of_split 29 prevCells_15_P_baseLcm_i0_s2 (checkCellRow 15 ((40501 : ℚ) / 104)) prevCells_15_P_baseLcm_i0_s2_ok_p1 prevCells_15_P_baseLcm_i0_s2_ok_p2

def lam_15_P_baseLcm_i0_s2 : List (ℕ × ℚ) := [(4, (13218146711344746043688817 : ℚ)), (5, (7109105532648832529397504 : ℚ)), (6, (2320854486841438059697231 : ℚ)), (7, (577744627575421814860800 : ℚ)), (8, (71351355755189791612402 : ℚ))]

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

def B_prior_15_P_baseLcm_i0_s2 : ℚ := (40501 : ℚ) / 104

def pdW_15_P_baseLcm_i0_s2 : List PddWitness := [
  ⟨1, 12, 188, (2 : ℚ), ⟨771, 18, (48 : ℚ) / 83⟩, 390, 1, 56, 100⟩,
  ⟨2, 10, 290, (5 : ℚ), ⟨747, 18, (8 : ℚ) / 9⟩, 390, 1, 56, 100⟩,
  ⟨10, 3, 134, (261023 : ℚ), ⟨765, 18, (4 : ℚ) / 79⟩, 390, 1, 56, 100⟩,
  ⟨10, 4, 134, (695528 : ℚ), ⟨760, 18, (73 : ℚ) / 164⟩, 390, 1, 56, 100⟩,
  ⟨10, 5, 134, (1284288 : ℚ), ⟨755, 18, (47 : ℚ) / 56⟩, 390, 1, 56, 100⟩,
  ⟨11, 3, 79, (529265 : ℚ), ⟨765, 18, (5 : ℚ) / 99⟩, 390, 1, 56, 100⟩,
  ⟨11, 4, 79, (1410325 : ℚ), ⟨760, 18, (77 : ℚ) / 173⟩, 390, 1, 56, 100⟩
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
(`D = 720720`, `B_scen = 386.2568`, `B_target = 386.2714`,
`74` primes in `[17..419]`). -/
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
    387 64 3643 320000 modulus_15_P_baseLcm_p_gt_16 primes_15_P_baseLcm_p_gt_16_primeCert_ok le_rfl B_scen_le_target_15_P_baseLcm
    strictDmaxCells_ok_15 tables_15_P_baseLcm_cover tables_15_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `P/baseLcm/p_ge_181`
(`D = 720720`, `B_scen = 386.2568`, `B_target = 386.2714`,
`64` primes in `[181..571]`). -/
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
    387 1 72 100 modulus_15_P_baseLcm_p_ge_181 primes_15_P_baseLcm_p_ge_181_primeCert_ok le_rfl B_scen_le_target_15_P_baseLcm
    strictDmaxCells_ok_15 tables_15_P_baseLcm_cover tables_15_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_15_P_baseLcm

/-! ### `n = 15` (`k = 16`) Track `G` / `baseLcm` (`D = 720720`, `B_scen = 375.3073`, `B_target = 375.3193`, `11` intervals) -/

section Track_15_G_baseLcm

def B_scen_15_G_baseLcm : ℚ := (72059 : ℚ) / 192
def B_target_15_G_baseLcm : ℚ := (3753193 : ℚ) / 10000
theorem B_scen_le_target_15_G_baseLcm : B_scen_15_G_baseLcm ≤ B_target_15_G_baseLcm := by decide +kernel

/-- `G/baseLcm` prime list `p_gt_16` (`72` primes, `[17..401]`). -/
def primes_15_G_baseLcm_p_gt_16 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401
]
def NQ_15_G_baseLcm_p_gt_16 : ℕ := 14001955799755418057756323293175150861023132525450111641575730549387560770700044704461970772835597355851725143334415809233082391198415668043673942943822068919
def modulus_15_G_baseLcm_p_gt_16 : ℕ := 10091489583999724902586137323857194728556592073742404462316460521554602798658936219399831575398071726309455345303980162030467140984522140272436684158471441511301680

theorem primes_15_G_baseLcm_p_gt_16_prod_eq : (primes_15_G_baseLcm_p_gt_16.prod : ℕ) = NQ_15_G_baseLcm_p_gt_16 := by decide +kernel

theorem primes_15_G_baseLcm_p_gt_16_primeCert_ok :
    checkPrimeCert 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_gt_16 376 32 212 10000 modulus_15_G_baseLcm_p_gt_16 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_G_baseLcm_p_gt_16 :
    (B_target_15_G_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_G_baseLcm_p_gt_16.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_gt_16 376 32 212 10000 modulus_15_G_baseLcm_p_gt_16
    primes_15_G_baseLcm_p_gt_16_primeCert_ok).2.2.2

/-- `G/baseLcm` prime list `p_ge_181` (`62` primes, `[181..563]`). -/
def primes_15_G_baseLcm_p_ge_181 : List ℕ := [
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563
]
def NQ_15_G_baseLcm_p_ge_181 : ℕ := 27104918871800011655498682480709041575290890495319957890977536478001051705050517580744283783455368607927109671444842293089651667640337475220471466411415041177
def modulus_15_G_baseLcm_p_ge_181 : ℕ := 19535057129283704400351010437496620444143650597787000051185330090424917984864009030794020208411953263105226482403726737475573749901744025140898195272035048477087440

theorem primes_15_G_baseLcm_p_ge_181_prod_eq : (primes_15_G_baseLcm_p_ge_181.prod : ℕ) = NQ_15_G_baseLcm_p_ge_181 := by decide +kernel

theorem primes_15_G_baseLcm_p_ge_181_primeCert_ok :
    checkPrimeCert 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_ge_181 376 1 68 100 modulus_15_G_baseLcm_p_ge_181 = true := by
  decide +kernel

theorem log_mul_prod_gt_15_G_baseLcm_p_ge_181 :
    (B_target_15_G_baseLcm : ℝ) < Real.log ((720720 * ∏ q ∈ primes_15_G_baseLcm_p_ge_181.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 720720 B_target_15_G_baseLcm primes_15_G_baseLcm_p_ge_181 376 1 68 100 modulus_15_G_baseLcm_p_ge_181
    primes_15_G_baseLcm_p_ge_181_primeCert_ok).2.2.2

def cells_15_G_baseLcm_i0 : List CellRow := [
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (2128681 : ℚ) / 22202944, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (4 : ℚ) / 101, (16 : ℚ) / 303], (19889 : ℚ) / 53, ⟨750, 18, (28 : ℚ) / 53⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (2128681 : ℚ) / 22202944, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (4 : ℚ) / 101, (16 : ℚ) / 303], (19889 : ℚ) / 53, ⟨750, 18, (28 : ℚ) / 53⟩⟩,
  ⟨4, 10, 135, (303750 : ℚ) / 817, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363, (5 : ℚ) / 192, (5 : ℚ) / 144, (5 : ℚ) / 108], (7013 : ℚ) / 19, ⟨738, 18, (4 : ℚ) / 19⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493], (38717 : ℚ) / 108, ⟨716, 18, (53 : ℚ) / 54⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493], (29277 : ℚ) / 79, ⟨741, 18, (15 : ℚ) / 79⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (43 : ℚ) / 902], (48599 : ℚ) / 132, ⟨736, 18, (23 : ℚ) / 66⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363, (7 : ℚ) / 262, (14 : ℚ) / 393], (16516 : ℚ) / 45, ⟨734, 18, (2 : ℚ) / 45⟩⟩,
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (20 : ℚ) / 1121, (27 : ℚ) / 1135, (19 : ℚ) / 599], (58385 : ℚ) / 158, ⟨739, 18, (4 : ℚ) / 79⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (7 : ℚ) / 557, (3 : ℚ) / 179, (4 : ℚ) / 179, (16 : ℚ) / 537], (22939 : ℚ) / 62, ⟨739, 18, (30 : ℚ) / 31⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (7 : ℚ) / 773, (28 : ℚ) / 2319, (26 : ℚ) / 1615, (29 : ℚ) / 1351, (33 : ℚ) / 1153], (52241 : ℚ) / 142, ⟨735, 18, (56 : ℚ) / 71⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (5 : ℚ) / 759, (6 : ℚ) / 683, (8 : ℚ) / 683, (32 : ℚ) / 2049, (43 : ℚ) / 2065, (58 : ℚ) / 2089], (34773 : ℚ) / 95, ⟨732, 18, (6 : ℚ) / 95⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 209, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529, (10 : ℚ) / 493, (15 : ℚ) / 548], (20660 : ℚ) / 57, ⟨724, 18, (52 : ℚ) / 57⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904, (2128681 : ℚ) / 22202944], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493, (15 : ℚ) / 548], (5751 : ℚ) / 16, ⟨718, 18, (7 : ℚ) / 8⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681], (54613 : ℚ) / 152, ⟨718, 18, (45 : ℚ) / 76⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681], (7269 : ℚ) / 20, ⟨726, 18, (9 : ℚ) / 10⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363, (5 : ℚ) / 143], (60829 : ℚ) / 164, ⟨741, 18, (67 : ℚ) / 82⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 203, (16 : ℚ) / 609], (27652 : ℚ) / 75, ⟨737, 18, (29 : ℚ) / 75⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (1 : ℚ) / 76, (1 : ℚ) / 57, (4 : ℚ) / 171], (12471 : ℚ) / 34, ⟨733, 18, (10 : ℚ) / 17⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (6 : ℚ) / 649, (8 : ℚ) / 649, (6 : ℚ) / 365, (8 : ℚ) / 365], (18565 : ℚ) / 51, ⟨728, 18, (2 : ℚ) / 51⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1056, (7 : ℚ) / 792, (7 : ℚ) / 594, (14 : ℚ) / 891, (26 : ℚ) / 1241], (67971 : ℚ) / 188, ⟨723, 18, (9 : ℚ) / 94⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 209, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529, (10 : ℚ) / 493], (25059 : ℚ) / 70, ⟨715, 18, (34 : ℚ) / 35⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136, (480249 : ℚ) / 7011904], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681, (10 : ℚ) / 493], (28383 : ℚ) / 80, ⟨709, 18, (23 : ℚ) / 40⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363], (11624 : ℚ) / 33, ⟨704, 18, (16 : ℚ) / 33⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (4 : ℚ) / 363], (66305 : ℚ) / 182, ⟨728, 18, (57 : ℚ) / 91⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247, (10 : ℚ) / 389], (44387 : ℚ) / 124, ⟨715, 18, (57 : ℚ) / 62⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (20 : ℚ) / 1381, (9 : ℚ) / 466], (26240 : ℚ) / 73, ⟨718, 18, (66 : ℚ) / 73⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (7 : ℚ) / 726, (9 : ℚ) / 700, (3 : ℚ) / 175], (41467 : ℚ) / 116, ⟨714, 18, (55 : ℚ) / 58⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (5 : ℚ) / 743, (7 : ℚ) / 780, (7 : ℚ) / 585, (28 : ℚ) / 1755], (62507 : ℚ) / 176, ⟨710, 18, (27 : ℚ) / 88⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 209, (4 : ℚ) / 627, (9 : ℚ) / 1058, (6 : ℚ) / 529, (8 : ℚ) / 529], (16540 : ℚ) / 47, ⟨703, 18, (39 : ℚ) / 47⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904, (1703025 : ℚ) / 35331136], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (5 : ℚ) / 454, (10 : ℚ) / 681], (21543 : ℚ) / 62, ⟨694, 18, (29 : ℚ) / 31⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247], (26042 : ℚ) / 75, ⟨694, 18, (34 : ℚ) / 75⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (2 : ℚ) / 247], (65633 : ℚ) / 188, ⟨698, 18, (21 : ℚ) / 94⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (3 : ℚ) / 514, (3 : ℚ) / 157], (33397 : ℚ) / 96, ⟨695, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (6 : ℚ) / 1507, (11 : ℚ) / 1029, (7 : ℚ) / 491], (6341 : ℚ) / 18, ⟨704, 18, (5 : ℚ) / 9⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (8 : ℚ) / 1137, (7 : ℚ) / 746, (12 : ℚ) / 959], (28697 : ℚ) / 82, ⟨699, 18, (38 : ℚ) / 41⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1031, (5 : ℚ) / 773, (16 : ℚ) / 1855, (21 : ℚ) / 1826], (52731 : ℚ) / 152, ⟨693, 18, (63 : ℚ) / 76⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (758641 : ℚ) / 88661056, (1006009 : ℚ) / 69889600, (1247689 : ℚ) / 55472704, (1481089 : ℚ) / 44195904], [(1 : ℚ) / 1923, (3 : ℚ) / 889, (4 : ℚ) / 889, (16 : ℚ) / 2667, (2 : ℚ) / 247, (4 : ℚ) / 363], (64479 : ℚ) / 188, ⟨685, 18, (89 : ℚ) / 94⟩⟩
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
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (3 : ℚ) / 169, (4 : ℚ) / 169, (16 : ℚ) / 507], (85785 : ℚ) / 232, ⟨739, 18, (61 : ℚ) / 116⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (17 : ℚ) / 1359, (22 : ℚ) / 1319, (88 : ℚ) / 3957, (127 : ℚ) / 4283], (21843 : ℚ) / 59, ⟨740, 18, (26 : ℚ) / 59⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 111, (4 : ℚ) / 333, (7 : ℚ) / 437, (11 : ℚ) / 515, (9 : ℚ) / 316], (9940 : ℚ) / 27, ⟨736, 18, (8 : ℚ) / 27⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1068, (5 : ℚ) / 572, (5 : ℚ) / 429, (20 : ℚ) / 1287, (23 : ℚ) / 1110, (41 : ℚ) / 1484], (35893 : ℚ) / 98, ⟨732, 18, (25 : ℚ) / 49⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1053, (10 : ℚ) / 1579, (19 : ℚ) / 2250, (27 : ℚ) / 2398, (18 : ℚ) / 1199, (24 : ℚ) / 1199, (3 : ℚ) / 109], (74735 : ℚ) / 206, ⟨725, 18, (60 : ℚ) / 103⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503, (3 : ℚ) / 109], (56123 : ℚ) / 156, ⟨719, 18, (41 : ℚ) / 78⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (29120 : ℚ) / 81, ⟨719, 18, (1 : ℚ) / 81⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (18183 : ℚ) / 50, ⟨727, 18, (8 : ℚ) / 25⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (8 : ℚ) / 231], (46775 : ℚ) / 126, ⟨742, 18, (29 : ℚ) / 63⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (13 : ℚ) / 667, (25 : ℚ) / 962], (58299 : ℚ) / 158, ⟨737, 18, (76 : ℚ) / 79⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (5 : ℚ) / 384, (5 : ℚ) / 288, (5 : ℚ) / 216], (50663 : ℚ) / 138, ⟨734, 18, (17 : ℚ) / 69⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (5 : ℚ) / 546, (10 : ℚ) / 819, (19 : ℚ) / 1167, (31 : ℚ) / 1428], (61943 : ℚ) / 170, ⟨728, 18, (63 : ℚ) / 85⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 457, (4 : ℚ) / 457, (16 : ℚ) / 1371, (19 : ℚ) / 1221, (21 : ℚ) / 1012], (69487 : ℚ) / 192, ⟨723, 18, (79 : ℚ) / 96⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1053, (10 : ℚ) / 1579, (19 : ℚ) / 2250, (27 : ℚ) / 2398, (18 : ℚ) / 1199, (24 : ℚ) / 1199], (20785 : ℚ) / 58, ⟨716, 18, (21 : ℚ) / 29⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (4617 : ℚ) / 13, ⟨710, 18, (4 : ℚ) / 13⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (43709 : ℚ) / 124, ⟨704, 18, (61 : ℚ) / 62⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (104265 : ℚ) / 286, ⟨729, 18, (18 : ℚ) / 143⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (12 : ℚ) / 469], (57299 : ℚ) / 160, ⟨716, 18, (19 : ℚ) / 80⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (3 : ℚ) / 208, (1 : ℚ) / 52], (59695 : ℚ) / 166, ⟨719, 18, (18 : ℚ) / 83⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (6 : ℚ) / 625, (8 : ℚ) / 625, (12 : ℚ) / 703], (75819 : ℚ) / 212, ⟨715, 18, (29 : ℚ) / 106⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1045, (18 : ℚ) / 2015, (23 : ℚ) / 1931, (61 : ℚ) / 3841], (8527 : ℚ) / 24, ⟨710, 18, (7 : ℚ) / 12⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 210, (2 : ℚ) / 315, (8 : ℚ) / 945, (7 : ℚ) / 620, (7 : ℚ) / 465], (49997 : ℚ) / 142, ⟨704, 18, (13 : ℚ) / 71⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (27467 : ℚ) / 79, ⟨695, 18, (29 : ℚ) / 79⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (26746 : ℚ) / 77, ⟨694, 18, (54 : ℚ) / 77⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (84515 : ℚ) / 242, ⟨698, 18, (57 : ℚ) / 121⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (11 : ℚ) / 582], (28541 : ℚ) / 82, ⟨696, 18, (5 : ℚ) / 41⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 760, (5 : ℚ) / 472, (5 : ℚ) / 354], (35953 : ℚ) / 102, ⟨704, 18, (49 : ℚ) / 51⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242], (42721 : ℚ) / 122, ⟨700, 18, (21 : ℚ) / 61⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (10 : ℚ) / 2079, (13 : ℚ) / 2027, (17 : ℚ) / 1988, (17 : ℚ) / 1491], (43049 : ℚ) / 124, ⟨694, 18, (21 : ℚ) / 62⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 1923, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (1 : ℚ) / 124, (7 : ℚ) / 646], (28488 : ℚ) / 83, ⟨686, 18, (38 : ℚ) / 83⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 27/16]` (`B ≤ 375.3073`). -/
theorem cells_15_G_baseLcm_i1_ok :
            cells_15_G_baseLcm_i1.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def prevCells_15_G_baseLcm_i1_s4 : List CellRow := [
  ⟨4, 10, 225, (20250000 : ℚ) / 33283, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (531441 : ℚ) / 5569600, (9 : ℚ) / 64], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (5 : ℚ) / 126, (10 : ℚ) / 189], (48193 : ℚ) / 128, ⟨753, 18, (1 : ℚ) / 64⟩⟩,
  ⟨4, 10, 225, (20250000 : ℚ) / 33283, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (531441 : ℚ) / 5569600, (9 : ℚ) / 64], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (5 : ℚ) / 126, (10 : ℚ) / 189], (48193 : ℚ) / 128, ⟨753, 18, (1 : ℚ) / 64⟩⟩,
  ⟨4, 10, 135, (12150000 : ℚ) / 33283, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600, (9 : ℚ) / 64], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (7 : ℚ) / 268, (7 : ℚ) / 201, (28 : ℚ) / 603], (34813 : ℚ) / 94, ⟨740, 18, (33 : ℚ) / 47⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (20883 : ℚ) / 58, ⟨720, 18, (3 : ℚ) / 29⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (28656 : ℚ) / 77, ⟨744, 18, (24 : ℚ) / 77⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (11 : ℚ) / 232], (229907 : ℚ) / 622, ⟨739, 18, (78 : ℚ) / 311⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (11 : ℚ) / 413, (13 : ℚ) / 366], (42011 : ℚ) / 114, ⟨737, 18, (2 : ℚ) / 57⟩⟩,
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (3 : ℚ) / 169, (4 : ℚ) / 169, (16 : ℚ) / 507], (30419 : ℚ) / 82, ⟨741, 18, (38 : ℚ) / 41⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (17 : ℚ) / 1359, (22 : ℚ) / 1319, (88 : ℚ) / 3957, (127 : ℚ) / 4283], (46799 : ℚ) / 126, ⟨742, 18, (53 : ℚ) / 63⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 111, (4 : ℚ) / 333, (7 : ℚ) / 437, (11 : ℚ) / 515, (9 : ℚ) / 316], (24377 : ℚ) / 66, ⟨738, 18, (23 : ℚ) / 33⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (7 : ℚ) / 1068, (5 : ℚ) / 572, (5 : ℚ) / 429, (20 : ℚ) / 1287, (23 : ℚ) / 1110, (41 : ℚ) / 1484], (33071 : ℚ) / 90, ⟨734, 18, (41 : ℚ) / 45⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (5 : ℚ) / 1053, (10 : ℚ) / 1579, (19 : ℚ) / 2250, (27 : ℚ) / 2398, (18 : ℚ) / 1199, (24 : ℚ) / 1199, (3 : ℚ) / 109], (43679 : ℚ) / 120, ⟨727, 18, (59 : ℚ) / 60⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(82369 : ℚ) / 198471744, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896, (531441 : ℚ) / 5569600], [(1 : ℚ) / 2410, (3 : ℚ) / 886, (2 : ℚ) / 443, (8 : ℚ) / 1329, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503, (3 : ℚ) / 109], (29625 : ℚ) / 82, ⟨722, 18, (23 : ℚ) / 41⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (33185 : ℚ) / 92, ⟨721, 18, (19 : ℚ) / 46⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (15689 : ℚ) / 43, ⟨729, 18, (31 : ℚ) / 43⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646, (8 : ℚ) / 231], (26815 : ℚ) / 72, ⟨744, 18, (31 : ℚ) / 36⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (13 : ℚ) / 667, (25 : ℚ) / 962], (59229 : ℚ) / 160, ⟨740, 18, (29 : ℚ) / 80⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (5 : ℚ) / 384, (5 : ℚ) / 288, (5 : ℚ) / 216], (89871 : ℚ) / 244, ⟨736, 18, (79 : ℚ) / 122⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (5 : ℚ) / 546, (10 : ℚ) / 819, (19 : ℚ) / 1167, (31 : ℚ) / 1428], (87737 : ℚ) / 240, ⟨731, 18, (17 : ℚ) / 120⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 457, (4 : ℚ) / 457, (16 : ℚ) / 1371, (19 : ℚ) / 1221, (21 : ℚ) / 1012], (48657 : ℚ) / 134, ⟨726, 18, (15 : ℚ) / 67⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (5 : ℚ) / 1053, (10 : ℚ) / 1579, (19 : ℚ) / 2250, (27 : ℚ) / 2398, (18 : ℚ) / 1199, (24 : ℚ) / 1199], (5753 : ℚ) / 16, ⟨719, 18, (1 : ℚ) / 8⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(82369 : ℚ) / 198471744, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536, (29929 : ℚ) / 440896], [(1 : ℚ) / 2410, (3 : ℚ) / 886, (2 : ℚ) / 443, (8 : ℚ) / 1329, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610, (10 : ℚ) / 503], (23897 : ℚ) / 67, ⟨713, 18, (23 : ℚ) / 67⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (4598 : ℚ) / 13, ⟨707, 18, (5 : ℚ) / 13⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (7 : ℚ) / 646], (13899 : ℚ) / 38, ⟨731, 18, (10 : ℚ) / 19⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124, (12 : ℚ) / 469], (16888 : ℚ) / 47, ⟨718, 18, (30 : ℚ) / 47⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (3 : ℚ) / 208, (1 : ℚ) / 52], (24535 : ℚ) / 68, ⟨721, 18, (21 : ℚ) / 34⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (6 : ℚ) / 625, (8 : ℚ) / 625, (12 : ℚ) / 703], (15430 : ℚ) / 43, ⟨717, 18, (29 : ℚ) / 43⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (7 : ℚ) / 1045, (18 : ℚ) / 2015, (23 : ℚ) / 1931, (61 : ℚ) / 3841], (44205 : ℚ) / 124, ⟨712, 18, (61 : ℚ) / 62⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (1 : ℚ) / 210, (2 : ℚ) / 315, (8 : ℚ) / 945, (7 : ℚ) / 620, (7 : ℚ) / 465], (56880 : ℚ) / 161, ⟨706, 18, (94 : ℚ) / 161⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(82369 : ℚ) / 198471744, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896, (26569 : ℚ) / 553536], [(1 : ℚ) / 2410, (3 : ℚ) / 886, (2 : ℚ) / 443, (8 : ℚ) / 1329, (1 : ℚ) / 124, (7 : ℚ) / 646, (9 : ℚ) / 610], (53777 : ℚ) / 154, ⟨698, 18, (31 : ℚ) / 77⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (17079 : ℚ) / 49, ⟨697, 18, (5 : ℚ) / 49⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (1 : ℚ) / 124], (13667 : ℚ) / 39, ⟨700, 18, (34 : ℚ) / 39⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (1 : ℚ) / 172, (11 : ℚ) / 582], (30735 : ℚ) / 88, ⟨698, 18, (23 : ℚ) / 44⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (3 : ℚ) / 760, (5 : ℚ) / 472, (5 : ℚ) / 354], (16623 : ℚ) / 47, ⟨707, 18, (17 : ℚ) / 47⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (3 : ℚ) / 1196, (7 : ℚ) / 1004, (7 : ℚ) / 753, (3 : ℚ) / 242], (33029 : ℚ) / 94, ⟨702, 18, (35 : ℚ) / 47⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (74529 : ℚ) / 36096064, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 1819, (10 : ℚ) / 2079, (13 : ℚ) / 2027, (17 : ℚ) / 1988, (17 : ℚ) / 1491], (66887 : ℚ) / 192, ⟨696, 18, (71 : ℚ) / 96⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(82369 : ℚ) / 198471744, (516961 : ℚ) / 113039424, (189225 : ℚ) / 22202944, (251001 : ℚ) / 17505856, (77841 : ℚ) / 3474496, (1476225 : ℚ) / 44408896], [(1 : ℚ) / 2410, (3 : ℚ) / 886, (2 : ℚ) / 443, (8 : ℚ) / 1329, (1 : ℚ) / 124, (7 : ℚ) / 646], (50333 : ℚ) / 146, ⟨689, 18, (36 : ℚ) / 73⟩⟩
]

theorem prevCells_15_G_baseLcm_i1_s4_ok :
    prevCells_15_G_baseLcm_i1_s4.all (checkCellRow 15 ((48193 : ℚ) / 128)) = true := by
  decide +kernel

def lam_15_G_baseLcm_i1_s4 : List (ℕ × ℚ) := [(4, (2109830411785898221056000 : ℚ)), (5, (890287676453951287167082 : ℚ)), (6, (704851383900998759313778 : ℚ)), (7, (219693937839272340565334 : ℚ)), (8, (33024146901493472105472 : ℚ))]

theorem lam_15_G_baseLcm_i1_s4_ok_p1 :
    (prevCells_15_G_baseLcm_i1_s4.take 18).all (checkCellLambdaRow lam_15_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_15_G_baseLcm_i1_s4_ok_p2 :
    (prevCells_15_G_baseLcm_i1_s4.drop 18).all (checkCellLambdaRow lam_15_G_baseLcm_i1_s4) = true := by
  decide +kernel

theorem lam_15_G_baseLcm_i1_s4_ok :
    prevCells_15_G_baseLcm_i1_s4.all (checkCellLambdaRow lam_15_G_baseLcm_i1_s4) = true :=
  StagedCells.list_all_of_split 18 prevCells_15_G_baseLcm_i1_s4 (checkCellLambdaRow lam_15_G_baseLcm_i1_s4) lam_15_G_baseLcm_i1_s4_ok_p1 lam_15_G_baseLcm_i1_s4_ok_p2

def dmaxW_15_G_baseLcm_i1_s4 : List GcdShiftGen.DmaxWitness := [
  ⟨1, 13, 188, 2, (6241 : ℚ) / 11999296, (1 : ℚ), ⟨736, 18, (24 : ℚ) / 25⟩⟩,
  ⟨1, 14, 188, 1, (6241 : ℚ) / 11999296, (1 : ℚ), ⟨709, 18, (35 : ℚ) / 43⟩⟩
]

theorem dmaxW_15_G_baseLcm_i1_s4_ok :
    dmaxW_15_G_baseLcm_i1_s4.all (checkDmaxWitnessCellRowQ 128 15 (GcdShiftGen.dmaxTable 15) sharpM_15 B_target_15_G_baseLcm lam_15_G_baseLcm_i1_s4) = true := by
  decide +kernel

def B_prior_15_G_baseLcm_i1_s4 : ℚ := (48193 : ℚ) / 128

def pdW_15_G_baseLcm_i1_s4 : List PddWitness := [
  ⟨1, 12, 188, (2 : ℚ), ⟨744, 18, (3 : ℚ) / 56⟩, 377, 1, 49, 100⟩
]

theorem pdW_15_G_baseLcm_i1_s4_ok :
    pdW_15_G_baseLcm_i1_s4.all (checkPddWitnessRowQ 128 15 B_prior_15_G_baseLcm_i1_s4 sharpM_15 lam_15_G_baseLcm_i1_s4 NQ_15_G_baseLcm_p_gt_16 facsBase_15) = true := by
  decide +kernel

def cells_15_G_baseLcm_i2 : List CellRow := [
  ⟨4, 10, 225, (3375000 : ℚ) / 5779, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (2122849 : ℚ) / 22353984, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (7 : ℚ) / 176, (7 : ℚ) / 132], (53281 : ℚ) / 142, ⟨750, 18, (31 : ℚ) / 71⟩⟩,
  ⟨4, 10, 225, (3375000 : ℚ) / 5779, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (2122849 : ℚ) / 22353984, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (7 : ℚ) / 176, (7 : ℚ) / 132], (53281 : ℚ) / 142, ⟨750, 18, (31 : ℚ) / 71⟩⟩,
  ⟨4, 10, 135, (2025000 : ℚ) / 5779, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (4 : ℚ) / 153, (16 : ℚ) / 459, (33 : ℚ) / 710], (19559 : ℚ) / 53, ⟨738, 18, (4 : ℚ) / 53⟩⟩,
  ⟨5, 9, 179, (1611000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455], (38069 : ℚ) / 106, ⟨718, 18, (15 : ℚ) / 53⟩⟩,
  ⟨5, 9, 899, (8091000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455], (21161 : ℚ) / 57, ⟨742, 18, (28 : ℚ) / 57⟩⟩,
  ⟨5, 9, 1530, (13770000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (19 : ℚ) / 403], (30235 : ℚ) / 82, ⟨737, 18, (18 : ℚ) / 41⟩⟩,
  ⟨5, 9, 1785, (16065000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (11 : ℚ) / 415, (17 : ℚ) / 481], (12131 : ℚ) / 33, ⟨735, 18, (7 : ℚ) / 33⟩⟩,
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (11 : ℚ) / 622, (5 : ℚ) / 212, (5 : ℚ) / 159], (28867 : ℚ) / 78, ⟨740, 18, (7 : ℚ) / 39⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (7 : ℚ) / 562, (14 : ℚ) / 843, (19 : ℚ) / 858, (38 : ℚ) / 1287], (32607 : ℚ) / 88, ⟨741, 18, (3 : ℚ) / 44⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (2 : ℚ) / 223, (5 : ℚ) / 418, (10 : ℚ) / 627, (40 : ℚ) / 1881, (15 : ℚ) / 529], (54529 : ℚ) / 148, ⟨736, 18, (65 : ℚ) / 74⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 460, (1 : ℚ) / 115, (4 : ℚ) / 345, (16 : ℚ) / 1035, (33 : ℚ) / 1601, (13 : ℚ) / 473], (16492 : ℚ) / 45, ⟨732, 18, (44 : ℚ) / 45⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 423, (8 : ℚ) / 1269, (28 : ℚ) / 3331, (112 : ℚ) / 9993, (121 : ℚ) / 8097, (133 : ℚ) / 6675, (15 : ℚ) / 548], (19967 : ℚ) / 55, ⟨726, 18, (4 : ℚ) / 55⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400, (2122849 : ℚ) / 22353984], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455, (15 : ℚ) / 548], (29167 : ℚ) / 81, ⟨720, 18, (14 : ℚ) / 81⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613], (32738 : ℚ) / 91, ⟨719, 18, (47 : ℚ) / 91⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613], (20743 : ℚ) / 57, ⟨727, 18, (47 : ℚ) / 57⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103, (45 : ℚ) / 1306], (45321 : ℚ) / 122, ⟨742, 18, (59 : ℚ) / 61⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (11 : ℚ) / 566, (17 : ℚ) / 656], (59083 : ℚ) / 160, ⟨738, 18, (43 : ℚ) / 80⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (11 : ℚ) / 848, (5 : ℚ) / 289, (20 : ℚ) / 867], (161651 : ℚ) / 440, ⟨734, 18, (171 : ℚ) / 220⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 329, (4 : ℚ) / 329, (3 : ℚ) / 185, (4 : ℚ) / 185], (56881 : ℚ) / 156, ⟨729, 18, (19 : ℚ) / 78⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (10 : ℚ) / 1531, (5 : ℚ) / 574, (10 : ℚ) / 861, (7 : ℚ) / 452, (7 : ℚ) / 339], (49969 : ℚ) / 138, ⟨724, 18, (13 : ℚ) / 69⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 423, (8 : ℚ) / 1269, (28 : ℚ) / 3331, (112 : ℚ) / 9993, (121 : ℚ) / 8097, (133 : ℚ) / 6675], (19004 : ℚ) / 53, ⟨717, 18, (7 : ℚ) / 53⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600, (1912689 : ℚ) / 28302400], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613, (9 : ℚ) / 455], (19549 : ℚ) / 55, ⟨710, 18, (48 : ℚ) / 55⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103], (14461 : ℚ) / 41, ⟨705, 18, (17 : ℚ) / 41⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (12 : ℚ) / 1103], (90465 : ℚ) / 248, ⟨729, 18, (69 : ℚ) / 124⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125, (8 : ℚ) / 313], (33687 : ℚ) / 94, ⟨716, 18, (35 : ℚ) / 47⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (13 : ℚ) / 904, (7 : ℚ) / 365], (19791 : ℚ) / 55, ⟨719, 18, (37 : ℚ) / 55⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (2 : ℚ) / 209, (8 : ℚ) / 627, (32 : ℚ) / 1881], (15387 : ℚ) / 43, ⟨715, 18, (29 : ℚ) / 43⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (1 : ℚ) / 150, (2 : ℚ) / 225, (8 : ℚ) / 675, (11 : ℚ) / 696], (31634 : ℚ) / 89, ⟨710, 18, (78 : ℚ) / 89⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (7 : ℚ) / 1476, (7 : ℚ) / 1107, (5 : ℚ) / 593, (19 : ℚ) / 1690, (38 : ℚ) / 2535], (44383 : ℚ) / 126, ⟨704, 18, (31 : ℚ) / 63⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896, (1697809 : ℚ) / 35521600], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103, (9 : ℚ) / 613], (62627 : ℚ) / 180, ⟨695, 18, (77 : ℚ) / 90⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125], (50749 : ℚ) / 146, ⟨695, 18, (14 : ℚ) / 73⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (1 : ℚ) / 125], (18173 : ℚ) / 52, ⟨698, 18, (25 : ℚ) / 26⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 520, (28 : ℚ) / 1483], (21940 : ℚ) / 63, ⟨696, 18, (32 : ℚ) / 63⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (3 : ℚ) / 773, (3 : ℚ) / 284, (1 : ℚ) / 71], (7053 : ℚ) / 20, ⟨705, 18, (3 : ℚ) / 10⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (516961 : ℚ) / 113039424, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 1196, (7 : ℚ) / 1009, (10 : ℚ) / 1081, (14 : ℚ) / 1135], (23469 : ℚ) / 67, ⟨700, 18, (38 : ℚ) / 67⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1044, (5 : ℚ) / 783, (20 : ℚ) / 2349, (23 : ℚ) / 2026], (84741 : ℚ) / 244, ⟨694, 18, (73 : ℚ) / 122⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (516961 : ℚ) / 113039424, (47089 : ℚ) / 5569600, (15625 : ℚ) / 1098304, (310249 : ℚ) / 13957696, (368449 : ℚ) / 11128896], [(1 : ℚ) / 1923, (1 : ℚ) / 300, (1 : ℚ) / 225, (4 : ℚ) / 675, (1 : ℚ) / 125, (12 : ℚ) / 1103], (43273 : ℚ) / 126, ⟨686, 18, (55 : ℚ) / 63⟩⟩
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
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (6 : ℚ) / 343, (8 : ℚ) / 343, (13 : ℚ) / 418], (39271 : ℚ) / 106, ⟨740, 18, (51 : ℚ) / 53⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (7 : ℚ) / 568, (7 : ℚ) / 426, (11 : ℚ) / 502, (22 : ℚ) / 753], (52306 : ℚ) / 141, ⟨741, 18, (131 : ℚ) / 141⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (5 : ℚ) / 563, (9 : ℚ) / 760, (3 : ℚ) / 190, (2 : ℚ) / 95, (8 : ℚ) / 285], (15125 : ℚ) / 41, ⟨737, 18, (33 : ℚ) / 41⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 774, (10 : ℚ) / 1161, (14 : ℚ) / 1219, (56 : ℚ) / 3657, (89 : ℚ) / 4359, (206 : ℚ) / 7567], (14679 : ℚ) / 40, ⟨733, 18, (19 : ℚ) / 20⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 851, (9 : ℚ) / 1436, (3 : ℚ) / 359, (4 : ℚ) / 359, (13 : ℚ) / 875, (10 : ℚ) / 503, (3 : ℚ) / 112], (22533 : ℚ) / 62, ⟨726, 18, (27 : ℚ) / 31⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896, (2117025 : ℚ) / 22505536], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (10 : ℚ) / 503, (3 : ℚ) / 112], (429715 : ℚ) / 1192, ⟨720, 18, (595 : ℚ) / 596⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693], (20524 : ℚ) / 57, ⟨720, 18, (8 : ℚ) / 57⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693], (21125 : ℚ) / 58, ⟨728, 18, (13 : ℚ) / 29⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277, (13 : ℚ) / 379], (13381 : ℚ) / 36, ⟨743, 18, (7 : ℚ) / 18⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (7 : ℚ) / 362, (9 : ℚ) / 349], (53945 : ℚ) / 146, ⟨738, 18, (71 : ℚ) / 73⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (7 : ℚ) / 542, (14 : ℚ) / 813, (11 : ℚ) / 479], (21321 : ℚ) / 58, ⟨735, 18, (6 : ℚ) / 29⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (6 : ℚ) / 661, (5 : ℚ) / 413, (18 : ℚ) / 1115, (24 : ℚ) / 1115], (25539 : ℚ) / 70, ⟨729, 18, (24 : ℚ) / 35⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 615, (10 : ℚ) / 1153, (15 : ℚ) / 1297, (20 : ℚ) / 1297, (11 : ℚ) / 535], (42753 : ℚ) / 118, ⟨724, 18, (37 : ℚ) / 59⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 851, (9 : ℚ) / 1436, (3 : ℚ) / 359, (4 : ℚ) / 359, (13 : ℚ) / 875, (10 : ℚ) / 503], (27269 : ℚ) / 76, ⟨717, 18, (23 : ℚ) / 38⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576, (477481 : ℚ) / 7096896], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693, (10 : ℚ) / 503], (53353 : ℚ) / 150, ⟨711, 18, (28 : ℚ) / 75⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277], (24349 : ℚ) / 69, ⟨705, 18, (53 : ℚ) / 69⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (3 : ℚ) / 277], (32481 : ℚ) / 89, ⟨729, 18, (81 : ℚ) / 89⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251, (5 : ℚ) / 198], (25461 : ℚ) / 71, ⟨717, 18, (15 : ℚ) / 71⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (4 : ℚ) / 281, (16 : ℚ) / 843], (38171 : ℚ) / 106, ⟨720, 18, (11 : ℚ) / 53⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (28293 : ℚ) / 79, ⟨716, 18, (22 : ℚ) / 79⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 454, (2 : ℚ) / 227, (8 : ℚ) / 681, (6 : ℚ) / 383], (58345 : ℚ) / 164, ⟨711, 18, (43 : ℚ) / 82⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 851, (9 : ℚ) / 1436, (3 : ℚ) / 359, (4 : ℚ) / 359, (13 : ℚ) / 875], (56413 : ℚ) / 160, ⟨705, 18, (13 : ℚ) / 80⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400, (1692601 : ℚ) / 35712576], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (5 : ℚ) / 462, (10 : ℚ) / 693], (12884 : ℚ) / 37, ⟨696, 18, (16 : ℚ) / 37⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251], (46597 : ℚ) / 134, ⟨695, 18, (32 : ℚ) / 67⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (2 : ℚ) / 251], (62233 : ℚ) / 178, ⟨699, 18, (22 : ℚ) / 89⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (12 : ℚ) / 2087, (5 : ℚ) / 266], (272449 : ℚ) / 782, ⟨696, 18, (313 : ℚ) / 391⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 776, (13 : ℚ) / 1236, (7 : ℚ) / 499], (167933 : ℚ) / 476, ⟨705, 18, (143 : ℚ) / 238⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 434, (2 : ℚ) / 217, (8 : ℚ) / 651], (46957 : ℚ) / 134, ⟨700, 18, (57 : ℚ) / 67⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 839, (7 : ℚ) / 1101, (22 : ℚ) / 2595, (58 : ℚ) / 5131], (27447 : ℚ) / 79, ⟨694, 18, (68 : ℚ) / 79⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (751689 : ℚ) / 89264704, (998001 : ℚ) / 70425664, (1238769 : ℚ) / 55950400, (1471369 : ℚ) / 44622400], [(1 : ℚ) / 1923, (4 : ℚ) / 1205, (8 : ℚ) / 1807, (32 : ℚ) / 5421, (2 : ℚ) / 251, (3 : ℚ) / 277], (13400 : ℚ) / 39, ⟨687, 18, (7 : ℚ) / 39⟩⟩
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
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (3 : ℚ) / 173, (4 : ℚ) / 173, (16 : ℚ) / 519], (12244 : ℚ) / 33, ⟨742, 18, (2 : ℚ) / 33⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (8 : ℚ) / 655, (5 : ℚ) / 307, (20 : ℚ) / 921, (54 : ℚ) / 1865], (126309 : ℚ) / 340, ⟨742, 18, (169 : ℚ) / 170⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (7 : ℚ) / 796, (7 : ℚ) / 597, (17 : ℚ) / 1087, (22 : ℚ) / 1055, (88 : ℚ) / 3165], (25119 : ℚ) / 68, ⟨738, 18, (27 : ℚ) / 34⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 782, (7 : ℚ) / 821, (18 : ℚ) / 1583, (24 : ℚ) / 1583, (32 : ℚ) / 1583, (69 : ℚ) / 2560], (60993 : ℚ) / 166, ⟨734, 18, (71 : ℚ) / 83⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 606, (9 : ℚ) / 818, (6 : ℚ) / 409, (8 : ℚ) / 409, (3 : ℚ) / 112], (10557 : ℚ) / 29, ⟨728, 18, (2 : ℚ) / 29⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904, (2111209 : ℚ) / 22657600], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (7 : ℚ) / 361, (3 : ℚ) / 112], (31420 : ℚ) / 87, ⟨722, 18, (26 : ℚ) / 87⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555], (54799 : ℚ) / 152, ⟨721, 18, (3 : ℚ) / 76⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555], (52513 : ℚ) / 144, ⟨729, 18, (25 : ℚ) / 72⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187, (12 : ℚ) / 355], (96413 : ℚ) / 259, ⟨744, 18, (130 : ℚ) / 259⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (7 : ℚ) / 367, (25 : ℚ) / 983], (56247 : ℚ) / 152, ⟨740, 18, (7 : ℚ) / 76⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (2 : ℚ) / 157, (8 : ℚ) / 471, (13 : ℚ) / 574], (35345 : ℚ) / 96, ⟨736, 18, (17 : ℚ) / 48⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (7 : ℚ) / 782, (9 : ℚ) / 754, (6 : ℚ) / 377, (8 : ℚ) / 377], (79657 : ℚ) / 218, ⟨730, 18, (87 : ℚ) / 109⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (5 : ℚ) / 329, (20 : ℚ) / 987], (13063 : ℚ) / 36, ⟨725, 18, (13 : ℚ) / 18⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 431, (5 : ℚ) / 808, (5 : ℚ) / 606, (9 : ℚ) / 818, (6 : ℚ) / 409, (8 : ℚ) / 409], (40253 : ℚ) / 112, ⟨718, 18, (45 : ℚ) / 56⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064, (1901641 : ℚ) / 28643904], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555, (7 : ℚ) / 361], (32783 : ℚ) / 92, ⟨712, 18, (31 : ℚ) / 46⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187], (48053 : ℚ) / 136, ⟨706, 18, (45 : ℚ) / 68⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (2 : ℚ) / 187], (40925 : ℚ) / 112, ⟨730, 18, (45 : ℚ) / 56⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127, (6 : ℚ) / 239], (146473 : ℚ) / 408, ⟨718, 18, (1 : ℚ) / 204⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (4 : ℚ) / 283, (16 : ℚ) / 849], (6849 : ℚ) / 19, ⟨720, 18, (18 : ℚ) / 19⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (5 : ℚ) / 532, (5 : ℚ) / 399, (13 : ℚ) / 778], (4660 : ℚ) / 13, ⟨716, 18, (12 : ℚ) / 13⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 611, (9 : ℚ) / 1031, (10 : ℚ) / 859, (33 : ℚ) / 2126], (9257 : ℚ) / 26, ⟨712, 18, (1 : ℚ) / 13⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 644, (1 : ℚ) / 161, (4 : ℚ) / 483, (9 : ℚ) / 815, (10 : ℚ) / 679], (80112 : ℚ) / 227, ⟨705, 18, (189 : ℚ) / 227⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904, (1687401 : ℚ) / 35904064], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187, (8 : ℚ) / 555], (18480 : ℚ) / 53, ⟨697, 18, (19 : ℚ) / 53⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127], (49429 : ℚ) / 142, ⟨696, 18, (13 : ℚ) / 71⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (1 : ℚ) / 127], (29748 : ℚ) / 85, ⟨699, 18, (81 : ℚ) / 85⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (1 : ℚ) / 177, (7 : ℚ) / 377], (29993 : ℚ) / 86, ⟨697, 18, (22 : ℚ) / 43⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1053, (3 : ℚ) / 289, (4 : ℚ) / 289], (21541 : ℚ) / 61, ⟨706, 18, (16 : ℚ) / 61⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 587, (16 : ℚ) / 1761, (11 : ℚ) / 908], (54015 : ℚ) / 154, ⟨701, 18, (38 : ℚ) / 77⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 425, (3 : ℚ) / 478, (2 : ℚ) / 239, (8 : ℚ) / 717], (13565 : ℚ) / 39, ⟨695, 18, (25 : ℚ) / 39⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (748225 : ℚ) / 89567296, (62001 : ℚ) / 4426816, (308025 : ℚ) / 14077504, (366025 : ℚ) / 11235904], [(1 : ℚ) / 1923, (1 : ℚ) / 305, (3 : ℚ) / 686, (2 : ℚ) / 343, (1 : ℚ) / 127, (2 : ℚ) / 187], (130051 : ℚ) / 378, ⟨688, 18, (19 : ℚ) / 189⟩⟩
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
  ⟨5, 9, 3199, (28791000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (9 : ℚ) / 527, (10 : ℚ) / 439, (13 : ℚ) / 428], (64687 : ℚ) / 174, ⟨743, 18, (46 : ℚ) / 87⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (9 : ℚ) / 748, (3 : ℚ) / 187, (4 : ℚ) / 187, (16 : ℚ) / 561], (60305 : ℚ) / 162, ⟨744, 18, (41 : ℚ) / 81⟩⟩,
  ⟨5, 9, 4375, (39375000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (7 : ℚ) / 807, (13 : ℚ) / 1124, (13 : ℚ) / 843, (19 : ℚ) / 924, (19 : ℚ) / 693], (14067 : ℚ) / 38, ⟨740, 18, (7 : ℚ) / 19⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 635, (16 : ℚ) / 1905, (7 : ℚ) / 625, (20 : ℚ) / 1339, (33 : ℚ) / 1657, (44 : ℚ) / 1657], (21718 : ℚ) / 59, ⟨736, 18, (12 : ℚ) / 59⟩⟩,
  ⟨5, 9, 4851, (43659000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 437, (5 : ℚ) / 819, (20 : ℚ) / 2457, (22 : ℚ) / 2027, (88 : ℚ) / 6081, (17 : ℚ) / 881, (19 : ℚ) / 721], (55445 : ℚ) / 152, ⟨729, 18, (41 : ℚ) / 76⟩⟩,
  ⟨5, 9, 5625, (50625000 : ℚ) / 2509, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224, (525625 : ℚ) / 5721664], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (6 : ℚ) / 311, (19 : ℚ) / 721], (243263 : ℚ) / 672, ⟨723, 18, (335 : ℚ) / 336⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777], (16617 : ℚ) / 46, ⟨722, 18, (11 : ℚ) / 23⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777], (32520 : ℚ) / 89, ⟨730, 18, (70 : ℚ) / 89⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767, (10 : ℚ) / 299], (17527 : ℚ) / 47, ⟨745, 18, (39 : ℚ) / 47⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (6 : ℚ) / 319, (8 : ℚ) / 319], (8525 : ℚ) / 23, ⟨741, 18, (7 : ℚ) / 23⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (5 : ℚ) / 398, (10 : ℚ) / 597, (13 : ℚ) / 582], (33929 : ℚ) / 92, ⟨737, 18, (27 : ℚ) / 46⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (6 : ℚ) / 679, (7 : ℚ) / 594, (14 : ℚ) / 891, (26 : ℚ) / 1241], (51613 : ℚ) / 141, ⟨732, 18, (14 : ℚ) / 141⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 633, (3 : ℚ) / 356, (1 : ℚ) / 89, (4 : ℚ) / 267, (16 : ℚ) / 801], (48695 : ℚ) / 134, ⟨726, 18, (53 : ℚ) / 67⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 437, (5 : ℚ) / 819, (20 : ℚ) / 2457, (22 : ℚ) / 2027, (88 : ℚ) / 6081, (17 : ℚ) / 881], (24841 : ℚ) / 69, ⟨720, 18, (2 : ℚ) / 69⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576, (1849 : ℚ) / 28224], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777, (6 : ℚ) / 311], (16782 : ℚ) / 47, ⟨714, 18, (6 : ℚ) / 47⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767], (20881 : ℚ) / 59, ⟨707, 18, (49 : ℚ) / 59⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (8 : ℚ) / 767], (26351 : ℚ) / 72, ⟨731, 18, (35 : ℚ) / 36⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900, (16 : ℚ) / 651], (18697 : ℚ) / 52, ⟨719, 18, (3 : ℚ) / 26⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (9 : ℚ) / 649, (12 : ℚ) / 649], (51271 : ℚ) / 142, ⟨722, 18, (9 : ℚ) / 71⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (4 : ℚ) / 433, (6 : ℚ) / 487, (8 : ℚ) / 487], (48121 : ℚ) / 134, ⟨718, 18, (15 : ℚ) / 67⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 778, (10 : ℚ) / 1167, (21 : ℚ) / 1838, (11 : ℚ) / 722], (20326 : ℚ) / 57, ⟨713, 18, (11 : ℚ) / 57⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 437, (5 : ℚ) / 819, (20 : ℚ) / 2457, (22 : ℚ) / 2027, (88 : ℚ) / 6081], (22982 : ℚ) / 65, ⟨707, 18, (9 : ℚ) / 65⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424, (1677025 : ℚ) / 36288576], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767, (11 : ℚ) / 777], (50309 : ℚ) / 144, ⟨698, 18, (53 : ℚ) / 72⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900], (56455 : ℚ) / 162, ⟨696, 18, (79 : ℚ) / 81⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (7 : ℚ) / 900], (17869 : ℚ) / 51, ⟨700, 18, (38 : ℚ) / 51⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (10 : ℚ) / 1779, (11 : ℚ) / 604], (28984 : ℚ) / 83, ⟨698, 18, (34 : ℚ) / 83⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 1091, (11 : ℚ) / 1077, (7 : ℚ) / 514], (57997 : ℚ) / 164, ⟨707, 18, (23 : ℚ) / 82⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (2 : ℚ) / 299, (8 : ℚ) / 897, (11 : ℚ) / 925], (25635 : ℚ) / 73, ⟨702, 18, (24 : ℚ) / 73⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1081, (7 : ℚ) / 1135, (5 : ℚ) / 608, (5 : ℚ) / 456], (64095 : ℚ) / 184, ⟨696, 18, (63 : ℚ) / 92⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (741321 : ℚ) / 90174016, (986049 : ℚ) / 71233600, (1225449 : ℚ) / 56670784, (363609 : ℚ) / 11343424], [(1 : ℚ) / 1923, (3 : ℚ) / 926, (2 : ℚ) / 463, (5 : ℚ) / 868, (7 : ℚ) / 900, (8 : ℚ) / 767], (18264 : ℚ) / 53, ⟨689, 18, (11 : ℚ) / 53⟩⟩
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
  ⟨5, 9, 3199, (5998125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (11 : ℚ) / 656, (11 : ℚ) / 492, (11 : ℚ) / 369], (30503 : ℚ) / 82, ⟨743, 18, (40 : ℚ) / 41⟩⟩,
  ⟨5, 9, 4375, (8203125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (3 : ℚ) / 254, (2 : ℚ) / 127, (8 : ℚ) / 381, (7 : ℚ) / 250], (21603 : ℚ) / 58, ⟨744, 18, (27 : ℚ) / 29⟩⟩,
  ⟨5, 9, 4375, (8203125 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 588, (5 : ℚ) / 441, (20 : ℚ) / 1323, (18 : ℚ) / 893, (24 : ℚ) / 893], (27403 : ℚ) / 74, ⟨740, 18, (23 : ℚ) / 37⟩⟩,
  ⟨5, 9, 4851, (9095625 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 162, (2 : ℚ) / 243, (8 : ℚ) / 729, (32 : ℚ) / 2187, (35 : ℚ) / 1794, (8 : ℚ) / 307], (39035 : ℚ) / 106, ⟨736, 18, (27 : ℚ) / 53⟩⟩,
  ⟨5, 9, 4851, (9095625 : ℚ) / 578, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 447, (5 : ℚ) / 838, (10 : ℚ) / 1257, (11 : ℚ) / 1037, (10 : ℚ) / 707, (40 : ℚ) / 2121, (8 : ℚ) / 307], (25559 : ℚ) / 70, ⟨730, 18, (9 : ℚ) / 35⟩⟩,
  ⟨5, 9, 5625, (10546875 : ℚ) / 578, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056, (522729 : ℚ) / 5798464], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (3 : ℚ) / 161, (8 : ℚ) / 307], (126115 : ℚ) / 348, ⟨724, 18, (139 : ℚ) / 174⟩⟩,
  ⟨6, 8, 7499, (13498200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079], (99189 : ℚ) / 274, ⟨724, 18, (1 : ℚ) / 137⟩⟩,
  ⟨6, 8, 13048, (23486400 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079], (39545 : ℚ) / 108, ⟨732, 18, (17 : ℚ) / 54⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387, (19 : ℚ) / 584], (1495 : ℚ) / 4, ⟨747, 18, (1 : ℚ) / 2⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (7 : ℚ) / 381, (11 : ℚ) / 449], (32326 : ℚ) / 87, ⟨743, 18, (11 : ℚ) / 87⟩⟩,
  ⟨6, 8, 84035, (151263000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 570, (14 : ℚ) / 855, (5 : ℚ) / 229], (27359 : ℚ) / 74, ⟨739, 18, (16 : ℚ) / 37⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (10 : ℚ) / 1159, (40 : ℚ) / 3477, (31 : ℚ) / 2021, (19 : ℚ) / 929], (65309 : ℚ) / 178, ⟨733, 18, (72 : ℚ) / 89⟩⟩,
  ⟨6, 8, 75625, (136125000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 162, (2 : ℚ) / 243, (8 : ℚ) / 729, (32 : ℚ) / 2187, (35 : ℚ) / 1794], (15664 : ℚ) / 43, ⟨728, 18, (24 : ℚ) / 43⟩⟩,
  ⟨6, 8, 74529, (134152200 : ℚ) / 383, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (2 : ℚ) / 447, (5 : ℚ) / 838, (10 : ℚ) / 1257, (11 : ℚ) / 1037, (10 : ℚ) / 707, (40 : ℚ) / 2121], (8304 : ℚ) / 23, ⟨722, 18, (2 : ℚ) / 23⟩⟩,
  ⟨6, 8, 84375, (151875000 : ℚ) / 383, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136, (1879641 : ℚ) / 29333056], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079, (3 : ℚ) / 161], (31874 : ℚ) / 89, ⟨716, 18, (24 : ℚ) / 89⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387], (41127 : ℚ) / 116, ⟨709, 18, (5 : ℚ) / 58⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (4 : ℚ) / 387], (20897 : ℚ) / 57, ⟨733, 18, (13 : ℚ) / 57⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918, (15 : ℚ) / 619], (33861 : ℚ) / 94, ⟨720, 18, (21 : ℚ) / 47⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (4 : ℚ) / 293, (12 : ℚ) / 659], (20979 : ℚ) / 58, ⟨723, 18, (12 : ℚ) / 29⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969], (24457 : ℚ) / 68, ⟨719, 18, (11 : ℚ) / 34⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (7 : ℚ) / 1110, (9 : ℚ) / 1070, (6 : ℚ) / 535, (8 : ℚ) / 535], (38573 : ℚ) / 108, ⟨714, 18, (17 : ℚ) / 54⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 667, (4 : ℚ) / 667, (16 : ℚ) / 2001, (9 : ℚ) / 844, (3 : ℚ) / 211], (50301 : ℚ) / 142, ⟨708, 18, (33 : ℚ) / 71⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456, (1666681 : ℚ) / 36675136], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387, (15 : ℚ) / 1079], (100151 : ℚ) / 286, ⟨700, 18, (51 : ℚ) / 143⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918], (66319 : ℚ) / 190, ⟨698, 18, (9 : ℚ) / 95⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (7 : ℚ) / 918], (20705 : ℚ) / 59, ⟨701, 18, (51 : ℚ) / 59⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 923, (3 : ℚ) / 167], (11191 : ℚ) / 32, ⟨699, 18, (7 : ℚ) / 16⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 833, (5 : ℚ) / 499, (6 : ℚ) / 449], (23722 : ℚ) / 67, ⟨708, 18, (8 : ℚ) / 67⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 457, (4 : ℚ) / 457, (16 : ℚ) / 1371], (60473 : ℚ) / 172, ⟨703, 18, (15 : ℚ) / 86⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (9 : ℚ) / 1979, (12 : ℚ) / 1979, (16 : ℚ) / 1979, (17 : ℚ) / 1577], (44653 : ℚ) / 128, ⟨697, 18, (45 : ℚ) / 64⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (737881 : ℚ) / 90478144, (61009 : ℚ) / 4494400, (303601 : ℚ) / 14318656, (361201 : ℚ) / 11451456], [(1 : ℚ) / 1923, (1 : ℚ) / 315, (4 : ℚ) / 945, (6 : ℚ) / 1063, (7 : ℚ) / 918, (4 : ℚ) / 387], (138111 : ℚ) / 400, ⟨690, 18, (111 : ℚ) / 200⟩⟩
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
  ⟨5, 9, 3199, (41130000 : ℚ) / 4493, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (11 : ℚ) / 675, (44 : ℚ) / 2025, (31 : ℚ) / 1070], (15271 : ℚ) / 41, ⟨744, 18, (38 : ℚ) / 41⟩⟩,
  ⟨5, 9, 4375, (56250000 : ℚ) / 4493, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (9 : ℚ) / 784, (3 : ℚ) / 196, (1 : ℚ) / 49, (4 : ℚ) / 147], (7086 : ℚ) / 19, ⟨745, 18, (17 : ℚ) / 19⟩⟩,
  ⟨5, 9, 4375, (56250000 : ℚ) / 4493, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 485, (10 : ℚ) / 909, (23 : ℚ) / 1568, (23 : ℚ) / 1176, (23 : ℚ) / 882], (19644 : ℚ) / 53, ⟨741, 18, (15 : ℚ) / 53⟩⟩,
  ⟨5, 9, 4851, (62370000 : ℚ) / 4493, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 834, (10 : ℚ) / 1251, (5 : ℚ) / 469, (20 : ℚ) / 1407, (21 : ℚ) / 1108, (7 : ℚ) / 277], (11059 : ℚ) / 30, ⟨737, 18, (4 : ℚ) / 15⟩⟩,
  ⟨5, 9, 4851, (62370000 : ℚ) / 4493, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 689, (4 : ℚ) / 689, (6 : ℚ) / 775, (8 : ℚ) / 775, (26 : ℚ) / 1889, (47 : ℚ) / 2561, (8 : ℚ) / 317], (30715 : ℚ) / 84, ⟨731, 18, (13 : ℚ) / 42⟩⟩,
  ⟨5, 9, 5625, (506250000 : ℚ) / 31451, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296, (2025 : ℚ) / 23104], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 602, (8 : ℚ) / 317], (29053 : ℚ) / 80, ⟨726, 18, (13 : ℚ) / 40⟩⟩,
  ⟨6, 8, 7499, (37495000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520], (13435 : ℚ) / 37, ⟨726, 18, (8 : ℚ) / 37⟩⟩,
  ⟨6, 8, 13048, (65240000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520], (37828 : ℚ) / 103, ⟨734, 18, (54 : ℚ) / 103⟩⟩,
  ⟨6, 8, 84035, (420175000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299, (27 : ℚ) / 851], (50973 : ℚ) / 136, ⟨749, 18, (41 : ℚ) / 68⟩⟩,
  ⟨6, 8, 84035, (420175000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (7 : ℚ) / 391, (9 : ℚ) / 377], (28317 : ℚ) / 76, ⟨745, 18, (7 : ℚ) / 38⟩⟩,
  ⟨6, 8, 84035, (420175000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (7 : ℚ) / 585, (28 : ℚ) / 1755, (112 : ℚ) / 5265], (12605 : ℚ) / 34, ⟨741, 18, (8 : ℚ) / 17⟩⟩,
  ⟨6, 8, 75625, (378125000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (3 : ℚ) / 358, (2 : ℚ) / 179, (8 : ℚ) / 537, (32 : ℚ) / 1611], (18757 : ℚ) / 51, ⟨735, 18, (29 : ℚ) / 51⟩⟩,
  ⟨6, 8, 75625, (378125000 : ℚ) / 1083, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 500, (1 : ℚ) / 125, (4 : ℚ) / 375, (16 : ℚ) / 1125, (15 : ℚ) / 791], (6939 : ℚ) / 19, ⟨730, 18, (8 : ℚ) / 19⟩⟩,
  ⟨6, 8, 74529, (124215000 : ℚ) / 361, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 689, (4 : ℚ) / 689, (6 : ℚ) / 775, (8 : ℚ) / 775, (26 : ℚ) / 1889, (47 : ℚ) / 2561], (7967 : ℚ) / 22, ⟨724, 18, (3 : ℚ) / 11⟩⟩,
  ⟨6, 8, 84375, (140625000 : ℚ) / 361, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784, (1863225 : ℚ) / 29855296], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520, (11 : ℚ) / 602], (10065 : ℚ) / 28, ⟨718, 18, (13 : ℚ) / 14⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299], (17777 : ℚ) / 50, ⟨711, 18, (2 : ℚ) / 25⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (3 : ℚ) / 299], (76463 : ℚ) / 208, ⟨735, 18, (23 : ℚ) / 104⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674, (9 : ℚ) / 383], (20590 : ℚ) / 57, ⟨722, 18, (26 : ℚ) / 57⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (11 : ℚ) / 830, (17 : ℚ) / 962], (35184 : ℚ) / 97, ⟨725, 18, (43 : ℚ) / 97⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (9 : ℚ) / 1027, (7 : ℚ) / 599, (6 : ℚ) / 385], (36057 : ℚ) / 100, ⟨721, 18, (7 : ℚ) / 50⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 819, (6 : ℚ) / 737, (8 : ℚ) / 737, (11 : ℚ) / 760], (45125 : ℚ) / 126, ⟨716, 18, (17 : ℚ) / 63⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 917, (10 : ℚ) / 1719, (40 : ℚ) / 5157, (62 : ℚ) / 5995, (25 : ℚ) / 1813], (34827 : ℚ) / 98, ⟨710, 18, (37 : ℚ) / 49⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976, (103041 : ℚ) / 2334784], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299, (7 : ℚ) / 520], (64675 : ℚ) / 184, ⟨702, 18, (91 : ℚ) / 92⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674], (9795 : ℚ) / 28, ⟨699, 18, (9 : ℚ) / 14⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (5 : ℚ) / 674], (44315 : ℚ) / 126, ⟨703, 18, (26 : ℚ) / 63⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 391, (7 : ℚ) / 401], (111109 : ℚ) / 317, ⟨701, 18, (1 : ℚ) / 317⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 517, (11 : ℚ) / 853], (35473 : ℚ) / 100, ⟨709, 18, (23 : ℚ) / 50⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (2 : ℚ) / 315, (8 : ℚ) / 945, (7 : ℚ) / 620], (47213 : ℚ) / 134, ⟨704, 18, (45 : ℚ) / 67⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 680, (1 : ℚ) / 170, (2 : ℚ) / 255, (8 : ℚ) / 765], (27981 : ℚ) / 80, ⟨699, 18, (21 : ℚ) / 40⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (962361 : ℚ) / 72863296, (1199025 : ℚ) / 58125376, (1428025 : ℚ) / 46566976], [(1 : ℚ) / 1923, (6 : ℚ) / 1945, (8 : ℚ) / 1945, (3 : ℚ) / 547, (5 : ℚ) / 674, (3 : ℚ) / 299], (42255 : ℚ) / 122, ⟨692, 18, (43 : ℚ) / 61⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/8, 45/16]` (`B ≤ 375.1867`). -/
theorem cells_15_G_baseLcm_i7_ok :
            cells_15_G_baseLcm_i7.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i8 : List CellRow := [
  ⟨4, 10, 225, (3375000 : ℚ) / 12253, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (2059225 : ℚ) / 24049216, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527, (23 : ℚ) / 551, (30 : ℚ) / 539], (9703 : ℚ) / 26, ⟨746, 18, (5 : ℚ) / 13⟩⟩,
  ⟨4, 10, 225, (3375000 : ℚ) / 12253, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (2059225 : ℚ) / 24049216, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527, (23 : ℚ) / 551, (30 : ℚ) / 539], (9703 : ℚ) / 26, ⟨746, 18, (5 : ℚ) / 13⟩⟩,
  ⟨4, 10, 135, (2025000 : ℚ) / 12253, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (10 : ℚ) / 419, (40 : ℚ) / 1257, (16 : ℚ) / 291], (15785 : ℚ) / 43, ⟨734, 18, (8 : ℚ) / 43⟩⟩,
  ⟨5, 9, 179, (16110000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527, (10 : ℚ) / 561], (23129 : ℚ) / 64, ⟨722, 18, (25 : ℚ) / 32⟩⟩,
  ⟨5, 9, 899, (80910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527, (10 : ℚ) / 561], (35482 : ℚ) / 95, ⟨746, 18, (94 : ℚ) / 95⟩⟩,
  ⟨5, 9, 1530, (137700000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527, (12 : ℚ) / 283], (22259 : ℚ) / 60, ⟨741, 18, (29 : ℚ) / 30⟩⟩,
  ⟨5, 9, 1785, (160650000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (10 : ℚ) / 419, (40 : ℚ) / 1257], (14426 : ℚ) / 39, ⟨739, 18, (31 : ℚ) / 39⟩⟩,
  ⟨5, 9, 3199, (287910000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 314, (10 : ℚ) / 471, (22 : ℚ) / 777], (100541 : ℚ) / 270, ⟨744, 18, (101 : ℚ) / 135⟩⟩,
  ⟨5, 9, 4375, (393750000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (3 : ℚ) / 268, (1 : ℚ) / 67, (4 : ℚ) / 201, (16 : ℚ) / 603], (50695 : ℚ) / 136, ⟨745, 18, (35 : ℚ) / 68⟩⟩,
  ⟨5, 9, 4375, (393750000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 622, (7 : ℚ) / 653, (21 : ℚ) / 1469, (28 : ℚ) / 1469, (23 : ℚ) / 905], (40007 : ℚ) / 108, ⟨740, 18, (47 : ℚ) / 54⟩⟩,
  ⟨5, 9, 4851, (39690000 : ℚ) / 3343, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (12 : ℚ) / 2051, (16 : ℚ) / 2051, (29 : ℚ) / 2788, (29 : ℚ) / 2091, (116 : ℚ) / 6273, (43 : ℚ) / 1744], (8477 : ℚ) / 23, ⟨737, 18, (3 : ℚ) / 23⟩⟩,
  ⟨5, 9, 4851, (39690000 : ℚ) / 3343, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 235, (4 : ℚ) / 705, (6 : ℚ) / 793, (8 : ℚ) / 793, (3 : ℚ) / 223, (4 : ℚ) / 223, (7 : ℚ) / 285], (16823 : ℚ) / 46, ⟨731, 18, (10 : ℚ) / 23⟩⟩,
  ⟨5, 9, 5625, (506250000 : ℚ) / 36773, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336, (2059225 : ℚ) / 24049216], [(1 : ℚ) / 1923, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (5 : ℚ) / 511, (7 : ℚ) / 527, (10 : ℚ) / 561, (7 : ℚ) / 285], (159867 : ℚ) / 440, ⟨726, 18, (147 : ℚ) / 220⟩⟩,
  ⟨6, 8, 7499, (674910000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527], (38527 : ℚ) / 106, ⟨726, 18, (49 : ℚ) / 53⟩⟩,
  ⟨6, 8, 13048, (1174320000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 527], (31615 : ℚ) / 86, ⟨735, 18, (10 : ℚ) / 43⟩⟩,
  ⟨6, 8, 84035, (7563150000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511, (7 : ℚ) / 225], (29641 : ℚ) / 79, ⟨750, 18, (32 : ℚ) / 79⟩⟩,
  ⟨6, 8, 84035, (7563150000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (15 : ℚ) / 856, (5 : ℚ) / 214], (55201 : ℚ) / 148, ⟨745, 18, (71 : ℚ) / 74⟩⟩,
  ⟨6, 8, 84035, (7563150000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (3 : ℚ) / 257, (4 : ℚ) / 257, (11 : ℚ) / 530], (54911 : ℚ) / 148, ⟨742, 18, (3 : ℚ) / 74⟩⟩,
  ⟨6, 8, 75625, (6806250000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 612, (5 : ℚ) / 459, (13 : ℚ) / 895, (19 : ℚ) / 981], (23923 : ℚ) / 65, ⟨736, 18, (6 : ℚ) / 65⟩⟩,
  ⟨6, 8, 75625, (6806250000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 512, (1 : ℚ) / 128, (1 : ℚ) / 96, (1 : ℚ) / 72, (1 : ℚ) / 54], (43141 : ℚ) / 118, ⟨731, 18, (12 : ℚ) / 59⟩⟩,
  ⟨6, 8, 74529, (6707610000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (1 : ℚ) / 235, (4 : ℚ) / 705, (6 : ℚ) / 793, (8 : ℚ) / 793, (3 : ℚ) / 223, (4 : ℚ) / 223], (38443 : ℚ) / 106, ⟨725, 18, (18 : ℚ) / 53⟩⟩,
  ⟨6, 8, 84375, (7593750000 : ℚ) / 20833, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104, (7225 : ℚ) / 118336], [(1 : ℚ) / 1923, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (5 : ℚ) / 511, (7 : ℚ) / 527, (10 : ℚ) / 561], (27008 : ℚ) / 75, ⟨720, 18, (16 : ℚ) / 75⟩⟩,
  ⟨7, 7, 151263, (113447250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511], (54869 : ℚ) / 154, ⟨712, 18, (45 : ℚ) / 77⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (5 : ℚ) / 511], (45677 : ℚ) / 124, ⟨736, 18, (45 : ℚ) / 62⟩⟩,
  ⟨7, 7, 756315, (567236250 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141, (14 : ℚ) / 607], (37279 : ℚ) / 103, ⟨723, 18, (89 : ℚ) / 103⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (8 : ℚ) / 619, (32 : ℚ) / 1857], (47959 : ℚ) / 132, ⟨726, 18, (43 : ℚ) / 66⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (13 : ℚ) / 1522, (5 : ℚ) / 439, (6 : ℚ) / 395], (31781 : ℚ) / 88, ⟨722, 18, (13 : ℚ) / 44⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (3 : ℚ) / 503, (4 : ℚ) / 503, (7 : ℚ) / 660, (7 : ℚ) / 495], (90785 : ℚ) / 253, ⟨717, 18, (169 : ℚ) / 253⟩⟩,
  ⟨7, 7, 1240029, (930021750 : ℚ) / 121, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (6 : ℚ) / 593, (8 : ℚ) / 593], (37045 : ℚ) / 104, ⟨712, 18, (21 : ℚ) / 52⟩⟩,
  ⟨7, 7, 1188495, (81033750 : ℚ) / 11, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384, (1635841 : ℚ) / 37847104], [(1 : ℚ) / 1923, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (5 : ℚ) / 511, (7 : ℚ) / 527], (31368 : ℚ) / 89, ⟨704, 18, (80 : ℚ) / 89⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141], (33637 : ℚ) / 96, ⟨700, 18, (37 : ℚ) / 48⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (1 : ℚ) / 141], (13034 : ℚ) / 37, ⟨704, 18, (20 : ℚ) / 37⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 403, (4 : ℚ) / 237], (18602 : ℚ) / 53, ⟨701, 18, (51 : ℚ) / 53⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (6 : ℚ) / 641, (8 : ℚ) / 641], (20958 : ℚ) / 59, ⟨710, 18, (26 : ℚ) / 59⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (1 : ℚ) / 162, (2 : ℚ) / 243, (8 : ℚ) / 729], (12354 : ℚ) / 35, ⟨705, 18, (33 : ℚ) / 35⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 1163, (7 : ℚ) / 1221, (11 : ℚ) / 1439, (9 : ℚ) / 883], (25589 : ℚ) / 73, ⟨701, 18, (5 : ℚ) / 73⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (239121 : ℚ) / 18318400, (1185921 : ℚ) / 58859584, (1413721 : ℚ) / 47224384], [(1 : ℚ) / 1923, (3 : ℚ) / 991, (3 : ℚ) / 743, (4 : ℚ) / 743, (16 : ℚ) / 2229, (5 : ℚ) / 511], (48609 : ℚ) / 140, ⟨694, 18, (29 : ℚ) / 70⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[45/16, 51/16]` (`B ≤ 375.2025`). -/
theorem cells_15_G_baseLcm_i8_ok :
            cells_15_G_baseLcm_i8.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i9 : List CellRow := [
  ⟨4, 10, 225, (20250000 : ℚ) / 98203, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (127449 : ℚ) / 1537600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392, (4 : ℚ) / 97, (25 : ℚ) / 433], (24192 : ℚ) / 65, ⟨744, 18, (24 : ℚ) / 65⟩⟩,
  ⟨4, 10, 225, (20250000 : ℚ) / 98203, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (127449 : ℚ) / 1537600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392, (4 : ℚ) / 97, (25 : ℚ) / 433], (24192 : ℚ) / 65, ⟨744, 18, (24 : ℚ) / 65⟩⟩,
  ⟨4, 10, 135, (12150000 : ℚ) / 98203, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600, (9 : ℚ) / 64], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (14 : ℚ) / 605, (22 : ℚ) / 713, (25 : ℚ) / 433], (30017 : ℚ) / 82, ⟨732, 18, (5 : ℚ) / 41⟩⟩,
  ⟨5, 9, 179, (201375 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392, (4 : ℚ) / 231], (13349 : ℚ) / 37, ⟨721, 18, (21 : ℚ) / 37⟩⟩,
  ⟨5, 9, 899, (1011375 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392, (4 : ℚ) / 231], (43255 : ℚ) / 116, ⟨745, 18, (45 : ℚ) / 58⟩⟩,
  ⟨5, 9, 1530, (860625 : ℚ) / 307, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392, (4 : ℚ) / 97], (67407 : ℚ) / 182, ⟨740, 18, (67 : ℚ) / 91⟩⟩,
  ⟨5, 9, 1785, (2008125 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (14 : ℚ) / 605, (22 : ℚ) / 713], (20677 : ℚ) / 56, ⟨738, 18, (13 : ℚ) / 28⟩⟩,
  ⟨5, 9, 3199, (3598875 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (26 : ℚ) / 1689, (104 : ℚ) / 5067, (257 : ℚ) / 9391], (34931 : ℚ) / 94, ⟨743, 18, (10 : ℚ) / 47⟩⟩,
  ⟨5, 9, 4375, (4921875 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 649, (15 : ℚ) / 1043, (7 : ℚ) / 365, (10 : ℚ) / 391], (12643 : ℚ) / 34, ⟨743, 18, (12 : ℚ) / 17⟩⟩,
  ⟨5, 9, 4375, (4921875 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (11 : ℚ) / 1418, (22 : ℚ) / 2127, (45 : ℚ) / 3263, (47 : ℚ) / 2556, (47 : ℚ) / 1917], (49897 : ℚ) / 135, ⟨739, 18, (29 : ℚ) / 135⟩⟩,
  ⟨5, 9, 4851, (5457375 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 709, (13 : ℚ) / 1728, (13 : ℚ) / 1296, (13 : ℚ) / 972, (13 : ℚ) / 729, (5 : ℚ) / 209], (61085 : ℚ) / 166, ⟨735, 18, (80 : ℚ) / 83⟩⟩,
  ⟨5, 9, 4851, (5457375 : ℚ) / 614, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 731, (4 : ℚ) / 731, (16 : ℚ) / 2193, (39 : ℚ) / 4009, (52 : ℚ) / 4009, (4 : ℚ) / 231, (5 : ℚ) / 209], (56267 : ℚ) / 154, ⟨730, 18, (57 : ℚ) / 77⟩⟩,
  ⟨5, 9, 5625, (6328125 : ℚ) / 614, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416, (127449 : ℚ) / 1537600], [(1 : ℚ) / 1923, (6 : ℚ) / 2041, (8 : ℚ) / 2041, (3 : ℚ) / 574, (2 : ℚ) / 287, (5 : ℚ) / 538, (5 : ℚ) / 392, (4 : ℚ) / 231, (5 : ℚ) / 209], (49389 : ℚ) / 136, ⟨726, 18, (21 : ℚ) / 68⟩⟩,
  ⟨6, 8, 7499, (674910000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392], (60353 : ℚ) / 166, ⟨727, 18, (12 : ℚ) / 83⟩⟩,
  ⟨6, 8, 13048, (1174320000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (5 : ℚ) / 392], (30889 : ℚ) / 84, ⟨735, 18, (19 : ℚ) / 42⟩⟩,
  ⟨6, 8, 84035, (7563150000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647, (4 : ℚ) / 133], (30021 : ℚ) / 80, ⟨750, 18, (21 : ℚ) / 40⟩⟩,
  ⟨6, 8, 84035, (7563150000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (10 : ℚ) / 593, (15 : ℚ) / 667], (44009 : ℚ) / 118, ⟨745, 18, (54 : ℚ) / 59⟩⟩,
  ⟨6, 8, 84035, (7563150000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 447, (20 : ℚ) / 1341, (7 : ℚ) / 352], (3709 : ℚ) / 10, ⟨741, 18, (4 : ℚ) / 5⟩⟩,
  ⟨6, 8, 75625, (6806250000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (7 : ℚ) / 892, (7 : ℚ) / 669, (28 : ℚ) / 2007, (29 : ℚ) / 1559], (61091 : ℚ) / 166, ⟨736, 18, (3 : ℚ) / 83⟩⟩,
  ⟨6, 8, 75625, (6806250000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (4 : ℚ) / 709, (13 : ℚ) / 1728, (13 : ℚ) / 1296, (13 : ℚ) / 972, (13 : ℚ) / 729], (41699 : ℚ) / 114, ⟨731, 18, (32 : ℚ) / 57⟩⟩,
  ⟨6, 8, 74529, (6707610000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 731, (4 : ℚ) / 731, (16 : ℚ) / 2193, (39 : ℚ) / 4009, (52 : ℚ) / 4009, (4 : ℚ) / 231], (42841 : ℚ) / 118, ⟨726, 18, (7 : ℚ) / 59⟩⟩,
  ⟨6, 8, 84375, (7593750000 : ℚ) / 24569, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544, (28561 : ℚ) / 484416], [(1 : ℚ) / 1923, (6 : ℚ) / 2041, (8 : ℚ) / 2041, (3 : ℚ) / 574, (2 : ℚ) / 287, (5 : ℚ) / 538, (5 : ℚ) / 392, (4 : ℚ) / 231], (44001 : ℚ) / 122, ⟨721, 18, (20 : ℚ) / 61⟩⟩,
  ⟨7, 7, 151263, (252105000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647], (60737 : ℚ) / 170, ⟨714, 18, (47 : ℚ) / 85⟩⟩,
  ⟨7, 7, 756315, (1260525000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (6 : ℚ) / 647], (26593 : ℚ) / 72, ⟨738, 18, (25 : ℚ) / 36⟩⟩,
  ⟨7, 7, 756315, (1260525000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752, (5 : ℚ) / 227], (25763 : ℚ) / 71, ⟨725, 18, (51 : ℚ) / 71⟩⟩,
  ⟨7, 7, 1240029, (2066715000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (8 : ℚ) / 651, (32 : ℚ) / 1953], (46615 : ℚ) / 128, ⟨728, 18, (23 : ℚ) / 64⟩⟩,
  ⟨7, 7, 1240029, (2066715000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 613, (12 : ℚ) / 1103, (16 : ℚ) / 1103], (78943 : ℚ) / 218, ⟨724, 18, (27 : ℚ) / 109⟩⟩,
  ⟨7, 7, 1240029, (2066715000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 874, (10 : ℚ) / 1311, (22 : ℚ) / 2163, (65 : ℚ) / 4793], (38163 : ℚ) / 106, ⟨720, 18, (3 : ℚ) / 53⟩⟩,
  ⟨7, 7, 1240029, (2066715000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (3 : ℚ) / 731, (4 : ℚ) / 731, (16 : ℚ) / 2193, (39 : ℚ) / 4009, (52 : ℚ) / 4009], (17523 : ℚ) / 49, ⟨715, 18, (11 : ℚ) / 49⟩⟩,
  ⟨7, 7, 1188495, (1980825000 : ℚ) / 271, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696, (403225 : ℚ) / 9684544], [(1 : ℚ) / 1923, (6 : ℚ) / 2041, (8 : ℚ) / 2041, (3 : ℚ) / 574, (2 : ℚ) / 287, (5 : ℚ) / 538, (5 : ℚ) / 392], (10973 : ℚ) / 31, ⟨707, 18, (29 : ℚ) / 31⟩⟩,
  ⟨8, 6, 5294205, (47647845000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752], (40719 : ℚ) / 116, ⟨702, 18, (3 : ℚ) / 58⟩⟩,
  ⟨8, 6, 6806835, (61261515000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 752], (19763 : ℚ) / 56, ⟨705, 18, (23 : ℚ) / 28⟩⟩,
  ⟨8, 6, 13640319, (122762871000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 314], (18985 : ℚ) / 54, ⟨703, 18, (4 : ℚ) / 27⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (7 : ℚ) / 786, (5 : ℚ) / 421], (51971 : ℚ) / 146, ⟨711, 18, (68 : ℚ) / 73⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (5 : ℚ) / 2009, (10 : ℚ) / 1691, (5 : ℚ) / 634, (10 : ℚ) / 951], (69371 : ℚ) / 196, ⟨707, 18, (85 : ℚ) / 98⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (2 : ℚ) / 1295, (4 : ℚ) / 967, (13 : ℚ) / 2357, (48 : ℚ) / 6527, (64 : ℚ) / 6527], (12661 : ℚ) / 36, ⟨703, 18, (7 : ℚ) / 18⟩⟩,
  ⟨8, 6, 33480783, (301327047000 : ℚ) / 1093, [(6241 : ℚ) / 11999296, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (292681 : ℚ) / 14930496, (87025 : ℚ) / 3013696], [(1 : ℚ) / 1923, (6 : ℚ) / 2041, (8 : ℚ) / 2041, (3 : ℚ) / 574, (2 : ℚ) / 287, (5 : ℚ) / 538], (8712 : ℚ) / 25, ⟨696, 18, (24 : ℚ) / 25⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[51/16, 63/16]` (`B ≤ 375.2625`). -/
theorem cells_15_G_baseLcm_i9_ok :
            cells_15_G_baseLcm_i9.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
          decide +kernel

def cells_15_G_baseLcm_i10 : List CellRow := [
  ⟨4, 10, 225, (506250 : ℚ) / 4213, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556, (10 : ℚ) / 159], (19620 : ℚ) / 53, ⟨740, 18, (20 : ℚ) / 53⟩⟩,
  ⟨4, 10, 225, (506250 : ℚ) / 4213, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556, (10 : ℚ) / 159], (19620 : ℚ) / 53, ⟨740, 18, (20 : ℚ) / 53⟩⟩,
  ⟨4, 10, 135, (303750 : ℚ) / 4213, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296, (9 : ℚ) / 64], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (9 : ℚ) / 425, (12 : ℚ) / 425, (10 : ℚ) / 159], (77905 : ℚ) / 214, ⟨728, 18, (9 : ℚ) / 107⟩⟩,
  ⟨5, 9, 179, (4027500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (49591 : ℚ) / 138, ⟨718, 18, (49 : ℚ) / 69⟩⟩,
  ⟨5, 9, 899, (20227500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (7 : ℚ) / 437], (63891 : ℚ) / 172, ⟨742, 18, (79 : ℚ) / 86⟩⟩,
  ⟨5, 9, 1530, (34425000 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257, (21 : ℚ) / 556], (26200 : ℚ) / 71, ⟨738, 18, (2 : ℚ) / 71⟩⟩,
  ⟨5, 9, 1785, (40162500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (9 : ℚ) / 425, (12 : ℚ) / 425], (20232 : ℚ) / 55, ⟨735, 18, (39 : ℚ) / 55⟩⟩,
  ⟨5, 9, 3199, (71977500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (3 : ℚ) / 212, (1 : ℚ) / 53, (4 : ℚ) / 159], (7778 : ℚ) / 21, ⟨740, 18, (16 : ℚ) / 21⟩⟩,
  ⟨5, 9, 4375, (98437500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (9 : ℚ) / 901, (12 : ℚ) / 901, (10 : ℚ) / 563, (9 : ℚ) / 380], (36353 : ℚ) / 98, ⟨741, 18, (44 : ℚ) / 49⟩⟩,
  ⟨5, 9, 4375, (98437500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (2 : ℚ) / 277, (7 : ℚ) / 727, (28 : ℚ) / 2181, (31 : ℚ) / 1811, (43 : ℚ) / 1884], (21407 : ℚ) / 58, ⟨738, 18, (5 : ℚ) / 29⟩⟩,
  ⟨5, 9, 4851, (109147500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 947, (20 : ℚ) / 2841, (15 : ℚ) / 1598, (10 : ℚ) / 799, (13 : ℚ) / 779, (17 : ℚ) / 764], (32367 : ℚ) / 88, ⟨735, 18, (27 : ℚ) / 44⟩⟩,
  ⟨5, 9, 4851, (109147500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (2 : ℚ) / 515, (8 : ℚ) / 1545, (5 : ℚ) / 724, (5 : ℚ) / 543, (20 : ℚ) / 1629, (23 : ℚ) / 1405, (27 : ℚ) / 1237], (37995 : ℚ) / 104, ⟨730, 18, (35 : ℚ) / 52⟩⟩,
  ⟨5, 9, 5625, (126562500 : ℚ) / 21073, [(87025 : ℚ) / 196672576, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056, (499849 : ℚ) / 6431296], [(1 : ℚ) / 2260, (4 : ℚ) / 1403, (16 : ℚ) / 4209, (7 : ℚ) / 1381, (27 : ℚ) / 3995, (35 : ℚ) / 3884, (35 : ℚ) / 2913, (12 : ℚ) / 749, (43 : ℚ) / 1977], (32689 : ℚ) / 90, ⟨726, 18, (19 : ℚ) / 45⟩⟩,
  ⟨6, 8, 7499, (112485000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (21332 : ℚ) / 59, ⟨723, 18, (7 : ℚ) / 59⟩⟩,
  ⟨6, 8, 13048, (195720000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (3 : ℚ) / 457, (4 : ℚ) / 457, (3 : ℚ) / 257], (44617 : ℚ) / 122, ⟨731, 18, (26 : ℚ) / 61⟩⟩,
  ⟨6, 8, 84035, (1260525000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253, (13 : ℚ) / 470], (129121 : ℚ) / 346, ⟨746, 18, (63 : ℚ) / 173⟩⟩,
  ⟨6, 8, 84035, (1260525000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (18 : ℚ) / 1153, (24 : ℚ) / 1153], (109815 : ℚ) / 296, ⟨741, 18, (147 : ℚ) / 148⟩⟩,
  ⟨6, 8, 84035, (1260525000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (5 : ℚ) / 478, (10 : ℚ) / 717, (13 : ℚ) / 699], (67933 : ℚ) / 184, ⟨738, 18, (37 : ℚ) / 92⟩⟩,
  ⟨6, 8, 75625, (1134375000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (5 : ℚ) / 677, (11 : ℚ) / 1117, (13 : ℚ) / 990, (9 : ℚ) / 514], (12832 : ℚ) / 35, ⟨733, 18, (9 : ℚ) / 35⟩⟩,
  ⟨6, 8, 75625, (1134375000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 938, (3 : ℚ) / 422, (2 : ℚ) / 211, (8 : ℚ) / 633, (32 : ℚ) / 1899], (35011 : ℚ) / 96, ⟨729, 18, (19 : ℚ) / 48⟩⟩,
  ⟨6, 8, 74529, (1117935000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (6 : ℚ) / 1543, (5 : ℚ) / 964, (5 : ℚ) / 723, (9 : ℚ) / 976, (3 : ℚ) / 244, (1 : ℚ) / 61], (118101 : ℚ) / 326, ⟨724, 18, (89 : ℚ) / 163⟩⟩,
  ⟨6, 8, 84375, (1265625000 : ℚ) / 7027, [(87025 : ℚ) / 196672576, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776, (112225 : ℚ) / 2005056], [(1 : ℚ) / 2260, (4 : ℚ) / 1403, (16 : ℚ) / 4209, (7 : ℚ) / 1381, (27 : ℚ) / 3995, (35 : ℚ) / 3884, (35 : ℚ) / 2913, (12 : ℚ) / 749], (56881 : ℚ) / 158, ⟨720, 18, (1 : ℚ) / 79⟩⟩,
  ⟨7, 7, 151263, (13613670000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253], (32029 : ℚ) / 90, ⟨711, 18, (34 : ℚ) / 45⟩⟩,
  ⟨7, 7, 756315, (68068350000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (11 : ℚ) / 1253], (50041 : ℚ) / 136, ⟨735, 18, (61 : ℚ) / 68⟩⟩,
  ⟨7, 7, 756315, (68068350000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913, (29 : ℚ) / 1420], (26398 : ℚ) / 73, ⟨723, 18, (17 : ℚ) / 73⟩⟩,
  ⟨7, 7, 1240029, (111602610000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 605, (28 : ℚ) / 1815], (15617 : ℚ) / 43, ⟨726, 18, (16 : ℚ) / 43⟩⟩,
  ⟨7, 7, 1240029, (111602610000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (10 : ℚ) / 1291, (5 : ℚ) / 484, (5 : ℚ) / 363], (52763 : ℚ) / 146, ⟨722, 18, (57 : ℚ) / 73⟩⟩,
  ⟨7, 7, 1240029, (111602610000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 916, (5 : ℚ) / 687, (20 : ℚ) / 2061, (7 : ℚ) / 541], (17977 : ℚ) / 50, ⟨719, 18, (2 : ℚ) / 25⟩⟩,
  ⟨7, 7, 1240029, (111602610000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 1273, (9 : ℚ) / 1718, (6 : ℚ) / 859, (8 : ℚ) / 859, (17 : ℚ) / 1369], (13222 : ℚ) / 37, ⟨714, 18, (26 : ℚ) / 37⟩⟩,
  ⟨7, 7, 1188495, (106964550000 : ℚ) / 21089, [(87025 : ℚ) / 196672576, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256, (99225 : ℚ) / 2483776], [(1 : ℚ) / 2260, (4 : ℚ) / 1403, (16 : ℚ) / 4209, (7 : ℚ) / 1381, (27 : ℚ) / 3995, (35 : ℚ) / 3884, (35 : ℚ) / 2913], (9559 : ℚ) / 27, ⟨708, 18, (2 : ℚ) / 27⟩⟩,
  ⟨8, 6, 5294205, (3529470000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (26031 : ℚ) / 74, ⟨703, 18, (20 : ℚ) / 37⟩⟩,
  ⟨8, 6, 6806835, (4537890000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (6 : ℚ) / 913], (10256 : ℚ) / 29, ⟨707, 18, (9 : ℚ) / 29⟩⟩,
  ⟨8, 6, 13640319, (9093546000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (4 : ℚ) / 823, (7 : ℚ) / 456], (63451 : ℚ) / 180, ⟨705, 18, (1 : ℚ) / 90⟩⟩,
  ⟨8, 6, 33480783, (22320522000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (5 : ℚ) / 1414, (7 : ℚ) / 808, (7 : ℚ) / 606], (47129 : ℚ) / 132, ⟨714, 18, (5 : ℚ) / 66⟩⟩,
  ⟨8, 6, 33480783, (22320522000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (128881 : ℚ) / 28302400, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (5 : ℚ) / 2009, (6 : ℚ) / 1039, (6 : ℚ) / 779, (8 : ℚ) / 779], (49007 : ℚ) / 138, ⟨710, 18, (17 : ℚ) / 69⟩⟩,
  ⟨8, 6, 33480783, (22320522000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (74529 : ℚ) / 36096064, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (2 : ℚ) / 1233, (8 : ℚ) / 1977, (3 : ℚ) / 556, (1 : ℚ) / 139, (4 : ℚ) / 417], (33889 : ℚ) / 96, ⟨706, 18, (1 : ℚ) / 48⟩⟩,
  ⟨8, 6, 33480783, (22320522000 : ℚ) / 83, [(87025 : ℚ) / 196672576, (128881 : ℚ) / 28302400, (734449 : ℚ) / 90782784, (3721 : ℚ) / 287296, (1168561 : ℚ) / 59845696, (1380625 : ℚ) / 48776256], [(1 : ℚ) / 2260, (5 : ℚ) / 1731, (5 : ℚ) / 1298, (3 : ℚ) / 584, (1 : ℚ) / 146, (2 : ℚ) / 219], (37817 : ℚ) / 108, ⟨700, 18, (17 : ℚ) / 54⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[63/16, 15/2]` (`B ≤ 373.1821`). -/
theorem cells_15_G_baseLcm_i10_ok :
            cells_15_G_baseLcm_i10.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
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
  ⟨(45 : ℚ) / 16, (51 : ℚ) / 16, cells_15_G_baseLcm_i8⟩,
  ⟨(51 : ℚ) / 16, (63 : ℚ) / 16, cells_15_G_baseLcm_i9⟩,
  ⟨(63 : ℚ) / 16, (15 : ℚ) / 2, cells_15_G_baseLcm_i10⟩
]

theorem tables_15_G_baseLcm_cover :
    checkWCover 15 (tables_15_G_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_15_G_baseLcm_all_ok :
    ∀ t ∈ tables_15_G_baseLcm, t.rows.all (checkCellRow 15 B_scen_15_G_baseLcm) = true := by
  intro t ht
  simp only [tables_15_G_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact cells_15_G_baseLcm_i10_ok

    /-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `G/baseLcm/p_gt_16`
    (`D = 720720`, `B_scen = 375.3073`, `B_target = 375.3193`,
    `72` primes in `[17..401]`). -/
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
        376 32 212 10000 modulus_15_G_baseLcm_p_gt_16 primes_15_G_baseLcm_p_gt_16_primeCert_ok le_rfl B_scen_le_target_15_G_baseLcm
        strictDmaxCells_ok_15 tables_15_G_baseLcm_cover tables_15_G_baseLcm_all_ok hD hq
        F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

    /-- End-to-end `LonelyRunnerPosInt 15` W-sliced `PB → PD` endpoint for `G/baseLcm/p_ge_181`
    (`D = 720720`, `B_scen = 375.3073`, `B_target = 375.3193`,
    `62` primes in `[181..563]`). -/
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
        376 1 68 100 modulus_15_G_baseLcm_p_ge_181 primes_15_G_baseLcm_p_ge_181_primeCert_ok le_rfl B_scen_le_target_15_G_baseLcm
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

theorem capAudit_15_r5_a10 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 5 10 = some 3199 := by
  decide +kernel

theorem capAudit_15_r6_a7 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 6 7 = some 7499 := by
  decide +kernel

theorem capAudit_15_r6_a8 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 6 8 = some 13048 := by
  decide +kernel

theorem capAudit_15_r6_a9 : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 6 9 = some 84035 := by
  decide +kernel

/- Total representative surviving-orbit pivot-inverse audits verified at `n = 15`: `6`. -/
end OrbitAudits

end LonelyRunner.StagedCellsW16
