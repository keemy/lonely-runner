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

set_option exponentiation.threshold 4096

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

/-! ### `n = 6` (`k = 7`) Track `P` / `baseLcm` (`D = 420`, `B_scen = 31.1831`, `B_target = 31.8473`, `1` intervals) -/

section Track_6_P_baseLcm

def B_scen_6_P_baseLcm : ℚ := (2214 : ℚ) / 71
def B_target_6_P_baseLcm : ℚ := (318473 : ℚ) / 10000
theorem B_scen_le_target_6_P_baseLcm : B_scen_6_P_baseLcm ≤ B_target_6_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_7` (`9` primes, `[11..41]`). -/
def primes_6_P_baseLcm_p_gt_7 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41
]
def NQ_6_P_baseLcm_p_gt_7 : ℕ := 1448810778701
def modulus_6_P_baseLcm_p_gt_7 : ℕ := 608500527054420

theorem primes_6_P_baseLcm_p_gt_7_prod_eq : (primes_6_P_baseLcm_p_gt_7.prod : ℕ) = NQ_6_P_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_P_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 32 1 15 100 modulus_6_P_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_p_gt_7 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_p_gt_7 32 1 15 100 modulus_6_P_baseLcm_p_gt_7
    primes_6_P_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B43` (`7` primes, `[43..71]`). -/
def primes_6_P_baseLcm_B43 : List ℕ := [
  43, 47, 53, 59, 61, 67, 71
]
def NQ_6_P_baseLcm_B43 : ℕ := 1833822011059
def modulus_6_P_baseLcm_B43 : ℕ := 770205244644780

theorem primes_6_P_baseLcm_B43_prod_eq : (primes_6_P_baseLcm_B43.prod : ℕ) = NQ_6_P_baseLcm_B43 := by decide +kernel

theorem primes_6_P_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 32 1 15 100 modulus_6_P_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_P_baseLcm_B43 :
    (B_target_6_P_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_P_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_P_baseLcm primes_6_P_baseLcm_B43 32 1 15 100 modulus_6_P_baseLcm_B43
    primes_6_P_baseLcm_B43_primeCert_ok).2.2.2

def cells_6_P_baseLcm_i0 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(36 : ℚ) / 5929, (2500 : ℚ) / 47089, (4 : ℚ) / 49, (1156 : ℚ) / 5929, (25 : ℚ) / 49], [(4 : ℚ) / 659, (9 : ℚ) / 278, (6 : ℚ) / 139, (17 : ℚ) / 150, (29 : ℚ) / 92], (2214 : ℚ) / 71, ⟨62, 18, (26 : ℚ) / 71⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/1]` (`B ≤ 31.1831`). -/
theorem cells_6_P_baseLcm_i0_ok :
            cells_6_P_baseLcm_i0.all (checkCellRow 6 B_scen_6_P_baseLcm) = true := by
          decide +kernel

def prevCells_6_P_baseLcm_i0_s5 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(36 : ℚ) / 5929, (484 : ℚ) / 14161, (2916 : ℚ) / 41209, (4356 : ℚ) / 25921, (25 : ℚ) / 49], [(4 : ℚ) / 659, (12 : ℚ) / 433, (16 : ℚ) / 433, (25 : ℚ) / 257, (13 : ℚ) / 38], (2263 : ℚ) / 70, ⟨64, 18, (23 : ℚ) / 35⟩⟩
]

theorem prevCells_6_P_baseLcm_i0_s5_ok :
    prevCells_6_P_baseLcm_i0_s5.all (checkCellRow 6 ((2263 : ℚ) / 70)) = true := by
  decide +kernel

def lam_6_P_baseLcm_i0_s5 : List (ℕ × ℚ) := [(0, (4834298 : ℚ))]

theorem lam_6_P_baseLcm_i0_s5_ok :
    prevCells_6_P_baseLcm_i0_s5.all (checkCellLambdaRow lam_6_P_baseLcm_i0_s5) = true := by
  decide +kernel

def B_prior_6_P_baseLcm_i0_s5 : ℚ := (2263 : ℚ) / 70

def pdW_6_P_baseLcm_i0_s5 : List PddWitness := [
  ⟨2, 3, 9, (1 : ℚ), ⟨61, 18, (2 : ℚ) / 41⟩, 33, 1, 67, 100⟩,
  ⟨2, 4, 9, (1 : ℚ), ⟨56, 18, (21 : ℚ) / 53⟩, 33, 1, 67, 100⟩,
  ⟨3, 2, 4, (1 : ℚ), ⟨59, 18, (31 : ℚ) / 49⟩, 33, 1, 67, 100⟩,
  ⟨3, 3, 4, (2 : ℚ), ⟨56, 18, (37 : ℚ) / 60⟩, 33, 1, 67, 100⟩,
  ⟨4, 2, 2, (1 : ℚ), ⟨58, 18, (28 : ℚ) / 59⟩, 33, 1, 67, 100⟩
]

theorem pdW_6_P_baseLcm_i0_s5_ok :
    pdW_6_P_baseLcm_i0_s5.all (checkPddWitnessRow 6 B_prior_6_P_baseLcm_i0_s5 StagedCellsLow.sharpM_6 lam_6_P_baseLcm_i0_s5 NQ_6_P_baseLcm_p_gt_7 facsBase_6) = true := by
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
(`D = 420`, `B_scen = 31.1831`, `B_target = 31.8473`,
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
    32 1 15 100 modulus_6_P_baseLcm_p_gt_7 primes_6_P_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `P/baseLcm/B43`
(`D = 420`, `B_scen = 31.1831`, `B_target = 31.8473`,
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
    32 1 15 100 modulus_6_P_baseLcm_B43 primes_6_P_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_6 tables_6_P_baseLcm_cover tables_6_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_6_P_baseLcm

/-! ### `n = 6` (`k = 7`) Track `B` / `baseLcm` (`D = 420`, `B_scen = 30.1664`, `B_target = 30.167`, `1` intervals) -/

section Track_6_B_baseLcm

def B_scen_6_B_baseLcm : ℚ := (19759 : ℚ) / 655
def B_target_6_B_baseLcm : ℚ := (30167 : ℚ) / 1000
theorem B_scen_le_target_6_B_baseLcm : B_scen_6_B_baseLcm ≤ B_target_6_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_7` (`8` primes, `[11..37]`). -/
def primes_6_B_baseLcm_p_gt_7 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37
]
def NQ_6_B_baseLcm_p_gt_7 : ℕ := 35336848261
def modulus_6_B_baseLcm_p_gt_7 : ℕ := 14841476269620

theorem primes_6_B_baseLcm_p_gt_7_prod_eq : (primes_6_B_baseLcm_p_gt_7.prod : ℕ) = NQ_6_B_baseLcm_p_gt_7 := by decide +kernel

theorem primes_6_B_baseLcm_p_gt_7_primeCert_ok :
    checkPrimeCert 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7 31 4 20 100 modulus_6_B_baseLcm_p_gt_7 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_B_baseLcm_p_gt_7 :
    (B_target_6_B_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_B_baseLcm_p_gt_7.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_B_baseLcm primes_6_B_baseLcm_p_gt_7 31 4 20 100 modulus_6_B_baseLcm_p_gt_7
    primes_6_B_baseLcm_p_gt_7_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B43` (`6` primes, `[43..71]`). -/
def primes_6_B_baseLcm_B43 : List ℕ := [
  43, 47, 53, 61, 67, 71
]
def NQ_6_B_baseLcm_B43 : ℕ := 31081729001
def modulus_6_B_baseLcm_B43 : ℕ := 13054326180420

theorem primes_6_B_baseLcm_B43_prod_eq : (primes_6_B_baseLcm_B43.prod : ℕ) = NQ_6_B_baseLcm_B43 := by decide +kernel

theorem primes_6_B_baseLcm_B43_primeCert_ok :
    checkPrimeCert 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43 31 16 52 1000 modulus_6_B_baseLcm_B43 = true := by
  decide +kernel

theorem log_mul_prod_gt_6_B_baseLcm_B43 :
    (B_target_6_B_baseLcm : ℝ) < Real.log ((420 * ∏ q ∈ primes_6_B_baseLcm_B43.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 420 B_target_6_B_baseLcm primes_6_B_baseLcm_B43 31 16 52 1000 modulus_6_B_baseLcm_B43
    primes_6_B_baseLcm_B43_primeCert_ok).2.2.2

def cells_6_B_baseLcm_i0 : List CellRow := [
  ⟨0, 5, 1, (144 : ℚ) / 101, [(36 : ℚ) / 5929, (676 : ℚ) / 11025, (900 : ℚ) / 8281, (1156 : ℚ) / 5929, (25 : ℚ) / 49], [(4 : ℚ) / 659, (4 : ℚ) / 91, (16 : ℚ) / 273, (22 : ℚ) / 255, (29 : ℚ) / 92], (19759 : ℚ) / 655, ⟨60, 18, (218 : ℚ) / 655⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 3/1]` (`B ≤ 30.1664`). -/
theorem cells_6_B_baseLcm_i0_ok :
            cells_6_B_baseLcm_i0.all (checkCellRow 6 B_scen_6_B_baseLcm) = true := by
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
(`D = 420`, `B_scen = 30.1664`, `B_target = 30.167`,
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
    31 4 20 100 modulus_6_B_baseLcm_p_gt_7 primes_6_B_baseLcm_p_gt_7_primeCert_ok le_rfl B_scen_le_target_6_B_baseLcm
    StagedCellsLow.allokCells_ok_6 tables_6_B_baseLcm_cover tables_6_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 6` W-sliced `PB → PD` endpoint for `B/baseLcm/B43`
(`D = 420`, `B_scen = 30.1664`, `B_target = 30.167`,
`6` primes in `[43..71]`). -/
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
    31 16 52 1000 modulus_6_B_baseLcm_B43 primes_6_B_baseLcm_B43_primeCert_ok le_rfl B_scen_le_target_6_B_baseLcm
    StagedCellsLow.allokCells_ok_6 tables_6_B_baseLcm_cover tables_6_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_6_B_baseLcm

/-! ### `n = 7` (`k = 8`) Track `P` / `baseLcm` (`D = 840`, `B_scen = 49.4006`, `B_target = 50.3095`, `1` intervals) -/

section Track_7_P_baseLcm

def B_scen_7_P_baseLcm : ℚ := (15907 : ℚ) / 322
def B_target_7_P_baseLcm : ℚ := (100619 : ℚ) / 2000
theorem B_scen_le_target_7_P_baseLcm : B_scen_7_P_baseLcm ≤ B_target_7_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_8` (`13` primes, `[11..59]`). -/
def primes_7_P_baseLcm_p_gt_8 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59
]
def NQ_7_P_baseLcm_p_gt_8 : ℕ := 9156001667401012567
def modulus_7_P_baseLcm_p_gt_8 : ℕ := 7691041400616850556280

theorem primes_7_P_baseLcm_p_gt_8_prod_eq : (primes_7_P_baseLcm_p_gt_8.prod : ℕ) = NQ_7_P_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_P_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 51 4 17 100 modulus_7_P_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_p_gt_8 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_p_gt_8 51 4 17 100 modulus_7_P_baseLcm_p_gt_8
    primes_7_P_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B47` (`11` primes, `[47..97]`). -/
def primes_7_P_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
]
def NQ_7_P_baseLcm_B47 : ℕ := 176229459935520350869
def modulus_7_P_baseLcm_B47 : ℕ := 148032746345837094729960

theorem primes_7_P_baseLcm_B47_prod_eq : (primes_7_P_baseLcm_B47.prod : ℕ) = NQ_7_P_baseLcm_B47 := by decide +kernel

theorem primes_7_P_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 51 1 69 100 modulus_7_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B47 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B47 51 1 69 100 modulus_7_P_baseLcm_B47
    primes_7_P_baseLcm_B47_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B59` (`10` primes, `[59..103]`). -/
def primes_7_P_baseLcm_B59 : List ℕ := [
  59, 61, 67, 71, 73, 79, 89, 97, 101, 103
]
def NQ_7_P_baseLcm_B59 : ℕ := 8867175188312712319
def modulus_7_P_baseLcm_B59 : ℕ := 7448427158182678347960

theorem primes_7_P_baseLcm_B59_prod_eq : (primes_7_P_baseLcm_B59.prod : ℕ) = NQ_7_P_baseLcm_B59 := by decide +kernel

theorem primes_7_P_baseLcm_B59_primeCert_ok :
    checkPrimeCert 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59 51 16 43 1000 modulus_7_P_baseLcm_B59 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_P_baseLcm_B59 :
    (B_target_7_P_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_P_baseLcm_B59.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_P_baseLcm primes_7_P_baseLcm_B59 51 16 43 1000 modulus_7_P_baseLcm_B59
    primes_7_P_baseLcm_B59_primeCert_ok).2.2.2

def cells_7_P_baseLcm_i0 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(9 : ℚ) / 2704, (169 : ℚ) / 5776, (289 : ℚ) / 3600, (81 : ℚ) / 784, (441 : ℚ) / 1936, (9 : ℚ) / 16], [(2 : ℚ) / 601, (8 : ℚ) / 329, (19 : ℚ) / 586, (23 : ℚ) / 532, (27 : ℚ) / 217, (81 : ℚ) / 242], (15907 : ℚ) / 322, ⟨98, 18, (129 : ℚ) / 161⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/2]` (`B ≤ 49.4006`). -/
theorem cells_7_P_baseLcm_i0_ok :
            cells_7_P_baseLcm_i0.all (checkCellRow 7 B_scen_7_P_baseLcm) = true := by
          decide +kernel

def prevCells_7_P_baseLcm_i0_s6 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(9 : ℚ) / 2704, (169 : ℚ) / 5776, (1089 : ℚ) / 15376, (289 : ℚ) / 3600, (1681 : ℚ) / 8464, (9 : ℚ) / 16], [(2 : ℚ) / 601, (7 : ℚ) / 374, (14 : ℚ) / 561, (19 : ℚ) / 571, (11 : ℚ) / 93, (131 : ℚ) / 360], (3070 : ℚ) / 59, ⟨104, 18, (4 : ℚ) / 59⟩⟩
]

theorem prevCells_7_P_baseLcm_i0_s6_ok :
    prevCells_7_P_baseLcm_i0_s6.all (checkCellRow 7 ((3070 : ℚ) / 59)) = true := by
  decide +kernel

def lam_7_P_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (449217680 : ℚ))]

theorem lam_7_P_baseLcm_i0_s6_ok :
    prevCells_7_P_baseLcm_i0_s6.all (checkCellLambdaRow lam_7_P_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_7_P_baseLcm_i0_s6 : ℚ := (3070 : ℚ) / 59

def pdW_7_P_baseLcm_i0_s6 : List PddWitness := [
  ⟨3, 3, 10, (5 : ℚ), ⟨102, 18, (28 : ℚ) / 33⟩, 53, 4, 24, 100⟩,
  ⟨3, 4, 10, (4 : ℚ), ⟨97, 18, (24 : ℚ) / 59⟩, 53, 1, 96, 100⟩,
  ⟨4, 2, 4, (11 : ℚ), ⟨103, 18, (11 : ℚ) / 65⟩, 53, 16, 6, 100⟩,
  ⟨4, 3, 4, (7 : ℚ), ⟨95, 18, (37 : ℚ) / 57⟩, 53, 1, 96, 100⟩,
  ⟨5, 2, 2, (11 : ℚ), ⟨102, 18, (78 : ℚ) / 85⟩, 53, 16, 6, 100⟩
]

theorem pdW_7_P_baseLcm_i0_s6_ok :
    pdW_7_P_baseLcm_i0_s6.all (checkPddWitnessRow 7 B_prior_7_P_baseLcm_i0_s6 StagedCellsLow.sharpM_7 lam_7_P_baseLcm_i0_s6 NQ_7_P_baseLcm_p_gt_8 facsBase_7) = true := by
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
(`D = 840`, `B_scen = 49.4006`, `B_target = 50.3095`,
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
    51 4 17 100 modulus_7_P_baseLcm_p_gt_8 primes_7_P_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 840`, `B_scen = 49.4006`, `B_target = 50.3095`,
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
    51 1 69 100 modulus_7_P_baseLcm_B47 primes_7_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `P/baseLcm/B59`
(`D = 840`, `B_scen = 49.4006`, `B_target = 50.3095`,
`10` primes in `[59..103]`). -/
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
    51 16 43 1000 modulus_7_P_baseLcm_B59 primes_7_P_baseLcm_B59_primeCert_ok le_rfl B_scen_le_target_7_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_7 tables_7_P_baseLcm_cover tables_7_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_7_P_baseLcm

/-! ### `n = 7` (`k = 8`) Track `B` / `baseLcm` (`D = 840`, `B_scen = 46.7976`, `B_target = 46.8416`, `1` intervals) -/

section Track_7_B_baseLcm

def B_scen_7_B_baseLcm : ℚ := (3931 : ℚ) / 84
def B_target_7_B_baseLcm : ℚ := (29276 : ℚ) / 625
theorem B_scen_le_target_7_B_baseLcm : B_scen_7_B_baseLcm ≤ B_target_7_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_8` (`12` primes, `[11..59]`). -/
def primes_7_B_baseLcm_p_gt_8 : List ℕ := [
  11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59
]
def NQ_7_B_baseLcm_p_gt_8 : ℕ := 295354892496806857
def modulus_7_B_baseLcm_p_gt_8 : ℕ := 248098109697317759880

theorem primes_7_B_baseLcm_p_gt_8_prod_eq : (primes_7_B_baseLcm_p_gt_8.prod : ℕ) = NQ_7_B_baseLcm_p_gt_8 := by decide +kernel

theorem primes_7_B_baseLcm_p_gt_8_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8 47 1 15 100 modulus_7_B_baseLcm_p_gt_8 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_p_gt_8 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_p_gt_8.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_p_gt_8 47 1 15 100 modulus_7_B_baseLcm_p_gt_8
    primes_7_B_baseLcm_p_gt_8_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`10` primes, `[47..89]`). -/
def primes_7_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89
]
def NQ_7_B_baseLcm_B47 : ℕ := 1816798556036292277
def modulus_7_B_baseLcm_B47 : ℕ := 1526110787070485512680

theorem primes_7_B_baseLcm_B47_prod_eq : (primes_7_B_baseLcm_B47.prod : ℕ) = NQ_7_B_baseLcm_B47 := by decide +kernel

theorem primes_7_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47 47 1 15 100 modulus_7_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_B47 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B47 47 1 15 100 modulus_7_B_baseLcm_B47
    primes_7_B_baseLcm_B47_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B59` (`10` primes, `[59..101]`). -/
def primes_7_B_baseLcm_B59 : List ℕ := [
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101
]
def NQ_7_B_baseLcm_B59 : ℕ := 7145393598349078859
def modulus_7_B_baseLcm_B59 : ℕ := 6002130622613226241560

theorem primes_7_B_baseLcm_B59_prod_eq : (primes_7_B_baseLcm_B59.prod : ℕ) = NQ_7_B_baseLcm_B59 := by decide +kernel

theorem primes_7_B_baseLcm_B59_primeCert_ok :
    checkPrimeCert 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59 47 1 15 100 modulus_7_B_baseLcm_B59 = true := by
  decide +kernel

theorem log_mul_prod_gt_7_B_baseLcm_B59 :
    (B_target_7_B_baseLcm : ℝ) < Real.log ((840 * ∏ q ∈ primes_7_B_baseLcm_B59.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 840 B_target_7_B_baseLcm primes_7_B_baseLcm_B59 47 1 15 100 modulus_7_B_baseLcm_B59
    primes_7_B_baseLcm_B59_primeCert_ok).2.2.2

def cells_7_B_baseLcm_i0 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(169 : ℚ) / 41616, (729 : ℚ) / 21904, (289 : ℚ) / 3600, (1521 : ℚ) / 10000, (441 : ℚ) / 1936, (9 : ℚ) / 16], [(3 : ℚ) / 739, (13 : ℚ) / 445, (7 : ℚ) / 149, (11 : ℚ) / 174, (22 : ℚ) / 261, (81 : ℚ) / 242], (3931 : ℚ) / 84, ⟨93, 18, (25 : ℚ) / 42⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/2]` (`B ≤ 46.7976`). -/
theorem cells_7_B_baseLcm_i0_ok :
            cells_7_B_baseLcm_i0.all (checkCellRow 7 B_scen_7_B_baseLcm) = true := by
          decide +kernel

def prevCells_7_B_baseLcm_i0_s2 : List CellRow := [
  ⟨0, 6, 1, (196 : ℚ) / 157, [(169 : ℚ) / 41616, (169 : ℚ) / 5776, (289 : ℚ) / 3600, (1521 : ℚ) / 10000, (441 : ℚ) / 1936, (9 : ℚ) / 16], [(3 : ℚ) / 739, (10 : ℚ) / 397, (7 : ℚ) / 145, (15 : ℚ) / 233, (20 : ℚ) / 233, (81 : ℚ) / 242], (4003 : ℚ) / 85, ⟨94, 18, (16 : ℚ) / 85⟩⟩
]

theorem prevCells_7_B_baseLcm_i0_s2_ok :
    prevCells_7_B_baseLcm_i0_s2.all (checkCellRow 7 ((4003 : ℚ) / 85)) = true := by
  decide +kernel

def lam_7_B_baseLcm_i0_s2 : List (ℕ × ℚ) := [(0, (109522813 : ℚ))]

theorem lam_7_B_baseLcm_i0_s2_ok :
    prevCells_7_B_baseLcm_i0_s2.all (checkCellLambdaRow lam_7_B_baseLcm_i0_s2) = true := by
  decide +kernel

def dmaxW_7_B_baseLcm_i0_s2 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 5, 11, 2, (729 : ℚ) / 21904, (1 : ℚ), ⟨86, 18, (1 : ℚ) / 7⟩⟩
]

theorem dmaxW_7_B_baseLcm_i0_s2_ok :
    dmaxW_7_B_baseLcm_i0_s2.all (checkDmaxWitnessCellRow 7 (GcdShiftGen.dmaxTable 7) StagedCellsLow.sharpM_7 B_target_7_B_baseLcm lam_7_B_baseLcm_i0_s2) = true := by
  decide +kernel

def B_prior_7_B_baseLcm_i0_s2 : ℚ := (4003 : ℚ) / 85

def pdW_7_B_baseLcm_i0_s2 : List PddWitness := [
  ⟨2, 3, 11, (9 : ℚ) / 4, ⟨94, 18, (5 : ℚ) / 43⟩, 48, 4, 226, 1000⟩,
  ⟨2, 4, 11, (2 : ℚ), ⟨89, 18, (82 : ℚ) / 91⟩, 48, 1, 90, 100⟩
]

theorem pdW_7_B_baseLcm_i0_s2_ok :
    pdW_7_B_baseLcm_i0_s2.all (checkPddWitnessRow 7 B_prior_7_B_baseLcm_i0_s2 StagedCellsLow.sharpM_7 lam_7_B_baseLcm_i0_s2 NQ_7_B_baseLcm_p_gt_8 facsBase_7) = true := by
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
(`D = 840`, `B_scen = 46.7976`, `B_target = 46.8416`,
`12` primes in `[11..59]`). -/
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
    47 1 15 100 modulus_7_B_baseLcm_p_gt_8 primes_7_B_baseLcm_p_gt_8_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 840`, `B_scen = 46.7976`, `B_target = 46.8416`,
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
    47 1 15 100 modulus_7_B_baseLcm_B47 primes_7_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 7` W-sliced `PB → PD` endpoint for `B/baseLcm/B59`
(`D = 840`, `B_scen = 46.7976`, `B_target = 46.8416`,
`10` primes in `[59..101]`). -/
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
    47 1 15 100 modulus_7_B_baseLcm_B59 primes_7_B_baseLcm_B59_primeCert_ok le_rfl B_scen_le_target_7_B_baseLcm
    StagedCellsLow.allokCells_ok_7 tables_7_B_baseLcm_cover tables_7_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_7_B_baseLcm

/-! ### `n = 8` (`k = 9`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 69.3151`, `B_target = 73.3147`, `5` intervals) -/

section Track_8_P_baseLcm

def B_scen_8_P_baseLcm : ℚ := (5060 : ℚ) / 73
def B_target_8_P_baseLcm : ℚ := (733147 : ℚ) / 10000
theorem B_scen_le_target_8_P_baseLcm : B_scen_8_P_baseLcm ≤ B_target_8_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_9` (`18` primes, `[11..83]`). -/
def primes_8_P_baseLcm_p_gt_9 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73,
  79, 83
]
def NQ_8_P_baseLcm_p_gt_9 : ℕ := 29575250906896550537721375193
def modulus_8_P_baseLcm_p_gt_9 : ℕ := 74529632285379307355057865486360

theorem primes_8_P_baseLcm_p_gt_9_prod_eq : (primes_8_P_baseLcm_p_gt_9.prod : ℕ) = NQ_8_P_baseLcm_p_gt_9 := by decide +kernel

theorem primes_8_P_baseLcm_p_gt_9_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 74 4 17 100 modulus_8_P_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_p_gt_9 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_p_gt_9 74 4 17 100 modulus_8_P_baseLcm_p_gt_9
    primes_8_P_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B53` (`15` primes, `[53..113]`). -/
def primes_8_P_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113
]
def NQ_8_P_baseLcm_B53 : ℕ := 51407675872168960728167564239
def modulus_8_P_baseLcm_B53 : ℕ := 129547343197865781034982261882280

theorem primes_8_P_baseLcm_B53_prod_eq : (primes_8_P_baseLcm_B53.prod : ℕ) = NQ_8_P_baseLcm_B53 := by decide +kernel

theorem primes_8_P_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 74 1 68 100 modulus_8_P_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B53 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B53 74 1 68 100 modulus_8_P_baseLcm_B53
    primes_8_P_baseLcm_B53_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B73` (`14` primes, `[73..149]`). -/
def primes_8_P_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149
]
def NQ_8_P_baseLcm_B73 : ℕ := 27571603250592517373406392827
def modulus_8_P_baseLcm_B73 : ℕ := 69480440191493143780984109924040

theorem primes_8_P_baseLcm_B73_prod_eq : (primes_8_P_baseLcm_B73.prod : ℕ) = NQ_8_P_baseLcm_B73 := by decide +kernel

theorem primes_8_P_baseLcm_B73_primeCert_ok :
    checkPrimeCert 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 74 64 6853 640000 modulus_8_P_baseLcm_B73 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_P_baseLcm_B73 :
    (B_target_8_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_P_baseLcm_B73.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_P_baseLcm primes_8_P_baseLcm_B73 74 64 6853 640000 modulus_8_P_baseLcm_B73
    primes_8_P_baseLcm_B73_primeCert_ok).2.2.2

def cells_8_P_baseLcm_i0 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(676 : ℚ) / 281961, (3364 : ℚ) / 149769, (1444 : ℚ) / 23409, (196 : ℚ) / 2025, (2116 : ℚ) / 13689, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (7 : ℚ) / 349, (5 : ℚ) / 157, (11 : ℚ) / 259, (13 : ℚ) / 225, (21 : ℚ) / 209, (57 : ℚ) / 163], (2009 : ℚ) / 29, ⟨138, 18, (16 : ℚ) / 29⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/8]` (`B ≤ 69.2759`). -/
theorem cells_8_P_baseLcm_i0_ok :
            cells_8_P_baseLcm_i0.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i1 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(676 : ℚ) / 281961, (3364 : ℚ) / 149769, (1444 : ℚ) / 23409, (196 : ℚ) / 2025, (2116 : ℚ) / 13689, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (7 : ℚ) / 349, (5 : ℚ) / 157, (11 : ℚ) / 259, (13 : ℚ) / 225, (21 : ℚ) / 209, (57 : ℚ) / 163], (2009 : ℚ) / 29, ⟨138, 18, (16 : ℚ) / 29⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/8, 3/4]` (`B ≤ 69.2759`). -/
theorem cells_8_P_baseLcm_i1_ok :
            cells_8_P_baseLcm_i1.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i2 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(676 : ℚ) / 281961, (3364 : ℚ) / 149769, (1444 : ℚ) / 23409, (196 : ℚ) / 2025, (2116 : ℚ) / 13689, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (7 : ℚ) / 349, (5 : ℚ) / 157, (11 : ℚ) / 259, (13 : ℚ) / 225, (21 : ℚ) / 209, (57 : ℚ) / 163], (2009 : ℚ) / 29, ⟨138, 18, (16 : ℚ) / 29⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[3/4, 7/8]` (`B ≤ 69.2759`). -/
theorem cells_8_P_baseLcm_i2_ok :
            cells_8_P_baseLcm_i2.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i3 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(676 : ℚ) / 281961, (3364 : ℚ) / 149769, (5476 : ℚ) / 99225, (196 : ℚ) / 2025, (2116 : ℚ) / 13689, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (7 : ℚ) / 349, (5 : ℚ) / 157, (11 : ℚ) / 259, (13 : ℚ) / 225, (21 : ℚ) / 209, (57 : ℚ) / 163], (2009 : ℚ) / 29, ⟨138, 18, (16 : ℚ) / 29⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 69.2759`). -/
theorem cells_8_P_baseLcm_i3_ok :
            cells_8_P_baseLcm_i3.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def cells_8_P_baseLcm_i4 : List CellRow := [
  ⟨0, 7, 1, (2560 : ℚ) / 2553, [(676 : ℚ) / 281961, (100 : ℚ) / 3969, (4 : ℚ) / 81, (6724 : ℚ) / 77841, (8836 : ℚ) / 50625, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (3 : ℚ) / 149, (4 : ℚ) / 149, (25 : ℚ) / 676, (6 : ℚ) / 83, (8 : ℚ) / 83, (57 : ℚ) / 163], (5060 : ℚ) / 73, ⟨138, 18, (46 : ℚ) / 73⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 4/1]` (`B ≤ 69.3151`). -/
theorem cells_8_P_baseLcm_i4_ok :
            cells_8_P_baseLcm_i4.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
          decide +kernel

def prevCells_8_P_baseLcm_i4_s6 : List CellRow := [
  ⟨0, 7, 1, (2560 : ℚ) / 2553, [(676 : ℚ) / 281961, (676 : ℚ) / 42849, (4900 : ℚ) / 110889, (6724 : ℚ) / 77841, (7396 : ℚ) / 68121, (9604 : ℚ) / 42849, (49 : ℚ) / 81], [(4 : ℚ) / 1669, (4 : ℚ) / 299, (13 : ℚ) / 576, (13 : ℚ) / 432, (13 : ℚ) / 324, (26 : ℚ) / 225, (59 : ℚ) / 155], (8261 : ℚ) / 112, ⟨147, 18, (29 : ℚ) / 56⟩⟩
]

theorem prevCells_8_P_baseLcm_i4_s6_ok :
    prevCells_8_P_baseLcm_i4_s6.all (checkCellRow 8 ((8261 : ℚ) / 112)) = true := by
  decide +kernel

def lam_8_P_baseLcm_i4_s6 : List (ℕ × ℚ) := [(0, (26020616534 : ℚ))]

theorem lam_8_P_baseLcm_i4_s6_ok :
    prevCells_8_P_baseLcm_i4_s6.all (checkCellLambdaRow lam_8_P_baseLcm_i4_s6) = true := by
  decide +kernel

def dmaxW_8_P_baseLcm_i4_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 6, 14, 2, (100 : ℚ) / 3969, (1 : ℚ), ⟨135, 18, (9 : ℚ) / 16⟩⟩,
  ⟨3, 5, 12, 12, (4 : ℚ) / 81, (1 : ℚ), ⟨142, 18, (49 : ℚ) / 53⟩⟩
]

theorem dmaxW_8_P_baseLcm_i4_s6_ok :
    dmaxW_8_P_baseLcm_i4_s6.all (checkDmaxWitnessCellRow 8 (GcdShiftGen.dmaxTable 8) StagedCellsLow.sharpM_8 B_target_8_P_baseLcm lam_8_P_baseLcm_i4_s6) = true := by
  decide +kernel

def B_prior_8_P_baseLcm_i4_s6 : ℚ := (8261 : ℚ) / 112

def pdW_8_P_baseLcm_i4_s6 : List PddWitness := [
  ⟨2, 4, 14, (3 : ℚ), ⟨146, 18, (23 : ℚ) / 86⟩, 74, 1, 24, 100⟩,
  ⟨2, 5, 14, (3 : ℚ), ⟨143, 18, (38 : ℚ) / 83⟩, 74, 1, 24, 100⟩,
  ⟨3, 3, 12, (5 : ℚ), ⟨143, 18, (5 : ℚ) / 21⟩, 74, 1, 24, 100⟩,
  ⟨3, 4, 12, (4 : ℚ), ⟨137, 18, (1 : ℚ) / 30⟩, 74, 1, 24, 100⟩,
  ⟨5, 2, 7, (11 : ℚ), ⟨144, 18, (69 : ℚ) / 208⟩, 74, 1, 24, 100⟩,
  ⟨5, 3, 7, (9 : ℚ), ⟨137, 18, (44 : ℚ) / 79⟩, 74, 1, 24, 100⟩,
  ⟨6, 2, 2, (13 : ℚ), ⟨142, 18, (3 : ℚ) / 73⟩, 74, 1, 24, 100⟩
]

theorem pdW_8_P_baseLcm_i4_s6_ok :
    pdW_8_P_baseLcm_i4_s6.all (checkPddWitnessRow 8 B_prior_8_P_baseLcm_i4_s6 StagedCellsLow.sharpM_8 lam_8_P_baseLcm_i4_s6 NQ_8_P_baseLcm_p_gt_9 facsBase_8) = true := by
  decide +kernel

def tables_8_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 8, cells_8_P_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 8, (3 : ℚ) / 4, cells_8_P_baseLcm_i1⟩,
  ⟨(3 : ℚ) / 4, (7 : ℚ) / 8, cells_8_P_baseLcm_i2⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_8_P_baseLcm_i3⟩,
  ⟨(1 : ℚ), (4 : ℚ), cells_8_P_baseLcm_i4⟩
]

theorem tables_8_P_baseLcm_cover :
    checkWCover 8 (tables_8_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_8_P_baseLcm_all_ok :
    ∀ t ∈ tables_8_P_baseLcm, t.rows.all (checkCellRow 8 B_scen_8_P_baseLcm) = true := by
  intro t ht
  simp only [tables_8_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_8_P_baseLcm_i0_ok
  · exact cells_8_P_baseLcm_i1_ok
  · exact cells_8_P_baseLcm_i2_ok
  · exact cells_8_P_baseLcm_i3_ok
  · exact cells_8_P_baseLcm_i4_ok

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_9`
(`D = 2520`, `B_scen = 69.3151`, `B_target = 73.3147`,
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
    74 4 17 100 modulus_8_P_baseLcm_p_gt_9 primes_8_P_baseLcm_p_gt_9_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B53`
(`D = 2520`, `B_scen = 69.3151`, `B_target = 73.3147`,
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
    74 1 68 100 modulus_8_P_baseLcm_B53 primes_8_P_baseLcm_B53_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `P/baseLcm/B73`
(`D = 2520`, `B_scen = 69.3151`, `B_target = 73.3147`,
`14` primes in `[73..149]`). -/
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
    74 64 6853 640000 modulus_8_P_baseLcm_B73 primes_8_P_baseLcm_B73_primeCert_ok le_rfl B_scen_le_target_8_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_8 tables_8_P_baseLcm_cover tables_8_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_8_P_baseLcm

/-! ### `n = 8` (`k = 9`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 68.225`, `B_target = 68.2743`, `2` intervals) -/

section Track_8_B_baseLcm

def B_scen_8_B_baseLcm : ℚ := (2729 : ℚ) / 40
def B_target_8_B_baseLcm : ℚ := (682743 : ℚ) / 10000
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
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9 69 4 18 100 modulus_8_B_baseLcm_p_gt_9 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_p_gt_9 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_p_gt_9.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_p_gt_9 69 4 18 100 modulus_8_B_baseLcm_p_gt_9
    primes_8_B_baseLcm_p_gt_9_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B53` (`14` primes, `[53..109]`). -/
def primes_8_B_baseLcm_B53 : List ℕ := [
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109
]
def NQ_8_B_baseLcm_B53 : ℕ := 454935184709459829452810303
def modulus_8_B_baseLcm_B53 : ℕ := 1146436665467838770221081963560

theorem primes_8_B_baseLcm_B53_prod_eq : (primes_8_B_baseLcm_B53.prod : ℕ) = NQ_8_B_baseLcm_B53 := by decide +kernel

theorem primes_8_B_baseLcm_B53_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53 69 1 72 100 modulus_8_B_baseLcm_B53 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_B53 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_B53.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B53 69 1 72 100 modulus_8_B_baseLcm_B53
    primes_8_B_baseLcm_B53_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B73` (`13` primes, `[73..139]`). -/
def primes_8_B_baseLcm_B73 : List ℕ := [
  73, 79, 83, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139
]
def NQ_8_B_baseLcm_B73 : ℕ := 185044317118070586398700623
def modulus_8_B_baseLcm_B73 : ℕ := 466311679137537877724725569960

theorem primes_8_B_baseLcm_B73_prod_eq : (primes_8_B_baseLcm_B73.prod : ℕ) = NQ_8_B_baseLcm_B73 := by decide +kernel

theorem primes_8_B_baseLcm_B73_primeCert_ok :
    checkPrimeCert 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B73 69 16 45 1000 modulus_8_B_baseLcm_B73 = true := by
  decide +kernel

theorem log_mul_prod_gt_8_B_baseLcm_B73 :
    (B_target_8_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_8_B_baseLcm_B73.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_8_B_baseLcm primes_8_B_baseLcm_B73 69 16 45 1000 modulus_8_B_baseLcm_B73
    primes_8_B_baseLcm_B73_primeCert_ok).2.2.2

def cells_8_B_baseLcm_i0 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(196 : ℚ) / 68121, (100 : ℚ) / 3969, (5476 : ℚ) / 99225, (196 : ℚ) / 2025, (8836 : ℚ) / 50625, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(3 : ℚ) / 1043, (11 : ℚ) / 493, (14 : ℚ) / 467, (21 : ℚ) / 505, (31 : ℚ) / 457, (71 : ℚ) / 785, (57 : ℚ) / 163], (2729 : ℚ) / 40, ⟨136, 18, (9 : ℚ) / 20⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/4]` (`B ≤ 68.225`). -/
theorem cells_8_B_baseLcm_i0_ok :
            cells_8_B_baseLcm_i0.all (checkCellRow 8 B_scen_8_B_baseLcm) = true := by
          decide +kernel

def prevCells_8_B_baseLcm_i0_s5 : List CellRow := [
  ⟨0, 7, 1, (64 : ℚ) / 57, [(196 : ℚ) / 68121, (3364 : ℚ) / 149769, (5476 : ℚ) / 99225, (196 : ℚ) / 2025, (2116 : ℚ) / 13689, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(3 : ℚ) / 1043, (12 : ℚ) / 613, (5 : ℚ) / 157, (11 : ℚ) / 259, (13 : ℚ) / 225, (21 : ℚ) / 209, (57 : ℚ) / 163], (11738 : ℚ) / 171, ⟨137, 18, (49 : ℚ) / 171⟩⟩
]

theorem prevCells_8_B_baseLcm_i0_s5_ok :
    prevCells_8_B_baseLcm_i0_s5.all (checkCellRow 8 ((11738 : ℚ) / 171)) = true := by
  decide +kernel

def lam_8_B_baseLcm_i0_s5 : List (ℕ × ℚ) := [(0, (6467819854 : ℚ))]

theorem lam_8_B_baseLcm_i0_s5_ok :
    prevCells_8_B_baseLcm_i0_s5.all (checkCellLambdaRow lam_8_B_baseLcm_i0_s5) = true := by
  decide +kernel

def dmaxW_8_B_baseLcm_i0_s5 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 6, 14, 2, (100 : ℚ) / 3969, (1 : ℚ), ⟨124, 18, (26 : ℚ) / 61⟩⟩
]

theorem dmaxW_8_B_baseLcm_i0_s5_ok :
    dmaxW_8_B_baseLcm_i0_s5.all (checkDmaxWitnessCellRow 8 (GcdShiftGen.dmaxTable 8) StagedCellsLow.sharpM_8 B_target_8_B_baseLcm lam_8_B_baseLcm_i0_s5) = true := by
  decide +kernel

def B_prior_8_B_baseLcm_i0_s5 : ℚ := (11738 : ℚ) / 171

def pdW_8_B_baseLcm_i0_s5 : List PddWitness := [
  ⟨2, 4, 14, (3 : ℚ), ⟨135, 18, (11 : ℚ) / 84⟩, 69, 1, 35, 100⟩,
  ⟨2, 5, 14, (3 : ℚ), ⟨132, 18, (9 : ℚ) / 28⟩, 69, 1, 35, 100⟩,
  ⟨5, 2, 7, (11 : ℚ), ⟨133, 18, (9 : ℚ) / 46⟩, 69, 1, 35, 100⟩,
  ⟨5, 3, 7, (10 : ℚ), ⟨127, 18, (1 : ℚ) / 19⟩, 69, 1, 35, 100⟩
]

theorem pdW_8_B_baseLcm_i0_s5_ok :
    pdW_8_B_baseLcm_i0_s5.all (checkPddWitnessRow 8 B_prior_8_B_baseLcm_i0_s5 StagedCellsLow.sharpM_8 lam_8_B_baseLcm_i0_s5 NQ_8_B_baseLcm_p_gt_9 facsBase_8) = true := by
  decide +kernel

def cells_8_B_baseLcm_i1 : List CellRow := [
  ⟨0, 7, 1, (640 : ℚ) / 1117, [(196 : ℚ) / 68121, (4 : ℚ) / 225, (4 : ℚ) / 81, (6724 : ℚ) / 77841, (2116 : ℚ) / 13689, (2500 : ℚ) / 9801, (49 : ℚ) / 81], [(3 : ℚ) / 1043, (7 : ℚ) / 470, (35 : ℚ) / 1191, (25 : ℚ) / 638, (3 : ℚ) / 44, (21 : ℚ) / 209, (57 : ℚ) / 163], (2480 : ℚ) / 37, ⟨134, 18, (2 : ℚ) / 37⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/4, 4/1]` (`B ≤ 67.027`). -/
theorem cells_8_B_baseLcm_i1_ok :
            cells_8_B_baseLcm_i1.all (checkCellRow 8 B_scen_8_B_baseLcm) = true := by
          decide +kernel

def tables_8_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 4, cells_8_B_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 4, (4 : ℚ), cells_8_B_baseLcm_i1⟩
]

theorem tables_8_B_baseLcm_cover :
    checkWCover 8 (tables_8_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_8_B_baseLcm_all_ok :
    ∀ t ∈ tables_8_B_baseLcm, t.rows.all (checkCellRow 8 B_scen_8_B_baseLcm) = true := by
  intro t ht
  simp only [tables_8_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cells_8_B_baseLcm_i0_ok
  · exact cells_8_B_baseLcm_i1_ok

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_9`
(`D = 2520`, `B_scen = 68.225`, `B_target = 68.2743`,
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
    69 4 18 100 modulus_8_B_baseLcm_p_gt_9 primes_8_B_baseLcm_p_gt_9_primeCert_ok le_rfl B_scen_le_target_8_B_baseLcm
    StagedCellsLow.allokCells_ok_8 tables_8_B_baseLcm_cover tables_8_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `B/baseLcm/B53`
(`D = 2520`, `B_scen = 68.225`, `B_target = 68.2743`,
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
    69 1 72 100 modulus_8_B_baseLcm_B53 primes_8_B_baseLcm_B53_primeCert_ok le_rfl B_scen_le_target_8_B_baseLcm
    StagedCellsLow.allokCells_ok_8 tables_8_B_baseLcm_cover tables_8_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 8` W-sliced `PB → PD` endpoint for `B/baseLcm/B73`
(`D = 2520`, `B_scen = 68.225`, `B_target = 68.2743`,
`13` primes in `[73..139]`). -/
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
    69 16 45 1000 modulus_8_B_baseLcm_B73 primes_8_B_baseLcm_B73_primeCert_ok le_rfl B_scen_le_target_8_B_baseLcm
    StagedCellsLow.allokCells_ok_8 tables_8_B_baseLcm_cover tables_8_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_8_B_baseLcm

/-! ### `n = 9` (`k = 10`) Track `P` / `baseLcm` (`D = 2520`, `B_scen = 96.4789`, `B_target = 100.8747`, `1` intervals) -/

section Track_9_P_baseLcm

def B_scen_9_P_baseLcm : ℚ := (6850 : ℚ) / 71
def B_target_9_P_baseLcm : ℚ := (1008747 : ℚ) / 10000
theorem B_scen_le_target_9_P_baseLcm : B_scen_9_P_baseLcm ≤ B_target_9_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_10` (`24` primes, `[11..109]`). -/
def primes_9_P_baseLcm_p_gt_10 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109
]
def NQ_9_P_baseLcm_p_gt_10 : ℕ := 28341944966348017849876004242357427525329
def modulus_9_P_baseLcm_p_gt_10 : ℕ := 71421701315197004981687530690740717363829080

theorem primes_9_P_baseLcm_p_gt_10_prod_eq : (primes_9_P_baseLcm_p_gt_10.prod : ℕ) = NQ_9_P_baseLcm_p_gt_10 := by decide +kernel

theorem primes_9_P_baseLcm_p_gt_10_primeCert_ok :
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 101 1 12 100 modulus_9_P_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_p_gt_10 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_p_gt_10 101 1 12 100 modulus_9_P_baseLcm_p_gt_10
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
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 101 1 12 100 modulus_9_P_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B97 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B97 101 1 12 100 modulus_9_P_baseLcm_B97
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
    checkPrimeCert 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 101 1 12 100 modulus_9_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_P_baseLcm_B137 :
    (B_target_9_P_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_P_baseLcm primes_9_P_baseLcm_B137 101 1 12 100 modulus_9_P_baseLcm_B137
    primes_9_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_P_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(9 : ℚ) / 4225, (4 : ℚ) / 225, (1521 : ℚ) / 42025, (121 : ℚ) / 2025, (2401 : ℚ) / 24025, (729 : ℚ) / 4225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (8 : ℚ) / 571, (17 : ℚ) / 910, (7 : ℚ) / 281, (9 : ℚ) / 224, (9 : ℚ) / 124, (27 : ℚ) / 256, (38 : ℚ) / 105], (6850 : ℚ) / 71, ⟨192, 18, (68 : ℚ) / 71⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 9/2]` (`B ≤ 96.4789`). -/
theorem cells_9_P_baseLcm_i0_ok :
            cells_9_P_baseLcm_i0.all (checkCellRow 9 B_scen_9_P_baseLcm) = true := by
          decide +kernel

def prevCells_9_P_baseLcm_i0_s6 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(9 : ℚ) / 4225, (961 : ℚ) / 60025, (1521 : ℚ) / 42025, (121 : ℚ) / 2025, (2401 : ℚ) / 24025, (1 : ℚ) / 9, (49 : ℚ) / 225, (16 : ℚ) / 25], [(2 : ℚ) / 939, (2 : ℚ) / 177, (8 : ℚ) / 531, (9 : ℚ) / 448, (3 : ℚ) / 112, (1 : ℚ) / 28, (8 : ℚ) / 75, (19 : ℚ) / 45], (2695 : ℚ) / 26, ⟨207, 18, (4 : ℚ) / 13⟩⟩
]

theorem prevCells_9_P_baseLcm_i0_s6_ok :
    prevCells_9_P_baseLcm_i0_s6.all (checkCellRow 9 ((2695 : ℚ) / 26)) = true := by
  decide +kernel

def lam_9_P_baseLcm_i0_s6 : List (ℕ × ℚ) := [(0, (3186426420948 : ℚ))]

theorem lam_9_P_baseLcm_i0_s6_ok :
    prevCells_9_P_baseLcm_i0_s6.all (checkCellLambdaRow lam_9_P_baseLcm_i0_s6) = true := by
  decide +kernel

def dmaxW_9_P_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 7, 16, 2, (4 : ℚ) / 225, (1 : ℚ), ⟨187, 18, (77 : ℚ) / 79⟩⟩
]

theorem dmaxW_9_P_baseLcm_i0_s6_ok :
    dmaxW_9_P_baseLcm_i0_s6.all (checkDmaxWitnessCellRow 9 (GcdShiftGen.dmaxTable 9) StagedCellsLow.sharpM_9 B_target_9_P_baseLcm lam_9_P_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_9_P_baseLcm_i0_s6 : ℚ := (2695 : ℚ) / 26

def pdW_9_P_baseLcm_i0_s6 : List PddWitness := [
  ⟨2, 5, 16, (4 : ℚ), ⟨203, 18, (29 : ℚ) / 92⟩, 104, 1, 34, 100⟩,
  ⟨2, 6, 16, (4 : ℚ), ⟨200, 18, (41 : ℚ) / 69⟩, 104, 1, 34, 100⟩,
  ⟨6, 2, 6, (98 : ℚ), ⟨204, 18, (297 : ℚ) / 446⟩, 104, 1, 34, 100⟩,
  ⟨6, 3, 6, (45 : ℚ), ⟨195, 18, (22 : ℚ) / 57⟩, 104, 1, 34, 100⟩,
  ⟨7, 2, 2, (105 : ℚ), ⟨203, 18, (196 : ℚ) / 261⟩, 104, 1, 34, 100⟩
]

theorem pdW_9_P_baseLcm_i0_s6_ok :
    pdW_9_P_baseLcm_i0_s6.all (checkPddWitnessRow 9 B_prior_9_P_baseLcm_i0_s6 StagedCellsLow.sharpM_9 lam_9_P_baseLcm_i0_s6 NQ_9_P_baseLcm_p_gt_10 facsBase_9) = true := by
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
(`D = 2520`, `B_scen = 96.4789`, `B_target = 100.8747`,
`24` primes in `[11..109]`). -/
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
    101 1 12 100 modulus_9_P_baseLcm_p_gt_10 primes_9_P_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B97`
(`D = 2520`, `B_scen = 96.4789`, `B_target = 100.8747`,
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
    101 1 12 100 modulus_9_P_baseLcm_B97 primes_9_P_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 2520`, `B_scen = 96.4789`, `B_target = 100.8747`,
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
    101 1 12 100 modulus_9_P_baseLcm_B137 primes_9_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_9 tables_9_P_baseLcm_cover tables_9_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_P_baseLcm

/-! ### `n = 9` (`k = 10`) Track `B` / `baseLcm` (`D = 2520`, `B_scen = 94.0857`, `B_target = 94.1019`, `3` intervals) -/

section Track_9_B_baseLcm

def B_scen_9_B_baseLcm : ℚ := (3293 : ℚ) / 35
def B_target_9_B_baseLcm : ℚ := (941019 : ℚ) / 10000
theorem B_scen_le_target_9_B_baseLcm : B_scen_9_B_baseLcm ≤ B_target_9_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_10` (`23` primes, `[11..103]`). -/
def primes_9_B_baseLcm_p_gt_10 : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103
]
def NQ_9_B_baseLcm_p_gt_10 : ℕ := 114213445375834419870031055422344087601
def modulus_9_B_baseLcm_p_gt_10 : ℕ := 287817882347102738072478259664307100754520

theorem primes_9_B_baseLcm_p_gt_10_prod_eq : (primes_9_B_baseLcm_p_gt_10.prod : ℕ) = NQ_9_B_baseLcm_p_gt_10 := by decide +kernel

theorem primes_9_B_baseLcm_p_gt_10_primeCert_ok :
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 95 1 89 100 modulus_9_B_baseLcm_p_gt_10 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_p_gt_10 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_p_gt_10.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_p_gt_10 95 1 89 100 modulus_9_B_baseLcm_p_gt_10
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
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 95 1 89 100 modulus_9_B_baseLcm_B97 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B97 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B97.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B97 95 1 89 100 modulus_9_B_baseLcm_B97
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
    checkPrimeCert 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 95 1 89 100 modulus_9_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_9_B_baseLcm_B137 :
    (B_target_9_B_baseLcm : ℝ) < Real.log ((2520 * ∏ q ∈ primes_9_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 2520 B_target_9_B_baseLcm primes_9_B_baseLcm_B137 95 1 89 100 modulus_9_B_baseLcm_B137
    primes_9_B_baseLcm_B137_primeCert_ok).2.2.2

def cells_9_B_baseLcm_i0 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(9 : ℚ) / 4225, (1089 : ℚ) / 55225, (1 : ℚ) / 25, (529 : ℚ) / 7225, (2601 : ℚ) / 21025, (49 : ℚ) / 225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (8 : ℚ) / 493, (14 : ℚ) / 647, (9 : ℚ) / 271, (12 : ℚ) / 241, (16 : ℚ) / 241, (17 : ℚ) / 192, (38 : ℚ) / 105], (3293 : ℚ) / 35, ⟨188, 18, (6 : ℚ) / 35⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/4]` (`B ≤ 94.0857`). -/
theorem cells_9_B_baseLcm_i0_ok :
            cells_9_B_baseLcm_i0.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def prevCells_9_B_baseLcm_i0_s3 : List CellRow := [
  ⟨0, 8, 1, (81 : ℚ) / 79, [(9 : ℚ) / 4225, (1089 : ℚ) / 55225, (1 : ℚ) / 25, (529 : ℚ) / 7225, (1 : ℚ) / 9, (49 : ℚ) / 225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (8 : ℚ) / 493, (14 : ℚ) / 647, (11 : ℚ) / 361, (18 : ℚ) / 443, (50 : ℚ) / 699, (200 : ℚ) / 2097, (38 : ℚ) / 105], (3694 : ℚ) / 39, ⟨189, 18, (17 : ℚ) / 39⟩⟩
]

theorem prevCells_9_B_baseLcm_i0_s3_ok :
    prevCells_9_B_baseLcm_i0_s3.all (checkCellRow 9 ((3694 : ℚ) / 39)) = true := by
  decide +kernel

def lam_9_B_baseLcm_i0_s3 : List (ℕ × ℚ) := [(0, (437417163905 : ℚ))]

theorem lam_9_B_baseLcm_i0_s3_ok :
    prevCells_9_B_baseLcm_i0_s3.all (checkCellLambdaRow lam_9_B_baseLcm_i0_s3) = true := by
  decide +kernel

def B_prior_9_B_baseLcm_i0_s3 : ℚ := (3694 : ℚ) / 39

def pdW_9_B_baseLcm_i0_s3 : List PddWitness := [
  ⟨5, 2, 11, (10 : ℚ), ⟨181, 18, (34 : ℚ) / 39⟩, 95, 1, 28, 100⟩,
  ⟨5, 3, 11, (14 : ℚ), ⟨176, 18, (50 : ℚ) / 61⟩, 95, 1, 28, 100⟩,
  ⟨5, 4, 11, (18 : ℚ), ⟨172, 18, (5 : ℚ) / 54⟩, 95, 1, 28, 100⟩
]

theorem pdW_9_B_baseLcm_i0_s3_ok :
    pdW_9_B_baseLcm_i0_s3.all (checkPddWitnessRow 9 B_prior_9_B_baseLcm_i0_s3 StagedCellsLow.sharpM_9 lam_9_B_baseLcm_i0_s3 NQ_9_B_baseLcm_p_gt_10 facsBase_9) = true := by
  decide +kernel

def cells_9_B_baseLcm_i1 : List CellRow := [
  ⟨0, 8, 1, (648 : ℚ) / 931, [(9 : ℚ) / 4225, (4 : ℚ) / 225, (1521 : ℚ) / 42025, (81 : ℚ) / 1225, (1 : ℚ) / 9, (121 : ℚ) / 625, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (15 : ℚ) / 1028, (5 : ℚ) / 257, (12 : ℚ) / 401, (13 : ℚ) / 289, (50 : ℚ) / 699, (200 : ℚ) / 2097, (38 : ℚ) / 105], (18711 : ℚ) / 200, ⟨187, 18, (11 : ℚ) / 100⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[5/4, 19/8]` (`B ≤ 93.555`). -/
theorem cells_9_B_baseLcm_i1_ok :
            cells_9_B_baseLcm_i1.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def cells_9_B_baseLcm_i2 : List CellRow := [
  ⟨0, 8, 1, (8100 : ℚ) / 22547, [(9 : ℚ) / 4225, (841 : ℚ) / 65025, (1521 : ℚ) / 42025, (121 : ℚ) / 2025, (2401 : ℚ) / 24025, (2809 : ℚ) / 18225, (841 : ℚ) / 3025, (16 : ℚ) / 25], [(2 : ℚ) / 939, (5 : ℚ) / 463, (7 : ℚ) / 349, (13 : ℚ) / 486, (9 : ℚ) / 224, (11 : ℚ) / 203, (27 : ℚ) / 218, (38 : ℚ) / 105], (8731 : ℚ) / 94, ⟨185, 18, (36 : ℚ) / 47⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[19/8, 9/2]` (`B ≤ 92.883`). -/
theorem cells_9_B_baseLcm_i2_ok :
            cells_9_B_baseLcm_i2.all (checkCellRow 9 B_scen_9_B_baseLcm) = true := by
          decide +kernel

def tables_9_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 4, cells_9_B_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 4, (19 : ℚ) / 8, cells_9_B_baseLcm_i1⟩,
  ⟨(19 : ℚ) / 8, (9 : ℚ) / 2, cells_9_B_baseLcm_i2⟩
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
(`D = 2520`, `B_scen = 94.0857`, `B_target = 94.1019`,
`23` primes in `[11..103]`). -/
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
    95 1 89 100 modulus_9_B_baseLcm_p_gt_10 primes_9_B_baseLcm_p_gt_10_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B97`
(`D = 2520`, `B_scen = 94.0857`, `B_target = 94.1019`,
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
    95 1 89 100 modulus_9_B_baseLcm_B97 primes_9_B_baseLcm_B97_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 9` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 2520`, `B_scen = 94.0857`, `B_target = 94.1019`,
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
    95 1 89 100 modulus_9_B_baseLcm_B137 primes_9_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_9_B_baseLcm
    StagedCellsLow.allokCells_ok_9 tables_9_B_baseLcm_cover tables_9_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_9_B_baseLcm

/-! ### `n = 10` (`k = 11`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 129.458`, `B_target = 134.9882`, `1` intervals) -/

section Track_10_P_baseLcm

def B_scen_10_P_baseLcm : ℚ := (16959 : ℚ) / 131
def B_target_10_P_baseLcm : ℚ := (674941 : ℚ) / 5000
theorem B_scen_le_target_10_P_baseLcm : B_scen_10_P_baseLcm ≤ B_target_10_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_11` (`30` primes, `[13..151]`). -/
def primes_10_P_baseLcm_p_gt_11 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151
]
def NQ_10_P_baseLcm_p_gt_11 : ℕ := 1599031544899802550059543227797828410692535401052846101
def modulus_10_P_baseLcm_p_gt_11 : ℕ := 44325154424622526687650538274555803544397081317184893919720

theorem primes_10_P_baseLcm_p_gt_11_prod_eq : (primes_10_P_baseLcm_p_gt_11.prod : ℕ) = NQ_10_P_baseLcm_p_gt_11 := by decide +kernel

theorem primes_10_P_baseLcm_p_gt_11_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 135 1 1 100 modulus_10_P_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_p_gt_11 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_p_gt_11 135 1 1 100 modulus_10_P_baseLcm_p_gt_11
    primes_10_P_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B113` (`24` primes, `[113..251]`). -/
def primes_10_P_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251
]
def NQ_10_P_baseLcm_B113 : ℕ := 1541879500504607413358213979273531564959585276261197249
def modulus_10_P_baseLcm_B113 : ℕ := 42740899753987717498289691505462294980679703857960387742280

theorem primes_10_P_baseLcm_B113_prod_eq : (primes_10_P_baseLcm_B113.prod : ℕ) = NQ_10_P_baseLcm_B113 := by decide +kernel

theorem primes_10_P_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 135 1 1 100 modulus_10_P_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_P_baseLcm_B113 :
    (B_target_10_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_P_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_P_baseLcm primes_10_P_baseLcm_B113 135 1 1 100 modulus_10_P_baseLcm_B113
    primes_10_P_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_P_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (1156 : ℚ) / 88209, (6724 : ℚ) / 267289, (8836 : ℚ) / 203401, (676 : ℚ) / 9801, (12996 : ℚ) / 116281, (3844 : ℚ) / 20449, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (5 : ℚ) / 496, (5 : ℚ) / 372, (7 : ℚ) / 383, (11 : ℚ) / 431, (8 : ℚ) / 187, (8 : ℚ) / 105, (15 : ℚ) / 137, (29 : ℚ) / 78], (16959 : ℚ) / 131, ⟨258, 18, (120 : ℚ) / 131⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 5/1]` (`B ≤ 129.458`). -/
theorem cells_10_P_baseLcm_i0_ok :
            cells_10_P_baseLcm_i0.all (checkCellRow 10 B_scen_10_P_baseLcm) = true := by
          decide +kernel

def prevCells_10_P_baseLcm_i0_s7 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (64 : ℚ) / 5929, (6724 : ℚ) / 267289, (8836 : ℚ) / 203401, (676 : ℚ) / 9801, (12996 : ℚ) / 116281, (3364 : ℚ) / 27225, (256 : ℚ) / 1089, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (3 : ℚ) / 341, (4 : ℚ) / 341, (13 : ℚ) / 831, (17 : ℚ) / 815, (68 : ℚ) / 2445, (272 : ℚ) / 7335, (31 : ℚ) / 278, (33 : ℚ) / 76], (8662 : ℚ) / 63, ⟨274, 18, (62 : ℚ) / 63⟩⟩
]

theorem prevCells_10_P_baseLcm_i0_s7_ok :
    prevCells_10_P_baseLcm_i0_s7.all (checkCellRow 10 ((8662 : ℚ) / 63)) = true := by
  decide +kernel

def lam_10_P_baseLcm_i0_s7 : List (ℕ × ℚ) := [(0, (364335963540734 : ℚ))]

theorem lam_10_P_baseLcm_i0_s7_ok :
    prevCells_10_P_baseLcm_i0_s7.all (checkCellLambdaRow lam_10_P_baseLcm_i0_s7) = true := by
  decide +kernel

def dmaxW_10_P_baseLcm_i0_s7 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 8, 18, 2, (1156 : ℚ) / 88209, (1 : ℚ), ⟨248, 18, (45 : ℚ) / 71⟩⟩
]

theorem dmaxW_10_P_baseLcm_i0_s7_ok :
    dmaxW_10_P_baseLcm_i0_s7.all (checkDmaxWitnessCellRow 10 (GcdShiftGen.dmaxTable 10) StagedCellsLow.sharpM_10 B_target_10_P_baseLcm lam_10_P_baseLcm_i0_s7) = true := by
  decide +kernel

def B_prior_10_P_baseLcm_i0_s7 : ℚ := (8662 : ℚ) / 63

def pdW_10_P_baseLcm_i0_s7 : List PddWitness := [
  ⟨2, 5, 18, (4 : ℚ), ⟨269, 18, (15 : ℚ) / 34⟩, 138, 1, 50, 100⟩,
  ⟨2, 6, 18, (4 : ℚ), ⟨266, 18, (29 : ℚ) / 79⟩, 138, 1, 50, 100⟩,
  ⟨2, 7, 18, (3 : ℚ), ⟨259, 18, (6 : ℚ) / 67⟩, 138, 1, 50, 100⟩,
  ⟨7, 2, 6, (147 : ℚ), ⟨268, 18, (1 : ℚ) / 39⟩, 138, 1, 50, 100⟩,
  ⟨7, 3, 6, (158 : ℚ), ⟨261, 18, (52 : ℚ) / 89⟩, 138, 1, 50, 100⟩,
  ⟨8, 2, 2, (161 : ℚ), ⟨267, 18, (151 : ℚ) / 201⟩, 138, 1, 50, 100⟩
]

theorem pdW_10_P_baseLcm_i0_s7_ok :
    pdW_10_P_baseLcm_i0_s7.all (checkPddWitnessRow 10 B_prior_10_P_baseLcm_i0_s7 StagedCellsLow.sharpM_10 lam_10_P_baseLcm_i0_s7 NQ_10_P_baseLcm_p_gt_11 facsBase_10) = true := by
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
(`D = 27720`, `B_scen = 129.458`, `B_target = 134.9882`,
`30` primes in `[13..151]`). -/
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
    135 1 1 100 modulus_10_P_baseLcm_p_gt_11 primes_10_P_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `P/baseLcm/B113`
(`D = 27720`, `B_scen = 129.458`, `B_target = 134.9882`,
`24` primes in `[113..251]`). -/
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
    135 1 1 100 modulus_10_P_baseLcm_B113 primes_10_P_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_10 tables_10_P_baseLcm_cover tables_10_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_10_P_baseLcm

/-! ### `n = 10` (`k = 11`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 125.5297`, `B_target = 125.5459`, `4` intervals) -/

section Track_10_B_baseLcm

def B_scen_10_B_baseLcm : ℚ := (25357 : ℚ) / 202
def B_target_10_B_baseLcm : ℚ := (1255459 : ℚ) / 10000
theorem B_scen_le_target_10_B_baseLcm : B_scen_10_B_baseLcm ≤ B_target_10_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_11` (`28` primes, `[13..139]`). -/
def primes_10_B_baseLcm_p_gt_11 : List ℕ := [
  13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139
]
def NQ_10_B_baseLcm_p_gt_11 : ℕ := 139849834528685799015629564748637621245165963597269
def modulus_10_B_baseLcm_p_gt_11 : ℕ := 3876637413135170348713251534832234860916000510916296680

theorem primes_10_B_baseLcm_p_gt_11_prod_eq : (primes_10_B_baseLcm_p_gt_11.prod : ℕ) = NQ_10_B_baseLcm_p_gt_11 := by decide +kernel

theorem primes_10_B_baseLcm_p_gt_11_primeCert_ok :
    checkPrimeCert 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11 126 1 45 100 modulus_10_B_baseLcm_p_gt_11 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_B_baseLcm_p_gt_11 :
    (B_target_10_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_B_baseLcm_p_gt_11.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_p_gt_11 126 1 45 100 modulus_10_B_baseLcm_p_gt_11
    primes_10_B_baseLcm_p_gt_11_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B113` (`23` primes, `[113..239]`). -/
def primes_10_B_baseLcm_B113 : List ℕ := [
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239
]
def NQ_10_B_baseLcm_B113 : ℕ := 3797921105208816263417266748966890995007161497791711
def modulus_10_B_baseLcm_B113 : ℕ := 105278373036388386821926634281362218381598516718786228920

theorem primes_10_B_baseLcm_B113_prod_eq : (primes_10_B_baseLcm_B113.prod : ℕ) = NQ_10_B_baseLcm_B113 := by decide +kernel

theorem primes_10_B_baseLcm_B113_primeCert_ok :
    checkPrimeCert 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113 126 1 45 100 modulus_10_B_baseLcm_B113 = true := by
  decide +kernel

theorem log_mul_prod_gt_10_B_baseLcm_B113 :
    (B_target_10_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_10_B_baseLcm_B113.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_10_B_baseLcm primes_10_B_baseLcm_B113 126 1 45 100 modulus_10_B_baseLcm_B113
    primes_10_B_baseLcm_B113_primeCert_ok).2.2.2

def cells_10_B_baseLcm_i0 : List CellRow := [
  ⟨0, 9, 1, (25 : ℚ) / 26, [(16 : ℚ) / 9801, (4900 : ℚ) / 339889, (7396 : ℚ) / 245025, (9604 : ℚ) / 184041, (100 : ℚ) / 1089, (900 : ℚ) / 5929, (256 : ℚ) / 1089, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (4 : ℚ) / 327, (10 : ℚ) / 613, (13 : ℚ) / 591, (7 : ℚ) / 185, (11 : ℚ) / 218, (22 : ℚ) / 327, (34 : ℚ) / 379, (29 : ℚ) / 78], (6271 : ℚ) / 50, ⟨250, 18, (21 : ℚ) / 25⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 7/8]` (`B ≤ 125.42`). -/
theorem cells_10_B_baseLcm_i0_ok :
            cells_10_B_baseLcm_i0.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def cells_10_B_baseLcm_i1 : List CellRow := [
  ⟨0, 9, 1, (400 : ℚ) / 449, [(16 : ℚ) / 9801, (4900 : ℚ) / 339889, (7396 : ℚ) / 245025, (9604 : ℚ) / 184041, (2916 : ℚ) / 34969, (13924 : ℚ) / 101761, (256 : ℚ) / 1089, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (4 : ℚ) / 327, (10 : ℚ) / 613, (13 : ℚ) / 591, (16 : ℚ) / 513, (5 : ℚ) / 96, (5 : ℚ) / 72, (5 : ℚ) / 54, (29 : ℚ) / 78], (25357 : ℚ) / 202, ⟨251, 18, (6 : ℚ) / 101⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[7/8, 1/1]` (`B ≤ 125.5297`). -/
theorem cells_10_B_baseLcm_i1_ok :
            cells_10_B_baseLcm_i1.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def prevCells_10_B_baseLcm_i1_s2 : List CellRow := [
  ⟨0, 9, 1, (400 : ℚ) / 449, [(16 : ℚ) / 9801, (4900 : ℚ) / 339889, (7396 : ℚ) / 245025, (9604 : ℚ) / 184041, (2916 : ℚ) / 34969, (12996 : ℚ) / 116281, (15876 : ℚ) / 75625, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (7 : ℚ) / 613, (3 : ℚ) / 197, (4 : ℚ) / 197, (16 : ℚ) / 591, (37 : ℚ) / 1025, (16 : ℚ) / 201, (19 : ℚ) / 179, (29 : ℚ) / 78], (3706 : ℚ) / 29, ⟨255, 18, (17 : ℚ) / 29⟩⟩
]

theorem prevCells_10_B_baseLcm_i1_s2_ok :
    prevCells_10_B_baseLcm_i1_s2.all (checkCellRow 10 ((3706 : ℚ) / 29)) = true := by
  decide +kernel

def lam_10_B_baseLcm_i1_s2 : List (ℕ × ℚ) := [(0, (56519673222813 : ℚ))]

theorem lam_10_B_baseLcm_i1_s2_ok :
    prevCells_10_B_baseLcm_i1_s2.all (checkCellLambdaRow lam_10_B_baseLcm_i1_s2) = true := by
  decide +kernel

def B_prior_10_B_baseLcm_i1_s2 : ℚ := (3706 : ℚ) / 29

def pdW_10_B_baseLcm_i1_s2 : List PddWitness := [
  ⟨6, 2, 11, (71 : ℚ), ⟨250, 18, (11 : ℚ) / 30⟩, 128, 1, 20, 100⟩,
  ⟨6, 3, 11, (58 : ℚ), ⟨242, 18, (56 : ℚ) / 73⟩, 128, 1, 20, 100⟩,
  ⟨6, 4, 11, (75 : ℚ), ⟨237, 18, (97 : ℚ) / 140⟩, 128, 1, 20, 100⟩,
  ⟨7, 2, 8, (76 : ℚ), ⟨249, 18, (15 : ℚ) / 17⟩, 128, 1, 20, 100⟩,
  ⟨7, 3, 8, (69 : ℚ), ⟨242, 18, (33 : ℚ) / 49⟩, 128, 1, 20, 100⟩
]

theorem pdW_10_B_baseLcm_i1_s2_ok :
    pdW_10_B_baseLcm_i1_s2.all (checkPddWitnessRow 10 B_prior_10_B_baseLcm_i1_s2 StagedCellsLow.sharpM_10 lam_10_B_baseLcm_i1_s2 NQ_10_B_baseLcm_p_gt_11 facsBase_10) = true := by
  decide +kernel

def cells_10_B_baseLcm_i2 : List CellRow := [
  ⟨0, 9, 1, (5000 : ℚ) / 6527, [(16 : ℚ) / 9801, (1156 : ℚ) / 88209, (1764 : ℚ) / 64009, (144 : ℚ) / 3025, (2916 : ℚ) / 34969, (13924 : ℚ) / 101761, (15876 : ℚ) / 75625, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (1 : ℚ) / 90, (2 : ℚ) / 135, (9 : ℚ) / 449, (19 : ℚ) / 531, (5 : ℚ) / 96, (5 : ℚ) / 72, (5 : ℚ) / 54, (29 : ℚ) / 78], (4142 : ℚ) / 33, ⟨251, 18, (1 : ℚ) / 33⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/1, 13/8]` (`B ≤ 125.5152`). -/
theorem cells_10_B_baseLcm_i2_ok :
            cells_10_B_baseLcm_i2.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def cells_10_B_baseLcm_i3 : List CellRow := [
  ⟨0, 9, 1, (20000 : ℚ) / 46299, [(16 : ℚ) / 9801, (1156 : ℚ) / 88209, (6724 : ℚ) / 267289, (8836 : ℚ) / 203401, (676 : ℚ) / 9801, (12996 : ℚ) / 116281, (3844 : ℚ) / 20449, (36 : ℚ) / 121, (81 : ℚ) / 121], [(3 : ℚ) / 1838, (5 : ℚ) / 496, (5 : ℚ) / 372, (7 : ℚ) / 383, (11 : ℚ) / 431, (8 : ℚ) / 187, (8 : ℚ) / 105, (15 : ℚ) / 137, (29 : ℚ) / 78], (20575 : ℚ) / 164, ⟨250, 18, (75 : ℚ) / 82⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[13/8, 5/1]` (`B ≤ 125.4573`). -/
theorem cells_10_B_baseLcm_i3_ok :
            cells_10_B_baseLcm_i3.all (checkCellRow 10 B_scen_10_B_baseLcm) = true := by
          decide +kernel

def tables_10_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 8, cells_10_B_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_10_B_baseLcm_i1⟩,
  ⟨(1 : ℚ), (13 : ℚ) / 8, cells_10_B_baseLcm_i2⟩,
  ⟨(13 : ℚ) / 8, (5 : ℚ), cells_10_B_baseLcm_i3⟩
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
(`D = 27720`, `B_scen = 125.5297`, `B_target = 125.5459`,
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
    126 1 45 100 modulus_10_B_baseLcm_p_gt_11 primes_10_B_baseLcm_p_gt_11_primeCert_ok le_rfl B_scen_le_target_10_B_baseLcm
    StagedCellsLow.allokCells_ok_10 tables_10_B_baseLcm_cover tables_10_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 10` W-sliced `PB → PD` endpoint for `B/baseLcm/B113`
(`D = 27720`, `B_scen = 125.5297`, `B_target = 125.5459`,
`23` primes in `[113..239]`). -/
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
    126 1 45 100 modulus_10_B_baseLcm_B113 primes_10_B_baseLcm_B113_primeCert_ok le_rfl B_scen_le_target_10_B_baseLcm
    StagedCellsLow.allokCells_ok_10 tables_10_B_baseLcm_cover tables_10_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_10_B_baseLcm

/-! ### `n = 11` (`k = 12`) Track `P` / `baseLcm` (`D = 27720`, `B_scen = 169.1081`, `B_target = 175.8192`, `1` intervals) -/

section Track_11_P_baseLcm

def B_scen_11_P_baseLcm : ℚ := (6257 : ℚ) / 37
def B_target_11_P_baseLcm : ℚ := (109887 : ℚ) / 625
theorem B_scen_le_target_11_P_baseLcm : B_scen_11_P_baseLcm ≤ B_target_11_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_12` (`38` primes, `[13..193]`). -/
def primes_11_P_baseLcm_p_gt_12 : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193
]
def NQ_11_P_baseLcm_p_gt_12 : ℕ := 836222319134581522466335693461459898300905319723536578876997335751750139
def modulus_11_P_baseLcm_p_gt_12 : ℕ := 23180082686410599802766825422751668380901095462736433966470366147038513853080

theorem primes_11_P_baseLcm_p_gt_12_prod_eq : (primes_11_P_baseLcm_p_gt_12.prod : ℕ) = NQ_11_P_baseLcm_p_gt_12 := by decide +kernel

theorem primes_11_P_baseLcm_p_gt_12_primeCert_ok :
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 176 1 18 100 modulus_11_P_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_p_gt_12 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_p_gt_12 176 1 18 100 modulus_11_P_baseLcm_p_gt_12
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
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 176 1 18 100 modulus_11_P_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B47 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B47 176 1 18 100 modulus_11_P_baseLcm_B47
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
    checkPrimeCert 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 176 1 18 100 modulus_11_P_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_P_baseLcm_B137 :
    (B_target_11_P_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_P_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_P_baseLcm primes_11_P_baseLcm_B137 176 1 18 100 modulus_11_P_baseLcm_B137
    primes_11_P_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_P_baseLcm_i0 : List CellRow := [
  ⟨0, 10, 1, (242 : ℚ) / 265, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356, (25 : ℚ) / 36], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (4 : ℚ) / 89, (8 : ℚ) / 101, (7 : ℚ) / 62, (19 : ℚ) / 50], (6257 : ℚ) / 37, ⟨338, 18, (8 : ℚ) / 37⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 11/2]` (`B ≤ 169.1081`). -/
theorem cells_11_P_baseLcm_i0_ok :
            cells_11_P_baseLcm_i0.all (checkCellRow 11 B_scen_11_P_baseLcm) = true := by
          decide +kernel

def prevCells_11_P_baseLcm_i0_s5 : List CellRow := [
  ⟨0, 10, 1, (242 : ℚ) / 265, [(1 : ℚ) / 900, (1 : ℚ) / 144, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (4225 : ℚ) / 34596, (1 : ℚ) / 4, (25 : ℚ) / 36], [(1 : ℚ) / 900, (2 : ℚ) / 343, (3 : ℚ) / 361, (4 : ℚ) / 361, (16 : ℚ) / 1083, (17 : ℚ) / 863, (14 : ℚ) / 533, (20 : ℚ) / 571, (17 : ℚ) / 133, (4 : ℚ) / 9], (22847 : ℚ) / 126, ⟨362, 18, (41 : ℚ) / 63⟩⟩
]

theorem prevCells_11_P_baseLcm_i0_s5_ok :
    prevCells_11_P_baseLcm_i0_s5.all (checkCellRow 11 ((22847 : ℚ) / 126)) = true := by
  decide +kernel

def lam_11_P_baseLcm_i0_s5 : List (ℕ × ℚ) := [(0, (110204838767990470 : ℚ))]

theorem lam_11_P_baseLcm_i0_s5_ok :
    prevCells_11_P_baseLcm_i0_s5.all (checkCellLambdaRow lam_11_P_baseLcm_i0_s5) = true := by
  decide +kernel

def dmaxW_11_P_baseLcm_i0_s5 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 9, 21, 2, (1369 : ℚ) / 125316, (1 : ℚ), ⟨330, 18, (41 : ℚ) / 109⟩⟩
]

theorem dmaxW_11_P_baseLcm_i0_s5_ok :
    dmaxW_11_P_baseLcm_i0_s5.all (checkDmaxWitnessCellRow 11 (GcdShiftGen.dmaxTable 11) StagedCellsLow.sharpM_11 B_target_11_P_baseLcm lam_11_P_baseLcm_i0_s5) = true := by
  decide +kernel

def B_prior_11_P_baseLcm_i0_s5 : ℚ := (22847 : ℚ) / 126

def pdW_11_P_baseLcm_i0_s5 : List PddWitness := [
  ⟨2, 6, 21, (6 : ℚ), ⟨358, 18, (23 : ℚ) / 77⟩, 182, 1, 67, 100⟩,
  ⟨2, 7, 21, (5 : ℚ), ⟨353, 18, (9 : ℚ) / 53⟩, 182, 1, 67, 100⟩,
  ⟨2, 8, 21, (4 : ℚ), ⟨346, 18, (35 : ℚ) / 68⟩, 182, 1, 67, 100⟩,
  ⟨8, 2, 6, (1702 : ℚ), ⟨359, 18, (20 : ℚ) / 73⟩, 182, 1, 674, 1000⟩,
  ⟨8, 3, 6, (758 : ℚ), ⟨349, 18, (5 : ℚ) / 22⟩, 182, 1, 67, 100⟩,
  ⟨9, 2, 2, (1711 : ℚ), ⟨359, 18, (15 : ℚ) / 71⟩, 182, 1, 67, 100⟩
]

theorem pdW_11_P_baseLcm_i0_s5_ok :
    pdW_11_P_baseLcm_i0_s5.all (checkPddWitnessRow 11 B_prior_11_P_baseLcm_i0_s5 StagedCellsLow.sharpM_11 lam_11_P_baseLcm_i0_s5 NQ_11_P_baseLcm_p_gt_12 facsBase_11) = true := by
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
(`D = 27720`, `B_scen = 169.1081`, `B_target = 175.8192`,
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
    176 1 18 100 modulus_11_P_baseLcm_p_gt_12 primes_11_P_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B47`
(`D = 27720`, `B_scen = 169.1081`, `B_target = 175.8192`,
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
    176 1 18 100 modulus_11_P_baseLcm_B47 primes_11_P_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `P/baseLcm/B137`
(`D = 27720`, `B_scen = 169.1081`, `B_target = 175.8192`,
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
    176 1 18 100 modulus_11_P_baseLcm_B137 primes_11_P_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_11 tables_11_P_baseLcm_cover tables_11_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_P_baseLcm

/-! ### `n = 11` (`k = 12`) Track `B` / `baseLcm` (`D = 27720`, `B_scen = 162.7009`, `B_target = 163.2083`, `5` intervals) -/

section Track_11_B_baseLcm

def B_scen_11_B_baseLcm : ℚ := (36445 : ℚ) / 224
def B_target_11_B_baseLcm : ℚ := (1632083 : ℚ) / 10000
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
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 164 1 79 100 modulus_11_B_baseLcm_p_gt_12 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_p_gt_12 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_p_gt_12.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_p_gt_12 164 1 79 100 modulus_11_B_baseLcm_p_gt_12
    primes_11_B_baseLcm_p_gt_12_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B47` (`33` primes, `[47..211]`). -/
def primes_11_B_baseLcm_B47 : List ℕ := [
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211
]
def NQ_11_B_baseLcm_B47 : ℕ := 125797873176145770565335406162176287261532428922959817317130501262697
def modulus_11_B_baseLcm_B47 : ℕ := 3487117044442760760071097458815526682889678929744446136030857495001960840

theorem primes_11_B_baseLcm_B47_prod_eq : (primes_11_B_baseLcm_B47.prod : ℕ) = NQ_11_B_baseLcm_B47 := by decide +kernel

theorem primes_11_B_baseLcm_B47_primeCert_ok :
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 164 1 79 100 modulus_11_B_baseLcm_B47 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B47 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B47.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B47 164 1 79 100 modulus_11_B_baseLcm_B47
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
    checkPrimeCert 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137 164 1 79 100 modulus_11_B_baseLcm_B137 = true := by
  decide +kernel

theorem log_mul_prod_gt_11_B_baseLcm_B137 :
    (B_target_11_B_baseLcm : ℝ) < Real.log ((27720 * ∏ q ∈ primes_11_B_baseLcm_B137.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 27720 B_target_11_B_baseLcm primes_11_B_baseLcm_B137 164 1 79 100 modulus_11_B_baseLcm_B137
    primes_11_B_baseLcm_B137_primeCert_ok).2.2.2

def cells_11_B_baseLcm_i0 : List CellRow := [
  ⟨2, 8, 9, (9680 : ℚ) / 421, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (4 : ℚ) / 105, (16 : ℚ) / 315, (6 : ℚ) / 59], (9227 : ℚ) / 57, ⟨323, 18, (43 : ℚ) / 57⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (4 : ℚ) / 105, (16 : ℚ) / 315, (38 : ℚ) / 229], (25271 : ℚ) / 156, ⟨323, 18, (77 : ℚ) / 78⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (8 : ℚ) / 191, (22 : ℚ) / 241, (51 : ℚ) / 419], (3359 : ℚ) / 21, ⟨319, 18, (19 : ℚ) / 21⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (15 : ℚ) / 242, (10 : ℚ) / 121, (14 : ℚ) / 127], (41311 : ℚ) / 260, ⟨317, 18, (101 : ℚ) / 130⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (4 : ℚ) / 233, (13 : ℚ) / 306, (17 : ℚ) / 300, (17 : ℚ) / 225, (27 : ℚ) / 268], (6721 : ℚ) / 43, ⟨312, 18, (26 : ℚ) / 43⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (19 : ℚ) / 626, (38 : ℚ) / 939, (92 : ℚ) / 1705, (179 : ℚ) / 2488, (179 : ℚ) / 1866], (12031 : ℚ) / 78, ⟨308, 18, (19 : ℚ) / 39⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723, (4 : ℚ) / 105, (16 : ℚ) / 315, (17 : ℚ) / 239, (24 : ℚ) / 253], (17305 : ℚ) / 114, ⟨303, 18, (34 : ℚ) / 57⟩⟩,
  ⟨2, 8, 15, (48400 : ℚ) / 1263, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827, (4 : ℚ) / 105, (16 : ℚ) / 315, (17 : ℚ) / 239, (24 : ℚ) / 253], (9049 : ℚ) / 60, ⟨301, 18, (19 : ℚ) / 30⟩⟩,
  ⟨3, 7, 27, (261360 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (4 : ℚ) / 105, (16 : ℚ) / 315], (5015 : ℚ) / 32, ⟨313, 18, (7 : ℚ) / 16⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (4 : ℚ) / 105, (16 : ℚ) / 315], (8455 : ℚ) / 53, ⟨319, 18, (3 : ℚ) / 53⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (1 : ℚ) / 4], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (8 : ℚ) / 191, (18 : ℚ) / 121], (16189 : ℚ) / 102, ⟨317, 18, (22 : ℚ) / 51⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (21 : ℚ) / 257, (28 : ℚ) / 257], (12070 : ℚ) / 77, ⟨313, 18, (39 : ℚ) / 77⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (4 : ℚ) / 233, (19 : ℚ) / 405, (71 : ℚ) / 1135, (6 : ℚ) / 59], (16727 : ℚ) / 108, ⟨309, 18, (41 : ℚ) / 54⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (15 : ℚ) / 487, (20 : ℚ) / 487, (23 : ℚ) / 420, (6 : ℚ) / 59], (10719 : ℚ) / 70, ⟨306, 18, (9 : ℚ) / 35⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723, (4 : ℚ) / 105, (16 : ℚ) / 315, (6 : ℚ) / 59], (14477 : ℚ) / 96, ⟨301, 18, (29 : ℚ) / 48⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827, (4 : ℚ) / 105, (16 : ℚ) / 315, (6 : ℚ) / 59], (11886 : ℚ) / 79, ⟨300, 18, (72 : ℚ) / 79⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (8 : ℚ) / 191], (10657 : ℚ) / 71, ⟨300, 18, (14 : ℚ) / 71⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (8 : ℚ) / 191], (8719 : ℚ) / 55, ⟨317, 18, (3 : ℚ) / 55⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557, (4 : ℚ) / 45], (11093 : ℚ) / 71, ⟨312, 18, (34 : ℚ) / 71⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (49 : ℚ) / 484, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (4 : ℚ) / 233, (19 : ℚ) / 405, (71 : ℚ) / 1135], (21291 : ℚ) / 137, ⟨310, 18, (112 : ℚ) / 137⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (15 : ℚ) / 487, (20 : ℚ) / 487, (23 : ℚ) / 420], (5701 : ℚ) / 37, ⟨308, 18, (6 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723, (4 : ℚ) / 105, (16 : ℚ) / 315], (32465 : ℚ) / 212, ⟨306, 18, (29 : ℚ) / 106⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827, (4 : ℚ) / 105, (16 : ℚ) / 315], (8825 : ℚ) / 58, ⟨304, 18, (9 : ℚ) / 29⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557], (11207 : ℚ) / 74, ⟨302, 18, (33 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (9 : ℚ) / 557, (12 : ℚ) / 557], (18089 : ℚ) / 118, ⟨306, 18, (35 : ℚ) / 59⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (49 : ℚ) / 484], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (4 : ℚ) / 233, (45 : ℚ) / 721], (10557 : ℚ) / 70, ⟨301, 18, (22 : ℚ) / 35⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (49 : ℚ) / 484], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (16 : ℚ) / 469, (54 : ℚ) / 1187], (10216 : ℚ) / 67, ⟨304, 18, (64 : ℚ) / 67⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723, (8 : ℚ) / 191], (22379 : ℚ) / 148, ⟨302, 18, (31 : ℚ) / 74⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084, (49 : ℚ) / 484], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827, (8 : ℚ) / 191], (20431 : ℚ) / 136, ⟨300, 18, (31 : ℚ) / 68⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (4 : ℚ) / 233], (11953 : ℚ) / 84, ⟨284, 18, (25 : ℚ) / 42⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (169 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (4 : ℚ) / 233], (24543 : ℚ) / 166, ⟨295, 18, (58 : ℚ) / 83⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (17 : ℚ) / 451], (4161 : ℚ) / 28, ⟨297, 18, (3 : ℚ) / 14⟩⟩,
  ⟨6, 4, 194481, (470644020 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (169 : ℚ) / 4356, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723], (13907 : ℚ) / 94, ⟨295, 18, (42 : ℚ) / 47⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (169 : ℚ) / 4356, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827], (5540 : ℚ) / 37, ⟨299, 18, (17 : ℚ) / 37⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109], (7927 : ℚ) / 56, ⟨283, 18, (3 : ℚ) / 28⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109], (11149 : ℚ) / 78, ⟨285, 18, (34 : ℚ) / 39⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (169 : ℚ) / 4356], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (9 : ℚ) / 323], (11669 : ℚ) / 80, ⟨291, 18, (29 : ℚ) / 40⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (169 : ℚ) / 4356], [(1 : ℚ) / 900, (12 : ℚ) / 743, (16 : ℚ) / 743], (2039 : ℚ) / 14, ⟨291, 18, (2 : ℚ) / 7⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 9/8]` (`B ≤ 161.9936`). -/
theorem cells_11_B_baseLcm_i0_ok :
            cells_11_B_baseLcm_i0.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def cells_11_B_baseLcm_i1 : List CellRow := [
  ⟨2, 8, 9, (108900 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161, (6 : ℚ) / 59], (162 : ℚ), ⟨323, 18, (1 : ℚ)⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161, (38 : ℚ) / 229], (23669 : ℚ) / 146, ⟨324, 18, (17 : ℚ) / 73⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212, (27 : ℚ) / 284, (9 : ℚ) / 71], (10444 : ℚ) / 65, ⟨321, 18, (23 : ℚ) / 65⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (15 : ℚ) / 242, (10 : ℚ) / 121, (14 : ℚ) / 127], (21749 : ℚ) / 137, ⟨317, 18, (69 : ℚ) / 137⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (11 : ℚ) / 256, (11 : ℚ) / 192, (11 : ℚ) / 144, (11 : ℚ) / 108], (12855 : ℚ) / 82, ⟨313, 18, (22 : ℚ) / 41⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (1 : ℚ) / 33, (4 : ℚ) / 99, (15 : ℚ) / 278, (10 : ℚ) / 139, (19 : ℚ) / 198], (7071 : ℚ) / 46, ⟨307, 18, (10 : ℚ) / 23⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142, (15 : ℚ) / 278, (10 : ℚ) / 139, (19 : ℚ) / 198], (24279 : ℚ) / 160, ⟨303, 18, (39 : ℚ) / 80⟩⟩,
  ⟨2, 8, 15, (181500 : ℚ) / 5227, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839, (15 : ℚ) / 278, (10 : ℚ) / 139, (19 : ℚ) / 198], (6779 : ℚ) / 45, ⟨301, 18, (13 : ℚ) / 45⟩⟩,
  ⟨3, 7, 27, (261360 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161], (13535 : ℚ) / 86, ⟨314, 18, (33 : ℚ) / 43⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161], (24029 : ℚ) / 150, ⟨320, 18, (29 : ℚ) / 75⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (1 : ℚ) / 4], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212, (26 : ℚ) / 165], (12809 : ℚ) / 80, ⟨320, 18, (9 : ℚ) / 40⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (21 : ℚ) / 257, (28 : ℚ) / 257], (12887 : ℚ) / 82, ⟨314, 18, (13 : ℚ) / 41⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (11 : ℚ) / 228, (11 : ℚ) / 171, (6 : ℚ) / 59], (36151 : ℚ) / 232, ⟨311, 18, (75 : ℚ) / 116⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (1 : ℚ) / 33, (4 : ℚ) / 99, (9 : ℚ) / 161, (6 : ℚ) / 59], (17311 : ℚ) / 113, ⟨306, 18, (44 : ℚ) / 113⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142, (9 : ℚ) / 161, (6 : ℚ) / 59], (13005 : ℚ) / 86, ⟨302, 18, (19 : ℚ) / 43⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1 : ℚ) / 4], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839, (9 : ℚ) / 161, (6 : ℚ) / 59], (21709 : ℚ) / 144, ⟨301, 18, (37 : ℚ) / 72⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212], (22620 : ℚ) / 149, ⟨303, 18, (93 : ℚ) / 149⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (7 : ℚ) / 212], (8653 : ℚ) / 54, ⟨320, 18, (13 : ℚ) / 27⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296, (4 : ℚ) / 45], (11905 : ℚ) / 76, ⟨313, 18, (11 : ℚ) / 38⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (11 : ℚ) / 228, (11 : ℚ) / 171], (19075 : ℚ) / 122, ⟨312, 18, (43 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (1 : ℚ) / 33, (4 : ℚ) / 99, (9 : ℚ) / 161], (5241 : ℚ) / 34, ⟨308, 18, (5 : ℚ) / 17⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142, (9 : ℚ) / 161], (1382 : ℚ) / 9, ⟨307, 18, (1 : ℚ) / 9⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839, (9 : ℚ) / 161], (8690 : ℚ) / 57, ⟨304, 18, (52 : ℚ) / 57⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296], (11237 : ℚ) / 74, ⟨303, 18, (26 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (7 : ℚ) / 296], (15985 : ℚ) / 104, ⟨307, 18, (21 : ℚ) / 52⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985, (14 : ℚ) / 247], (13581 : ℚ) / 89, ⟨305, 18, (17 : ℚ) / 89⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (1 : ℚ) / 33, (4 : ℚ) / 99], (8458 : ℚ) / 55, ⟨307, 18, (31 : ℚ) / 55⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142], (25039 : ℚ) / 164, ⟨305, 18, (29 : ℚ) / 82⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839], (17583 : ℚ) / 116, ⟨303, 18, (9 : ℚ) / 58⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985], (7321 : ℚ) / 51, ⟨287, 18, (5 : ℚ) / 51⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (14 : ℚ) / 1665, (56 : ℚ) / 4995, (224 : ℚ) / 14985], (16252 : ℚ) / 109, ⟨298, 18, (22 : ℚ) / 109⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109, (17 : ℚ) / 451], (4161 : ℚ) / 28, ⟨297, 18, (3 : ℚ) / 14⟩⟩,
  ⟨6, 4, 194481, (470644020 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723], (13907 : ℚ) / 94, ⟨295, 18, (42 : ℚ) / 47⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827], (5540 : ℚ) / 37, ⟨299, 18, (17 : ℚ) / 37⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109], (7927 : ℚ) / 56, ⟨283, 18, (3 : ℚ) / 28⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (25 : ℚ) / 1156], [(1 : ℚ) / 900, (4 : ℚ) / 455, (13 : ℚ) / 1109], (11149 : ℚ) / 78, ⟨285, 18, (34 : ℚ) / 39⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 202], (10549 : ℚ) / 72, ⟨293, 18, (1 : ℚ) / 36⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (25 : ℚ) / 1156, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (2 : ℚ) / 135, (8 : ℚ) / 405], (3958 : ℚ) / 27, ⟨293, 18, (5 : ℚ) / 27⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[9/8, 11/8]` (`B ≤ 162.1164`). -/
theorem cells_11_B_baseLcm_i1_ok :
            cells_11_B_baseLcm_i1.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def cells_11_B_baseLcm_i2 : List CellRow := [
  ⟨2, 8, 9, (33 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161, (5 : ℚ) / 66], (8451 : ℚ) / 52, ⟨325, 18, (1 : ℚ) / 26⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161, (38 : ℚ) / 229], (9822 : ℚ) / 61, ⟨322, 18, (2 : ℚ) / 61⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212, (27 : ℚ) / 284, (9 : ℚ) / 71], (4149 : ℚ) / 26, ⟨319, 18, (2 : ℚ) / 13⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (15 : ℚ) / 242, (10 : ℚ) / 121, (14 : ℚ) / 127], (10405 : ℚ) / 66, ⟨315, 18, (10 : ℚ) / 33⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (11 : ℚ) / 256, (11 : ℚ) / 192, (11 : ℚ) / 144, (11 : ℚ) / 108], (33313 : ℚ) / 214, ⟨311, 18, (36 : ℚ) / 107⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (17 : ℚ) / 557, (7 : ℚ) / 172, (7 : ℚ) / 129, (11 : ℚ) / 152, (11 : ℚ) / 114], (2605 : ℚ) / 17, ⟨306, 18, (8 : ℚ) / 17⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142, (15 : ℚ) / 278, (10 : ℚ) / 139, (19 : ℚ) / 198], (19259 : ℚ) / 128, ⟨300, 18, (59 : ℚ) / 64⟩⟩,
  ⟨2, 8, 15, (55 : ℚ) / 2, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839, (15 : ℚ) / 278, (10 : ℚ) / 139, (19 : ℚ) / 198], (7020 : ℚ) / 47, ⟨298, 18, (34 : ℚ) / 47⟩⟩,
  ⟨3, 7, 27, (261360 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161], (40337 : ℚ) / 256, ⟨315, 18, (17 : ℚ) / 128⟩⟩,
  ⟨3, 7, 45, (435600 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212, (9 : ℚ) / 161], (17481 : ℚ) / 109, ⟨320, 18, (82 : ℚ) / 109⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212, (37 : ℚ) / 281], (8548 : ℚ) / 53, ⟨322, 18, (30 : ℚ) / 53⟩⟩,
  ⟨3, 7, 125, (1210000 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (6 : ℚ) / 85, (8 : ℚ) / 85], (16213 : ℚ) / 102, ⟨317, 18, (46 : ℚ) / 51⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (6 : ℚ) / 131, (8 : ℚ) / 131, (18 : ℚ) / 221], (29035 : ℚ) / 184, ⟨315, 18, (55 : ℚ) / 92⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 161, (20 : ℚ) / 483, (9 : ℚ) / 161, (5 : ℚ) / 66], (8709 : ℚ) / 56, ⟨311, 18, (1 : ℚ) / 28⟩⟩,
  ⟨3, 7, 147, (1422960 : ℚ) / 2953, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142, (9 : ℚ) / 161, (5 : ℚ) / 66], (22009 : ℚ) / 144, ⟨305, 18, (49 : ℚ) / 72⟩⟩,
  ⟨3, 7, 165, (1597200 : ℚ) / 2953, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839, (9 : ℚ) / 161, (5 : ℚ) / 66], (27123 : ℚ) / 178, ⟨304, 18, (67 : ℚ) / 89⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212], (29183 : ℚ) / 192, ⟨303, 18, (95 : ℚ) / 96⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (7 : ℚ) / 212], (23101 : ℚ) / 144, ⟨320, 18, (61 : ℚ) / 72⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296, (4 : ℚ) / 45], (26347 : ℚ) / 168, ⟨313, 18, (55 : ℚ) / 84⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (11 : ℚ) / 228, (11 : ℚ) / 171], (11114 : ℚ) / 71, ⟨313, 18, (5 : ℚ) / 71⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 161, (20 : ℚ) / 483, (9 : ℚ) / 161], (17653 : ℚ) / 114, ⟨309, 18, (40 : ℚ) / 57⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142, (9 : ℚ) / 161], (1382 : ℚ) / 9, ⟨307, 18, (1 : ℚ) / 9⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404, (4489 : ℚ) / 30276], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839, (9 : ℚ) / 161], (8690 : ℚ) / 57, ⟨304, 18, (52 : ℚ) / 57⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296], (13379 : ℚ) / 88, ⟨304, 18, (3 : ℚ) / 44⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (7 : ℚ) / 296], (4001 : ℚ) / 26, ⟨307, 18, (10 : ℚ) / 13⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190, (14 : ℚ) / 247], (35139 : ℚ) / 230, ⟨305, 18, (64 : ℚ) / 115⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 161, (20 : ℚ) / 483], (5407 : ℚ) / 35, ⟨308, 18, (34 : ℚ) / 35⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (2 : ℚ) / 101, (8 : ℚ) / 303, (5 : ℚ) / 142], (25039 : ℚ) / 164, ⟨305, 18, (29 : ℚ) / 82⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084, (961 : ℚ) / 10404], [(1 : ℚ) / 900, (17 : ℚ) / 1208, (7 : ℚ) / 373, (21 : ℚ) / 839, (28 : ℚ) / 839], (17583 : ℚ) / 116, ⟨303, 18, (9 : ℚ) / 58⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190], (5893 : ℚ) / 41, ⟨287, 18, (19 : ℚ) / 41⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (3 : ℚ) / 190], (10002 : ℚ) / 67, ⟨298, 18, (38 : ℚ) / 67⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (14 : ℚ) / 355], (54357 : ℚ) / 364, ⟨298, 18, (121 : ℚ) / 182⟩⟩,
  ⟨6, 4, 194481, (470644020 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 241, (20 : ℚ) / 723], (13907 : ℚ) / 94, ⟨295, 18, (42 : ℚ) / 47⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (289 : ℚ) / 8100, (361 : ℚ) / 6084], [(1 : ℚ) / 900, (8 : ℚ) / 565, (23 : ℚ) / 1218, (46 : ℚ) / 1827], (5540 : ℚ) / 37, ⟨299, 18, (17 : ℚ) / 37⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (20809 : ℚ) / 146, ⟨285, 18, (4 : ℚ) / 73⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (17557 : ℚ) / 122, ⟨287, 18, (50 : ℚ) / 61⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (5 : ℚ) / 202], (10549 : ℚ) / 72, ⟨293, 18, (1 : ℚ) / 36⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (289 : ℚ) / 8100], [(1 : ℚ) / 900, (2 : ℚ) / 135, (8 : ℚ) / 405], (3958 : ℚ) / 27, ⟨293, 18, (5 : ℚ) / 27⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[11/8, 15/8]` (`B ≤ 162.5192`). -/
theorem cells_11_B_baseLcm_i2_ok :
            cells_11_B_baseLcm_i2.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def cells_11_B_baseLcm_i3 : List CellRow := [
  ⟨2, 8, 9, (217800 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (37 : ℚ) / 739, (31 : ℚ) / 346], (14108 : ℚ) / 87, ⟨324, 18, (28 : ℚ) / 87⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (37 : ℚ) / 739, (16 : ℚ) / 89], (26427 : ℚ) / 164, ⟨322, 18, (23 : ℚ) / 82⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (13 : ℚ) / 132, (13 : ℚ) / 99], (5411 : ℚ) / 34, ⟨318, 18, (5 : ℚ) / 17⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (121 : ℚ) / 900, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (17 : ℚ) / 269, (15 : ℚ) / 178, (10 : ℚ) / 89], (627 : ℚ) / 4, ⟨313, 18, (1 : ℚ) / 2⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (26 : ℚ) / 599, (11 : ℚ) / 190, (22 : ℚ) / 285, (88 : ℚ) / 855], (31799 : ℚ) / 206, ⟨308, 18, (75 : ℚ) / 103⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 181, (7 : ℚ) / 190, (37 : ℚ) / 739, (40 : ℚ) / 519, (93 : ℚ) / 905], (24889 : ℚ) / 164, ⟨303, 18, (43 : ℚ) / 82⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (34 : ℚ) / 1903, (45 : ℚ) / 1889, (60 : ℚ) / 1889, (37 : ℚ) / 739, (40 : ℚ) / 519, (93 : ℚ) / 905], (37673 : ℚ) / 252, ⟨298, 18, (125 : ℚ) / 126⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 545, (13 : ℚ) / 759, (33 : ℚ) / 1445, (25 : ℚ) / 821, (37 : ℚ) / 739, (40 : ℚ) / 519, (93 : ℚ) / 905], (27363 : ℚ) / 184, ⟨297, 18, (39 : ℚ) / 92⟩⟩,
  ⟨3, 7, 27, (653400 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (37 : ℚ) / 739], (27933 : ℚ) / 176, ⟨317, 18, (37 : ℚ) / 88⟩⟩,
  ⟨3, 7, 45, (1089000 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (37 : ℚ) / 739], (24551 : ℚ) / 152, ⟨323, 18, (3 : ℚ) / 76⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (25 : ℚ) / 179], (23094 : ℚ) / 143, ⟨322, 18, (142 : ℚ) / 143⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (121 : ℚ) / 900, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (17 : ℚ) / 234, (25 : ℚ) / 258], (9835 : ℚ) / 62, ⟨317, 18, (8 : ℚ) / 31⟩⟩,
  ⟨3, 7, 147, (508200 : ℚ) / 1447, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (26 : ℚ) / 597, (59 : ℚ) / 1016, (31 : ℚ) / 346], (46885 : ℚ) / 298, ⟨314, 18, (99 : ℚ) / 149⟩⟩,
  ⟨3, 7, 147, (508200 : ℚ) / 1447, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 181, (7 : ℚ) / 190, (37 : ℚ) / 739, (31 : ℚ) / 346], (42401 : ℚ) / 274, ⟨309, 18, (68 : ℚ) / 137⟩⟩,
  ⟨3, 7, 147, (508200 : ℚ) / 1447, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (34 : ℚ) / 1903, (45 : ℚ) / 1889, (60 : ℚ) / 1889, (37 : ℚ) / 739, (31 : ℚ) / 346], (12961 : ℚ) / 85, ⟨304, 18, (82 : ℚ) / 85⟩⟩,
  ⟨3, 7, 165, (3993000 : ℚ) / 10129, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900, (5041 : ℚ) / 22500], [(1 : ℚ) / 900, (7 : ℚ) / 545, (13 : ℚ) / 759, (33 : ℚ) / 1445, (25 : ℚ) / 821, (37 : ℚ) / 739, (31 : ℚ) / 346], (457 : ℚ) / 3, ⟨304, 18, (2 : ℚ) / 3⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401], (20981 : ℚ) / 136, ⟨308, 18, (37 : ℚ) / 68⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401], (36445 : ℚ) / 224, ⟨325, 18, (45 : ℚ) / 112⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (121 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (2 : ℚ) / 25], (65567 : ℚ) / 412, ⟨318, 18, (59 : ℚ) / 206⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100, (121 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (26 : ℚ) / 597, (59 : ℚ) / 1016], (14937 : ℚ) / 94, ⟨317, 18, (38 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 181, (7 : ℚ) / 190, (37 : ℚ) / 739], (6113 : ℚ) / 39, ⟨313, 18, (19 : ℚ) / 39⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (34 : ℚ) / 1903, (45 : ℚ) / 1889, (60 : ℚ) / 1889, (37 : ℚ) / 739], (25561 : ℚ) / 164, ⟨311, 18, (59 : ℚ) / 82⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (121 : ℚ) / 900], [(1 : ℚ) / 900, (7 : ℚ) / 545, (13 : ℚ) / 759, (33 : ℚ) / 1445, (25 : ℚ) / 821, (37 : ℚ) / 739], (10235 : ℚ) / 66, ⟨310, 18, (5 : ℚ) / 33⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185], (11379 : ℚ) / 74, ⟨307, 18, (20 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185], (4513 : ℚ) / 29, ⟨311, 18, (7 : ℚ) / 29⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (5 : ℚ) / 97], (24727 : ℚ) / 160, ⟨309, 18, (7 : ℚ) / 80⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 181, (7 : ℚ) / 190], (12306 : ℚ) / 79, ⟨311, 18, (43 : ℚ) / 79⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (34 : ℚ) / 1903, (45 : ℚ) / 1889, (60 : ℚ) / 1889], (1235 : ℚ) / 8, ⟨308, 18, (3 : ℚ) / 4⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (7 : ℚ) / 545, (13 : ℚ) / 759, (33 : ℚ) / 1445, (25 : ℚ) / 821], (3379 : ℚ) / 22, ⟨307, 18, (2 : ℚ) / 11⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094], (5799 : ℚ) / 40, ⟨289, 18, (19 : ℚ) / 20⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094], (16859 : ℚ) / 112, ⟨301, 18, (3 : ℚ) / 56⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (17 : ℚ) / 492], (10054 : ℚ) / 67, ⟨300, 18, (8 : ℚ) / 67⟩⟩,
  ⟨6, 4, 194481, (470644020 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (8 : ℚ) / 429, (14 : ℚ) / 563], (9991 : ℚ) / 67, ⟨298, 18, (16 : ℚ) / 67⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (9 : ℚ) / 694, (6 : ℚ) / 347, (8 : ℚ) / 347], (1663 : ℚ) / 11, ⟨302, 18, (4 : ℚ) / 11⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (20809 : ℚ) / 146, ⟨285, 18, (4 : ℚ) / 73⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (17557 : ℚ) / 122, ⟨287, 18, (50 : ℚ) / 61⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (13 : ℚ) / 594], (16191 : ℚ) / 110, ⟨294, 18, (21 : ℚ) / 55⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (5 : ℚ) / 368, (5 : ℚ) / 276], (13279 : ℚ) / 90, ⟨295, 18, (4 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[15/8, 23/8]` (`B ≤ 162.7009`). -/
theorem cells_11_B_baseLcm_i3_ok :
            cells_11_B_baseLcm_i3.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def prevCells_11_B_baseLcm_i3_s3 : List CellRow := [
  ⟨2, 8, 9, (217800 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (23 : ℚ) / 793, (92 : ℚ) / 2379, (8 : ℚ) / 101], (9537 : ℚ) / 58, ⟨328, 18, (25 : ℚ) / 29⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (23 : ℚ) / 793, (92 : ℚ) / 2379, (34 : ℚ) / 177], (29551 : ℚ) / 182, ⟨324, 18, (67 : ℚ) / 91⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (13 : ℚ) / 132, (13 : ℚ) / 99], (5411 : ℚ) / 34, ⟨318, 18, (5 : ℚ) / 17⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (9 : ℚ) / 143, (12 : ℚ) / 143, (7 : ℚ) / 62], (2038 : ℚ) / 13, ⟨313, 18, (7 : ℚ) / 13⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (15 : ℚ) / 392, (5 : ℚ) / 98, (8 : ℚ) / 101, (7 : ℚ) / 62], (16751 : ℚ) / 108, ⟨310, 18, (11 : ℚ) / 54⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (9 : ℚ) / 362, (6 : ℚ) / 181, (8 : ℚ) / 181, (8 : ℚ) / 101, (7 : ℚ) / 62], (10247 : ℚ) / 67, ⟨305, 18, (59 : ℚ) / 67⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (10 : ℚ) / 583, (18 : ℚ) / 787, (19 : ℚ) / 623, (22 : ℚ) / 541, (8 : ℚ) / 101, (7 : ℚ) / 62], (19885 : ℚ) / 132, ⟨301, 18, (19 : ℚ) / 66⟩⟩,
  ⟨2, 8, 15, (363000 : ℚ) / 20123, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 558, (9 : ℚ) / 538, (6 : ℚ) / 269, (8 : ℚ) / 269, (14 : ℚ) / 353, (8 : ℚ) / 101, (7 : ℚ) / 62], (22177 : ℚ) / 148, ⟨299, 18, (51 : ℚ) / 74⟩⟩,
  ⟨3, 7, 27, (653400 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (23 : ℚ) / 793, (92 : ℚ) / 2379], (12183 : ℚ) / 76, ⟨320, 18, (23 : ℚ) / 38⟩⟩,
  ⟨3, 7, 45, (1089000 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (23 : ℚ) / 793, (92 : ℚ) / 2379], (15985 : ℚ) / 98, ⟨326, 18, (11 : ℚ) / 49⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401, (20 : ℚ) / 171], (14785 : ℚ) / 91, ⟨324, 18, (86 : ℚ) / 91⟩⟩,
  ⟨3, 7, 125, (3025000 : ℚ) / 10129, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (9 : ℚ) / 143, (12 : ℚ) / 143], (9933 : ℚ) / 62, ⟨320, 18, (13 : ℚ) / 31⟩⟩,
  ⟨3, 7, 147, (508200 : ℚ) / 1447, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (15 : ℚ) / 392, (5 : ℚ) / 98, (8 : ℚ) / 101], (13233 : ℚ) / 83, ⟨318, 18, (72 : ℚ) / 83⟩⟩,
  ⟨3, 7, 147, (508200 : ℚ) / 1447, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (9 : ℚ) / 362, (6 : ℚ) / 181, (8 : ℚ) / 181, (8 : ℚ) / 101], (21389 : ℚ) / 136, ⟨314, 18, (37 : ℚ) / 68⟩⟩,
  ⟨3, 7, 147, (508200 : ℚ) / 1447, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (10 : ℚ) / 583, (18 : ℚ) / 787, (19 : ℚ) / 623, (22 : ℚ) / 541, (8 : ℚ) / 101], (19217 : ℚ) / 124, ⟨309, 18, (59 : ℚ) / 62⟩⟩,
  ⟨3, 7, 165, (3993000 : ℚ) / 10129, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 558, (9 : ℚ) / 538, (6 : ℚ) / 269, (8 : ℚ) / 269, (14 : ℚ) / 353, (8 : ℚ) / 101], (28795 : ℚ) / 186, ⟨309, 18, (58 : ℚ) / 93⟩⟩,
  ⟨4, 6, 135, (1306800 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401], (20981 : ℚ) / 136, ⟨308, 18, (37 : ℚ) / 68⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (12 : ℚ) / 401], (36445 : ℚ) / 224, ⟨325, 18, (45 : ℚ) / 112⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185, (9 : ℚ) / 133], (7523 : ℚ) / 47, ⟨320, 18, (6 : ℚ) / 47⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (15 : ℚ) / 392, (5 : ℚ) / 98], (9780 : ℚ) / 61, ⟨320, 18, (40 : ℚ) / 61⟩⟩,
  ⟨4, 6, 1323, (12806640 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (9 : ℚ) / 362, (6 : ℚ) / 181, (8 : ℚ) / 181], (6185 : ℚ) / 39, ⟨317, 18, (7 : ℚ) / 39⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (10 : ℚ) / 583, (18 : ℚ) / 787, (19 : ℚ) / 623, (22 : ℚ) / 541], (5834 : ℚ) / 37, ⟨315, 18, (13 : ℚ) / 37⟩⟩,
  ⟨4, 6, 1701, (16465680 : ℚ) / 2273, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (7 : ℚ) / 558, (9 : ℚ) / 538, (6 : ℚ) / 269, (8 : ℚ) / 269, (14 : ℚ) / 353], (26669 : ℚ) / 170, ⟨313, 18, (64 : ℚ) / 85⟩⟩,
  ⟨5, 5, 3125, (1210000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185], (11379 : ℚ) / 74, ⟨307, 18, (20 : ℚ) / 37⟩⟩,
  ⟨5, 5, 4375, (1694000 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (4 : ℚ) / 185], (4513 : ℚ) / 29, ⟨311, 18, (7 : ℚ) / 29⟩⟩,
  ⟨5, 5, 8575, (3320240 : ℚ) / 69, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (5 : ℚ) / 97], (24727 : ℚ) / 160, ⟨309, 18, (7 : ℚ) / 80⟩⟩,
  ⟨5, 5, 16807, (32538352 : ℚ) / 345, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (5 : ℚ) / 181, (7 : ℚ) / 190], (12306 : ℚ) / 79, ⟨311, 18, (43 : ℚ) / 79⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (34 : ℚ) / 1903, (45 : ℚ) / 1889, (60 : ℚ) / 1889], (1235 : ℚ) / 8, ⟨308, 18, (3 : ℚ) / 4⟩⟩,
  ⟨5, 5, 19683, (12702096 : ℚ) / 115, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900, (3721 : ℚ) / 44100], [(1 : ℚ) / 900, (7 : ℚ) / 545, (13 : ℚ) / 759, (33 : ℚ) / 1445, (25 : ℚ) / 821], (3379 : ℚ) / 22, ⟨307, 18, (2 : ℚ) / 11⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094], (5799 : ℚ) / 40, ⟨289, 18, (19 : ℚ) / 20⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094], (16859 : ℚ) / 112, ⟨301, 18, (3 : ℚ) / 56⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084, (49 : ℚ) / 900], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (17 : ℚ) / 492], (10054 : ℚ) / 67, ⟨300, 18, (8 : ℚ) / 67⟩⟩,
  ⟨6, 4, 194481, (470644020 : ℚ) / 323, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (8 : ℚ) / 429, (14 : ℚ) / 563], (9991 : ℚ) / 67, ⟨298, 18, (16 : ℚ) / 67⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (49 : ℚ) / 900], [(1 : ℚ) / 900, (9 : ℚ) / 694, (6 : ℚ) / 347, (8 : ℚ) / 347], (1663 : ℚ) / 11, ⟨302, 18, (4 : ℚ) / 11⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (20809 : ℚ) / 146, ⟨285, 18, (4 : ℚ) / 73⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (17557 : ℚ) / 122, ⟨287, 18, (50 : ℚ) / 61⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (1369 : ℚ) / 125316, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (11 : ℚ) / 1121, (13 : ℚ) / 594], (16191 : ℚ) / 110, ⟨294, 18, (21 : ℚ) / 55⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (5 : ℚ) / 368, (5 : ℚ) / 276], (13279 : ℚ) / 90, ⟨295, 18, (4 : ℚ) / 45⟩⟩
]

theorem prevCells_11_B_baseLcm_i3_s3_ok :
    prevCells_11_B_baseLcm_i3_s3.all (checkCellRow 11 ((9537 : ℚ) / 58)) = true := by
  decide +kernel

def lam_11_B_baseLcm_i3_s3 : List (ℕ × ℚ) := [(2, (3878145762556020 : ℚ)), (3, (1535899311903375 : ℚ)), (4, (799542235233724 : ℚ)), (5, (172160678642400 : ℚ)), (6, (55968452680613 : ℚ)), (7, (21375050197248 : ℚ))]

theorem lam_11_B_baseLcm_i3_s3_ok_p1 :
    (prevCells_11_B_baseLcm_i3_s3.take 19).all (checkCellLambdaRow lam_11_B_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_11_B_baseLcm_i3_s3_ok_p2 :
    (prevCells_11_B_baseLcm_i3_s3.drop 19).all (checkCellLambdaRow lam_11_B_baseLcm_i3_s3) = true := by
  decide +kernel

theorem lam_11_B_baseLcm_i3_s3_ok :
    prevCells_11_B_baseLcm_i3_s3.all (checkCellLambdaRow lam_11_B_baseLcm_i3_s3) = true :=
  StagedCells.list_all_of_split 19 prevCells_11_B_baseLcm_i3_s3 (checkCellLambdaRow lam_11_B_baseLcm_i3_s3) lam_11_B_baseLcm_i3_s3_ok_p1 lam_11_B_baseLcm_i3_s3_ok_p2

def B_prior_11_B_baseLcm_i3_s3 : ℚ := (9537 : ℚ) / 58

def pdW_11_B_baseLcm_i3_s3 : List PddWitness := [
  ⟨7, 2, 10, (19 : ℚ), ⟨320, 18, (81 : ℚ) / 110⟩, 165, 1, 56, 100⟩,
  ⟨7, 3, 10, (68 : ℚ), ⟨315, 18, (3 : ℚ) / 10⟩, 165, 1, 56, 100⟩,
  ⟨7, 4, 10, (147 : ℚ), ⟨310, 18, (13 : ℚ) / 22⟩, 165, 1, 56, 100⟩,
  ⟨8, 2, 7, (21 : ℚ), ⟨320, 18, (47 : ℚ) / 72⟩, 165, 1, 56, 100⟩,
  ⟨8, 3, 7, (77 : ℚ), ⟨315, 18, (31 : ℚ) / 97⟩, 165, 1, 56, 100⟩
]

theorem pdW_11_B_baseLcm_i3_s3_ok :
    pdW_11_B_baseLcm_i3_s3.all (checkPddWitnessRow 11 B_prior_11_B_baseLcm_i3_s3 StagedCellsLow.sharpM_11 lam_11_B_baseLcm_i3_s3 NQ_11_B_baseLcm_p_gt_12 facsBase_11) = true := by
  decide +kernel

def cells_11_B_baseLcm_i4 : List CellRow := [
  ⟨2, 8, 9, (72600 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (4 : ℚ) / 89, (8 : ℚ) / 101], (22977 : ℚ) / 142, ⟨323, 18, (44 : ℚ) / 71⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (4 : ℚ) / 89, (34 : ℚ) / 177], (25879 : ℚ) / 162, ⟨319, 18, (40 : ℚ) / 81⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (19 : ℚ) / 187, (21 : ℚ) / 155], (14775 : ℚ) / 94, ⟨314, 18, (17 : ℚ) / 47⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (9 : ℚ) / 140, (3 : ℚ) / 35, (4 : ℚ) / 35], (18209 : ℚ) / 118, ⟨308, 18, (37 : ℚ) / 59⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (15 : ℚ) / 392, (5 : ℚ) / 98, (8 : ℚ) / 101, (7 : ℚ) / 62], (13031 : ℚ) / 86, ⟨303, 18, (2 : ℚ) / 43⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (4 : ℚ) / 163, (16 : ℚ) / 489, (4 : ℚ) / 89, (8 : ℚ) / 101, (7 : ℚ) / 62], (11206 : ℚ) / 75, ⟨298, 18, (62 : ℚ) / 75⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (1 : ℚ) / 100, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (2 : ℚ) / 225, (9 : ℚ) / 551, (12 : ℚ) / 551, (16 : ℚ) / 551, (4 : ℚ) / 89, (8 : ℚ) / 101, (7 : ℚ) / 62], (23363 : ℚ) / 158, ⟨295, 18, (58 : ℚ) / 79⟩⟩,
  ⟨2, 8, 15, (121000 : ℚ) / 12857, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084, (1369 : ℚ) / 4356], [(1 : ℚ) / 900, (4 : ℚ) / 341, (13 : ℚ) / 831, (17 : ℚ) / 815, (45 : ℚ) / 1618, (4 : ℚ) / 89, (8 : ℚ) / 101, (7 : ℚ) / 62], (8235 : ℚ) / 56, ⟨294, 18, (3 : ℚ) / 28⟩⟩,
  ⟨3, 7, 27, (11880 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (4 : ℚ) / 89], (32167 : ℚ) / 204, ⟨315, 18, (37 : ℚ) / 102⟩⟩,
  ⟨3, 7, 45, (19800 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (4 : ℚ) / 89], (8827 : ℚ) / 55, ⟨320, 18, (54 : ℚ) / 55⟩⟩,
  ⟨3, 7, 125, (55000 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405, (18 : ℚ) / 145], (14447 : ℚ) / 90, ⟨321, 18, (2 : ℚ) / 45⟩⟩,
  ⟨3, 7, 125, (55000 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (12 : ℚ) / 185, (16 : ℚ) / 185], (44793 : ℚ) / 284, ⟨315, 18, (63 : ℚ) / 142⟩⟩,
  ⟨3, 7, 147, (64680 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (15 : ℚ) / 392, (5 : ℚ) / 98, (8 : ℚ) / 101], (10754 : ℚ) / 69, ⟨311, 18, (49 : ℚ) / 69⟩⟩,
  ⟨3, 7, 147, (64680 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (4 : ℚ) / 163, (16 : ℚ) / 489, (4 : ℚ) / 89, (8 : ℚ) / 101], (7841 : ℚ) / 51, ⟨307, 18, (25 : ℚ) / 51⟩⟩,
  ⟨3, 7, 147, (64680 : ℚ) / 353, [(1 : ℚ) / 900, (1 : ℚ) / 100, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (2 : ℚ) / 225, (9 : ℚ) / 551, (12 : ℚ) / 551, (16 : ℚ) / 551, (4 : ℚ) / 89, (8 : ℚ) / 101], (25265 : ℚ) / 166, ⟨304, 18, (33 : ℚ) / 83⟩⟩,
  ⟨3, 7, 165, (72600 : ℚ) / 353, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596, (1225 : ℚ) / 6084], [(1 : ℚ) / 900, (4 : ℚ) / 341, (13 : ℚ) / 831, (17 : ℚ) / 815, (45 : ℚ) / 1618, (4 : ℚ) / 89, (8 : ℚ) / 101], (7297 : ℚ) / 48, ⟨304, 18, (1 : ℚ) / 24⟩⟩,
  ⟨4, 6, 135, (435600 : ℚ) / 1303, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405], (19309 : ℚ) / 126, ⟨306, 18, (31 : ℚ) / 63⟩⟩,
  ⟨4, 6, 625, (6050000 : ℚ) / 3909, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (11 : ℚ) / 405], (13419 : ℚ) / 83, ⟨323, 18, (29 : ℚ) / 83⟩⟩,
  ⟨4, 6, 875, (8470000 : ℚ) / 3909, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063, (15 : ℚ) / 208], (17397 : ℚ) / 110, ⟨316, 18, (17 : ℚ) / 55⟩⟩,
  ⟨4, 6, 1225, (11858000 : ℚ) / 3909, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (25 : ℚ) / 324, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (15 : ℚ) / 392, (5 : ℚ) / 98], (16836 : ℚ) / 107, ⟨314, 18, (74 : ℚ) / 107⟩⟩,
  ⟨4, 6, 1323, (4268880 : ℚ) / 1303, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (4 : ℚ) / 163, (16 : ℚ) / 489, (4 : ℚ) / 89], (6849 : ℚ) / 44, ⟨311, 18, (7 : ℚ) / 22⟩⟩,
  ⟨4, 6, 1701, (5488560 : ℚ) / 1303, [(1 : ℚ) / 900, (1 : ℚ) / 100, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (2 : ℚ) / 225, (9 : ℚ) / 551, (12 : ℚ) / 551, (16 : ℚ) / 551, (4 : ℚ) / 89], (16016 : ℚ) / 103, ⟨310, 18, (102 : ℚ) / 103⟩⟩,
  ⟨4, 6, 1701, (5488560 : ℚ) / 1303, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324, (4225 : ℚ) / 34596], [(1 : ℚ) / 900, (4 : ℚ) / 341, (13 : ℚ) / 831, (17 : ℚ) / 815, (45 : ℚ) / 1618, (4 : ℚ) / 89], (3403 : ℚ) / 22, ⟨309, 18, (4 : ℚ) / 11⟩⟩,
  ⟨5, 5, 3125, (75625000 : ℚ) / 4919, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063], (20081 : ℚ) / 130, ⟨308, 18, (61 : ℚ) / 65⟩⟩,
  ⟨5, 5, 4375, (105875000 : ℚ) / 4919, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516], [(1 : ℚ) / 900, (3 : ℚ) / 398, (2 : ℚ) / 199, (5 : ℚ) / 373, (19 : ℚ) / 1063], (26887 : ℚ) / 172, ⟨312, 18, (55 : ℚ) / 86⟩⟩,
  ⟨5, 5, 8575, (207515000 : ℚ) / 4919, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (25 : ℚ) / 324], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094, (9 : ℚ) / 203], (25981 : ℚ) / 168, ⟨309, 18, (25 : ℚ) / 84⟩⟩,
  ⟨5, 5, 16807, (406729400 : ℚ) / 4919, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (3025 : ℚ) / 60516, (25 : ℚ) / 324], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (4 : ℚ) / 163, (16 : ℚ) / 489], (13759 : ℚ) / 88, ⟨312, 18, (31 : ℚ) / 44⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 4919, [(1 : ℚ) / 900, (1 : ℚ) / 100, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324], [(1 : ℚ) / 900, (2 : ℚ) / 225, (9 : ℚ) / 551, (12 : ℚ) / 551, (16 : ℚ) / 551], (6227 : ℚ) / 40, ⟨311, 18, (7 : ℚ) / 20⟩⟩,
  ⟨5, 5, 19683, (476328600 : ℚ) / 4919, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516, (25 : ℚ) / 324], [(1 : ℚ) / 900, (4 : ℚ) / 341, (13 : ℚ) / 831, (17 : ℚ) / 815, (45 : ℚ) / 1618], (25707 : ℚ) / 166, ⟨309, 18, (60 : ℚ) / 83⟩⟩,
  ⟨6, 4, 21875, (52937500 : ℚ) / 323, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094], (5799 : ℚ) / 40, ⟨289, 18, (19 : ℚ) / 20⟩⟩,
  ⟨6, 4, 60025, (145260500 : ℚ) / 323, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (3 : ℚ) / 389, (4 : ℚ) / 389, (15 : ℚ) / 1094], (16859 : ℚ) / 112, ⟨301, 18, (3 : ℚ) / 56⟩⟩,
  ⟨6, 4, 151263, (366056460 : ℚ) / 323, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084, (3025 : ℚ) / 60516], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466, (13 : ℚ) / 432], (25941 : ℚ) / 172, ⟨301, 18, (55 : ℚ) / 86⟩⟩,
  ⟨6, 4, 194481, (470644020 : ℚ) / 323, [(1 : ℚ) / 900, (1 : ℚ) / 100, (625 : ℚ) / 19044, (3025 : ℚ) / 60516], [(1 : ℚ) / 900, (2 : ℚ) / 225, (8 : ℚ) / 467, (9 : ℚ) / 394], (10090 : ℚ) / 67, ⟨301, 18, (13 : ℚ) / 67⟩⟩,
  ⟨6, 4, 321489, (778003380 : ℚ) / 323, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044, (3025 : ℚ) / 60516], [(1 : ℚ) / 900, (7 : ℚ) / 589, (10 : ℚ) / 631, (19 : ℚ) / 899], (14041 : ℚ) / 92, ⟨305, 18, (11 : ℚ) / 46⟩⟩,
  ⟨7, 3, 823543, (1992974060 : ℚ) / 239, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (20809 : ℚ) / 146, ⟨285, 18, (4 : ℚ) / 73⟩⟩,
  ⟨7, 3, 1058841, (2562395220 : ℚ) / 239, [(1 : ℚ) / 900, (1 : ℚ) / 100, (121 : ℚ) / 6084], [(1 : ℚ) / 900, (7 : ℚ) / 870, (5 : ℚ) / 466], (17557 : ℚ) / 122, ⟨287, 18, (50 : ℚ) / 61⟩⟩,
  ⟨7, 3, 4782969, (11574784980 : ℚ) / 239, [(1 : ℚ) / 900, (1 : ℚ) / 100, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (2 : ℚ) / 225, (6 : ℚ) / 263], (11653 : ℚ) / 79, ⟨295, 18, (1 : ℚ) / 79⟩⟩,
  ⟨7, 3, 5845851, (14146959420 : ℚ) / 239, [(1 : ℚ) / 900, (121 : ℚ) / 6084, (625 : ℚ) / 19044], [(1 : ℚ) / 900, (5 : ℚ) / 368, (5 : ℚ) / 276], (13279 : ℚ) / 90, ⟨295, 18, (4 : ℚ) / 45⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[23/8, 11/2]` (`B ≤ 161.8099`). -/
theorem cells_11_B_baseLcm_i4_ok :
            cells_11_B_baseLcm_i4.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
          decide +kernel

def tables_11_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (9 : ℚ) / 8, cells_11_B_baseLcm_i0⟩,
  ⟨(9 : ℚ) / 8, (11 : ℚ) / 8, cells_11_B_baseLcm_i1⟩,
  ⟨(11 : ℚ) / 8, (15 : ℚ) / 8, cells_11_B_baseLcm_i2⟩,
  ⟨(15 : ℚ) / 8, (23 : ℚ) / 8, cells_11_B_baseLcm_i3⟩,
  ⟨(23 : ℚ) / 8, (11 : ℚ) / 2, cells_11_B_baseLcm_i4⟩
]

theorem tables_11_B_baseLcm_cover :
    checkWCover 11 (tables_11_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_11_B_baseLcm_all_ok :
    ∀ t ∈ tables_11_B_baseLcm, t.rows.all (checkCellRow 11 B_scen_11_B_baseLcm) = true := by
  intro t ht
  simp only [tables_11_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cells_11_B_baseLcm_i0_ok
  · exact cells_11_B_baseLcm_i1_ok
  · exact cells_11_B_baseLcm_i2_ok
  · exact cells_11_B_baseLcm_i3_ok
  · exact cells_11_B_baseLcm_i4_ok

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_12`
(`D = 27720`, `B_scen = 162.7009`, `B_target = 163.2083`,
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
    164 1 79 100 modulus_11_B_baseLcm_p_gt_12 primes_11_B_baseLcm_p_gt_12_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B47`
(`D = 27720`, `B_scen = 162.7009`, `B_target = 163.2083`,
`33` primes in `[47..211]`). -/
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
    164 1 79 100 modulus_11_B_baseLcm_B47 primes_11_B_baseLcm_B47_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 11` W-sliced `PB → PD` endpoint for `B/baseLcm/B137`
(`D = 27720`, `B_scen = 162.7009`, `B_target = 163.2083`,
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
    164 1 79 100 modulus_11_B_baseLcm_B137 primes_11_B_baseLcm_B137_primeCert_ok le_rfl B_scen_le_target_11_B_baseLcm
    StagedCellsLow.allokCells_ok_11 tables_11_B_baseLcm_cover tables_11_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_11_B_baseLcm

/-! ### `n = 12` (`k = 13`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 214.5043`, `B_target = 223.5532`, `1` intervals) -/

section Track_12_P_baseLcm

def B_scen_12_P_baseLcm : ℚ := (25097 : ℚ) / 117
def B_target_12_P_baseLcm : ℚ := (558883 : ℚ) / 2500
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
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 224 4 11 100 modulus_12_P_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_p_gt_13 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_p_gt_13 224 4 11 100 modulus_12_P_baseLcm_p_gt_13
    primes_12_P_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `P/baseLcm` prime list `B157` (`38` primes, `[157..379]`). -/
def primes_12_P_baseLcm_B157 : List ℕ := [
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241,
  251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
  349, 353, 359, 367, 373, 379
]
def NQ_12_P_baseLcm_B157 : ℕ := 34223845356407796445476014868479658445206177885061089875371814150083150681586112503324892827
def modulus_12_P_baseLcm_B157 : ℕ := 12332904912635113527091736718005329717314498262660614347488986947123964179616371501698158379137720

theorem primes_12_P_baseLcm_B157_prod_eq : (primes_12_P_baseLcm_B157.prod : ℕ) = NQ_12_P_baseLcm_B157 := by decide +kernel

theorem primes_12_P_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 224 16 279 10000 modulus_12_P_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B157 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B157 224 16 279 10000 modulus_12_P_baseLcm_B157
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
    checkPrimeCert 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 224 1 44 100 modulus_12_P_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_P_baseLcm_B167 :
    (B_target_12_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_P_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_P_baseLcm primes_12_P_baseLcm_B167 224 1 44 100 modulus_12_P_baseLcm_B167
    primes_12_P_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_P_baseLcm_i0 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449, (121 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (8 : ℚ) / 171, (13 : ℚ) / 159, (11 : ℚ) / 95, (12 : ℚ) / 31], (25097 : ℚ) / 117, ⟨429, 18, (1 : ℚ) / 117⟩⟩
]

        /-- Kernel `checkCellFinal` check for interval `[1/2, 6/1]` (`B ≤ 214.5043`). -/
theorem cells_12_P_baseLcm_i0_ok :
            cells_12_P_baseLcm_i0.all (checkCellRow 12 B_scen_12_P_baseLcm) = true := by
          decide +kernel

def prevCells_12_P_baseLcm_i0_s5 : List CellRow := [
  ⟨0, 11, 1, (576 : ℚ) / 659, [(1156 : ℚ) / 1279161, (3844 : ℚ) / 900601, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (17956 : ℚ) / 231361, (21316 : ℚ) / 162409, (21316 : ℚ) / 162409, (400 : ℚ) / 1521, (121 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 892, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453, (15 : ℚ) / 728, (5 : ℚ) / 182, (10 : ℚ) / 273, (27 : ℚ) / 205, (24 : ℚ) / 53], (23851 : ℚ) / 104, ⟨458, 18, (35 : ℚ) / 52⟩⟩
]

theorem prevCells_12_P_baseLcm_i0_s5_ok :
    prevCells_12_P_baseLcm_i0_s5.all (checkCellRow 12 ((23851 : ℚ) / 104)) = true := by
  decide +kernel

def lam_12_P_baseLcm_i0_s5 : List (ℕ × ℚ) := [(0, (26230172065089531128 : ℚ))]

theorem lam_12_P_baseLcm_i0_s5_ok :
    prevCells_12_P_baseLcm_i0_s5.all (checkCellLambdaRow lam_12_P_baseLcm_i0_s5) = true := by
  decide +kernel

def dmaxW_12_P_baseLcm_i0_s5 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 9, 23, 6, (36 : ℚ) / 4225, (1 : ℚ), ⟨443, 18, (22 : ℚ) / 29⟩⟩,
  ⟨2, 10, 23, 2, (36 : ℚ) / 4225, (1 : ℚ), ⟨418, 18, (13 : ℚ) / 25⟩⟩
]

theorem dmaxW_12_P_baseLcm_i0_s5_ok :
    dmaxW_12_P_baseLcm_i0_s5.all (checkDmaxWitnessCellRow 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_P_baseLcm lam_12_P_baseLcm_i0_s5) = true := by
  decide +kernel

def B_prior_12_P_baseLcm_i0_s5 : ℚ := (23851 : ℚ) / 104

def pdW_12_P_baseLcm_i0_s5 : List PddWitness := [
  ⟨2, 7, 23, (5 : ℚ), ⟨447, 18, (19 : ℚ) / 56⟩, 230, 1, 66, 100⟩,
  ⟨2, 8, 23, (5 : ℚ), ⟨443, 18, (59 : ℚ) / 61⟩, 230, 1, 66, 100⟩,
  ⟨7, 3, 12, (1876 : ℚ), ⟨445, 18, (3 : ℚ) / 86⟩, 230, 1, 66, 100⟩,
  ⟨7, 4, 12, (2579 : ℚ), ⟨440, 18, (37 : ℚ) / 129⟩, 230, 1, 66, 100⟩,
  ⟨7, 5, 12, (3236 : ℚ), ⟨435, 18, (31 : ℚ) / 48⟩, 230, 1, 66, 100⟩,
  ⟨9, 2, 6, (3677 : ℚ), ⟨451, 18, (32 : ℚ) / 35⟩, 230, 1, 66, 100⟩,
  ⟨9, 3, 6, (3690 : ℚ), ⟨444, 18, (50 : ℚ) / 53⟩, 230, 1, 66, 100⟩,
  ⟨10, 2, 2, (3454 : ℚ), ⟨452, 18, (9 : ℚ) / 65⟩, 230, 1, 66, 100⟩
]

theorem pdW_12_P_baseLcm_i0_s5_ok :
    pdW_12_P_baseLcm_i0_s5.all (checkPddWitnessRow 12 B_prior_12_P_baseLcm_i0_s5 StagedCellsLow.sharpM_12 lam_12_P_baseLcm_i0_s5 NQ_12_P_baseLcm_p_gt_13 facsBase_12) = true := by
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
(`D = 360360`, `B_scen = 214.5043`, `B_target = 223.5532`,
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
    224 4 11 100 modulus_12_P_baseLcm_p_gt_13 primes_12_P_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B157`
(`D = 360360`, `B_scen = 214.5043`, `B_target = 223.5532`,
`38` primes in `[157..379]`). -/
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
    224 16 279 10000 modulus_12_P_baseLcm_B157 primes_12_P_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `P/baseLcm/B167`
(`D = 360360`, `B_scen = 214.5043`, `B_target = 223.5532`,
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
    224 1 44 100 modulus_12_P_baseLcm_B167 primes_12_P_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_12 tables_12_P_baseLcm_cover tables_12_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_P_baseLcm

/-! ### `n = 12` (`k = 13`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 205.8021`, `B_target = 206.0696`, `6` intervals) -/

section Track_12_B_baseLcm

def B_scen_12_B_baseLcm : ℚ := (19757 : ℚ) / 96
def B_target_12_B_baseLcm : ℚ := (257587 : ℚ) / 1250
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
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 207 1 93 100 modulus_12_B_baseLcm_p_gt_13 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_p_gt_13 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_p_gt_13.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_p_gt_13 207 1 93 100 modulus_12_B_baseLcm_p_gt_13
    primes_12_B_baseLcm_p_gt_13_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B157` (`35` primes, `[157..359]`). -/
def primes_12_B_baseLcm_B157 : List ℕ := [
  157, 163, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
  251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
  349, 353, 359
]
def NQ_12_B_baseLcm_B157 : ℕ := 880852296021422757812110692834755791065319139430029454176840737173266416159419239467
def modulus_12_B_baseLcm_B157 : ℕ := 317423933394279905005172209269932596868298405085005414107166328047758285727208317134328120

theorem primes_12_B_baseLcm_B157_prod_eq : (primes_12_B_baseLcm_B157.prod : ℕ) = NQ_12_B_baseLcm_B157 := by decide +kernel

theorem primes_12_B_baseLcm_B157_primeCert_ok :
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 207 32 1163 40000 modulus_12_B_baseLcm_B157 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B157 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B157.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B157 207 32 1163 40000 modulus_12_B_baseLcm_B157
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
    checkPrimeCert 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 207 1 93 100 modulus_12_B_baseLcm_B167 = true := by
  decide +kernel

theorem log_mul_prod_gt_12_B_baseLcm_B167 :
    (B_target_12_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_12_B_baseLcm_B167.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_12_B_baseLcm primes_12_B_baseLcm_B167 207 1 93 100 modulus_12_B_baseLcm_B167
    primes_12_B_baseLcm_B167_primeCert_ok).2.2.2

def cells_12_B_baseLcm_i0 : List CellRow := [
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367, (23 : ℚ) / 355, (7 : ℚ) / 79], (15063 : ℚ) / 74, ⟨407, 18, (4 : ℚ) / 37⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367, (23 : ℚ) / 355, (21 : ℚ) / 136], (28031 : ℚ) / 140, ⟨400, 18, (31 : ℚ) / 70⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367, (14 : ℚ) / 149, (55 : ℚ) / 439], (10560 : ℚ) / 53, ⟨398, 18, (26 : ℚ) / 53⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (1444 : ℚ) / 8281, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (34 : ℚ) / 543, (136 : ℚ) / 1629, (181 : ℚ) / 1626], (36375 : ℚ) / 184, ⟨395, 18, (35 : ℚ) / 92⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (17 : ℚ) / 392, (17 : ℚ) / 294, (30 : ℚ) / 389, (40 : ℚ) / 389], (21115 : ℚ) / 108, ⟨391, 18, (1 : ℚ) / 54⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (4 : ℚ) / 129, (16 : ℚ) / 387, (43 : ℚ) / 780, (43 : ℚ) / 585, (59 : ℚ) / 602], (18173 : ℚ) / 94, ⟨386, 18, (31 : ℚ) / 47⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531, (13 : ℚ) / 580, (11 : ℚ) / 368, (11 : ℚ) / 276, (29 : ℚ) / 544, (15 : ℚ) / 211, (20 : ℚ) / 211], (24425 : ℚ) / 128, ⟨381, 18, (41 : ℚ) / 64⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 327, (20 : ℚ) / 981, (9 : ℚ) / 331, (14 : ℚ) / 367, (29 : ℚ) / 544, (15 : ℚ) / 211, (20 : ℚ) / 211], (12087 : ℚ) / 64, ⟨377, 18, (23 : ℚ) / 32⟩⟩,
  ⟨2, 9, 9, (6480 : ℚ) / 301, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (18 : ℚ) / 1655, (23 : ℚ) / 1586, (46 : ℚ) / 2379, (184 : ℚ) / 7137, (14 : ℚ) / 367, (29 : ℚ) / 544, (15 : ℚ) / 211, (20 : ℚ) / 211], (7507 : ℚ) / 40, ⟨375, 18, (7 : ℚ) / 20⟩⟩,
  ⟨3, 8, 27, (155520 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367, (23 : ℚ) / 355], (10838 : ℚ) / 55, ⟨394, 18, (6 : ℚ) / 55⟩⟩,
  ⟨3, 8, 45, (259200 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367, (23 : ℚ) / 355], (18411 : ℚ) / 92, ⟨400, 18, (11 : ℚ) / 46⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367, (25 : ℚ) / 163], (14257 : ℚ) / 72, ⟨396, 18, (1 : ℚ) / 36⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (11 : ℚ) / 134, (22 : ℚ) / 201], (4886 : ℚ) / 25, ⟨390, 18, (22 : ℚ) / 25⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 210, (22 : ℚ) / 315, (65 : ℚ) / 698], (18493 : ℚ) / 96, ⟨385, 18, (13 : ℚ) / 48⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (11 : ℚ) / 322, (19 : ℚ) / 417, (23 : ℚ) / 355, (7 : ℚ) / 79], (51127 : ℚ) / 268, ⟨381, 18, (73 : ℚ) / 134⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531, (13 : ℚ) / 580, (11 : ℚ) / 368, (11 : ℚ) / 276, (23 : ℚ) / 355, (7 : ℚ) / 79], (31345 : ℚ) / 166, ⟨377, 18, (54 : ℚ) / 83⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 327, (20 : ℚ) / 981, (9 : ℚ) / 331, (14 : ℚ) / 367, (23 : ℚ) / 355, (7 : ℚ) / 79], (13729 : ℚ) / 73, ⟨376, 18, (10 : ℚ) / 73⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (18 : ℚ) / 1655, (23 : ℚ) / 1586, (46 : ℚ) / 2379, (184 : ℚ) / 7137, (14 : ℚ) / 367, (23 : ℚ) / 355, (7 : ℚ) / 79], (8036 : ℚ) / 43, ⟨373, 18, (33 : ℚ) / 43⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367], (15536 : ℚ) / 81, ⟨383, 18, (49 : ℚ) / 81⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (14 : ℚ) / 367], (72359 : ℚ) / 360, ⟨401, 18, (179 : ℚ) / 180⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463, (7 : ℚ) / 68], (23795 : ℚ) / 122, ⟨390, 18, (5 : ℚ) / 61⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (12 : ℚ) / 221, (16 : ℚ) / 221], (28497 : ℚ) / 146, ⟨390, 18, (27 : ℚ) / 73⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (11 : ℚ) / 322, (19 : ℚ) / 417, (23 : ℚ) / 355], (30107 : ℚ) / 156, ⟨385, 18, (77 : ℚ) / 78⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531, (13 : ℚ) / 580, (11 : ℚ) / 368, (11 : ℚ) / 276, (23 : ℚ) / 355], (8215 : ℚ) / 43, ⟨382, 18, (4 : ℚ) / 43⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 327, (20 : ℚ) / 981, (9 : ℚ) / 331, (14 : ℚ) / 367, (23 : ℚ) / 355], (28741 : ℚ) / 152, ⟨378, 18, (13 : ℚ) / 76⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (1444 : ℚ) / 8281], [(1 : ℚ) / 1107, (18 : ℚ) / 1655, (23 : ℚ) / 1586, (46 : ℚ) / 2379, (184 : ℚ) / 7137, (14 : ℚ) / 367, (23 : ℚ) / 355], (21083 : ℚ) / 112, ⟨376, 18, (27 : ℚ) / 56⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463], (26199 : ℚ) / 136, ⟨385, 18, (19 : ℚ) / 68⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (11 : ℚ) / 463], (7981 : ℚ) / 41, ⟨389, 18, (13 : ℚ) / 41⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337, (13 : ℚ) / 210], (14009 : ℚ) / 73, ⟨383, 18, (59 : ℚ) / 73⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (11 : ℚ) / 322, (19 : ℚ) / 417], (2339 : ℚ) / 12, ⟨389, 18, (5 : ℚ) / 6⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531, (13 : ℚ) / 580, (11 : ℚ) / 368, (11 : ℚ) / 276], (18911 : ℚ) / 98, ⟨385, 18, (46 : ℚ) / 49⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 327, (20 : ℚ) / 981, (9 : ℚ) / 331, (14 : ℚ) / 367], (21775 : ℚ) / 114, ⟨382, 18, (1 : ℚ) / 57⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (18 : ℚ) / 1655, (23 : ℚ) / 1586, (46 : ℚ) / 2379, (184 : ℚ) / 7137, (14 : ℚ) / 367], (20501 : ℚ) / 108, ⟨379, 18, (35 : ℚ) / 54⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337], (9911 : ℚ) / 54, ⟨367, 18, (2 : ℚ) / 27⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (6 : ℚ) / 337], (17912 : ℚ) / 95, ⟨377, 18, (9 : ℚ) / 95⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959, (17 : ℚ) / 409], (25467 : ℚ) / 134, ⟨380, 18, (7 : ℚ) / 67⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531, (9 : ℚ) / 389, (12 : ℚ) / 389], (22760 : ℚ) / 121, ⟨376, 18, (24 : ℚ) / 121⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 327, (20 : ℚ) / 981, (9 : ℚ) / 331], (18371 : ℚ) / 98, ⟨374, 18, (45 : ℚ) / 49⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (18 : ℚ) / 1655, (23 : ℚ) / 1586, (46 : ℚ) / 2379, (184 : ℚ) / 7137], (9500 : ℚ) / 51, ⟨372, 18, (28 : ℚ) / 51⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959], (15289 : ℚ) / 86, ⟨355, 18, (24 : ℚ) / 43⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (12100 : ℚ) / 405769], [(1 : ℚ) / 1107, (5 : ℚ) / 711, (11 : ℚ) / 1173, (37 : ℚ) / 2959], (21387 : ℚ) / 116, ⟨368, 18, (43 : ℚ) / 58⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281, (14884 : ℚ) / 312481], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531, (13 : ℚ) / 430], (14262 : ℚ) / 79, ⟨361, 18, (5 : ℚ) / 79⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (3 : ℚ) / 179, (4 : ℚ) / 179], (7067 : ℚ) / 38, ⟨371, 18, (18 : ℚ) / 19⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769, (14884 : ℚ) / 312481], [(1 : ℚ) / 1107, (1 : ℚ) / 88, (1 : ℚ) / 66, (2 : ℚ) / 99], (10163 : ℚ) / 55, ⟨369, 18, (31 : ℚ) / 55⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531], (15091 : ℚ) / 88, ⟨342, 18, (43 : ℚ) / 44⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (144 : ℚ) / 8281], [(1 : ℚ) / 1107, (5 : ℚ) / 708, (5 : ℚ) / 531], (20753 : ℚ) / 114, ⟨364, 18, (5 : ℚ) / 57⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (12100 : ℚ) / 405769], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 986], (33445 : ℚ) / 188, ⟨355, 18, (75 : ℚ) / 94⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (144 : ℚ) / 8281, (12100 : ℚ) / 405769], [(1 : ℚ) / 1107, (7 : ℚ) / 565, (15 : ℚ) / 908], (13315 : ℚ) / 72, ⟨369, 18, (31 : ℚ) / 36⟩⟩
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
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141, (9 : ℚ) / 86], (5954 : ℚ) / 29, ⟨410, 18, (18 : ℚ) / 29⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141, (15 : ℚ) / 88], (12143 : ℚ) / 60, ⟨404, 18, (23 : ℚ) / 30⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (14 : ℚ) / 367, (14 : ℚ) / 149, (55 : ℚ) / 439], (13217 : ℚ) / 66, ⟨400, 18, (17 : ℚ) / 33⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (22500 : ℚ) / 142129, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (34 : ℚ) / 543, (136 : ℚ) / 1629, (181 : ℚ) / 1626], (7352 : ℚ) / 37, ⟨397, 18, (15 : ℚ) / 37⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 387, (14 : ℚ) / 239, (56 : ℚ) / 717, (78 : ℚ) / 749], (15174 : ℚ) / 77, ⟨394, 18, (10 : ℚ) / 77⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (38 : ℚ) / 1217, (51 : ℚ) / 1225, (68 : ℚ) / 1225, (47 : ℚ) / 635, (23 : ℚ) / 233], (22561 : ℚ) / 116, ⟨388, 18, (57 : ℚ) / 58⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (12 : ℚ) / 547, (11 : ℚ) / 376, (11 : ℚ) / 282, (22 : ℚ) / 423, (16 : ℚ) / 219, (34 : ℚ) / 349], (3455 : ℚ) / 18, ⟨383, 18, (8 : ℚ) / 9⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141, (16 : ℚ) / 219, (34 : ℚ) / 349], (14936 : ℚ) / 79, ⟨378, 18, (10 : ℚ) / 79⟩⟩,
  ⟨2, 9, 9, (518400 : ℚ) / 24337, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141, (16 : ℚ) / 219, (34 : ℚ) / 349], (27471 : ℚ) / 146, ⟨376, 18, (23 : ℚ) / 73⟩⟩,
  ⟨3, 8, 27, (155520 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141], (26783 : ℚ) / 134, ⟨399, 18, (50 : ℚ) / 67⟩⟩,
  ⟨3, 8, 45, (259200 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141], (16438 : ℚ) / 81, ⟨405, 18, (71 : ℚ) / 81⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (14 : ℚ) / 367, (25 : ℚ) / 163], (19909 : ℚ) / 100, ⟨398, 18, (9 : ℚ) / 50⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (11 : ℚ) / 134, (22 : ℚ) / 201], (6092 : ℚ) / 31, ⟨393, 18, (1 : ℚ) / 31⟩⟩,
  ⟨3, 8, 75, (432000 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (12 : ℚ) / 245, (16 : ℚ) / 245, (9 : ℚ) / 86], (143275 : ℚ) / 736, ⟨389, 18, (123 : ℚ) / 368⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (13 : ℚ) / 409, (27 : ℚ) / 637, (36 : ℚ) / 637, (9 : ℚ) / 86], (23919 : ℚ) / 124, ⟨385, 18, (49 : ℚ) / 62⟩⟩,
  ⟨3, 8, 81, (466560 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (12 : ℚ) / 547, (11 : ℚ) / 376, (11 : ℚ) / 282, (22 : ℚ) / 423, (9 : ℚ) / 86], (14479 : ℚ) / 76, ⟨381, 18, (1 : ℚ) / 38⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141, (9 : ℚ) / 86], (11519 : ℚ) / 61, ⟨377, 18, (41 : ℚ) / 61⟩⟩,
  ⟨3, 8, 99, (570240 : ℚ) / 1891, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129, (400 : ℚ) / 1521], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141, (9 : ℚ) / 86], (29693 : ℚ) / 158, ⟨375, 18, (68 : ℚ) / 79⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (14 : ℚ) / 367], (14273 : ℚ) / 74, ⟨385, 18, (28 : ℚ) / 37⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (14 : ℚ) / 367], (30311 : ℚ) / 150, ⟨404, 18, (11 : ℚ) / 75⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621, (41 : ℚ) / 472], (15968 : ℚ) / 81, ⟨394, 18, (22 : ℚ) / 81⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (12 : ℚ) / 245, (16 : ℚ) / 245], (13091 : ℚ) / 66, ⟨396, 18, (23 : ℚ) / 33⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (13 : ℚ) / 409, (27 : ℚ) / 637, (36 : ℚ) / 637], (11963 : ℚ) / 61, ⟨392, 18, (14 : ℚ) / 61⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (12 : ℚ) / 547, (11 : ℚ) / 376, (11 : ℚ) / 282, (22 : ℚ) / 423], (22473 : ℚ) / 116, ⟨387, 18, (27 : ℚ) / 58⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141], (34735 : ℚ) / 182, ⟨381, 18, (64 : ℚ) / 91⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912, (17 : ℚ) / 621, (7 : ℚ) / 188, (7 : ℚ) / 141], (55183 : ℚ) / 290, ⟨380, 18, (83 : ℚ) / 145⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621], (19759 : ℚ) / 102, ⟨387, 18, (22 : ℚ) / 51⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 621], (31709 : ℚ) / 162, ⟨391, 18, (38 : ℚ) / 81⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (23 : ℚ) / 351], (17801 : ℚ) / 92, ⟨386, 18, (45 : ℚ) / 46⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (19 : ℚ) / 541, (31 : ℚ) / 662], (18230 : ℚ) / 93, ⟨392, 18, (4 : ℚ) / 93⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (1 : ℚ) / 44, (1 : ℚ) / 33, (4 : ℚ) / 99], (22857 : ℚ) / 118, ⟨387, 18, (24 : ℚ) / 59⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789, (17 : ℚ) / 621, (14 : ℚ) / 367], (29801 : ℚ) / 156, ⟨382, 18, (5 : ℚ) / 78⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009, (20164 : ℚ) / 184041], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912, (17 : ℚ) / 621, (14 : ℚ) / 367], (31561 : ℚ) / 166, ⟨380, 18, (21 : ℚ) / 83⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463], (7604 : ℚ) / 41, ⟨370, 18, (38 : ℚ) / 41⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463], (3619 : ℚ) / 19, ⟨380, 18, (18 : ℚ) / 19⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (13 : ℚ) / 297], (24853 : ℚ) / 130, ⟨382, 18, (23 : ℚ) / 65⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (5 : ℚ) / 211, (14 : ℚ) / 443], (33605 : ℚ) / 178, ⟨377, 18, (52 : ℚ) / 89⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789, (17 : ℚ) / 621], (21373 : ℚ) / 114, ⟨374, 18, (55 : ℚ) / 57⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4356 : ℚ) / 61009], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912, (17 : ℚ) / 621], (4851 : ℚ) / 26, ⟨373, 18, (2 : ℚ) / 13⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433], (94625 : ℚ) / 528, ⟨358, 18, (113 : ℚ) / 264⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433], (31587 : ℚ) / 170, ⟨371, 18, (52 : ℚ) / 85⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (6 : ℚ) / 215], (26207 : ℚ) / 144, ⟨363, 18, (71 : ℚ) / 72⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789], (31065 : ℚ) / 166, ⟨374, 18, (23 : ℚ) / 83⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912], (32777 : ℚ) / 176, ⟨372, 18, (41 : ℚ) / 88⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (17247 : ℚ) / 100, ⟨344, 18, (47 : ℚ) / 50⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (7321 : ℚ) / 40, ⟨366, 18, (1 : ℚ) / 20⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 262], (9285 : ℚ) / 52, ⟨357, 18, (3 : ℚ) / 26⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (5 : ℚ) / 437, (11 : ℚ) / 721], (17845 : ℚ) / 96, ⟨371, 18, (37 : ℚ) / 48⟩⟩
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

def cells_12_B_baseLcm_i2 : List CellRow := [
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (4 : ℚ) / 69, (11 : ℚ) / 141], (19757 : ℚ) / 96, ⟨411, 18, (29 : ℚ) / 48⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (4 : ℚ) / 69, (15 : ℚ) / 88], (16089 : ℚ) / 80, ⟨402, 18, (9 : ℚ) / 40⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (14 : ℚ) / 143, (44 : ℚ) / 337], (16165 : ℚ) / 81, ⟨399, 18, (11 : ℚ) / 81⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (19 : ℚ) / 297, (18 : ℚ) / 211, (24 : ℚ) / 211], (39901 : ℚ) / 202, ⟨395, 18, (6 : ℚ) / 101⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 387, (14 : ℚ) / 239, (56 : ℚ) / 717, (78 : ℚ) / 749], (13837 : ℚ) / 71, ⟨389, 18, (55 : ℚ) / 71⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (10 : ℚ) / 321, (14 : ℚ) / 337, (1 : ℚ) / 18, (2 : ℚ) / 27, (8 : ℚ) / 81], (11155 : ℚ) / 58, ⟨384, 18, (19 : ℚ) / 29⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (11 : ℚ) / 537, (18 : ℚ) / 659, (11 : ℚ) / 302, (1 : ℚ) / 18, (2 : ℚ) / 27, (8 : ℚ) / 81], (15997 : ℚ) / 84, ⟨380, 18, (37 : ℚ) / 42⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 503, (9 : ℚ) / 485, (12 : ℚ) / 485, (13 : ℚ) / 376, (1 : ℚ) / 18, (2 : ℚ) / 27, (8 : ℚ) / 81], (15053 : ℚ) / 80, ⟨376, 18, (13 : ℚ) / 40⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464, (13 : ℚ) / 376, (1 : ℚ) / 18, (2 : ℚ) / 27, (8 : ℚ) / 81], (15733 : ℚ) / 84, ⟨374, 18, (25 : ℚ) / 42⟩⟩,
  ⟨3, 8, 27, (1555200 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (4 : ℚ) / 69], (21870 : ℚ) / 109, ⟨401, 18, (31 : ℚ) / 109⟩⟩,
  ⟨3, 8, 45, (2592000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (4 : ℚ) / 69], (8352 : ℚ) / 41, ⟨407, 18, (17 : ℚ) / 41⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (17 : ℚ) / 125], (31055 : ℚ) / 154, ⟨403, 18, (24 : ℚ) / 77⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (22 : ℚ) / 301, (23 : ℚ) / 236], (12149 : ℚ) / 61, ⟨398, 18, (20 : ℚ) / 61⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (8 : ℚ) / 171, (32 : ℚ) / 513, (128 : ℚ) / 1539], (56187 : ℚ) / 286, ⟨392, 18, (131 : ℚ) / 143⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (10 : ℚ) / 321, (14 : ℚ) / 337, (4 : ℚ) / 69, (11 : ℚ) / 141], (23353 : ℚ) / 120, ⟨389, 18, (13 : ℚ) / 60⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (11 : ℚ) / 537, (18 : ℚ) / 659, (11 : ℚ) / 302, (4 : ℚ) / 69, (11 : ℚ) / 141], (20043 : ℚ) / 104, ⟨385, 18, (23 : ℚ) / 52⟩⟩,
  ⟨3, 8, 99, (518400 : ℚ) / 1759, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 503, (9 : ℚ) / 485, (12 : ℚ) / 485, (13 : ℚ) / 376, (4 : ℚ) / 69, (11 : ℚ) / 141], (29897 : ℚ) / 156, ⟨383, 18, (23 : ℚ) / 78⟩⟩,
  ⟨3, 8, 99, (518400 : ℚ) / 1759, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464, (13 : ℚ) / 376, (4 : ℚ) / 69, (11 : ℚ) / 141], (4388 : ℚ) / 23, ⟨381, 18, (13 : ℚ) / 23⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376], (15394 : ℚ) / 79, ⟨389, 18, (57 : ℚ) / 79⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376], (43872 : ℚ) / 215, ⟨408, 18, (24 : ℚ) / 215⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (26 : ℚ) / 281], (30515 : ℚ) / 154, ⟨396, 18, (23 : ℚ) / 77⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (12 : ℚ) / 245, (16 : ℚ) / 245], (13091 : ℚ) / 66, ⟨396, 18, (23 : ℚ) / 33⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (10 : ℚ) / 321, (14 : ℚ) / 337, (4 : ℚ) / 69], (11576 : ℚ) / 59, ⟨392, 18, (24 : ℚ) / 59⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (11 : ℚ) / 537, (18 : ℚ) / 659, (11 : ℚ) / 302, (4 : ℚ) / 69], (26427 : ℚ) / 136, ⟨388, 18, (43 : ℚ) / 68⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 503, (9 : ℚ) / 485, (12 : ℚ) / 485, (13 : ℚ) / 376, (4 : ℚ) / 69], (25157 : ℚ) / 131, ⟨384, 18, (10 : ℚ) / 131⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (22500 : ℚ) / 142129], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464, (13 : ℚ) / 376, (4 : ℚ) / 69], (7086 : ℚ) / 37, ⟨383, 18, (1 : ℚ) / 37⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413], (7219 : ℚ) / 37, ⟨390, 18, (8 : ℚ) / 37⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413], (12419 : ℚ) / 63, ⟨394, 18, (16 : ℚ) / 63⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 302], (50933 : ℚ) / 262, ⟨388, 18, (105 : ℚ) / 131⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (10 : ℚ) / 321, (14 : ℚ) / 337], (19351 : ℚ) / 98, ⟨394, 18, (45 : ℚ) / 49⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (11 : ℚ) / 537, (18 : ℚ) / 659, (11 : ℚ) / 302], (35203 : ℚ) / 180, ⟨391, 18, (13 : ℚ) / 90⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 503, (9 : ℚ) / 485, (12 : ℚ) / 485, (13 : ℚ) / 376], (3286 : ℚ) / 17, ⟨386, 18, (10 : ℚ) / 17⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464, (13 : ℚ) / 376], (30019 : ℚ) / 156, ⟨384, 18, (67 : ℚ) / 78⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463], (7604 : ℚ) / 41, ⟨370, 18, (38 : ℚ) / 41⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463], (3619 : ℚ) / 19, ⟨380, 18, (18 : ℚ) / 19⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (9 : ℚ) / 236], (48001 : ℚ) / 250, ⟨384, 18, (1 : ℚ) / 125⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (1 : ℚ) / 47, (4 : ℚ) / 141], (11025 : ℚ) / 58, ⟨380, 18, (5 : ℚ) / 29⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 503, (9 : ℚ) / 485, (12 : ℚ) / 485], (15889 : ℚ) / 84, ⟨378, 18, (13 : ℚ) / 42⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464], (12992 : ℚ) / 69, ⟨376, 18, (40 : ℚ) / 69⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433], (94625 : ℚ) / 528, ⟨358, 18, (113 : ℚ) / 264⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433], (31587 : ℚ) / 170, ⟨371, 18, (52 : ℚ) / 85⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (6 : ℚ) / 215], (26207 : ℚ) / 144, ⟨363, 18, (71 : ℚ) / 72⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (4 : ℚ) / 263, (16 : ℚ) / 789], (31065 : ℚ) / 166, ⟨374, 18, (23 : ℚ) / 83⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912], (32777 : ℚ) / 176, ⟨372, 18, (41 : ℚ) / 88⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (17247 : ℚ) / 100, ⟨344, 18, (47 : ℚ) / 50⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (7321 : ℚ) / 40, ⟨366, 18, (1 : ℚ) / 20⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 262], (9285 : ℚ) / 52, ⟨357, 18, (3 : ℚ) / 26⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (5 : ℚ) / 437, (11 : ℚ) / 721], (17845 : ℚ) / 96, ⟨371, 18, (37 : ℚ) / 48⟩⟩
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

def prevCells_12_B_baseLcm_i2_s3 : List CellRow := [
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (9 : ℚ) / 563, (11 : ℚ) / 516, (11 : ℚ) / 387, (13 : ℚ) / 343, (3 : ℚ) / 49], (19857 : ℚ) / 94, ⟨422, 18, (23 : ℚ) / 47⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (9 : ℚ) / 563, (11 : ℚ) / 516, (11 : ℚ) / 387, (13 : ℚ) / 343, (16 : ℚ) / 81], (27365 : ℚ) / 134, ⟨408, 18, (29 : ℚ) / 67⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (20 : ℚ) / 217, (56 : ℚ) / 411], (8586 : ℚ) / 43, ⟨399, 18, (15 : ℚ) / 43⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (12 : ℚ) / 221, (16 : ℚ) / 221, (56 : ℚ) / 411], (8135 : ℚ) / 41, ⟨396, 18, (34 : ℚ) / 41⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (10 : ℚ) / 277, (13 : ℚ) / 270, (26 : ℚ) / 405, (56 : ℚ) / 411], (25191 : ℚ) / 128, ⟨393, 18, (39 : ℚ) / 64⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (3 : ℚ) / 119, (4 : ℚ) / 119, (16 : ℚ) / 357, (3 : ℚ) / 49, (56 : ℚ) / 411], (8987 : ℚ) / 46, ⟨390, 18, (17 : ℚ) / 23⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 394, (14 : ℚ) / 591, (50 : ℚ) / 1583, (98 : ℚ) / 2327, (3 : ℚ) / 49, (56 : ℚ) / 411], (14347 : ℚ) / 74, ⟨387, 18, (28 : ℚ) / 37⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (6 : ℚ) / 469, (8 : ℚ) / 469, (21 : ℚ) / 923, (27 : ℚ) / 890, (18 : ℚ) / 445, (3 : ℚ) / 49, (56 : ℚ) / 411], (15755 : ℚ) / 82, ⟨384, 18, (11 : ℚ) / 41⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 5831, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 319, (4 : ℚ) / 319, (5 : ℚ) / 299, (20 : ℚ) / 897, (11 : ℚ) / 370, (22 : ℚ) / 555, (3 : ℚ) / 49, (56 : ℚ) / 411], (19855 : ℚ) / 104, ⟨381, 18, (43 : ℚ) / 52⟩⟩,
  ⟨3, 8, 27, (1555200 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (9 : ℚ) / 563, (11 : ℚ) / 516, (11 : ℚ) / 387, (13 : ℚ) / 343], (17189 : ℚ) / 84, ⟨409, 18, (11 : ℚ) / 42⟩⟩,
  ⟨3, 8, 45, (2592000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (9 : ℚ) / 563, (11 : ℚ) / 516, (11 : ℚ) / 387, (13 : ℚ) / 343], (40293 : ℚ) / 194, ⟨415, 18, (38 : ℚ) / 97⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376, (20 : ℚ) / 217], (21215 : ℚ) / 104, ⟨407, 18, (51 : ℚ) / 52⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (12 : ℚ) / 221, (16 : ℚ) / 221], (41357 : ℚ) / 204, ⟨405, 18, (47 : ℚ) / 102⟩⟩,
  ⟨3, 8, 75, (4320000 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (10 : ℚ) / 277, (13 : ℚ) / 270, (26 : ℚ) / 405], (11665 : ℚ) / 58, ⟨402, 18, (7 : ℚ) / 29⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (3 : ℚ) / 119, (4 : ℚ) / 119, (16 : ℚ) / 357, (3 : ℚ) / 49], (44833 : ℚ) / 224, ⟨400, 18, (33 : ℚ) / 112⟩⟩,
  ⟨3, 8, 81, (4665600 : ℚ) / 19349, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 394, (14 : ℚ) / 591, (50 : ℚ) / 1583, (98 : ℚ) / 2327, (3 : ℚ) / 49], (6357 : ℚ) / 32, ⟨397, 18, (5 : ℚ) / 16⟩⟩,
  ⟨3, 8, 99, (518400 : ℚ) / 1759, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (6 : ℚ) / 469, (8 : ℚ) / 469, (21 : ℚ) / 923, (27 : ℚ) / 890, (18 : ℚ) / 445, (3 : ℚ) / 49], (13670 : ℚ) / 69, ⟨396, 18, (16 : ℚ) / 69⟩⟩,
  ⟨3, 8, 99, (518400 : ℚ) / 1759, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409, (23716 : ℚ) / 123201], [(1 : ℚ) / 1107, (3 : ℚ) / 319, (4 : ℚ) / 319, (5 : ℚ) / 299, (20 : ℚ) / 897, (11 : ℚ) / 370, (22 : ℚ) / 555, (3 : ℚ) / 49], (24415 : ℚ) / 124, ⟨393, 18, (49 : ℚ) / 62⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376], (15394 : ℚ) / 79, ⟨389, 18, (57 : ℚ) / 79⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (13 : ℚ) / 376], (43872 : ℚ) / 215, ⟨408, 18, (24 : ℚ) / 215⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413, (11 : ℚ) / 168], (31235 : ℚ) / 156, ⟨400, 18, (35 : ℚ) / 78⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (4 : ℚ) / 107, (16 : ℚ) / 321], (46769 : ℚ) / 232, ⟨403, 18, (21 : ℚ) / 116⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (3 : ℚ) / 119, (4 : ℚ) / 119, (16 : ℚ) / 357], (11817 : ℚ) / 59, ⟨400, 18, (34 : ℚ) / 59⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (7 : ℚ) / 394, (14 : ℚ) / 591, (50 : ℚ) / 1583, (98 : ℚ) / 2327], (13717 : ℚ) / 69, ⟨397, 18, (41 : ℚ) / 69⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (6 : ℚ) / 469, (8 : ℚ) / 469, (21 : ℚ) / 923, (27 : ℚ) / 890, (18 : ℚ) / 445], (3744 : ℚ) / 19, ⟨394, 18, (2 : ℚ) / 19⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 319, (4 : ℚ) / 319, (5 : ℚ) / 299, (20 : ℚ) / 897, (11 : ℚ) / 370, (22 : ℚ) / 555], (23933 : ℚ) / 122, ⟨392, 18, (21 : ℚ) / 61⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413], (7219 : ℚ) / 37, ⟨390, 18, (8 : ℚ) / 37⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (5 : ℚ) / 306, (9 : ℚ) / 413], (12419 : ℚ) / 63, ⟨394, 18, (16 : ℚ) / 63⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463, (17 : ℚ) / 302], (50933 : ℚ) / 262, ⟨388, 18, (105 : ℚ) / 131⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (10 : ℚ) / 321, (14 : ℚ) / 337], (19351 : ℚ) / 98, ⟨394, 18, (45 : ℚ) / 49⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (11 : ℚ) / 537, (18 : ℚ) / 659, (11 : ℚ) / 302], (35203 : ℚ) / 180, ⟨391, 18, (13 : ℚ) / 90⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (26 : ℚ) / 1847, (11 : ℚ) / 586, (17 : ℚ) / 679, (13 : ℚ) / 376], (31951 : ℚ) / 165, ⟨387, 18, (47 : ℚ) / 165⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464, (13 : ℚ) / 376], (30019 : ℚ) / 156, ⟨384, 18, (67 : ℚ) / 78⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463], (7604 : ℚ) / 41, ⟨370, 18, (38 : ℚ) / 41⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (24 : ℚ) / 1463], (3619 : ℚ) / 19, ⟨380, 18, (18 : ℚ) / 19⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433, (9 : ℚ) / 236], (48001 : ℚ) / 250, ⟨384, 18, (1 : ℚ) / 125⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (1 : ℚ) / 47, (4 : ℚ) / 141], (11025 : ℚ) / 58, ⟨380, 18, (5 : ℚ) / 29⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (26 : ℚ) / 1847, (11 : ℚ) / 586, (17 : ℚ) / 679], (61399 : ℚ) / 324, ⟨379, 18, (1 : ℚ) / 162⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (1 : ℚ) / 100, (1 : ℚ) / 75, (4 : ℚ) / 225, (11 : ℚ) / 464], (12992 : ℚ) / 69, ⟨376, 18, (40 : ℚ) / 69⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433], (94625 : ℚ) / 528, ⟨358, 18, (113 : ℚ) / 264⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (1 : ℚ) / 154, (2 : ℚ) / 231, (5 : ℚ) / 433], (31587 : ℚ) / 170, ⟨371, 18, (52 : ℚ) / 85⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461, (6 : ℚ) / 215], (26207 : ℚ) / 144, ⟨363, 18, (71 : ℚ) / 72⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (11 : ℚ) / 710, (5 : ℚ) / 242], (10311 : ℚ) / 55, ⟨374, 18, (52 : ℚ) / 55⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625, (900 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 477, (11 : ℚ) / 787, (17 : ℚ) / 912], (32777 : ℚ) / 176, ⟨372, 18, (41 : ℚ) / 88⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (17247 : ℚ) / 100, ⟨344, 18, (47 : ℚ) / 50⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (8836 : ℚ) / 549081], [(1 : ℚ) / 1107, (3 : ℚ) / 461, (4 : ℚ) / 461], (7321 : ℚ) / 40, ⟨366, 18, (1 : ℚ) / 20⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (1444 : ℚ) / 184041, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (9 : ℚ) / 1297, (8 : ℚ) / 405], (13597 : ℚ) / 76, ⟨357, 18, (31 : ℚ) / 38⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (8836 : ℚ) / 549081, (2916 : ℚ) / 105625], [(1 : ℚ) / 1107, (5 : ℚ) / 437, (11 : ℚ) / 721], (17845 : ℚ) / 96, ⟨371, 18, (37 : ℚ) / 48⟩⟩
]

theorem prevCells_12_B_baseLcm_i2_s3_ok_p1 :
    (prevCells_12_B_baseLcm_i2_s3.take 24).all (checkCellRow 12 ((19857 : ℚ) / 94)) = true := by
  decide +kernel

theorem prevCells_12_B_baseLcm_i2_s3_ok_p2 :
    (prevCells_12_B_baseLcm_i2_s3.drop 24).all (checkCellRow 12 ((19857 : ℚ) / 94)) = true := by
  decide +kernel

theorem prevCells_12_B_baseLcm_i2_s3_ok :
    prevCells_12_B_baseLcm_i2_s3.all (checkCellRow 12 ((19857 : ℚ) / 94)) = true :=
  StagedCells.list_all_of_split 24 prevCells_12_B_baseLcm_i2_s3 (checkCellRow 12 ((19857 : ℚ) / 94)) prevCells_12_B_baseLcm_i2_s3_ok_p1 prevCells_12_B_baseLcm_i2_s3_ok_p2

def lam_12_B_baseLcm_i2_s3 : List (ℕ × ℚ) := [(2, (682774829057497522 : ℚ)), (3, (209012702772703323 : ℚ)), (4, (86566865471493508 : ℚ)), (5, (22144471283725096 : ℚ)), (6, (6763483284009329 : ℚ)), (7, (2383711429231836 : ℚ)), (8, (1359387006104774 : ℚ))]

theorem lam_12_B_baseLcm_i2_s3_ok_p1_p1 :
    ((prevCells_12_B_baseLcm_i2_s3.take 24).take 12).all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i2_s3_ok_p1_p2 :
    ((prevCells_12_B_baseLcm_i2_s3.take 24).drop 12).all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i2_s3_ok_p1 :
    (prevCells_12_B_baseLcm_i2_s3.take 24).all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true :=
  StagedCells.list_all_of_split 12 (prevCells_12_B_baseLcm_i2_s3.take 24) (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) lam_12_B_baseLcm_i2_s3_ok_p1_p1 lam_12_B_baseLcm_i2_s3_ok_p1_p2

theorem lam_12_B_baseLcm_i2_s3_ok_p2_p1 :
    ((prevCells_12_B_baseLcm_i2_s3.drop 24).take 12).all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i2_s3_ok_p2_p2 :
    ((prevCells_12_B_baseLcm_i2_s3.drop 24).drop 12).all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true := by
  decide +kernel

theorem lam_12_B_baseLcm_i2_s3_ok_p2 :
    (prevCells_12_B_baseLcm_i2_s3.drop 24).all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true :=
  StagedCells.list_all_of_split 12 (prevCells_12_B_baseLcm_i2_s3.drop 24) (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) lam_12_B_baseLcm_i2_s3_ok_p2_p1 lam_12_B_baseLcm_i2_s3_ok_p2_p2

theorem lam_12_B_baseLcm_i2_s3_ok :
    prevCells_12_B_baseLcm_i2_s3.all (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) = true :=
  StagedCells.list_all_of_split 24 prevCells_12_B_baseLcm_i2_s3 (checkCellLambdaRow lam_12_B_baseLcm_i2_s3) lam_12_B_baseLcm_i2_s3_ok_p1 lam_12_B_baseLcm_i2_s3_ok_p2

def dmaxW_12_B_baseLcm_i2_s3 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 10, 23, 2, (36 : ℚ) / 4225, (1 : ℚ), ⟨388, 18, (11 : ℚ) / 35⟩⟩
]

theorem dmaxW_12_B_baseLcm_i2_s3_ok :
    dmaxW_12_B_baseLcm_i2_s3.all (checkDmaxWitnessCellRow 12 (GcdShiftGen.dmaxTable 12) StagedCellsLow.sharpM_12 B_target_12_B_baseLcm lam_12_B_baseLcm_i2_s3) = true := by
  decide +kernel

def B_prior_12_B_baseLcm_i2_s3 : ℚ := (19857 : ℚ) / 94

def pdW_12_B_baseLcm_i2_s3 : List PddWitness := [
  ⟨2, 7, 23, (4 : ℚ), ⟨415, 18, (9 : ℚ) / 23⟩, 212, 1, 75, 100⟩,
  ⟨2, 8, 23, (4 : ℚ), ⟨411, 18, (71 : ℚ) / 124⟩, 212, 1, 75, 100⟩,
  ⟨2, 9, 23, (3 : ℚ), ⟨402, 18, (53 : ℚ) / 119⟩, 212, 1, 75, 100⟩,
  ⟨8, 2, 11, (440 : ℚ), ⟨417, 18, (26 : ℚ) / 31⟩, 212, 1, 75, 100⟩,
  ⟨8, 3, 11, (498 : ℚ), ⟨408, 18, (25 : ℚ) / 26⟩, 212, 1, 75, 100⟩,
  ⟨8, 4, 11, (918 : ℚ), ⟨404, 18, (22 : ℚ) / 155⟩, 212, 1, 75, 100⟩,
  ⟨9, 2, 7, (497 : ℚ), ⟨416, 18, (49 : ℚ) / 51⟩, 212, 1, 75, 100⟩,
  ⟨9, 3, 7, (691 : ℚ), ⟨408, 18, (29 : ℚ) / 33⟩, 212, 1, 75, 100⟩
]

theorem pdW_12_B_baseLcm_i2_s3_ok :
    pdW_12_B_baseLcm_i2_s3.all (checkPddWitnessRow 12 B_prior_12_B_baseLcm_i2_s3 StagedCellsLow.sharpM_12 lam_12_B_baseLcm_i2_s3 NQ_12_B_baseLcm_p_gt_13 facsBase_12) = true := by
  decide +kernel

def cells_12_B_baseLcm_i3 : List CellRow := [
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246, (6 : ℚ) / 65], (20753 : ℚ) / 101, ⟨410, 18, (96 : ℚ) / 101⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246, (17 : ℚ) / 92], (14897 : ℚ) / 74, ⟨402, 18, (23 : ℚ) / 37⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (13 : ℚ) / 376, (14 : ℚ) / 143, (44 : ℚ) / 337], (19851 : ℚ) / 100, ⟨397, 18, (1 : ℚ) / 50⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (19 : ℚ) / 297, (18 : ℚ) / 211, (24 : ℚ) / 211], (34579 : ℚ) / 176, ⟨392, 18, (83 : ℚ) / 88⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (12 : ℚ) / 271, (16 : ℚ) / 271, (19 : ℚ) / 240, (17 : ℚ) / 161], (31109 : ℚ) / 160, ⟨388, 18, (69 : ℚ) / 80⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 243, (28 : ℚ) / 729, (19 : ℚ) / 371, (19 : ℚ) / 240, (17 : ℚ) / 161], (7114 : ℚ) / 37, ⟨384, 18, (20 : ℚ) / 37⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (5 : ℚ) / 251, (20 : ℚ) / 753, (38 : ℚ) / 1073, (62 : ℚ) / 1313, (19 : ℚ) / 240, (17 : ℚ) / 161], (13489 : ℚ) / 71, ⟨379, 18, (69 : ℚ) / 71⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246, (19 : ℚ) / 240, (17 : ℚ) / 161], (39595 : ℚ) / 212, ⟨373, 18, (57 : ℚ) / 106⟩⟩,
  ⟨2, 9, 9, (64800 : ℚ) / 6229, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246, (19 : ℚ) / 240, (17 : ℚ) / 161], (53418 : ℚ) / 287, ⟨372, 18, (72 : ℚ) / 287⟩⟩,
  ⟨3, 8, 27, (64800 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246], (13727 : ℚ) / 68, ⟨403, 18, (25 : ℚ) / 34⟩⟩,
  ⟨3, 8, 45, (108000 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246], (21313 : ℚ) / 104, ⟨409, 18, (45 : ℚ) / 52⟩⟩,
  ⟨3, 8, 75, (180000 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (13 : ℚ) / 376, (17 : ℚ) / 125], (12873 : ℚ) / 64, ⟨402, 18, (9 : ℚ) / 32⟩⟩,
  ⟨3, 8, 75, (180000 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (22 : ℚ) / 301, (23 : ℚ) / 236], (7350 : ℚ) / 37, ⟨397, 18, (11 : ℚ) / 37⟩⟩,
  ⟨3, 8, 75, (180000 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (12 : ℚ) / 271, (16 : ℚ) / 271, (6 : ℚ) / 65], (35431 : ℚ) / 180, ⟨393, 18, (61 : ℚ) / 90⟩⟩,
  ⟨3, 8, 81, (194400 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 243, (28 : ℚ) / 729, (19 : ℚ) / 371, (6 : ℚ) / 65], (8391 : ℚ) / 43, ⟨390, 18, (12 : ℚ) / 43⟩⟩,
  ⟨3, 8, 81, (194400 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (5 : ℚ) / 251, (20 : ℚ) / 753, (38 : ℚ) / 1073, (62 : ℚ) / 1313, (6 : ℚ) / 65], (14657 : ℚ) / 76, ⟨385, 18, (27 : ℚ) / 38⟩⟩,
  ⟨3, 8, 99, (237600 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246, (6 : ℚ) / 65], (27863 : ℚ) / 146, ⟨381, 18, (50 : ℚ) / 73⟩⟩,
  ⟨3, 8, 99, (237600 : ℚ) / 1049, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025, (24964 : ℚ) / 105625], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246, (6 : ℚ) / 65], (27769 : ℚ) / 146, ⟨380, 18, (29 : ℚ) / 73⟩⟩,
  ⟨4, 7, 135, (25920 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (13 : ℚ) / 376], (7837 : ℚ) / 40, ⟨391, 18, (17 : ℚ) / 20⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (13 : ℚ) / 376], (5128 : ℚ) / 25, ⟨410, 18, (6 : ℚ) / 25⟩⟩,
  ⟨4, 7, 625, (120000 : ℚ) / 49, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439, (9 : ℚ) / 115], (28431 : ℚ) / 142, ⟨400, 18, (31 : ℚ) / 71⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (12 : ℚ) / 271, (16 : ℚ) / 271], (12895 : ℚ) / 64, ⟨402, 18, (31 : ℚ) / 32⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 243, (28 : ℚ) / 729, (19 : ℚ) / 371], (6777 : ℚ) / 34, ⟨398, 18, (11 : ℚ) / 17⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (5 : ℚ) / 251, (20 : ℚ) / 753, (38 : ℚ) / 1073, (62 : ℚ) / 1313], (25221 : ℚ) / 128, ⟨394, 18, (5 : ℚ) / 64⟩⟩,
  ⟨4, 7, 1029, (4032 : ℚ), [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246], (8722 : ℚ) / 45, ⟨387, 18, (29 : ℚ) / 45⟩⟩,
  ⟨4, 7, 1089, (209088 : ℚ) / 49, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407, (11 : ℚ) / 439, (11 : ℚ) / 328, (11 : ℚ) / 246], (5225 : ℚ) / 27, ⟨387, 18, (1 : ℚ) / 27⟩⟩,
  ⟨5, 6, 3125, (18000000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439], (5689 : ℚ) / 29, ⟨392, 18, (10 : ℚ) / 29⟩⟩,
  ⟨5, 6, 4375, (25200000 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (11 : ℚ) / 439], (13477 : ℚ) / 68, ⟨396, 18, (13 : ℚ) / 34⟩⟩,
  ⟨5, 6, 7203, (41489280 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (13 : ℚ) / 218], (9995 : ℚ) / 51, ⟨391, 18, (49 : ℚ) / 51⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (9 : ℚ) / 281, (12 : ℚ) / 281], (25019 : ℚ) / 126, ⟨397, 18, (8 : ℚ) / 63⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (8 : ℚ) / 385, (11 : ℚ) / 397, (15 : ℚ) / 406], (23949 : ℚ) / 122, ⟨392, 18, (37 : ℚ) / 61⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381, (11 : ℚ) / 439, (13 : ℚ) / 376], (15467 : ℚ) / 80, ⟨386, 18, (27 : ℚ) / 40⟩⟩,
  ⟨5, 6, 16807, (96808320 : ℚ) / 1129, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521, (4900 : ℚ) / 48841], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407, (11 : ℚ) / 439, (13 : ℚ) / 376], (9442 : ℚ) / 49, ⟨385, 18, (19 : ℚ) / 49⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463], (79453 : ℚ) / 424, ⟨374, 18, (165 : ℚ) / 212⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463], (55411 : ℚ) / 288, ⟨384, 18, (115 : ℚ) / 144⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (9 : ℚ) / 224], (13712 : ℚ) / 71, ⟨386, 18, (18 : ℚ) / 71⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (9 : ℚ) / 413, (12 : ℚ) / 413], (8967 : ℚ) / 47, ⟨381, 18, (27 : ℚ) / 47⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381, (11 : ℚ) / 439], (18163 : ℚ) / 96, ⟨378, 18, (19 : ℚ) / 48⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (100 : ℚ) / 1521], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407, (11 : ℚ) / 439], (17347 : ℚ) / 92, ⟨377, 18, (5 : ℚ) / 46⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656], (3613 : ℚ) / 20, ⟨361, 18, (3 : ℚ) / 10⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656], (22469 : ℚ) / 120, ⟨374, 18, (29 : ℚ) / 60⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (9 : ℚ) / 349], (24583 : ℚ) / 134, ⟨366, 18, (61 : ℚ) / 67⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381], (12241 : ℚ) / 65, ⟨376, 18, (42 : ℚ) / 65⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407], (14639 : ℚ) / 78, ⟨375, 18, (14 : ℚ) / 39⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876], (22723 : ℚ) / 131, ⟨346, 18, (120 : ℚ) / 131⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876], (13801 : ℚ) / 75, ⟨368, 18, (2 : ℚ) / 75⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (10 : ℚ) / 587], (12009 : ℚ) / 67, ⟨358, 18, (32 : ℚ) / 67⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (3 : ℚ) / 284, (1 : ℚ) / 71], (22795 : ℚ) / 122, ⟨373, 18, (42 : ℚ) / 61⟩⟩
]

theorem cells_12_B_baseLcm_i3_ok_p1 :
    (cells_12_B_baseLcm_i3.take 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i3_ok_p2 :
    (cells_12_B_baseLcm_i3.drop 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i3_ok :
    cells_12_B_baseLcm_i3.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 24 cells_12_B_baseLcm_i3 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i3_ok_p1 cells_12_B_baseLcm_i3_ok_p2

def cells_12_B_baseLcm_i4 : List CellRow := [
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223, (7 : ℚ) / 135, (13 : ℚ) / 188], (75085 : ℚ) / 366, ⟨410, 18, (55 : ℚ) / 183⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223, (13 : ℚ) / 250, (17 : ℚ) / 92], (34667 : ℚ) / 174, ⟨398, 18, (41 : ℚ) / 87⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223, (7 : ℚ) / 69, (23 : ℚ) / 170], (39025 : ℚ) / 198, ⟨394, 18, (19 : ℚ) / 99⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (5476 : ℚ) / 38025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (3 : ℚ) / 46, (2 : ℚ) / 23, (8 : ℚ) / 69], (26071 : ℚ) / 134, ⟨389, 18, (8 : ℚ) / 67⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (7 : ℚ) / 167, (28 : ℚ) / 501, (31 : ℚ) / 416, (11 : ℚ) / 95], (23033 : ℚ) / 120, ⟨383, 18, (53 : ℚ) / 60⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 246, (14 : ℚ) / 369, (7 : ℚ) / 135, (13 : ℚ) / 188, (11 : ℚ) / 95], (25033 : ℚ) / 132, ⟨379, 18, (19 : ℚ) / 66⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (3 : ℚ) / 160, (1 : ℚ) / 40, (1 : ℚ) / 30, (7 : ℚ) / 135, (13 : ℚ) / 188, (11 : ℚ) / 95], (17279 : ℚ) / 92, ⟨375, 18, (29 : ℚ) / 46⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 1658, (14 : ℚ) / 829, (56 : ℚ) / 2487, (7 : ℚ) / 223, (7 : ℚ) / 135, (13 : ℚ) / 188, (11 : ℚ) / 95], (2408 : ℚ) / 13, ⟨370, 18, (6 : ℚ) / 13⟩⟩,
  ⟨2, 9, 9, (86400 : ℚ) / 13597, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (7 : ℚ) / 223, (7 : ℚ) / 135, (13 : ℚ) / 188, (11 : ℚ) / 95], (22122613 : ℚ) / 119808, ⟨369, 20, (18037 : ℚ) / 59904⟩⟩,
  ⟨3, 8, 27, (194400 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223, (13 : ℚ) / 250], (28379 : ℚ) / 142, ⟨399, 18, (50 : ℚ) / 71⟩⟩,
  ⟨3, 8, 45, (324000 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223, (13 : ℚ) / 250], (61281 : ℚ) / 302, ⟨405, 18, (126 : ℚ) / 151⟩⟩,
  ⟨3, 8, 75, (540000 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223, (19 : ℚ) / 157], (11653 : ℚ) / 58, ⟨401, 18, (24 : ℚ) / 29⟩⟩,
  ⟨3, 8, 75, (540000 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (16 : ℚ) / 245, (27 : ℚ) / 310], (12108 : ℚ) / 61, ⟨396, 18, (60 : ℚ) / 61⟩⟩,
  ⟨3, 8, 75, (540000 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (7 : ℚ) / 167, (28 : ℚ) / 501, (31 : ℚ) / 416], (8423 : ℚ) / 43, ⟨391, 18, (33 : ℚ) / 43⟩⟩,
  ⟨3, 8, 81, (583200 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 246, (14 : ℚ) / 369, (7 : ℚ) / 135, (13 : ℚ) / 188], (4075 : ℚ) / 21, ⟨388, 18, (2 : ℚ) / 21⟩⟩,
  ⟨3, 8, 81, (583200 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (3 : ℚ) / 160, (1 : ℚ) / 40, (1 : ℚ) / 30, (7 : ℚ) / 135, (13 : ℚ) / 188], (34215 : ℚ) / 178, ⟨384, 18, (39 : ℚ) / 89⟩⟩,
  ⟨3, 8, 99, (712800 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 1658, (14 : ℚ) / 829, (56 : ℚ) / 2487, (7 : ℚ) / 223, (7 : ℚ) / 135, (13 : ℚ) / 188], (5916 : ℚ) / 31, ⟨381, 18, (21 : ℚ) / 31⟩⟩,
  ⟨3, 8, 99, (712800 : ℚ) / 5101, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (7 : ℚ) / 223, (7 : ℚ) / 135, (13 : ℚ) / 188], (12557 : ℚ) / 66, ⟨380, 18, (17 : ℚ) / 33⟩⟩,
  ⟨4, 7, 135, (7776000 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223], (26251 : ℚ) / 134, ⟨391, 18, (54 : ℚ) / 67⟩⟩,
  ⟨4, 7, 625, (36000000 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (7 : ℚ) / 223], (18869 : ℚ) / 92, ⟨410, 18, (9 : ℚ) / 46⟩⟩,
  ⟨4, 7, 625, (36000000 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199, (82 : ℚ) / 983], (15341 : ℚ) / 77, ⟨398, 18, (36 : ℚ) / 77⟩⟩,
  ⟨4, 7, 1029, (59270400 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (12 : ℚ) / 271, (16 : ℚ) / 271], (11770 : ℚ) / 59, ⟨398, 18, (58 : ℚ) / 59⟩⟩,
  ⟨4, 7, 1029, (59270400 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 246, (14 : ℚ) / 369, (13 : ℚ) / 250], (8685 : ℚ) / 44, ⟨394, 18, (17 : ℚ) / 22⟩⟩,
  ⟨4, 7, 1029, (59270400 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (3 : ℚ) / 160, (1 : ℚ) / 40, (1 : ℚ) / 30, (13 : ℚ) / 250], (10169 : ℚ) / 52, ⟨391, 18, (3 : ℚ) / 26⟩⟩,
  ⟨4, 7, 1029, (59270400 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 1658, (14 : ℚ) / 829, (56 : ℚ) / 2487, (7 : ℚ) / 223, (13 : ℚ) / 250], (21613 : ℚ) / 112, ⟨385, 18, (53 : ℚ) / 56⟩⟩,
  ⟨4, 7, 1089, (62726400 : ℚ) / 20491, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025, (5476 : ℚ) / 38025], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (7 : ℚ) / 223, (13 : ℚ) / 250], (10793 : ℚ) / 56, ⟨385, 18, (13 : ℚ) / 28⟩⟩,
  ⟨5, 6, 3125, (45000000 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199], (17361 : ℚ) / 88, ⟨394, 18, (25 : ℚ) / 44⟩⟩,
  ⟨5, 6, 4375, (63000000 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (8 : ℚ) / 533, (24 : ℚ) / 1199], (28301 : ℚ) / 142, ⟨398, 18, (43 : ℚ) / 71⟩⟩,
  ⟨5, 6, 7203, (103723200 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463, (2 : ℚ) / 39], (31457 : ℚ) / 160, ⟨393, 18, (17 : ℚ) / 80⟩⟩,
  ⟨5, 6, 16807, (242020800 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (256 : ℚ) / 4225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 246, (14 : ℚ) / 369], (5392 : ℚ) / 27, ⟨399, 18, (11 : ℚ) / 27⟩⟩,
  ⟨5, 6, 16807, (242020800 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (3 : ℚ) / 160, (1 : ℚ) / 40, (1 : ℚ) / 30], (1583 : ℚ) / 8, ⟨395, 18, (3 : ℚ) / 4⟩⟩,
  ⟨5, 6, 16807, (242020800 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 1658, (14 : ℚ) / 829, (56 : ℚ) / 2487, (7 : ℚ) / 223], (28903 : ℚ) / 148, ⟨390, 18, (43 : ℚ) / 74⟩⟩,
  ⟨5, 6, 16807, (242020800 : ℚ) / 2957, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225, (19044 : ℚ) / 207025], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733, (7 : ℚ) / 223], (28817 : ℚ) / 148, ⟨389, 18, (31 : ℚ) / 74⟩⟩,
  ⟨6, 5, 21875, (15750000 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463], (79453 : ℚ) / 424, ⟨374, 18, (165 : ℚ) / 212⟩⟩,
  ⟨6, 5, 50421, (36303120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (7 : ℚ) / 463], (55411 : ℚ) / 288, ⟨384, 18, (115 : ℚ) / 144⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656, (9 : ℚ) / 257], (7952 : ℚ) / 41, ⟨387, 18, (37 : ℚ) / 41⟩⟩,
  ⟨6, 5, 151263, (108909360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (13 : ℚ) / 664, (10 : ℚ) / 383], (2689 : ℚ) / 14, ⟨384, 18, (1 : ℚ) / 7⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 1658, (14 : ℚ) / 829, (56 : ℚ) / 2487], (16604 : ℚ) / 87, ⟨381, 18, (61 : ℚ) / 87⟩⟩,
  ⟨6, 5, 184877, (133111440 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225, (256 : ℚ) / 4225], [(1 : ℚ) / 1107, (5 : ℚ) / 543, (9 : ℚ) / 733, (12 : ℚ) / 733, (16 : ℚ) / 733], (21881 : ℚ) / 115, ⟨380, 18, (62 : ℚ) / 115⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656], (3613 : ℚ) / 20, ⟨361, 18, (3 : ℚ) / 10⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (7 : ℚ) / 656], (22469 : ℚ) / 120, ⟨374, 18, (29 : ℚ) / 60⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (9 : ℚ) / 349], (24583 : ℚ) / 134, ⟨366, 18, (61 : ℚ) / 67⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (7 : ℚ) / 508, (7 : ℚ) / 381], (12241 : ℚ) / 65, ⟨376, 18, (42 : ℚ) / 65⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569, (13924 : ℚ) / 342225], [(1 : ℚ) / 1107, (8 : ℚ) / 827, (17 : ℚ) / 1318, (7 : ℚ) / 407], (14639 : ℚ) / 78, ⟨375, 18, (14 : ℚ) / 39⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876], (22723 : ℚ) / 131, ⟨346, 18, (120 : ℚ) / 131⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876], (13801 : ℚ) / 75, ⟨368, 18, (2 : ℚ) / 75⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (10 : ℚ) / 587], (12009 : ℚ) / 67, ⟨358, 18, (32 : ℚ) / 67⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (11236 : ℚ) / 439569], [(1 : ℚ) / 1107, (3 : ℚ) / 284, (1 : ℚ) / 71], (22795 : ℚ) / 122, ⟨373, 18, (42 : ℚ) / 61⟩⟩
]

theorem cells_12_B_baseLcm_i4_ok_p1 :
    (cells_12_B_baseLcm_i4.take 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i4_ok_p2 :
    (cells_12_B_baseLcm_i4.drop 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i4_ok :
    cells_12_B_baseLcm_i4.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 24 cells_12_B_baseLcm_i4 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i4_ok_p1 cells_12_B_baseLcm_i4_ok_p2

def cells_12_B_baseLcm_i5 : List CellRow := [
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (8 : ℚ) / 171, (13 : ℚ) / 159], (14098 : ℚ) / 69, ⟨408, 18, (44 : ℚ) / 69⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (8 : ℚ) / 171, (16 : ℚ) / 81], (38213 : ℚ) / 192, ⟨398, 18, (5 : ℚ) / 96⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (20 : ℚ) / 191, (31 : ℚ) / 222], (42395 : ℚ) / 216, ⟨392, 18, (59 : ℚ) / 108⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (15 : ℚ) / 226, (10 : ℚ) / 113, (19 : ℚ) / 161], (39419 : ℚ) / 204, ⟨386, 18, (47 : ℚ) / 102⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (3 : ℚ) / 215, (14 : ℚ) / 349, (23 : ℚ) / 430, (13 : ℚ) / 159, (11 : ℚ) / 95], (151919 : ℚ) / 798, ⟨380, 18, (299 : ℚ) / 399⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (5 : ℚ) / 192, (5 : ℚ) / 144, (8 : ℚ) / 171, (13 : ℚ) / 159, (11 : ℚ) / 95], (44439 : ℚ) / 236, ⟨376, 18, (71 : ℚ) / 118⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133, (8 : ℚ) / 171, (13 : ℚ) / 159, (11 : ℚ) / 95], (28245 : ℚ) / 152, ⟨371, 18, (49 : ℚ) / 76⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 434, (10 : ℚ) / 651, (40 : ℚ) / 1953, (37 : ℚ) / 1296, (8 : ℚ) / 171, (13 : ℚ) / 159, (11 : ℚ) / 95], (9183 : ℚ) / 50, ⟨367, 18, (8 : ℚ) / 25⟩⟩,
  ⟨2, 9, 9, (103680 : ℚ) / 29033, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169, (6724 : ℚ) / 20449], [(1 : ℚ) / 1107, (9 : ℚ) / 1061, (12 : ℚ) / 1061, (16 : ℚ) / 1061, (64 : ℚ) / 3183, (37 : ℚ) / 1296, (8 : ℚ) / 171, (13 : ℚ) / 159, (11 : ℚ) / 95], (28235 : ℚ) / 154, ⟨366, 18, (53 : ℚ) / 77⟩⟩,
  ⟨3, 8, 27, (194400 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (8 : ℚ) / 171], (14003 : ℚ) / 70, ⟨400, 18, (3 : ℚ) / 35⟩⟩,
  ⟨3, 8, 45, (324000 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (8 : ℚ) / 171], (20717 : ℚ) / 102, ⟨406, 18, (11 : ℚ) / 51⟩⟩,
  ⟨3, 8, 75, (540000 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296, (32 : ℚ) / 249], (16409 : ℚ) / 82, ⟨400, 18, (9 : ℚ) / 41⟩⟩,
  ⟨3, 8, 75, (540000 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (20 : ℚ) / 297, (51 : ℚ) / 568], (15769 : ℚ) / 80, ⟨394, 18, (9 : ℚ) / 40⟩⟩,
  ⟨3, 8, 75, (540000 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (3 : ℚ) / 215, (14 : ℚ) / 349, (23 : ℚ) / 430, (13 : ℚ) / 159], (11659 : ℚ) / 60, ⟨388, 18, (19 : ℚ) / 30⟩⟩,
  ⟨3, 8, 81, (583200 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (5 : ℚ) / 192, (5 : ℚ) / 144, (8 : ℚ) / 171, (13 : ℚ) / 159], (13682 : ℚ) / 71, ⟨385, 18, (29 : ℚ) / 71⟩⟩,
  ⟨3, 8, 81, (583200 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133, (8 : ℚ) / 171, (13 : ℚ) / 159], (27773 : ℚ) / 146, ⟨380, 18, (33 : ℚ) / 73⟩⟩,
  ⟨3, 8, 99, (712800 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 434, (10 : ℚ) / 651, (40 : ℚ) / 1953, (37 : ℚ) / 1296, (8 : ℚ) / 171, (13 : ℚ) / 159], (16277 : ℚ) / 86, ⟨378, 18, (23 : ℚ) / 43⟩⟩,
  ⟨3, 8, 99, (712800 : ℚ) / 9077, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409, (36 : ℚ) / 169], [(1 : ℚ) / 1107, (9 : ℚ) / 1061, (12 : ℚ) / 1061, (16 : ℚ) / 1061, (64 : ℚ) / 3183, (37 : ℚ) / 1296, (8 : ℚ) / 171, (13 : ℚ) / 159], (11715 : ℚ) / 62, ⟨377, 18, (28 : ℚ) / 31⟩⟩,
  ⟨4, 7, 135, (7776000 : ℚ) / 36323, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296], (22285 : ℚ) / 114, ⟨390, 18, (55 : ℚ) / 57⟩⟩,
  ⟨4, 7, 625, (36000000 : ℚ) / 36323, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (37 : ℚ) / 1296], (6345 : ℚ) / 31, ⟨409, 18, (11 : ℚ) / 31⟩⟩,
  ⟨4, 7, 625, (36000000 : ℚ) / 36323, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163, (11 : ℚ) / 146], (12329 : ℚ) / 62, ⟨397, 18, (22 : ℚ) / 31⟩⟩,
  ⟨4, 7, 1029, (8467200 : ℚ) / 5189, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (3 : ℚ) / 215, (14 : ℚ) / 349, (23 : ℚ) / 430], (15933 : ℚ) / 80, ⟨398, 18, (13 : ℚ) / 40⟩⟩,
  ⟨4, 7, 1029, (8467200 : ℚ) / 5189, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (5 : ℚ) / 192, (5 : ℚ) / 144, (8 : ℚ) / 171], (6701 : ℚ) / 34, ⟨394, 18, (3 : ℚ) / 17⟩⟩,
  ⟨4, 7, 1029, (8467200 : ℚ) / 5189, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133, (8 : ℚ) / 171], (19461 : ℚ) / 100, ⟨389, 18, (11 : ℚ) / 50⟩⟩,
  ⟨4, 7, 1029, (8467200 : ℚ) / 5189, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 434, (10 : ℚ) / 651, (40 : ℚ) / 1953, (37 : ℚ) / 1296, (8 : ℚ) / 171], (20207 : ℚ) / 105, ⟨384, 18, (94 : ℚ) / 105⟩⟩,
  ⟨4, 7, 1089, (62726400 : ℚ) / 36323, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689, (21316 : ℚ) / 162409], [(1 : ℚ) / 1107, (9 : ℚ) / 1061, (12 : ℚ) / 1061, (16 : ℚ) / 1061, (64 : ℚ) / 3183, (37 : ℚ) / 1296, (8 : ℚ) / 171], (10201 : ℚ) / 53, ⟨384, 18, (50 : ℚ) / 53⟩⟩,
  ⟨5, 6, 3125, (180000000 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163], (50077 : ℚ) / 254, ⟨394, 18, (39 : ℚ) / 127⟩⟩,
  ⟨5, 6, 4375, (252000000 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (9 : ℚ) / 652, (3 : ℚ) / 163], (5776 : ℚ) / 29, ⟨398, 18, (10 : ℚ) / 29⟩⟩,
  ⟨5, 6, 7203, (414892800 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (3 : ℚ) / 215, (11 : ℚ) / 235], (64255 : ℚ) / 327, ⟨392, 18, (326 : ℚ) / 327⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (5 : ℚ) / 192, (5 : ℚ) / 144], (12976 : ℚ) / 65, ⟨399, 18, (17 : ℚ) / 65⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (8 : ℚ) / 473, (3 : ℚ) / 133, (4 : ℚ) / 133], (20701 : ℚ) / 105, ⟨394, 18, (32 : ℚ) / 105⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 434, (10 : ℚ) / 651, (40 : ℚ) / 1953, (37 : ℚ) / 1296], (19109 : ℚ) / 98, ⟨389, 18, (48 : ℚ) / 49⟩⟩,
  ⟨5, 6, 16807, (968083200 : ℚ) / 18169, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089, (1156 : ℚ) / 13689], [(1 : ℚ) / 1107, (9 : ℚ) / 1061, (12 : ℚ) / 1061, (16 : ℚ) / 1061, (64 : ℚ) / 3183, (37 : ℚ) / 1296], (17326 : ℚ) / 89, ⟨389, 18, (31 : ℚ) / 89⟩⟩,
  ⟨6, 5, 21875, (9843750 : ℚ) / 71, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (3 : ℚ) / 215], (3779 : ℚ) / 20, ⟨377, 18, (9 : ℚ) / 10⟩⟩,
  ⟨6, 5, 50421, (22689450 : ℚ) / 71, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (3 : ℚ) / 215], (14741 : ℚ) / 76, ⟨387, 18, (35 : ℚ) / 38⟩⟩,
  ⟨6, 5, 151263, (68068350 : ℚ) / 71, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (15876 : ℚ) / 284089], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508, (18 : ℚ) / 559], (28157 : ℚ) / 144, ⟨391, 18, (5 : ℚ) / 72⟩⟩,
  ⟨6, 5, 151263, (68068350 : ℚ) / 71, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (12 : ℚ) / 683, (16 : ℚ) / 683], (15441 : ℚ) / 80, ⟨386, 18, (1 : ℚ) / 40⟩⟩,
  ⟨6, 5, 184877, (83194650 : ℚ) / 71, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 434, (10 : ℚ) / 651, (40 : ℚ) / 1953], (12685 : ℚ) / 66, ⟨384, 18, (13 : ℚ) / 33⟩⟩,
  ⟨6, 5, 184877, (83194650 : ℚ) / 71, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401, (15876 : ℚ) / 284089], [(1 : ℚ) / 1107, (9 : ℚ) / 1061, (12 : ℚ) / 1061, (16 : ℚ) / 1061, (64 : ℚ) / 3183], (11321 : ℚ) / 59, ⟨383, 18, (45 : ℚ) / 59⟩⟩,
  ⟨7, 4, 352947, (338829120 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508], (8194 : ℚ) / 45, ⟨364, 18, (8 : ℚ) / 45⟩⟩,
  ⟨7, 4, 1058841, (1016487360 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (4 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 542, (2 : ℚ) / 271, (5 : ℚ) / 508], (31321 : ℚ) / 166, ⟨377, 18, (30 : ℚ) / 83⟩⟩,
  ⟨7, 4, 1361367, (1306912320 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129, (3364 : ℚ) / 89401], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876, (40 : ℚ) / 1759], (14921 : ℚ) / 81, ⟨368, 18, (34 : ℚ) / 81⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169, (3364 : ℚ) / 89401], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (5 : ℚ) / 401, (7 : ℚ) / 421], (34493 : ℚ) / 182, ⟨379, 18, (4 : ℚ) / 91⟩⟩,
  ⟨7, 4, 4782969, (4591650240 : ℚ) / 107, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169, (3364 : ℚ) / 89401], [(1 : ℚ) / 1107, (1 : ℚ) / 112, (1 : ℚ) / 84, (1 : ℚ) / 63], (20047 : ℚ) / 106, ⟨378, 18, (13 : ℚ) / 53⟩⟩,
  ⟨8, 3, 7411887, (4743607680 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876], (22723 : ℚ) / 131, ⟨346, 18, (120 : ℚ) / 131⟩⟩,
  ⟨8, 3, 43046721, (27549901440 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (2116 : ℚ) / 142129], [(1 : ℚ) / 1107, (7 : ℚ) / 1168, (7 : ℚ) / 876], (13801 : ℚ) / 75, ⟨368, 18, (2 : ℚ) / 75⟩⟩,
  ⟨8, 3, 52612659, (33672101760 : ℚ) / 53, [(1156 : ℚ) / 1279161, (36 : ℚ) / 4225, (4 : ℚ) / 169], [(1 : ℚ) / 1107, (3 : ℚ) / 394, (21 : ℚ) / 1387], (10077 : ℚ) / 56, ⟨359, 18, (25 : ℚ) / 28⟩⟩,
  ⟨8, 3, 214358881, (137189683840 : ℚ) / 53, [(1156 : ℚ) / 1279161, (2116 : ℚ) / 142129, (4 : ℚ) / 169], [(1 : ℚ) / 1107, (2 : ℚ) / 205, (8 : ℚ) / 615], (21409 : ℚ) / 114, ⟨375, 18, (34 : ℚ) / 57⟩⟩
]

theorem cells_12_B_baseLcm_i5_ok_p1 :
    (cells_12_B_baseLcm_i5.take 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i5_ok_p2 :
    (cells_12_B_baseLcm_i5.drop 24).all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  decide +kernel

theorem cells_12_B_baseLcm_i5_ok :
    cells_12_B_baseLcm_i5.all (checkCellRow 12 B_scen_12_B_baseLcm) = true :=
  StagedCells.list_all_of_split 24 cells_12_B_baseLcm_i5 (checkCellRow 12 B_scen_12_B_baseLcm) cells_12_B_baseLcm_i5_ok_p1 cells_12_B_baseLcm_i5_ok_p2

def tables_12_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (1 : ℚ), cells_12_B_baseLcm_i0⟩,
  ⟨(1 : ℚ), (11 : ℚ) / 8, cells_12_B_baseLcm_i1⟩,
  ⟨(11 : ℚ) / 8, (7 : ℚ) / 4, cells_12_B_baseLcm_i2⟩,
  ⟨(7 : ℚ) / 4, (19 : ℚ) / 8, cells_12_B_baseLcm_i3⟩,
  ⟨(19 : ℚ) / 8, (13 : ℚ) / 4, cells_12_B_baseLcm_i4⟩,
  ⟨(13 : ℚ) / 4, (6 : ℚ), cells_12_B_baseLcm_i5⟩
]

theorem tables_12_B_baseLcm_cover :
    checkWCover 12 (tables_12_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_12_B_baseLcm_all_ok :
    ∀ t ∈ tables_12_B_baseLcm, t.rows.all (checkCellRow 12 B_scen_12_B_baseLcm) = true := by
  intro t ht
  simp only [tables_12_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_12_B_baseLcm_i0_ok
  · exact cells_12_B_baseLcm_i1_ok
  · exact cells_12_B_baseLcm_i2_ok
  · exact cells_12_B_baseLcm_i3_ok
  · exact cells_12_B_baseLcm_i4_ok
  · exact cells_12_B_baseLcm_i5_ok

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_13`
(`D = 360360`, `B_scen = 205.8021`, `B_target = 206.0696`,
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
    207 1 93 100 modulus_12_B_baseLcm_p_gt_13 primes_12_B_baseLcm_p_gt_13_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B157`
(`D = 360360`, `B_scen = 205.8021`, `B_target = 206.0696`,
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
    207 32 1163 40000 modulus_12_B_baseLcm_B157 primes_12_B_baseLcm_B157_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 12` W-sliced `PB → PD` endpoint for `B/baseLcm/B167`
(`D = 360360`, `B_scen = 205.8021`, `B_target = 206.0696`,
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
    207 1 93 100 modulus_12_B_baseLcm_B167 primes_12_B_baseLcm_B167_primeCert_ok le_rfl B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 tables_12_B_baseLcm_cover tables_12_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_12_B_baseLcm

/-! ### `n = 13` (`k = 14`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 274.7119`, `B_target = 275.6152`, `1` intervals) -/

section Track_13_P_baseLcm

def B_scen_13_P_baseLcm : ℚ := (16208 : ℚ) / 59
def B_target_13_P_baseLcm : ℚ := (344519 : ℚ) / 1250
theorem B_scen_le_target_13_P_baseLcm : B_scen_13_P_baseLcm ≤ B_target_13_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_14` (`55` primes, `[17..293]`). -/
def primes_13_P_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293
]
def NQ_13_P_baseLcm_p_gt_14 : ℕ := 1448041148925651994996059281776949331681503736456843327501832465757852293492394369651734050995523167863569571448381
def modulus_13_P_baseLcm_p_gt_14 : ℕ := 521816108426847952916779922781141461164746686469588061498560347360499652482919235047698882616746728771315930767138577160

theorem primes_13_P_baseLcm_p_gt_14_prod_eq : (primes_13_P_baseLcm_p_gt_14.prod : ℕ) = NQ_13_P_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_P_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 276 4 9 100 modulus_13_P_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_p_gt_14 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_p_gt_14 276 4 9 100 modulus_13_P_baseLcm_p_gt_14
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
    checkPrimeCert 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191 276 1 38 100 modulus_13_P_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_P_baseLcm_B191 :
    (B_target_13_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_P_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_P_baseLcm primes_13_P_baseLcm_B191 276 1 38 100 modulus_13_P_baseLcm_B191
    primes_13_P_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_P_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 607, (4 : ℚ) / 607, (5 : ℚ) / 569, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48, (1 : ℚ) / 22], (32567 : ℚ) / 120, ⟨542, 18, (47 : ℚ) / 60⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 607, (4 : ℚ) / 607, (5 : ℚ) / 569, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48, (1 : ℚ) / 22], (16208 : ℚ) / 59, ⟨549, 18, (25 : ℚ) / 59⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 607, (4 : ℚ) / 607, (5 : ℚ) / 569, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48, (13 : ℚ) / 232], (14761 : ℚ) / 54, ⟨546, 18, (19 : ℚ) / 27⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 497, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188, (17 : ℚ) / 891, (6 : ℚ) / 211, (8 : ℚ) / 211], (17791 : ℚ) / 66, ⟨539, 18, (4 : ℚ) / 33⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (10 : ℚ) / 659, (33 : ℚ) / 1631, (44 : ℚ) / 1631, (176 : ℚ) / 4893], (36505 : ℚ) / 136, ⟨536, 18, (57 : ℚ) / 68⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (10 : ℚ) / 659, (33 : ℚ) / 1631, (44 : ℚ) / 1631, (176 : ℚ) / 4893], (56171 : ℚ) / 208, ⟨540, 18, (11 : ℚ) / 104⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (5 : ℚ) / 782, (7 : ℚ) / 821, (18 : ℚ) / 1583, (24 : ℚ) / 1583, (32 : ℚ) / 1583, (69 : ℚ) / 2560, (23 : ℚ) / 640], (19441 : ℚ) / 72, ⟨540, 18, (1 : ℚ) / 36⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (5 : ℚ) / 782, (7 : ℚ) / 821, (18 : ℚ) / 1583, (24 : ℚ) / 1583, (32 : ℚ) / 1583, (69 : ℚ) / 2560, (23 : ℚ) / 640], (19441 : ℚ) / 72, ⟨540, 18, (1 : ℚ) / 36⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (5 : ℚ) / 782, (7 : ℚ) / 821, (18 : ℚ) / 1583, (24 : ℚ) / 1583, (32 : ℚ) / 1583, (69 : ℚ) / 2560, (23 : ℚ) / 640], (19441 : ℚ) / 72, ⟨540, 18, (1 : ℚ) / 36⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 638, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (20 : ℚ) / 757, (31 : ℚ) / 880], (71581 : ℚ) / 269, ⟨532, 18, (54 : ℚ) / 269⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 607, (4 : ℚ) / 607, (5 : ℚ) / 569, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48], (16855 : ℚ) / 64, ⟨526, 18, (23 : ℚ) / 32⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 607, (4 : ℚ) / 607, (5 : ℚ) / 569, (3 : ℚ) / 256, (1 : ℚ) / 64, (1 : ℚ) / 48], (872641 : ℚ) / 3232, ⟨540, 18, (1 : ℚ) / 1616⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 497, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188, (17 : ℚ) / 891, (16 : ℚ) / 287], (67935 : ℚ) / 262, ⟨518, 18, (77 : ℚ) / 131⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (3 : ℚ) / 187, (11 : ℚ) / 419, (1 : ℚ) / 22], (7157 : ℚ) / 28, ⟨511, 18, (3 : ℚ) / 14⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (6 : ℚ) / 331, (8 : ℚ) / 331, (1 : ℚ) / 22], (16447 : ℚ) / 64, ⟨513, 18, (31 : ℚ) / 32⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 583, (10 : ℚ) / 1093, (3 : ℚ) / 235, (4 : ℚ) / 235, (16 : ℚ) / 705, (1 : ℚ) / 22], (15720 : ℚ) / 61, ⟨515, 18, (25 : ℚ) / 61⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (7 : ℚ) / 1011, (4 : ℚ) / 421, (14 : ℚ) / 1105, (56 : ℚ) / 3315, (224 : ℚ) / 9945, (1 : ℚ) / 22], (22779 : ℚ) / 88, ⟨517, 18, (31 : ℚ) / 44⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 563, (9 : ℚ) / 950, (6 : ℚ) / 475, (8 : ℚ) / 475, (17 : ℚ) / 757, (1 : ℚ) / 22], (35369 : ℚ) / 136, ⟨520, 18, (9 : ℚ) / 68⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(81 : ℚ) / 108241, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (6241 : ℚ) / 53361], [(2 : ℚ) / 2673, (6 : ℚ) / 1175, (8 : ℚ) / 1175, (32 : ℚ) / 3525, (47 : ℚ) / 3883, (188 : ℚ) / 11649, (358 : ℚ) / 16637, (1 : ℚ) / 22], (14841 : ℚ) / 58, ⟨511, 18, (22 : ℚ) / 29⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 497, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188, (17 : ℚ) / 891], (17533 : ℚ) / 70, ⟨500, 18, (33 : ℚ) / 35⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 497, (4 : ℚ) / 497, (11 : ℚ) / 1025, (17 : ℚ) / 1188, (17 : ℚ) / 891], (6091 : ℚ) / 24, ⟨507, 18, (7 : ℚ) / 12⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (3 : ℚ) / 187, (11 : ℚ) / 419], (28235 : ℚ) / 112, ⟨504, 18, (11 : ℚ) / 56⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (6 : ℚ) / 331, (8 : ℚ) / 331], (26419 : ℚ) / 104, ⟨508, 18, (3 : ℚ) / 52⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 583, (10 : ℚ) / 1093, (3 : ℚ) / 235, (4 : ℚ) / 235, (16 : ℚ) / 705], (56291 : ℚ) / 222, ⟨507, 18, (14 : ℚ) / 111⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (7 : ℚ) / 1011, (4 : ℚ) / 421, (14 : ℚ) / 1105, (56 : ℚ) / 3315, (224 : ℚ) / 9945], (44829 : ℚ) / 176, ⟨509, 18, (37 : ℚ) / 88⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 563, (9 : ℚ) / 950, (6 : ℚ) / 475, (8 : ℚ) / 475, (17 : ℚ) / 757], (9003 : ℚ) / 35, ⟨514, 18, (16 : ℚ) / 35⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (6 : ℚ) / 1175, (8 : ℚ) / 1175, (32 : ℚ) / 3525, (47 : ℚ) / 3883, (188 : ℚ) / 11649, (358 : ℚ) / 16637], (6613 : ℚ) / 26, ⟨508, 18, (9 : ℚ) / 13⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (3 : ℚ) / 187], (70747 : ℚ) / 294, ⟨481, 18, (40 : ℚ) / 147⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (3 : ℚ) / 187], (39823 : ℚ) / 164, ⟨485, 18, (53 : ℚ) / 82⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559, (4 : ℚ) / 125], (8552 : ℚ) / 35, ⟨488, 18, (24 : ℚ) / 35⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 583, (10 : ℚ) / 1093, (10 : ℚ) / 553, (17 : ℚ) / 705], (91547 : ℚ) / 378, ⟨484, 18, (71 : ℚ) / 189⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (7 : ℚ) / 1011, (6 : ℚ) / 481, (8 : ℚ) / 481, (11 : ℚ) / 496], (40339 : ℚ) / 166, ⟨486, 18, (1 : ℚ) / 83⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (5 : ℚ) / 557, (11 : ℚ) / 919, (11 : ℚ) / 689, (38 : ℚ) / 1785], (16334 : ℚ) / 67, ⟨487, 18, (39 : ℚ) / 67⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757], (36007 : ℚ) / 150, ⟨480, 18, (7 : ℚ) / 75⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559], (26267 : ℚ) / 114, ⟨460, 18, (47 : ℚ) / 57⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (8 : ℚ) / 1255, (29 : ℚ) / 3412, (29 : ℚ) / 2559], (62515 : ℚ) / 262, ⟨477, 18, (28 : ℚ) / 131⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 583, (10 : ℚ) / 1093, (8 : ℚ) / 305], (27797 : ℚ) / 120, ⟨463, 18, (17 : ℚ) / 60⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (7 : ℚ) / 1011, (13 : ℚ) / 859, (9 : ℚ) / 446], (6876 : ℚ) / 29, ⟨474, 18, (6 : ℚ) / 29⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (3 : ℚ) / 292, (1 : ℚ) / 73, (4 : ℚ) / 219], (21847 : ℚ) / 92, ⟨474, 18, (43 : ℚ) / 46⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (7 : ℚ) / 1020, (7 : ℚ) / 765, (18 : ℚ) / 1475, (24 : ℚ) / 1475], (13017 : ℚ) / 56, ⟨464, 18, (25 : ℚ) / 28⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 583, (10 : ℚ) / 1093], (39703 : ℚ) / 178, ⟨446, 18, (9 : ℚ) / 89⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (4 : ℚ) / 583, (10 : ℚ) / 1093], (5155 : ℚ) / 23, ⟨448, 18, (6 : ℚ) / 23⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (529 : ℚ) / 53361, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (7 : ℚ) / 1011, (8 : ℚ) / 415], (49621 : ℚ) / 218, ⟨455, 18, (26 : ℚ) / 109⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (961 : ℚ) / 321489, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 1339, (13 : ℚ) / 1158, (5 : ℚ) / 334], (15776 : ℚ) / 69, ⟨457, 18, (19 : ℚ) / 69⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (529 : ℚ) / 53361, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1012, (5 : ℚ) / 542, (10 : ℚ) / 813], (65749 : ℚ) / 292, ⟨450, 18, (49 : ℚ) / 146⟩⟩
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

def prevCells_13_P_baseLcm_i0_s6 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (2 : ℚ) / 561, (3 : ℚ) / 631, (4 : ℚ) / 631, (16 : ℚ) / 1893, (15 : ℚ) / 1331, (20 : ℚ) / 1331, (57 : ℚ) / 2845], (45113 : ℚ) / 154, ⟨585, 18, (68 : ℚ) / 77⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (2 : ℚ) / 561, (3 : ℚ) / 631, (4 : ℚ) / 631, (16 : ℚ) / 1893, (15 : ℚ) / 1331, (20 : ℚ) / 1331, (57 : ℚ) / 2845], (12443 : ℚ) / 42, ⟨592, 18, (11 : ℚ) / 21⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (13 : ℚ) / 1285, (15 : ℚ) / 1112, (5 : ℚ) / 278, (13 : ℚ) / 196], (4785 : ℚ) / 17, ⟨562, 18, (16 : ℚ) / 17⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947, (13 : ℚ) / 232], (31191 : ℚ) / 112, ⟨556, 18, (55 : ℚ) / 56⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947, (13 : ℚ) / 232], (31191 : ℚ) / 112, ⟨556, 18, (55 : ℚ) / 56⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947, (13 : ℚ) / 232], (85438 : ℚ) / 305, ⟨560, 18, (76 : ℚ) / 305⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947, (13 : ℚ) / 232], (85438 : ℚ) / 305, ⟨560, 18, (76 : ℚ) / 305⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947, (13 : ℚ) / 232], (85438 : ℚ) / 305, ⟨560, 18, (76 : ℚ) / 305⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947, (13 : ℚ) / 232], (85438 : ℚ) / 305, ⟨560, 18, (76 : ℚ) / 305⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 826, (2 : ℚ) / 413, (6 : ℚ) / 929, (8 : ℚ) / 929, (11 : ℚ) / 958, (22 : ℚ) / 1437, (81 : ℚ) / 3968, (13 : ℚ) / 232], (15665 : ℚ) / 57, ⟨549, 18, (37 : ℚ) / 57⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (13 : ℚ) / 1285, (15 : ℚ) / 1112, (5 : ℚ) / 278], (40341 : ℚ) / 148, ⟨545, 18, (11 : ℚ) / 74⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 703, (4 : ℚ) / 703, (5 : ℚ) / 659, (13 : ℚ) / 1285, (15 : ℚ) / 1112, (5 : ℚ) / 278], (25967 : ℚ) / 93, ⟨558, 18, (40 : ℚ) / 93⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947], (11831 : ℚ) / 43, ⟨550, 18, (12 : ℚ) / 43⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947], (43293 : ℚ) / 158, ⟨548, 18, (1 : ℚ) / 79⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947], (37487 : ℚ) / 136, ⟨551, 18, (19 : ℚ) / 68⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947], (35491 : ℚ) / 128, ⟨554, 18, (35 : ℚ) / 64⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947], (12536 : ℚ) / 45, ⟨557, 18, (7 : ℚ) / 45⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 998, (3 : ℚ) / 449, (4 : ℚ) / 449, (11 : ℚ) / 926, (15 : ℚ) / 947, (20 : ℚ) / 947], (40303 : ℚ) / 144, ⟨559, 18, (55 : ℚ) / 72⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(81 : ℚ) / 108241, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 826, (2 : ℚ) / 413, (6 : ℚ) / 929, (8 : ℚ) / 929, (11 : ℚ) / 958, (22 : ℚ) / 1437, (81 : ℚ) / 3968], (64201 : ℚ) / 234, ⟨548, 18, (85 : ℚ) / 117⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 947, (20 : ℚ) / 2841, (28 : ℚ) / 2983, (61 : ℚ) / 4874, (7 : ℚ) / 281], (19945 : ℚ) / 78, ⟨511, 18, (16 : ℚ) / 39⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 947, (20 : ℚ) / 2841, (28 : ℚ) / 2983, (61 : ℚ) / 4874, (7 : ℚ) / 281], (30565 : ℚ) / 118, ⟨518, 18, (3 : ℚ) / 59⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 947, (20 : ℚ) / 2841, (28 : ℚ) / 2983, (61 : ℚ) / 4874, (7 : ℚ) / 281], (20897 : ℚ) / 80, ⟨522, 18, (17 : ℚ) / 40⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (9 : ℚ) / 1468, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258], (14363 : ℚ) / 55, ⟨522, 18, (16 : ℚ) / 55⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (9 : ℚ) / 1468, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258], (34007 : ℚ) / 130, ⟨523, 18, (12 : ℚ) / 65⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (9 : ℚ) / 1468, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258], (33125 : ℚ) / 126, ⟨525, 18, (50 : ℚ) / 63⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (9 : ℚ) / 1468, (3 : ℚ) / 367, (4 : ℚ) / 367, (5 : ℚ) / 344, (5 : ℚ) / 258], (23630 : ℚ) / 89, ⟨531, 18, (1 : ℚ) / 89⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (4 : ℚ) / 917, (11 : ℚ) / 1891, (29 : ℚ) / 3739, (33 : ℚ) / 3191, (44 : ℚ) / 3191, (74 : ℚ) / 4025], (8596 : ℚ) / 33, ⟨520, 18, (32 : ℚ) / 33⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 947, (20 : ℚ) / 2841, (28 : ℚ) / 2983, (61 : ℚ) / 4874], (26188 : ℚ) / 105, ⟨498, 18, (86 : ℚ) / 105⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (5 : ℚ) / 947, (20 : ℚ) / 2841, (28 : ℚ) / 2983, (61 : ℚ) / 4874], (14341 : ℚ) / 57, ⟨503, 18, (11 : ℚ) / 57⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (2 : ℚ) / 303, (8 : ℚ) / 909, (23 : ℚ) / 1960, (4 : ℚ) / 125], (6673 : ℚ) / 27, ⟨494, 18, (8 : ℚ) / 27⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 448, (1 : ℚ) / 112, (5 : ℚ) / 269, (7 : ℚ) / 281], (54523 : ℚ) / 222, ⟨491, 18, (22 : ℚ) / 111⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (13 : ℚ) / 1819, (5 : ℚ) / 431, (11 : ℚ) / 711, (7 : ℚ) / 281], (13063 : ℚ) / 53, ⟨492, 18, (50 : ℚ) / 53⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (6 : ℚ) / 721, (8 : ℚ) / 721, (12 : ℚ) / 811, (7 : ℚ) / 281], (19571 : ℚ) / 79, ⟨495, 18, (37 : ℚ) / 79⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (7 : ℚ) / 1277, (11 : ℚ) / 1505, (18 : ℚ) / 1847, (22 : ℚ) / 1693, (7 : ℚ) / 281], (48168 : ℚ) / 199, ⟨484, 18, (20 : ℚ) / 199⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (2 : ℚ) / 303, (8 : ℚ) / 909, (23 : ℚ) / 1960], (28919 : ℚ) / 124, ⟨466, 18, (27 : ℚ) / 62⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (2 : ℚ) / 303, (8 : ℚ) / 909, (23 : ℚ) / 1960], (19313 : ℚ) / 80, ⟨482, 18, (33 : ℚ) / 40⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (16 : ℚ) / 441], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 448, (1 : ℚ) / 112, (5 : ℚ) / 269], (30661 : ℚ) / 129, ⟨475, 18, (47 : ℚ) / 129⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (3721 : ℚ) / 127449, (16 : ℚ) / 441], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (13 : ℚ) / 1819, (5 : ℚ) / 431, (11 : ℚ) / 711], (19507 : ℚ) / 80, ⟨487, 18, (27 : ℚ) / 40⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (6 : ℚ) / 721, (8 : ℚ) / 721, (12 : ℚ) / 811], (20095 : ℚ) / 82, ⟨490, 18, (5 : ℚ) / 41⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449, (16 : ℚ) / 441], [(2 : ℚ) / 2673, (7 : ℚ) / 1277, (11 : ℚ) / 1505, (18 : ℚ) / 1847, (22 : ℚ) / 1693], (31931 : ℚ) / 134, ⟨476, 18, (39 : ℚ) / 67⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 448, (1 : ℚ) / 112], (19963 : ℚ) / 88, ⟨453, 18, (31 : ℚ) / 44⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (729 : ℚ) / 41209], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (3 : ℚ) / 448, (1 : ℚ) / 112], (13448 : ℚ) / 59, ⟨455, 18, (51 : ℚ) / 59⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (2025 : ℚ) / 219961, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (13 : ℚ) / 1819, (20 : ℚ) / 1001], (68277 : ℚ) / 296, ⟨461, 18, (49 : ℚ) / 148⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (729 : ℚ) / 354025, (729 : ℚ) / 41209, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (1 : ℚ) / 763, (1 : ℚ) / 86, (2 : ℚ) / 129], (695 : ℚ) / 3, ⟨463, 18, (1 : ℚ) / 3⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (2025 : ℚ) / 219961, (729 : ℚ) / 41209, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1012, (5 : ℚ) / 542, (10 : ℚ) / 813], (65749 : ℚ) / 292, ⟨450, 18, (49 : ℚ) / 146⟩⟩
]

theorem prevCells_13_P_baseLcm_i0_s6_ok_p1 :
    (prevCells_13_P_baseLcm_i0_s6.take 22).all (checkCellRow 13 ((12443 : ℚ) / 42)) = true := by
  decide +kernel

theorem prevCells_13_P_baseLcm_i0_s6_ok_p2 :
    (prevCells_13_P_baseLcm_i0_s6.drop 22).all (checkCellRow 13 ((12443 : ℚ) / 42)) = true := by
  decide +kernel

theorem prevCells_13_P_baseLcm_i0_s6_ok :
    prevCells_13_P_baseLcm_i0_s6.all (checkCellRow 13 ((12443 : ℚ) / 42)) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_P_baseLcm_i0_s6 (checkCellRow 13 ((12443 : ℚ) / 42)) prevCells_13_P_baseLcm_i0_s6_ok_p1 prevCells_13_P_baseLcm_i0_s6_ok_p2

def lam_13_P_baseLcm_i0_s6 : List (ℕ × ℚ) := [(3, (14893242310212658845295 : ℚ)), (4, (937109538706445041298 : ℚ)), (5, (79393808314611888673 : ℚ)), (6, (7152234134207408371 : ℚ)), (7, (1983295663293075782 : ℚ)), (8, (189385739032243100 : ℚ))]

theorem lam_13_P_baseLcm_i0_s6_ok_p1_p1 :
    ((prevCells_13_P_baseLcm_i0_s6.take 22).take 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s6_ok_p1_p2 :
    ((prevCells_13_P_baseLcm_i0_s6.take 22).drop 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s6_ok_p1 :
    (prevCells_13_P_baseLcm_i0_s6.take 22).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_P_baseLcm_i0_s6.take 22) (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) lam_13_P_baseLcm_i0_s6_ok_p1_p1 lam_13_P_baseLcm_i0_s6_ok_p1_p2

theorem lam_13_P_baseLcm_i0_s6_ok_p2_p1 :
    ((prevCells_13_P_baseLcm_i0_s6.drop 22).take 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s6_ok_p2_p2 :
    ((prevCells_13_P_baseLcm_i0_s6.drop 22).drop 11).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true := by
  decide +kernel

theorem lam_13_P_baseLcm_i0_s6_ok_p2 :
    (prevCells_13_P_baseLcm_i0_s6.drop 22).all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_P_baseLcm_i0_s6.drop 22) (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) lam_13_P_baseLcm_i0_s6_ok_p2_p1 lam_13_P_baseLcm_i0_s6_ok_p2_p2

theorem lam_13_P_baseLcm_i0_s6_ok :
    prevCells_13_P_baseLcm_i0_s6.all (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_P_baseLcm_i0_s6 (checkCellLambdaRow lam_13_P_baseLcm_i0_s6) lam_13_P_baseLcm_i0_s6_ok_p1 lam_13_P_baseLcm_i0_s6_ok_p2

def dmaxW_13_P_baseLcm_i0_s6 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 15, 2, (961 : ℚ) / 321489, (1 : ℚ), ⟨525, 18, (23 : ℚ) / 57⟩⟩,
  ⟨3, 10, 22, 6, (529 : ℚ) / 53361, (1 : ℚ), ⟨524, 18, (30 : ℚ) / 41⟩⟩,
  ⟨4, 9, 23, 48, (3025 : ℚ) / 159201, (1 : ℚ), ⟨541, 18, (47 : ℚ) / 50⟩⟩
]

theorem dmaxW_13_P_baseLcm_i0_s6_ok :
    dmaxW_13_P_baseLcm_i0_s6.all (checkDmaxWitnessCellRow 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_P_baseLcm lam_13_P_baseLcm_i0_s6) = true := by
  decide +kernel

def B_prior_13_P_baseLcm_i0_s6 : ℚ := (12443 : ℚ) / 42

def pdW_13_P_baseLcm_i0_s6 : List PddWitness := [
  ⟨2, 9, 15, (19 : ℚ), ⟨588, 18, (15 : ℚ) / 52⟩, 297, 1, 73, 100⟩,
  ⟨2, 10, 15, (15 : ℚ), ⟨577, 18, (41 : ℚ) / 102⟩, 297, 1, 73, 100⟩,
  ⟨3, 7, 22, (52 : ℚ), ⟨583, 18, (61 : ℚ) / 88⟩, 297, 1, 73, 100⟩,
  ⟨3, 8, 22, (36 : ℚ), ⟨573, 18, (37 : ℚ) / 48⟩, 297, 1, 73, 100⟩,
  ⟨3, 9, 22, (30 : ℚ), ⟨565, 18, (55 : ℚ) / 93⟩, 297, 1, 73, 100⟩,
  ⟨4, 5, 23, (324 : ℚ), ⟨591, 18, (23 : ℚ) / 30⟩, 297, 16, 46, 1000⟩,
  ⟨4, 6, 23, (138 : ℚ), ⟨577, 18, (63 : ℚ) / 71⟩, 297, 1, 73, 100⟩,
  ⟨4, 7, 23, (101 : ℚ), ⟨568, 18, (1 : ℚ) / 113⟩, 297, 1, 73, 100⟩,
  ⟨4, 8, 23, (94 : ℚ), ⟨560, 18, (7 : ℚ) / 12⟩, 297, 1, 73, 100⟩,
  ⟨6, 4, 19, (2590 : ℚ), ⟨585, 18, (49 : ℚ) / 74⟩, 297, 1, 73, 100⟩,
  ⟨6, 5, 19, (1209 : ℚ), ⟨572, 18, (5 : ℚ) / 22⟩, 297, 1, 73, 100⟩,
  ⟨6, 6, 19, (1321 : ℚ), ⟨565, 18, (260 : ℚ) / 347⟩, 297, 1, 73, 100⟩,
  ⟨6, 7, 19, (1572 : ℚ), ⟨560, 18, (17 : ℚ) / 26⟩, 297, 1, 73, 100⟩,
  ⟨8, 3, 9, (103597 : ℚ), ⟨592, 18, (20 : ℚ) / 73⟩, 297, 64, 115, 10000⟩,
  ⟨8, 4, 9, (22486 : ℚ), ⟨574, 18, (26 : ℚ) / 31⟩, 297, 1, 73, 100⟩,
  ⟨8, 5, 9, (31183 : ℚ), ⟨569, 18, (44 : ℚ) / 75⟩, 297, 1, 73, 100⟩,
  ⟨9, 3, 7, (107787 : ℚ), ⟨590, 18, (55 : ℚ) / 101⟩, 297, 4, 18, 100⟩,
  ⟨9, 4, 7, (30441 : ℚ), ⟨574, 18, (39 : ℚ) / 61⟩, 297, 1, 73, 100⟩
]

theorem pdW_13_P_baseLcm_i0_s6_ok_p1 :
    (pdW_13_P_baseLcm_i0_s6.take 9).all (checkPddWitnessRow 13 B_prior_13_P_baseLcm_i0_s6 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s6 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

theorem pdW_13_P_baseLcm_i0_s6_ok_p2 :
    (pdW_13_P_baseLcm_i0_s6.drop 9).all (checkPddWitnessRow 13 B_prior_13_P_baseLcm_i0_s6 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s6 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

theorem pdW_13_P_baseLcm_i0_s6_ok :
    pdW_13_P_baseLcm_i0_s6.all (checkPddWitnessRow 13 B_prior_13_P_baseLcm_i0_s6 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s6 NQ_13_P_baseLcm_p_gt_14 facsBase_13) = true :=
  StagedCells.list_all_of_split 9 pdW_13_P_baseLcm_i0_s6 (checkPddWitnessRow 13 B_prior_13_P_baseLcm_i0_s6 StagedCellsLow.sharpM_13 lam_13_P_baseLcm_i0_s6 NQ_13_P_baseLcm_p_gt_14 facsBase_13) pdW_13_P_baseLcm_i0_s6_ok_p1 pdW_13_P_baseLcm_i0_s6_ok_p2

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
(`D = 360360`, `B_scen = 274.7119`, `B_target = 275.6152`,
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
    276 4 9 100 modulus_13_P_baseLcm_p_gt_14 primes_13_P_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `P/baseLcm/B191`
(`D = 360360`, `B_scen = 274.7119`, `B_target = 275.6152`,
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
    276 1 38 100 modulus_13_P_baseLcm_B191 primes_13_P_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_13 tables_13_P_baseLcm_cover tables_13_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_P_baseLcm

/-! ### `n = 13` (`k = 14`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 253.7517`, `B_target = 254.1521`, `5` intervals) -/

section Track_13_B_baseLcm

def B_scen_13_B_baseLcm : ℚ := (37809 : ℚ) / 149
def B_target_13_B_baseLcm : ℚ := (2541521 : ℚ) / 10000
theorem B_scen_le_target_13_B_baseLcm : B_scen_13_B_baseLcm ≤ B_target_13_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_14` (`52` primes, `[17..271]`). -/
def primes_13_B_baseLcm_p_gt_14 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271
]
def NQ_13_B_baseLcm_p_gt_14 : ℕ := 10544806541838235299751047678980357765204373311282023766097014141397228873646118495165672199654941065915369
def modulus_13_B_baseLcm_p_gt_14 : ℕ := 3799926485416826472618287541597361724269047966453590084350720015993905396907115260917901633867654562513262372840

theorem primes_13_B_baseLcm_p_gt_14_prod_eq : (primes_13_B_baseLcm_p_gt_14.prod : ℕ) = NQ_13_B_baseLcm_p_gt_14 := by decide +kernel

theorem primes_13_B_baseLcm_p_gt_14_primeCert_ok :
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 255 1 84 100 modulus_13_B_baseLcm_p_gt_14 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_p_gt_14 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_p_gt_14.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_p_gt_14 255 1 84 100 modulus_13_B_baseLcm_p_gt_14
    primes_13_B_baseLcm_p_gt_14_primeCert_ok).2.2.2

/-- `B/baseLcm` prime list `B191` (`43` primes, `[191..439]`). -/
def primes_13_B_baseLcm_B191 : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439
]
def NQ_13_B_baseLcm_B191 : ℕ := 44666775227806878611983295664065906866929983747026553669968680750260637466589225709657457663158067633559927
def modulus_13_B_baseLcm_B191 : ℕ := 16096119121092486776614300425502790198566888943078488880509913795163923317460093376732161443495641252429655293720

theorem primes_13_B_baseLcm_B191_prod_eq : (primes_13_B_baseLcm_B191.prod : ℕ) = NQ_13_B_baseLcm_B191 := by decide +kernel

theorem primes_13_B_baseLcm_B191_primeCert_ok :
    checkPrimeCert 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 255 1 84 100 modulus_13_B_baseLcm_B191 = true := by
  decide +kernel

theorem log_mul_prod_gt_13_B_baseLcm_B191 :
    (B_target_13_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_13_B_baseLcm_B191.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_13_B_baseLcm primes_13_B_baseLcm_B191 255 1 84 100 modulus_13_B_baseLcm_B191
    primes_13_B_baseLcm_B191_primeCert_ok).2.2.2

def cells_13_B_baseLcm_i0 : List CellRow := [
  ⟨3, 9, 27, (18252 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 614, (7 : ℚ) / 293, (23 : ℚ) / 722, (15 : ℚ) / 251], (23537 : ℚ) / 94, ⟨500, 18, (37 : ℚ) / 47⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 614, (7 : ℚ) / 293, (23 : ℚ) / 722, (15 : ℚ) / 251], (91337 : ℚ) / 360, ⟨507, 18, (77 : ℚ) / 180⟩⟩,
  ⟨3, 9, 45, (30420 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 614, (7 : ℚ) / 293, (23 : ℚ) / 722, (19 : ℚ) / 136], (25564 : ℚ) / 103, ⟨496, 18, (40 : ℚ) / 103⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 588, (11 : ℚ) / 441, (4 : ℚ) / 55, (16 : ℚ) / 165], (7158 : ℚ) / 29, ⟨493, 18, (19 : ℚ) / 29⟩⟩,
  ⟨3, 9, 63, (42588 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (6 : ℚ) / 319, (15 : ℚ) / 317, (13 : ℚ) / 206, (26 : ℚ) / 309], (9779 : ℚ) / 40, ⟨488, 18, (19 : ℚ) / 20⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (16 : ℚ) / 507, (17 : ℚ) / 404, (15 : ℚ) / 251, (53 : ℚ) / 663], (18803 : ℚ) / 77, ⟨488, 18, (30 : ℚ) / 77⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (15 : ℚ) / 251, (53 : ℚ) / 663], (11647 : ℚ) / 48, ⟨485, 18, (7 : ℚ) / 24⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (5 : ℚ) / 341, (7 : ℚ) / 358, (14 : ℚ) / 537, (17 : ℚ) / 489, (15 : ℚ) / 251, (53 : ℚ) / 663], (65317 : ℚ) / 272, ⟨480, 18, (37 : ℚ) / 136⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (5 : ℚ) / 477, (11 : ℚ) / 787, (14 : ℚ) / 751, (56 : ℚ) / 2253, (23 : ℚ) / 694, (15 : ℚ) / 251, (53 : ℚ) / 663], (5229 : ℚ) / 22, ⟨475, 18, (4 : ℚ) / 11⟩⟩,
  ⟨3, 9, 81, (54756 : ℚ) / 239, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (11 : ℚ) / 1429, (44 : ℚ) / 4287, (95 : ℚ) / 6942, (190 : ℚ) / 10413, (279 : ℚ) / 11468, (93 : ℚ) / 2867, (15 : ℚ) / 251, (53 : ℚ) / 663], (25987 : ℚ) / 110, ⟨472, 18, (27 : ℚ) / 55⟩⟩,
  ⟨4, 8, 135, (304200 : ℚ) / 623, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 614, (7 : ℚ) / 293, (23 : ℚ) / 722], (40039 : ℚ) / 164, ⟨488, 18, (23 : ℚ) / 82⟩⟩,
  ⟨4, 8, 375, (845000 : ℚ) / 623, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 614, (7 : ℚ) / 293, (23 : ℚ) / 722], (18307 : ℚ) / 73, ⟨501, 18, (41 : ℚ) / 73⟩⟩,
  ⟨4, 8, 525, (169000 : ℚ) / 89, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 588, (11 : ℚ) / 441, (7 : ℚ) / 78], (32429 : ℚ) / 132, ⟨491, 18, (23 : ℚ) / 66⟩⟩,
  ⟨4, 8, 441, (141960 : ℚ) / 89, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (6 : ℚ) / 319, (11 : ℚ) / 224, (11 : ℚ) / 168], (19130 : ℚ) / 79, ⟨484, 18, (24 : ℚ) / 79⟩⟩,
  ⟨4, 8, 567, (182520 : ℚ) / 89, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (16 : ℚ) / 507, (17 : ℚ) / 404, (15 : ℚ) / 251], (12585 : ℚ) / 52, ⟨484, 18, (1 : ℚ) / 26⟩⟩,
  ⟨4, 8, 729, (1642680 : ℚ) / 623, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (15 : ℚ) / 251], (25663 : ℚ) / 106, ⟨484, 18, (11 : ℚ) / 53⟩⟩,
  ⟨4, 8, 891, (2007720 : ℚ) / 623, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (5 : ℚ) / 341, (7 : ℚ) / 358, (14 : ℚ) / 537, (17 : ℚ) / 489, (15 : ℚ) / 251], (16622 : ℚ) / 69, ⟨481, 18, (55 : ℚ) / 69⟩⟩,
  ⟨4, 8, 1089, (2453880 : ℚ) / 623, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (5 : ℚ) / 477, (11 : ℚ) / 787, (14 : ℚ) / 751, (56 : ℚ) / 2253, (23 : ℚ) / 694, (15 : ℚ) / 251], (86789 : ℚ) / 362, ⟨479, 18, (90 : ℚ) / 181⟩⟩,
  ⟨4, 8, 1053, (2372760 : ℚ) / 623, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (11 : ℚ) / 1429, (44 : ℚ) / 4287, (95 : ℚ) / 6942, (190 : ℚ) / 10413, (279 : ℚ) / 11468, (93 : ℚ) / 2867, (15 : ℚ) / 251], (7619 : ℚ) / 32, ⟨476, 18, (3 : ℚ) / 16⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 588, (11 : ℚ) / 441], (31193 : ℚ) / 130, ⟨479, 18, (58 : ℚ) / 65⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 588, (11 : ℚ) / 441], (3649 : ℚ) / 15, ⟨486, 18, (8 : ℚ) / 15⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (6 : ℚ) / 319, (13 : ℚ) / 237], (6488 : ℚ) / 27, ⟨480, 18, (16 : ℚ) / 27⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (16 : ℚ) / 507, (17 : ℚ) / 404], (26011 : ℚ) / 108, ⟨481, 18, (37 : ℚ) / 54⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319], (37879 : ℚ) / 158, ⟨479, 18, (38 : ℚ) / 79⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (5 : ℚ) / 341, (7 : ℚ) / 358, (14 : ℚ) / 537, (17 : ℚ) / 489], (40551 : ℚ) / 170, ⟨477, 18, (6 : ℚ) / 85⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (5 : ℚ) / 477, (11 : ℚ) / 787, (14 : ℚ) / 751, (56 : ℚ) / 2253, (23 : ℚ) / 694], (37713 : ℚ) / 158, ⟨477, 18, (30 : ℚ) / 79⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (11 : ℚ) / 1429, (44 : ℚ) / 4287, (95 : ℚ) / 6942, (190 : ℚ) / 10413, (279 : ℚ) / 11468, (93 : ℚ) / 2867], (13347 : ℚ) / 56, ⟨476, 18, (19 : ℚ) / 28⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (6 : ℚ) / 319], (49061 : ℚ) / 210, ⟨467, 18, (26 : ℚ) / 105⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (6 : ℚ) / 319], (38673 : ℚ) / 164, ⟨471, 18, (51 : ℚ) / 82⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (11 : ℚ) / 252], (66177 : ℚ) / 280, ⟨472, 18, (97 : ℚ) / 140⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (19 : ℚ) / 778, (38 : ℚ) / 1167], (32335 : ℚ) / 138, ⟨468, 18, (43 : ℚ) / 69⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (9 : ℚ) / 569, (12 : ℚ) / 569, (9 : ℚ) / 320], (26617 : ℚ) / 114, ⟨466, 18, (55 : ℚ) / 57⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (5 : ℚ) / 456, (5 : ℚ) / 342, (7 : ℚ) / 359, (13 : ℚ) / 500], (10006 : ℚ) / 43, ⟨465, 18, (17 : ℚ) / 43⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601, (1369 : ℚ) / 17689], [(2 : ℚ) / 2673, (6 : ℚ) / 755, (8 : ℚ) / 755, (9 : ℚ) / 637, (12 : ℚ) / 637, (16 : ℚ) / 637], (10920 : ℚ) / 47, ⟨464, 18, (32 : ℚ) / 47⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126], (11895 : ℚ) / 53, ⟨448, 18, (46 : ℚ) / 53⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126], (8142 : ℚ) / 35, ⟨465, 18, (9 : ℚ) / 35⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (4761 : ℚ) / 90601], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 249], (43007 : ℚ) / 190, ⟨452, 18, (67 : ℚ) / 95⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (4761 : ℚ) / 90601], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (15 : ℚ) / 871, (11 : ℚ) / 479], (11296 : ℚ) / 49, ⟨461, 18, (3 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (9 : ℚ) / 800, (3 : ℚ) / 200, (1 : ℚ) / 50], (11720 : ℚ) / 51, ⟨459, 18, (31 : ℚ) / 51⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (4761 : ℚ) / 90601], [(2 : ℚ) / 2673, (6 : ℚ) / 751, (7 : ℚ) / 657, (13 : ℚ) / 915, (33 : ℚ) / 1742], (14852 : ℚ) / 65, ⟨456, 18, (64 : ℚ) / 65⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294], (5477 : ℚ) / 25, ⟨438, 18, (4 : ℚ) / 25⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294], (5504 : ℚ) / 25, ⟨440, 18, (8 : ℚ) / 25⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (13 : ℚ) / 608], (20873 : ℚ) / 94, ⟨444, 18, (5 : ℚ) / 47⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (12 : ℚ) / 1021, (5 : ℚ) / 319], (49761 : ℚ) / 224, ⟨444, 18, (33 : ℚ) / 112⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (3 : ℚ) / 374, (2 : ℚ) / 187, (8 : ℚ) / 561], (10225 : ℚ) / 46, ⟨444, 18, (13 : ℚ) / 23⟩⟩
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
  ⟨3, 9, 27, (1825200 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (7 : ℚ) / 195, (15 : ℚ) / 251], (41331 : ℚ) / 166, ⟨497, 18, (80 : ℚ) / 83⟩⟩,
  ⟨3, 9, 45, (3042000 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (7 : ℚ) / 195, (15 : ℚ) / 251], (10849 : ℚ) / 43, ⟨504, 18, (26 : ℚ) / 43⟩⟩,
  ⟨3, 9, 45, (3042000 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (7 : ℚ) / 195, (19 : ℚ) / 136], (5676 : ℚ) / 23, ⟨493, 18, (13 : ℚ) / 23⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (7 : ℚ) / 93, (28 : ℚ) / 279], (34483 : ℚ) / 140, ⟨492, 18, (43 : ℚ) / 70⟩⟩,
  ⟨3, 9, 63, (4258800 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (11 : ℚ) / 228, (11 : ℚ) / 171, (32 : ℚ) / 373], (26781 : ℚ) / 110, ⟨486, 18, (51 : ℚ) / 55⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (16 : ℚ) / 507, (17 : ℚ) / 404, (15 : ℚ) / 251, (53 : ℚ) / 663], (12341 : ℚ) / 51, ⟨483, 18, (49 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (15 : ℚ) / 251, (53 : ℚ) / 663], (12262 : ℚ) / 51, ⟨480, 18, (44 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (2 : ℚ) / 139, (8 : ℚ) / 417, (32 : ℚ) / 1251, (7 : ℚ) / 195, (15 : ℚ) / 251, (53 : ℚ) / 663], (2857 : ℚ) / 12, ⟨476, 18, (1 : ℚ) / 6⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 33601, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671, (7 : ℚ) / 195, (15 : ℚ) / 251, (53 : ℚ) / 663], (18174 : ℚ) / 77, ⟨472, 18, (4 : ℚ) / 77⟩⟩,
  ⟨3, 9, 81, (5475600 : ℚ) / 33601, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345, (7 : ℚ) / 195, (15 : ℚ) / 251, (53 : ℚ) / 663], (18325 : ℚ) / 78, ⟨469, 18, (34 : ℚ) / 39⟩⟩,
  ⟨4, 8, 135, (126750 : ℚ) / 277, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (7 : ℚ) / 195], (11737 : ℚ) / 48, ⟨489, 18, (1 : ℚ) / 24⟩⟩,
  ⟨4, 8, 375, (1056250 : ℚ) / 831, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (7 : ℚ) / 195], (32651 : ℚ) / 130, ⟨502, 18, (21 : ℚ) / 65⟩⟩,
  ⟨4, 8, 525, (1478750 : ℚ) / 831, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747, (11 : ℚ) / 115], (11361 : ℚ) / 46, ⟨493, 18, (22 : ℚ) / 23⟩⟩,
  ⟨4, 8, 441, (414050 : ℚ) / 277, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 335, (9 : ℚ) / 133], (26717 : ℚ) / 110, ⟨485, 18, (42 : ℚ) / 55⟩⟩,
  ⟨4, 8, 567, (532350 : ℚ) / 277, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (16 : ℚ) / 507, (17 : ℚ) / 404, (15 : ℚ) / 251], (17395 : ℚ) / 72, ⟨483, 18, (7 : ℚ) / 36⟩⟩,
  ⟨4, 8, 729, (684450 : ℚ) / 277, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319, (15 : ℚ) / 251], (5317 : ℚ) / 22, ⟨483, 18, (4 : ℚ) / 11⟩⟩,
  ⟨4, 8, 891, (836550 : ℚ) / 277, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (2 : ℚ) / 139, (8 : ℚ) / 417, (32 : ℚ) / 1251, (7 : ℚ) / 195, (15 : ℚ) / 251], (36577 : ℚ) / 152, ⟨481, 18, (21 : ℚ) / 76⟩⟩,
  ⟨4, 8, 1089, (1022450 : ℚ) / 277, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671, (7 : ℚ) / 195, (15 : ℚ) / 251], (14633 : ℚ) / 61, ⟨479, 18, (47 : ℚ) / 61⟩⟩,
  ⟨4, 8, 1053, (988650 : ℚ) / 277, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (6889 : ℚ) / 41209], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345, (7 : ℚ) / 195, (15 : ℚ) / 251], (20279 : ℚ) / 85, ⟨477, 18, (13 : ℚ) / 85⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747], (47449 : ℚ) / 196, ⟨484, 18, (17 : ℚ) / 98⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (17 : ℚ) / 747], (34357 : ℚ) / 140, ⟨490, 18, (57 : ℚ) / 70⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556, (19 : ℚ) / 324], (28973 : ℚ) / 120, ⟨482, 18, (53 : ℚ) / 60⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (16 : ℚ) / 507, (17 : ℚ) / 404], (26011 : ℚ) / 108, ⟨481, 18, (37 : ℚ) / 54⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (11 : ℚ) / 520, (9 : ℚ) / 319, (12 : ℚ) / 319], (37879 : ℚ) / 158, ⟨479, 18, (38 : ℚ) / 79⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (2 : ℚ) / 139, (8 : ℚ) / 417, (32 : ℚ) / 1251, (7 : ℚ) / 195], (7877 : ℚ) / 33, ⟨477, 18, (13 : ℚ) / 33⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671, (7 : ℚ) / 195], (68425 : ℚ) / 286, ⟨478, 18, (71 : ℚ) / 143⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345, (7 : ℚ) / 195], (20575 : ℚ) / 86, ⟨478, 18, (21 : ℚ) / 43⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556], (13877 : ℚ) / 59, ⟨470, 18, (24 : ℚ) / 59⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (8 : ℚ) / 659, (9 : ℚ) / 556], (15193 : ℚ) / 64, ⟨474, 18, (25 : ℚ) / 32⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126, (25 : ℚ) / 662], (15661 : ℚ) / 66, ⟨474, 18, (19 : ℚ) / 33⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (16 : ℚ) / 731, (19 : ℚ) / 651], (8015 : ℚ) / 34, ⟨471, 18, (8 : ℚ) / 17⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (2 : ℚ) / 139, (8 : ℚ) / 417, (32 : ℚ) / 1251], (22121 : ℚ) / 94, ⟨470, 18, (31 : ℚ) / 47⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671], (38531 : ℚ) / 164, ⟨469, 18, (73 : ℚ) / 82⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345], (35711 : ℚ) / 152, ⟨469, 18, (67 : ℚ) / 76⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126], (11895 : ℚ) / 53, ⟨448, 18, (46 : ℚ) / 53⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (15 : ℚ) / 1126], (8142 : ℚ) / 35, ⟨465, 18, (9 : ℚ) / 35⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294, (10 : ℚ) / 353], (35893 : ℚ) / 158, ⟨454, 18, (27 : ℚ) / 79⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (8 : ℚ) / 513, (11 : ℚ) / 529], (15532 : ℚ) / 67, ⟨463, 18, (43 : ℚ) / 67⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (8 : ℚ) / 775, (17 : ℚ) / 1235, (29 : ℚ) / 1580], (22685 : ℚ) / 98, ⟨462, 18, (47 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (9 : ℚ) / 1216, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57], (15673 : ℚ) / 68, ⟨460, 18, (33 : ℚ) / 34⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294], (5477 : ℚ) / 25, ⟨438, 18, (4 : ℚ) / 25⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (1 : ℚ) / 49], [(2 : ℚ) / 2673, (5 : ℚ) / 1046, (7 : ℚ) / 1098, (11 : ℚ) / 1294], (5504 : ℚ) / 25, ⟨440, 18, (8 : ℚ) / 25⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 81, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (4 : ℚ) / 805, (10 : ℚ) / 1509, (13 : ℚ) / 608], (20873 : ℚ) / 94, ⟨444, 18, (5 : ℚ) / 47⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (12 : ℚ) / 1021, (5 : ℚ) / 319], (49761 : ℚ) / 224, ⟨444, 18, (33 : ℚ) / 112⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (1 : ℚ) / 81, (1 : ℚ) / 49, (81 : ℚ) / 2401], [(2 : ℚ) / 2673, (3 : ℚ) / 374, (2 : ℚ) / 187, (8 : ℚ) / 561], (10225 : ℚ) / 46, ⟨444, 18, (13 : ℚ) / 23⟩⟩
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
  ⟨3, 9, 27, (114075 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (11 : ℚ) / 317, (44 : ℚ) / 951], (37561 : ℚ) / 150, ⟨500, 18, (61 : ℚ) / 75⟩⟩,
  ⟨3, 9, 45, (190125 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (11 : ℚ) / 317, (44 : ℚ) / 951], (65969 : ℚ) / 260, ⟨507, 18, (59 : ℚ) / 130⟩⟩,
  ⟨3, 9, 45, (190125 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (7 : ℚ) / 195, (19 : ℚ) / 136], (24386 : ℚ) / 99, ⟨492, 18, (64 : ℚ) / 99⟩⟩,
  ⟨3, 9, 63, (266175 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (7 : ℚ) / 93, (28 : ℚ) / 279], (50153 : ℚ) / 204, ⟨491, 18, (71 : ℚ) / 102⟩⟩,
  ⟨3, 9, 63, (266175 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (5 : ℚ) / 288, (2 : ℚ) / 45, (8 : ℚ) / 135, (16 : ℚ) / 169], (31157 : ℚ) / 128, ⟨486, 18, (53 : ℚ) / 64⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (21 : ℚ) / 713, (28 : ℚ) / 713, (41 : ℚ) / 783, (16 : ℚ) / 169], (16539 : ℚ) / 68, ⟨486, 18, (15 : ℚ) / 34⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 340, (7 : ℚ) / 255, (19 : ℚ) / 519, (76 : ℚ) / 1557, (16 : ℚ) / 169], (11099 : ℚ) / 46, ⟨482, 18, (13 : ℚ) / 23⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (2 : ℚ) / 137, (8 : ℚ) / 411, (17 : ℚ) / 655, (11 : ℚ) / 317, (44 : ℚ) / 951, (16 : ℚ) / 169], (54797 : ℚ) / 230, ⟨476, 18, (57 : ℚ) / 115⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 2584, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671, (11 : ℚ) / 317, (44 : ℚ) / 951, (16 : ℚ) / 169], (18837 : ℚ) / 80, ⟨470, 18, (37 : ℚ) / 40⟩⟩,
  ⟨3, 9, 81, (342225 : ℚ) / 2584, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025, (7569 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345, (11 : ℚ) / 317, (44 : ℚ) / 951, (16 : ℚ) / 169], (22031 : ℚ) / 94, ⟨468, 18, (35 : ℚ) / 47⟩⟩,
  ⟨4, 8, 135, (4563000 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (7 : ℚ) / 195], (29333 : ℚ) / 120, ⟨488, 18, (53 : ℚ) / 60⟩⟩,
  ⟨4, 8, 375, (12675000 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (7 : ℚ) / 195], (39671 : ℚ) / 158, ⟨502, 18, (13 : ℚ) / 79⟩⟩,
  ⟨4, 8, 525, (17745000 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349, (17 : ℚ) / 210], (15127 : ℚ) / 61, ⟨495, 18, (59 : ℚ) / 61⟩⟩,
  ⟨4, 8, 441, (14905800 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (5 : ℚ) / 288, (2 : ℚ) / 45, (8 : ℚ) / 135], (11492 : ℚ) / 47, ⟨489, 18, (1 : ℚ) / 47⟩⟩,
  ⟨4, 8, 567, (19164600 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (21 : ℚ) / 713, (28 : ℚ) / 713, (41 : ℚ) / 783], (10017 : ℚ) / 41, ⟨488, 18, (26 : ℚ) / 41⟩⟩,
  ⟨4, 8, 729, (24640200 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (7 : ℚ) / 340, (7 : ℚ) / 255, (19 : ℚ) / 519, (76 : ℚ) / 1557], (19033 : ℚ) / 78, ⟨488, 18, (1 : ℚ) / 39⟩⟩,
  ⟨4, 8, 891, (30115800 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (2 : ℚ) / 137, (8 : ℚ) / 411, (17 : ℚ) / 655, (11 : ℚ) / 317, (44 : ℚ) / 951], (20594 : ℚ) / 85, ⟨484, 18, (48 : ℚ) / 85⟩⟩,
  ⟨4, 8, 1089, (36808200 : ℚ) / 11573, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671, (11 : ℚ) / 317, (44 : ℚ) / 951], (35157 : ℚ) / 146, ⟨481, 18, (44 : ℚ) / 73⟩⟩,
  ⟨4, 8, 1053, (35591400 : ℚ) / 11573, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161, (1681 : ℚ) / 11025], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345, (11 : ℚ) / 317, (44 : ℚ) / 951], (32571 : ℚ) / 136, ⟨478, 18, (67 : ℚ) / 68⟩⟩,
  ⟨5, 7, 1875, (2112500 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349], (29643 : ℚ) / 122, ⟨485, 18, (58 : ℚ) / 61⟩⟩,
  ⟨5, 7, 3125, (10562500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (6 : ℚ) / 349, (8 : ℚ) / 349], (24137 : ℚ) / 98, ⟨492, 18, (29 : ℚ) / 49⟩⟩,
  ⟨5, 7, 4375, (14787500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (5 : ℚ) / 288, (19 : ℚ) / 324], (12358 : ℚ) / 51, ⟨484, 18, (32 : ℚ) / 51⟩⟩,
  ⟨5, 7, 6125, (20702500 : ℚ) / 723, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (10 : ℚ) / 307, (40 : ℚ) / 921], (16723 : ℚ) / 69, ⟨484, 18, (50 : ℚ) / 69⟩⟩,
  ⟨5, 7, 6561, (7392060 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (21 : ℚ) / 977, (9 : ℚ) / 314, (6 : ℚ) / 157], (26979 : ℚ) / 112, ⟨481, 18, (43 : ℚ) / 56⟩⟩,
  ⟨5, 7, 8019, (9034740 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (2 : ℚ) / 137, (8 : ℚ) / 411, (17 : ℚ) / 655, (7 : ℚ) / 195], (51237 : ℚ) / 214, ⟨478, 18, (91 : ℚ) / 107⟩⟩,
  ⟨5, 7, 11979, (13496340 : ℚ) / 241, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671, (7 : ℚ) / 195], (68425 : ℚ) / 286, ⟨478, 18, (71 : ℚ) / 143⟩⟩,
  ⟨5, 7, 14157, (15950220 : ℚ) / 241, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529, (1521 : ℚ) / 14161], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345, (7 : ℚ) / 195], (20575 : ℚ) / 86, ⟨478, 18, (21 : ℚ) / 43⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (5 : ℚ) / 288], (12512 : ℚ) / 53, ⟨472, 18, (8 : ℚ) / 53⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (5 : ℚ) / 288], (19061 : ℚ) / 80, ⟨476, 18, (21 : ℚ) / 40⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404, (14 : ℚ) / 349], (34391 : ℚ) / 144, ⟨477, 18, (47 : ℚ) / 72⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (9 : ℚ) / 400, (3 : ℚ) / 100], (20841 : ℚ) / 88, ⟨473, 18, (29 : ℚ) / 44⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (2 : ℚ) / 137, (8 : ℚ) / 411, (17 : ℚ) / 655], (44851 : ℚ) / 190, ⟨472, 18, (11 : ℚ) / 95⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (7 : ℚ) / 696, (7 : ℚ) / 522, (12 : ℚ) / 671, (16 : ℚ) / 671], (38531 : ℚ) / 164, ⟨469, 18, (73 : ℚ) / 82⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929, (5329 : ℚ) / 74529], [(2 : ℚ) / 2673, (3 : ℚ) / 409, (4 : ℚ) / 409, (3 : ℚ) / 230, (2 : ℚ) / 115, (8 : ℚ) / 345], (35711 : ℚ) / 152, ⟨469, 18, (67 : ℚ) / 76⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404], (16751 : ℚ) / 74, ⟨452, 18, (27 : ℚ) / 37⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (5 : ℚ) / 404], (19703 : ℚ) / 84, ⟨469, 18, (5 : ℚ) / 42⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (8 : ℚ) / 269], (49771 : ℚ) / 218, ⟨456, 18, (67 : ℚ) / 109⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (961 : ℚ) / 30625, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (8 : ℚ) / 501, (27 : ℚ) / 1268], (48365 : ℚ) / 208, ⟨465, 18, (5 : ℚ) / 104⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (8 : ℚ) / 775, (17 : ℚ) / 1235, (29 : ℚ) / 1580], (22685 : ℚ) / 98, ⟨462, 18, (47 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625, (289 : ℚ) / 5929], [(2 : ℚ) / 2673, (9 : ℚ) / 1216, (3 : ℚ) / 304, (1 : ℚ) / 76, (1 : ℚ) / 57], (15673 : ℚ) / 68, ⟨460, 18, (33 : ℚ) / 34⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507], (20289 : ℚ) / 92, ⟨441, 18, (3 : ℚ) / 46⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507], (31469 : ℚ) / 142, ⟨443, 18, (16 : ℚ) / 71⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (9 : ℚ) / 784, (961 : ℚ) / 30625], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (11 : ℚ) / 553], (26377 : ℚ) / 118, ⟨447, 18, (4 : ℚ) / 59⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (25 : ℚ) / 3969, (3025 : ℚ) / 159201, (961 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 721, (13 : ℚ) / 1210, (5 : ℚ) / 349], (20545 : ℚ) / 92, ⟨446, 18, (29 : ℚ) / 46⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (961 : ℚ) / 30625], [(2 : ℚ) / 2673, (4 : ℚ) / 537, (3 : ℚ) / 302, (2 : ℚ) / 151], (6488 : ℚ) / 29, ⟨447, 18, (13 : ℚ) / 29⟩⟩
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
  ⟨3, 9, 27, (608400 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (8 : ℚ) / 255, (21 : ℚ) / 502], (40069 : ℚ) / 160, ⟨500, 18, (69 : ℚ) / 80⟩⟩,
  ⟨3, 9, 45, (1014000 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (8 : ℚ) / 255, (21 : ℚ) / 502], (37809 : ℚ) / 149, ⟨507, 18, (75 : ℚ) / 149⟩⟩,
  ⟨3, 9, 45, (1014000 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (8 : ℚ) / 245, (29 : ℚ) / 233], (11581 : ℚ) / 47, ⟨492, 18, (38 : ℚ) / 47⟩⟩,
  ⟨3, 9, 63, (1419600 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (20 : ℚ) / 297, (22 : ℚ) / 245], (28045 : ℚ) / 114, ⟨492, 18, (1 : ℚ) / 57⟩⟩,
  ⟨3, 9, 63, (1419600 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 187, (5 : ℚ) / 124, (5 : ℚ) / 93, (12 : ℚ) / 143], (28259 : ℚ) / 116, ⟨487, 18, (13 : ℚ) / 58⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 112, (1 : ℚ) / 28, (1 : ℚ) / 21, (12 : ℚ) / 143], (28245 : ℚ) / 116, ⟨486, 18, (57 : ℚ) / 58⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (8 : ℚ) / 431, (5 : ℚ) / 202, (10 : ℚ) / 303, (29 : ℚ) / 659, (12 : ℚ) / 143], (33506 : ℚ) / 139, ⟨482, 18, (14 : ℚ) / 139⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (7 : ℚ) / 528, (7 : ℚ) / 396, (7 : ℚ) / 297, (11 : ℚ) / 350, (22 : ℚ) / 525, (12 : ℚ) / 143], (10255 : ℚ) / 43, ⟨476, 18, (42 : ℚ) / 43⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (1 : ℚ) / 197, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (8 : ℚ) / 255, (21 : ℚ) / 502, (12 : ℚ) / 143], (21281 : ℚ) / 90, ⟨472, 18, (41 : ℚ) / 45⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089, (1849 : ℚ) / 8281], [(2 : ℚ) / 2673, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (8 : ℚ) / 255, (21 : ℚ) / 502, (12 : ℚ) / 143], (16237 : ℚ) / 69, ⟨470, 18, (44 : ℚ) / 69⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (8 : ℚ) / 245], (17356 : ℚ) / 71, ⟨488, 18, (64 : ℚ) / 71⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (8 : ℚ) / 245], (41179 : ℚ) / 164, ⟨502, 18, (15 : ℚ) / 82⟩⟩,
  ⟨4, 8, 525, (35490000 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237, (47 : ℚ) / 642], (24307 : ℚ) / 98, ⟨496, 18, (3 : ℚ) / 49⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 187, (5 : ℚ) / 124, (5 : ℚ) / 93], (40115 : ℚ) / 164, ⟨489, 18, (17 : ℚ) / 82⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 112, (1 : ℚ) / 28, (1 : ℚ) / 21], (7090 : ℚ) / 29, ⟨488, 18, (28 : ℚ) / 29⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (8 : ℚ) / 431, (5 : ℚ) / 202, (10 : ℚ) / 303, (29 : ℚ) / 659], (18763 : ℚ) / 77, ⟨487, 18, (27 : ℚ) / 77⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (7 : ℚ) / 528, (7 : ℚ) / 396, (7 : ℚ) / 297, (11 : ℚ) / 350, (22 : ℚ) / 525], (19151 : ℚ) / 79, ⟨484, 18, (66 : ℚ) / 79⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 36899, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (1 : ℚ) / 197, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (8 : ℚ) / 255, (21 : ℚ) / 502], (31903 : ℚ) / 132, ⟨483, 18, (25 : ℚ) / 66⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 36899, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225, (6561 : ℚ) / 47089], [(2 : ℚ) / 2673, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (8 : ℚ) / 255, (21 : ℚ) / 502], (97095 : ℚ) / 404, ⟨480, 18, (135 : ℚ) / 202⟩⟩,
  ⟨5, 7, 1875, (42250000 : ℚ) / 6203, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237], (23401 : ℚ) / 96, ⟨487, 18, (25 : ℚ) / 48⟩⟩,
  ⟨5, 7, 3125, (211250000 : ℚ) / 18609, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (5 : ℚ) / 316, (5 : ℚ) / 237], (33603 : ℚ) / 136, ⟨494, 18, (11 : ℚ) / 68⟩⟩,
  ⟨5, 7, 4375, (295750000 : ℚ) / 18609, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 187, (16 : ℚ) / 299], (9482 : ℚ) / 39, ⟨486, 18, (10 : ℚ) / 39⟩⟩,
  ⟨5, 7, 6125, (414050000 : ℚ) / 18609, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (11 : ℚ) / 369, (13 : ℚ) / 327], (27727 : ℚ) / 114, ⟨486, 18, (25 : ℚ) / 57⟩⟩,
  ⟨5, 7, 6561, (147841200 : ℚ) / 6203, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (9 : ℚ) / 464, (3 : ℚ) / 116, (1 : ℚ) / 29], (67067 : ℚ) / 278, ⟨482, 18, (69 : ℚ) / 139⟩⟩,
  ⟨5, 7, 8019, (180694800 : ℚ) / 6203, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (4 : ℚ) / 301, (7 : ℚ) / 395, (28 : ℚ) / 1185, (8 : ℚ) / 245], (13453 : ℚ) / 56, ⟨480, 18, (13 : ℚ) / 28⟩⟩,
  ⟨5, 7, 11979, (269926800 : ℚ) / 6203, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (1 : ℚ) / 197, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (8 : ℚ) / 245], (181107 : ℚ) / 752, ⟨481, 18, (251 : ℚ) / 376⟩⟩,
  ⟨5, 7, 14157, (319004400 : ℚ) / 6203, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (8 : ℚ) / 245], (5538 : ℚ) / 23, ⟨481, 18, (13 : ℚ) / 23⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 187], (14514 : ℚ) / 61, ⟨475, 18, (53 : ℚ) / 61⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (3 : ℚ) / 187], (17769 : ℚ) / 74, ⟨480, 18, (9 : ℚ) / 37⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769, (11 : ℚ) / 298], (22627 : ℚ) / 94, ⟨481, 18, (20 : ℚ) / 47⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (13 : ℚ) / 644, (7 : ℚ) / 260], (30971 : ℚ) / 130, ⟨476, 18, (31 : ℚ) / 65⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (4 : ℚ) / 301, (7 : ℚ) / 395, (28 : ℚ) / 1185], (100389 : ℚ) / 422, ⟨475, 18, (164 : ℚ) / 211⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (1 : ℚ) / 197, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907], (21855 : ℚ) / 92, ⟨475, 18, (5 : ℚ) / 46⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (81 : ℚ) / 1225], [(2 : ℚ) / 2673, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140], (34438 : ℚ) / 145, ⟨475, 18, (1 : ℚ) / 145⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769], (8653 : ℚ) / 38, ⟨455, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1595, (9 : ℚ) / 1538, (6 : ℚ) / 769, (8 : ℚ) / 769], (17457 : ℚ) / 74, ⟨471, 18, (30 : ℚ) / 37⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507, (8 : ℚ) / 305], (46283 : ℚ) / 202, ⟨458, 18, (25 : ℚ) / 101⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (7 : ℚ) / 484, (7 : ℚ) / 363], (19874 : ℚ) / 85, ⟨467, 18, (53 : ℚ) / 85⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (1 : ℚ) / 197, (3 : ℚ) / 313, (4 : ℚ) / 313, (16 : ℚ) / 939], (42031 : ℚ) / 180, ⟨467, 18, (1 : ℚ) / 90⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (7 : ℚ) / 1020, (7 : ℚ) / 765, (18 : ℚ) / 1475, (24 : ℚ) / 1475], (13017 : ℚ) / 56, ⟨464, 18, (25 : ℚ) / 28⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507], (20289 : ℚ) / 92, ⟨441, 18, (3 : ℚ) / 46⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 676, (1 : ℚ) / 169, (4 : ℚ) / 507], (31469 : ℚ) / 142, ⟨443, 18, (16 : ℚ) / 71⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (9 : ℚ) / 784, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (2 : ℚ) / 435, (8 : ℚ) / 1305, (11 : ℚ) / 621], (16373 : ℚ) / 73, ⟨448, 18, (42 : ℚ) / 73⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (1521 : ℚ) / 261121, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (1 : ℚ) / 197, (7 : ℚ) / 699, (9 : ℚ) / 674], (31473 : ℚ) / 140, ⟨449, 18, (43 : ℚ) / 70⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1012, (5 : ℚ) / 542, (10 : ℚ) / 813], (65749 : ℚ) / 292, ⟨450, 18, (49 : ℚ) / 146⟩⟩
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

def prevCells_13_B_baseLcm_i3_s1 : List CellRow := [
  ⟨3, 9, 27, (608400 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (6 : ℚ) / 211, (8 : ℚ) / 211], (34695 : ℚ) / 136, ⟨510, 18, (15 : ℚ) / 68⟩⟩,
  ⟨3, 9, 45, (1014000 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (6 : ℚ) / 211, (8 : ℚ) / 211], (2381705 : ℚ) / 9216, ⟨516, 20, (3977 : ℚ) / 4608⟩⟩,
  ⟨3, 9, 45, (1014000 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (8 : ℚ) / 213, (3 : ℚ) / 29], (23009 : ℚ) / 92, ⟨500, 18, (9 : ℚ) / 46⟩⟩,
  ⟨3, 9, 63, (1419600 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (11 : ℚ) / 182, (22 : ℚ) / 273], (53173 : ℚ) / 212, ⟨501, 18, (67 : ℚ) / 106⟩⟩,
  ⟨3, 9, 63, (1419600 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (121 : ℚ) / 1225, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187, (14 : ℚ) / 397, (15 : ℚ) / 319, (18 : ℚ) / 241], (27947 : ℚ) / 113, ⟨494, 18, (72 : ℚ) / 113⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (5 : ℚ) / 209, (20 : ℚ) / 627, (41 : ℚ) / 964, (18 : ℚ) / 241], (22537 : ℚ) / 91, ⟨495, 18, (29 : ℚ) / 91⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (7 : ℚ) / 418, (14 : ℚ) / 627, (17 : ℚ) / 571, (21 : ℚ) / 529, (18 : ℚ) / 241], (25049 : ℚ) / 102, ⟨491, 18, (8 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (10 : ℚ) / 831, (13 : ℚ) / 810, (11 : ℚ) / 514, (22 : ℚ) / 771, (74 : ℚ) / 1945, (18 : ℚ) / 241], (35063 : ℚ) / 144, ⟨486, 18, (71 : ℚ) / 72⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334, (6 : ℚ) / 211, (8 : ℚ) / 211, (18 : ℚ) / 241], (12391 : ℚ) / 51, ⟨485, 18, (47 : ℚ) / 51⟩⟩,
  ⟨3, 9, 81, (1825200 : ℚ) / 24389, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (6 : ℚ) / 211, (8 : ℚ) / 211, (18 : ℚ) / 241], (9356 : ℚ) / 39, ⟨479, 18, (31 : ℚ) / 39⟩⟩,
  ⟨4, 8, 135, (9126000 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (8 : ℚ) / 213], (21237 : ℚ) / 86, ⟨493, 18, (38 : ℚ) / 43⟩⟩,
  ⟨4, 8, 375, (25350000 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (8 : ℚ) / 213], (29162 : ℚ) / 115, ⟨507, 18, (19 : ℚ) / 115⟩⟩,
  ⟨4, 8, 525, (35490000 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (13 : ℚ) / 196], (37811 : ℚ) / 150, ⟨504, 18, (11 : ℚ) / 75⟩⟩,
  ⟨4, 8, 441, (29811600 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187, (14 : ℚ) / 397, (15 : ℚ) / 319], (51491 : ℚ) / 208, ⟨495, 18, (11 : ℚ) / 104⟩⟩,
  ⟨4, 8, 567, (38329200 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (5 : ℚ) / 209, (20 : ℚ) / 627, (41 : ℚ) / 964], (11651 : ℚ) / 47, ⟨495, 18, (37 : ℚ) / 47⟩⟩,
  ⟨4, 8, 729, (49280400 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (7 : ℚ) / 418, (14 : ℚ) / 627, (17 : ℚ) / 571, (21 : ℚ) / 529], (46025 : ℚ) / 186, ⟨494, 18, (83 : ℚ) / 93⟩⟩,
  ⟨4, 8, 891, (60231600 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (10 : ℚ) / 831, (13 : ℚ) / 810, (11 : ℚ) / 514, (22 : ℚ) / 771, (74 : ℚ) / 1945], (55253 : ℚ) / 224, ⟨493, 18, (37 : ℚ) / 112⟩⟩,
  ⟨4, 8, 1089, (73616400 : ℚ) / 36899, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334, (6 : ℚ) / 211, (8 : ℚ) / 211], (61117 : ℚ) / 247, ⟨494, 18, (216 : ℚ) / 247⟩⟩,
  ⟨4, 8, 1053, (71182800 : ℚ) / 36899, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (6 : ℚ) / 211, (8 : ℚ) / 211], (36135 : ℚ) / 148, ⟨488, 18, (23 : ℚ) / 74⟩⟩,
  ⟨5, 7, 1875, (42250000 : ℚ) / 6203, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479], (32131 : ℚ) / 130, ⟨494, 18, (21 : ℚ) / 65⟩⟩,
  ⟨5, 7, 3125, (211250000 : ℚ) / 18609, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479], (27553 : ℚ) / 110, ⟨500, 18, (53 : ℚ) / 55⟩⟩,
  ⟨5, 7, 4375, (295750000 : ℚ) / 18609, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187, (16 : ℚ) / 299], (41537 : ℚ) / 170, ⟨488, 18, (57 : ℚ) / 85⟩⟩,
  ⟨5, 7, 6125, (414050000 : ℚ) / 18609, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (11 : ℚ) / 369, (13 : ℚ) / 327], (16621 : ℚ) / 68, ⟨488, 18, (29 : ℚ) / 34⟩⟩,
  ⟨5, 7, 6561, (147841200 : ℚ) / 6203, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (10 : ℚ) / 553, (17 : ℚ) / 705, (8 : ℚ) / 213], (13591 : ℚ) / 56, ⟨485, 18, (11 : ℚ) / 28⟩⟩,
  ⟨5, 7, 8019, (180694800 : ℚ) / 6203, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (7 : ℚ) / 579, (28 : ℚ) / 1737, (19 : ℚ) / 884, (8 : ℚ) / 213], (37795 : ℚ) / 156, ⟨484, 18, (43 : ℚ) / 78⟩⟩,
  ⟨5, 7, 11979, (269926800 : ℚ) / 6203, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334, (8 : ℚ) / 213], (8065 : ℚ) / 33, ⟨488, 18, (26 : ℚ) / 33⟩⟩,
  ⟨5, 7, 14157, (319004400 : ℚ) / 6203, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (121 : ℚ) / 1225], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (8 : ℚ) / 213], (75149 : ℚ) / 310, ⟨484, 18, (129 : ℚ) / 155⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 1107, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187], (28697 : ℚ) / 120, ⟨478, 18, (17 : ℚ) / 60⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 1107, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187], (17617 : ℚ) / 73, ⟨482, 18, (48 : ℚ) / 73⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (4 : ℚ) / 125], (27199 : ℚ) / 112, ⟨485, 18, (39 : ℚ) / 56⟩⟩,
  ⟨6, 6, 77175, (57967000 : ℚ) / 123, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (10 : ℚ) / 553, (17 : ℚ) / 705], (14205 : ℚ) / 59, ⟨481, 18, (31 : ℚ) / 59⟩⟩,
  ⟨6, 6, 101871, (25505480 : ℚ) / 41, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (7 : ℚ) / 579, (28 : ℚ) / 1737, (19 : ℚ) / 884], (4576 : ℚ) / 19, ⟨481, 18, (13 : ℚ) / 19⟩⟩,
  ⟨6, 6, 131769, (98973160 : ℚ) / 123, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334], (9923 : ℚ) / 41, ⟨484, 18, (2 : ℚ) / 41⟩⟩,
  ⟨6, 6, 155727, (116968280 : ℚ) / 123, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757], (36007 : ℚ) / 150, ⟨480, 18, (7 : ℚ) / 75⟩⟩,
  ⟨7, 5, 214375, (1449175000 : ℚ) / 839, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827], (16711 : ℚ) / 73, ⟨457, 18, (61 : ℚ) / 73⟩⟩,
  ⟨7, 5, 756315, (5112689400 : ℚ) / 839, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827], (18969 : ℚ) / 80, ⟨474, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 5, 694575, (4695327000 : ℚ) / 839, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (8 : ℚ) / 305], (13813 : ℚ) / 60, ⟨460, 18, (13 : ℚ) / 30⟩⟩,
  ⟨7, 5, 2066715, (13970993400 : ℚ) / 839, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (7 : ℚ) / 484, (7 : ℚ) / 363], (8692 : ℚ) / 37, ⟨469, 18, (31 : ℚ) / 37⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615], (21685 : ℚ) / 92, ⟨471, 18, (19 : ℚ) / 46⟩⟩,
  ⟨7, 5, 2657205, (17962705800 : ℚ) / 839, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (7 : ℚ) / 1020, (7 : ℚ) / 765, (18 : ℚ) / 1475, (24 : ℚ) / 1475], (13017 : ℚ) / 56, ⟨464, 18, (25 : ℚ) / 28⟩⟩,
  ⟨8, 4, 5294205, (35788825800 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463], (88207 : ℚ) / 398, ⟨443, 18, (50 : ℚ) / 199⟩⟩,
  ⟨8, 4, 6251175, (42257943000 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463], (32515 : ℚ) / 146, ⟨445, 18, (30 : ℚ) / 73⟩⟩,
  ⟨8, 4, 22733865, (153680927400 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (11 : ℚ) / 621], (8565 : ℚ) / 38, ⟨450, 18, (15 : ℚ) / 19⟩⟩,
  ⟨8, 4, 33480783, (226330093080 : ℚ) / 629, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 461, (7 : ℚ) / 484], (62175 : ℚ) / 274, ⟨453, 18, (114 : ℚ) / 137⟩⟩,
  ⟨8, 4, 40920957, (276625669320 : ℚ) / 629, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1012, (5 : ℚ) / 542, (10 : ℚ) / 813], (65749 : ℚ) / 292, ⟨450, 18, (49 : ℚ) / 146⟩⟩
]

theorem prevCells_13_B_baseLcm_i3_s1_ok_p1 :
    (prevCells_13_B_baseLcm_i3_s1.take 22).all (checkCellRow 13 ((2381705 : ℚ) / 9216)) = true := by
  decide +kernel

theorem prevCells_13_B_baseLcm_i3_s1_ok_p2 :
    (prevCells_13_B_baseLcm_i3_s1.drop 22).all (checkCellRow 13 ((2381705 : ℚ) / 9216)) = true := by
  decide +kernel

theorem prevCells_13_B_baseLcm_i3_s1_ok :
    prevCells_13_B_baseLcm_i3_s1.all (checkCellRow 13 ((2381705 : ℚ) / 9216)) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_B_baseLcm_i3_s1 (checkCellRow 13 ((2381705 : ℚ) / 9216)) prevCells_13_B_baseLcm_i3_s1_ok_p1 prevCells_13_B_baseLcm_i3_s1_ok_p2

def lam_13_B_baseLcm_i3_s1 : List (ℕ × ℚ) := [(3, (135279765454273567855 : ℚ)), (4, (32360672538532681154 : ℚ)), (5, (10128536005800526183 : ℚ)), (6, (1861807777837274335 : ℚ)), (7, (583862919129769232 : ℚ)), (8, (91188519412037217 : ℚ))]

theorem lam_13_B_baseLcm_i3_s1_ok_p1_p1 :
    ((prevCells_13_B_baseLcm_i3_s1.take 22).take 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s1_ok_p1_p2 :
    ((prevCells_13_B_baseLcm_i3_s1.take 22).drop 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s1_ok_p1 :
    (prevCells_13_B_baseLcm_i3_s1.take 22).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_B_baseLcm_i3_s1.take 22) (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) lam_13_B_baseLcm_i3_s1_ok_p1_p1 lam_13_B_baseLcm_i3_s1_ok_p1_p2

theorem lam_13_B_baseLcm_i3_s1_ok_p2_p1 :
    ((prevCells_13_B_baseLcm_i3_s1.drop 22).take 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s1_ok_p2_p2 :
    ((prevCells_13_B_baseLcm_i3_s1.drop 22).drop 11).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true := by
  decide +kernel

theorem lam_13_B_baseLcm_i3_s1_ok_p2 :
    (prevCells_13_B_baseLcm_i3_s1.drop 22).all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true :=
  StagedCells.list_all_of_split 11 (prevCells_13_B_baseLcm_i3_s1.drop 22) (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) lam_13_B_baseLcm_i3_s1_ok_p2_p1 lam_13_B_baseLcm_i3_s1_ok_p2_p2

theorem lam_13_B_baseLcm_i3_s1_ok :
    prevCells_13_B_baseLcm_i3_s1.all (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) = true :=
  StagedCells.list_all_of_split 22 prevCells_13_B_baseLcm_i3_s1 (checkCellLambdaRow lam_13_B_baseLcm_i3_s1) lam_13_B_baseLcm_i3_s1_ok_p1 lam_13_B_baseLcm_i3_s1_ok_p2

def dmaxW_13_B_baseLcm_i3_s1 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 11, 23, 2, (1521 : ℚ) / 261121, (1 : ℚ), ⟨478, 18, (27 : ℚ) / 28⟩⟩
]

theorem dmaxW_13_B_baseLcm_i3_s1_ok :
    dmaxW_13_B_baseLcm_i3_s1.all (checkDmaxWitnessCellRow 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 B_target_13_B_baseLcm lam_13_B_baseLcm_i3_s1) = true := by
  decide +kernel

def B_prior_13_B_baseLcm_i3_s1 : ℚ := (2381705 : ℚ) / 9216

def pdW_13_B_baseLcm_i3_s1 : List PddWitness := [
  ⟨2, 7, 23, (3 : ℚ), ⟨516, 18, (1 : ℚ) / 350⟩, 259, 1, 56, 100⟩,
  ⟨2, 8, 23, (3 : ℚ), ⟨511, 18, (2 : ℚ) / 71⟩, 259, 1, 56, 100⟩,
  ⟨2, 9, 23, (3 : ℚ), ⟨505, 18, (13 : ℚ) / 14⟩, 259, 1, 56, 100⟩,
  ⟨2, 10, 23, (3 : ℚ), ⟨497, 18, (43 : ℚ) / 102⟩, 259, 1, 56, 100⟩,
  ⟨7, 3, 16, (113 : ℚ), ⟨503, 18, (27 : ℚ) / 58⟩, 259, 1, 56, 100⟩,
  ⟨7, 4, 16, (371 : ℚ), ⟨498, 18, (25 : ℚ) / 47⟩, 259, 1, 56, 100⟩,
  ⟨7, 5, 16, (798 : ℚ), ⟨493, 18, (34 : ℚ) / 39⟩, 259, 1, 56, 100⟩,
  ⟨7, 6, 16, (1357 : ℚ), ⟨489, 18, (16 : ℚ) / 63⟩, 259, 1, 56, 100⟩,
  ⟨9, 2, 9, (79 : ℚ), ⟨509, 18, (11 : ℚ) / 71⟩, 259, 1, 56, 100⟩,
  ⟨9, 3, 9, (611 : ℚ), ⟨503, 18, (7 : ℚ) / 60⟩, 259, 1, 56, 100⟩,
  ⟨9, 4, 9, (2106 : ℚ), ⟨498, 18, (31 : ℚ) / 68⟩, 259, 1, 56, 100⟩,
  ⟨10, 2, 6, (74 : ℚ), ⟨509, 18, (15 : ℚ) / 56⟩, 259, 1, 56, 100⟩,
  ⟨10, 3, 6, (557 : ℚ), ⟨503, 18, (8 : ℚ) / 65⟩, 259, 1, 56, 100⟩
]

theorem pdW_13_B_baseLcm_i3_s1_ok :
    pdW_13_B_baseLcm_i3_s1.all (checkPddWitnessRow 13 B_prior_13_B_baseLcm_i3_s1 StagedCellsLow.sharpM_13 lam_13_B_baseLcm_i3_s1 NQ_13_B_baseLcm_p_gt_14 facsBase_13) = true := by
  decide +kernel

def cells_13_B_baseLcm_i4 : List CellRow := [
  ⟨3, 9, 27, (6760 : ℚ) / 799, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (6 : ℚ) / 211, (8 : ℚ) / 211], (15133 : ℚ) / 61, ⟨496, 18, (10 : ℚ) / 61⟩⟩,
  ⟨3, 9, 45, (33800 : ℚ) / 2397, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (6 : ℚ) / 211, (8 : ℚ) / 211], (20615 : ℚ) / 82, ⟨502, 18, (33 : ℚ) / 41⟩⟩,
  ⟨3, 9, 45, (33800 : ℚ) / 2397, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (13 : ℚ) / 437, (64 : ℚ) / 575], (13426 : ℚ) / 55, ⟨488, 18, (12 : ℚ) / 55⟩⟩,
  ⟨3, 9, 63, (47320 : ℚ) / 2397, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (11 : ℚ) / 182, (22 : ℚ) / 273], (19503 : ℚ) / 80, ⟨487, 18, (23 : ℚ) / 40⟩⟩,
  ⟨3, 9, 63, (47320 : ℚ) / 2397, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (361 : ℚ) / 3969, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187, (14 : ℚ) / 397, (15 : ℚ) / 319, (18 : ℚ) / 241], (38927 : ℚ) / 162, ⟨480, 18, (47 : ℚ) / 81⟩⟩,
  ⟨3, 9, 81, (20280 : ℚ) / 799, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (5 : ℚ) / 209, (20 : ℚ) / 627, (41 : ℚ) / 964, (18 : ℚ) / 241], (20213 : ℚ) / 84, ⟨481, 18, (11 : ℚ) / 42⟩⟩,
  ⟨3, 9, 81, (20280 : ℚ) / 799, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (7 : ℚ) / 418, (14 : ℚ) / 627, (17 : ℚ) / 571, (21 : ℚ) / 529, (18 : ℚ) / 241], (4771 : ℚ) / 20, ⟨477, 18, (1 : ℚ) / 10⟩⟩,
  ⟨3, 9, 81, (20280 : ℚ) / 799, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (10 : ℚ) / 831, (13 : ℚ) / 810, (11 : ℚ) / 514, (22 : ℚ) / 771, (74 : ℚ) / 1945, (18 : ℚ) / 241], (16789 : ℚ) / 71, ⟨472, 18, (66 : ℚ) / 71⟩⟩,
  ⟨3, 9, 81, (20280 : ℚ) / 799, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334, (6 : ℚ) / 211, (8 : ℚ) / 211, (18 : ℚ) / 241], (17459 : ℚ) / 74, ⟨471, 18, (32 : ℚ) / 37⟩⟩,
  ⟨3, 9, 81, (20280 : ℚ) / 799, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196, (7225 : ℚ) / 35721], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (6 : ℚ) / 211, (8 : ℚ) / 211, (18 : ℚ) / 241], (19561 : ℚ) / 84, ⟨465, 18, (31 : ℚ) / 42⟩⟩,
  ⟨4, 8, 135, (608400 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (13 : ℚ) / 437], (61323 : ℚ) / 254, ⟨482, 18, (109 : ℚ) / 127⟩⟩,
  ⟨4, 8, 375, (1690000 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (13 : ℚ) / 437], (10667 : ℚ) / 43, ⟨496, 18, (6 : ℚ) / 43⟩⟩,
  ⟨4, 8, 525, (2366000 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479, (13 : ℚ) / 196], (21809 : ℚ) / 89, ⟨490, 18, (8 : ℚ) / 89⟩⟩,
  ⟨4, 8, 441, (1987440 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187, (14 : ℚ) / 397, (15 : ℚ) / 319], (19723 : ℚ) / 82, ⟨481, 18, (2 : ℚ) / 41⟩⟩,
  ⟨4, 8, 567, (2555280 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (5 : ℚ) / 209, (20 : ℚ) / 627, (41 : ℚ) / 964], (21437 : ℚ) / 89, ⟨481, 18, (65 : ℚ) / 89⟩⟩,
  ⟨4, 8, 729, (3285360 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (7 : ℚ) / 418, (14 : ℚ) / 627, (17 : ℚ) / 571, (21 : ℚ) / 529], (29331 : ℚ) / 122, ⟨480, 18, (51 : ℚ) / 61⟩⟩,
  ⟨4, 8, 891, (4015440 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (10 : ℚ) / 831, (13 : ℚ) / 810, (11 : ℚ) / 514, (22 : ℚ) / 771, (74 : ℚ) / 1945], (34987 : ℚ) / 146, ⟨479, 18, (20 : ℚ) / 73⟩⟩,
  ⟨4, 8, 1089, (4907760 : ℚ) / 7253, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334, (6 : ℚ) / 211, (8 : ℚ) / 211], (5289 : ℚ) / 22, ⟨480, 18, (9 : ℚ) / 11⟩⟩,
  ⟨4, 8, 1053, (4745520 : ℚ) / 7253, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969, (25 : ℚ) / 196], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (6 : ℚ) / 211, (8 : ℚ) / 211], (27981 : ℚ) / 118, ⟨474, 18, (15 : ℚ) / 59⟩⟩,
  ⟨5, 7, 1875, (42250000 : ℚ) / 18289, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479], (3602 : ℚ) / 15, ⟨480, 18, (4 : ℚ) / 15⟩⟩,
  ⟨5, 7, 3125, (211250000 : ℚ) / 54867, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (4 : ℚ) / 673, (6 : ℚ) / 757, (8 : ℚ) / 757, (27 : ℚ) / 1916, (9 : ℚ) / 479], (26293 : ℚ) / 108, ⟨486, 18, (49 : ℚ) / 54⟩⟩,
  ⟨5, 7, 4375, (295750000 : ℚ) / 54867, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187, (8 : ℚ) / 175], (29553 : ℚ) / 124, ⟨476, 18, (41 : ℚ) / 62⟩⟩,
  ⟨5, 7, 6125, (414050000 : ℚ) / 54867, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (5 : ℚ) / 189, (20 : ℚ) / 567], (24851 : ℚ) / 104, ⟨477, 18, (47 : ℚ) / 52⟩⟩,
  ⟨5, 7, 6561, (147841200 : ℚ) / 18289, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (7 : ℚ) / 400, (7 : ℚ) / 300, (7 : ℚ) / 225], (17087 : ℚ) / 72, ⟨474, 18, (23 : ℚ) / 36⟩⟩,
  ⟨5, 7, 8019, (180694800 : ℚ) / 18289, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (7 : ℚ) / 579, (28 : ℚ) / 1737, (19 : ℚ) / 884, (13 : ℚ) / 437], (13969 : ℚ) / 59, ⟨473, 18, (31 : ℚ) / 59⟩⟩,
  ⟨5, 7, 11979, (269926800 : ℚ) / 18289, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334, (13 : ℚ) / 437], (10033 : ℚ) / 42, ⟨477, 18, (16 : ℚ) / 21⟩⟩,
  ⟨5, 7, 14157, (319004400 : ℚ) / 18289, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369, (361 : ℚ) / 3969], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757, (13 : ℚ) / 437], (41695 : ℚ) / 176, ⟨473, 18, (71 : ℚ) / 88⟩⟩,
  ⟨6, 6, 21875, (147875000 : ℚ) / 2767, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187], (21220 : ℚ) / 91, ⟨466, 18, (34 : ℚ) / 91⟩⟩,
  ⟨6, 6, 30625, (207025000 : ℚ) / 2767, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (3 : ℚ) / 187], (52253 : ℚ) / 222, ⟨470, 18, (83 : ℚ) / 111⟩⟩,
  ⟨6, 6, 77175, (521703000 : ℚ) / 2767, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827, (4 : ℚ) / 125], (11134 : ℚ) / 47, ⟨473, 18, (37 : ℚ) / 47⟩⟩,
  ⟨6, 6, 77175, (521703000 : ℚ) / 2767, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (10 : ℚ) / 553, (17 : ℚ) / 705], (23246 : ℚ) / 99, ⟨469, 18, (61 : ℚ) / 99⟩⟩,
  ⟨6, 6, 101871, (688647960 : ℚ) / 2767, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (7 : ℚ) / 579, (28 : ℚ) / 1737, (19 : ℚ) / 884], (18791 : ℚ) / 80, ⟨469, 18, (31 : ℚ) / 40⟩⟩,
  ⟨6, 6, 131769, (890758440 : ℚ) / 2767, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (8 : ℚ) / 905, (6 : ℚ) / 509, (8 : ℚ) / 509, (7 : ℚ) / 334], (37299 : ℚ) / 158, ⟨472, 18, (11 : ℚ) / 79⟩⟩,
  ⟨6, 6, 155727, (1052714520 : ℚ) / 2767, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225, (5041 : ℚ) / 82369], [(2 : ℚ) / 2673, (2 : ℚ) / 319, (8 : ℚ) / 957, (32 : ℚ) / 2871, (45 : ℚ) / 3028, (15 : ℚ) / 757], (20366 : ℚ) / 87, ⟨468, 18, (16 : ℚ) / 87⟩⟩,
  ⟨7, 5, 214375, (7245875000 : ℚ) / 6977, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827], (95659 : ℚ) / 424, ⟨451, 18, (47 : ℚ) / 212⟩⟩,
  ⟨7, 5, 756315, (25563447000 : ℚ) / 6977, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 812, (5 : ℚ) / 609, (20 : ℚ) / 1827], (24082 : ℚ) / 103, ⟨467, 18, (63 : ℚ) / 103⟩⟩,
  ⟨7, 5, 694575, (23476635000 : ℚ) / 6977, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463, (8 : ℚ) / 305], (22691 : ℚ) / 100, ⟨453, 18, (41 : ℚ) / 50⟩⟩,
  ⟨7, 5, 2066715, (69854967000 : ℚ) / 6977, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (7 : ℚ) / 484, (7 : ℚ) / 363], (11349 : ℚ) / 49, ⟨463, 18, (11 : ℚ) / 49⟩⟩,
  ⟨7, 5, 2657205, (89813529000 : ℚ) / 6977, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 497, (11 : ℚ) / 820, (11 : ℚ) / 615], (1162 : ℚ) / 5, ⟨464, 18, (4 : ℚ) / 5⟩⟩,
  ⟨7, 5, 2657205, (89813529000 : ℚ) / 6977, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449, (4489 : ℚ) / 99225], [(2 : ℚ) / 2673, (7 : ℚ) / 1020, (7 : ℚ) / 765, (18 : ℚ) / 1475, (24 : ℚ) / 1475], (31163 : ℚ) / 136, ⟨458, 18, (19 : ℚ) / 68⟩⟩,
  ⟨8, 4, 5294205, (357888258000 : ℚ) / 7037, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463], (17009 : ℚ) / 77, ⟨441, 18, (61 : ℚ) / 77⟩⟩,
  ⟨8, 4, 6251175, (422579430000 : ℚ) / 7037, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3025 : ℚ) / 159201], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (3 : ℚ) / 463, (4 : ℚ) / 463], (9323 : ℚ) / 42, ⟨443, 18, (20 : ℚ) / 21⟩⟩,
  ⟨8, 4, 22733865, (1536809274000 : ℚ) / 7037, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (9 : ℚ) / 784, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 658, (11 : ℚ) / 621], (54369 : ℚ) / 242, ⟨449, 18, (40 : ℚ) / 121⟩⟩,
  ⟨8, 4, 33480783, (2263300930800 : ℚ) / 7037, [(81 : ℚ) / 108241, (289 : ℚ) / 74529, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (3 : ℚ) / 959, (5 : ℚ) / 461, (7 : ℚ) / 484], (16964 : ℚ) / 75, ⟨452, 18, (28 : ℚ) / 75⟩⟩,
  ⟨8, 4, 40920957, (2766256693200 : ℚ) / 7037, [(81 : ℚ) / 108241, (9 : ℚ) / 784, (3025 : ℚ) / 159201, (3721 : ℚ) / 127449], [(2 : ℚ) / 2673, (7 : ℚ) / 1012, (5 : ℚ) / 542, (10 : ℚ) / 813], (16384 : ℚ) / 73, ⟨448, 18, (64 : ℚ) / 73⟩⟩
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
  ⟨(1 : ℚ) / 2, (7 : ℚ) / 4, cells_13_B_baseLcm_i0⟩,
  ⟨(7 : ℚ) / 4, (2 : ℚ), cells_13_B_baseLcm_i1⟩,
  ⟨(2 : ℚ), (11 : ℚ) / 4, cells_13_B_baseLcm_i2⟩,
  ⟨(11 : ℚ) / 4, (9 : ℚ) / 2, cells_13_B_baseLcm_i3⟩,
  ⟨(9 : ℚ) / 2, (13 : ℚ) / 2, cells_13_B_baseLcm_i4⟩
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
(`D = 360360`, `B_scen = 253.7517`, `B_target = 254.1521`,
`52` primes in `[17..271]`). -/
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
    255 1 84 100 modulus_13_B_baseLcm_p_gt_14 primes_13_B_baseLcm_p_gt_14_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 13` W-sliced `PB → PD` endpoint for `B/baseLcm/B191`
(`D = 360360`, `B_scen = 253.7517`, `B_target = 254.1521`,
`43` primes in `[191..439]`). -/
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
    255 1 84 100 modulus_13_B_baseLcm_B191 primes_13_B_baseLcm_B191_primeCert_ok le_rfl B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 tables_13_B_baseLcm_cover tables_13_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_13_B_baseLcm

/-! ### `n = 14` (`k = 15`) Track `P` / `baseLcm` (`D = 360360`, `B_scen = 333.2061`, `B_target = 333.8968`, `9` intervals) -/

section Track_14_P_baseLcm

def B_scen_14_P_baseLcm : ℚ := (75971 : ℚ) / 228
def B_target_14_P_baseLcm : ℚ := (417371 : ℚ) / 1250
theorem B_scen_le_target_14_P_baseLcm : B_scen_14_P_baseLcm ≤ B_target_14_P_baseLcm := by decide +kernel

/-- `P/baseLcm` prime list `p_gt_15` (`65` primes, `[17..359]`). -/
def primes_14_P_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359
]
def NQ_14_P_baseLcm_p_gt_15 : ℕ := 29830556259882139965477393283295838195816839000683079167010058206612919581394959129396065061972164749967436808256930915316990906505492980909
def modulus_14_P_baseLcm_p_gt_15 : ℕ := 10749739253811127957959433443568488252244556102286154408623744575335031700351487471869166005732289289298265528223467624643630843068319450600367240

theorem primes_14_P_baseLcm_p_gt_15_prod_eq : (primes_14_P_baseLcm_p_gt_15.prod : ℕ) = NQ_14_P_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_P_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 1 10 100 modulus_14_P_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_p_gt_15 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_p_gt_15 334 1 10 100 modulus_14_P_baseLcm_p_gt_15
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
    checkPrimeCert 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 10 100 modulus_14_P_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_P_baseLcm_B211 :
    (B_target_14_P_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_P_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_P_baseLcm primes_14_P_baseLcm_B211 334 1 10 100 modulus_14_P_baseLcm_B211
    primes_14_P_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_P_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179, (13 : ℚ) / 170], (94329 : ℚ) / 320, ⟨589, 18, (89 : ℚ) / 160⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179, (13 : ℚ) / 170], (19393 : ℚ) / 65, ⟨596, 18, (46 : ℚ) / 65⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (37636 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179, (111 : ℚ) / 611], (18707 : ℚ) / 64, ⟨584, 18, (19 : ℚ) / 32⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (3844 : ℚ) / 18225, (37636 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877, (11 : ℚ) / 117, (42 : ℚ) / 335], (32879 : ℚ) / 114, ⟨576, 18, (47 : ℚ) / 57⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (3844 : ℚ) / 18225, (37636 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (16 : ℚ) / 263, (34 : ℚ) / 419, (136 : ℚ) / 1257], (16571 : ℚ) / 58, ⟨571, 18, (12 : ℚ) / 29⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225, (37636 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (13 : ℚ) / 343, (52 : ℚ) / 1029, (13 : ℚ) / 170, (2 : ℚ) / 19], (20383 : ℚ) / 72, ⟨566, 18, (7 : ℚ) / 36⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225, (37636 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (17 : ℚ) / 672, (11 : ℚ) / 326, (22 : ℚ) / 489, (13 : ℚ) / 170, (2 : ℚ) / 19], (13223 : ℚ) / 47, ⟨562, 18, (32 : ℚ) / 47⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225, (37636 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (6 : ℚ) / 337, (8 : ℚ) / 337, (12 : ℚ) / 379, (16 : ℚ) / 379, (13 : ℚ) / 170, (2 : ℚ) / 19], (13139 : ℚ) / 47, ⟨559, 18, (5 : ℚ) / 47⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179], (28103 : ℚ) / 97, ⟨579, 18, (43 : ℚ) / 97⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179], (21078 : ℚ) / 71, ⟨593, 18, (53 : ℚ) / 71⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877, (17 : ℚ) / 149], (56767 : ℚ) / 194, ⟨585, 18, (22 : ℚ) / 97⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (19 : ℚ) / 306, (13 : ℚ) / 157], (24438 : ℚ) / 85, ⟨575, 18, (1 : ℚ) / 85⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (13 : ℚ) / 343, (52 : ℚ) / 1029, (13 : ℚ) / 170], (19176 : ℚ) / 67, ⟨572, 18, (28 : ℚ) / 67⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (17 : ℚ) / 672, (11 : ℚ) / 326, (22 : ℚ) / 489, (13 : ℚ) / 170], (53477 : ℚ) / 188, ⟨568, 18, (85 : ℚ) / 94⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (6 : ℚ) / 337, (8 : ℚ) / 337, (12 : ℚ) / 379, (16 : ℚ) / 379, (13 : ℚ) / 170], (22298 : ℚ) / 79, ⟨564, 18, (40 : ℚ) / 79⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (5 : ℚ) / 391, (14 : ℚ) / 821, (50 : ℚ) / 2199, (200 : ℚ) / 6597, (800 : ℚ) / 19791, (13 : ℚ) / 170], (31365 : ℚ) / 112, ⟨560, 18, (5 : ℚ) / 56⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (80 : ℚ) / 2721, (55 : ℚ) / 1403, (13 : ℚ) / 170], (8915 : ℚ) / 32, ⟨557, 18, (3 : ℚ) / 16⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (10 : ℚ) / 341, (7 : ℚ) / 179, (13 : ℚ) / 170], (21897 : ℚ) / 79, ⟨554, 18, (28 : ℚ) / 79⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877], (20653 : ℚ) / 72, ⟨573, 18, (25 : ℚ) / 36⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877], (78995 : ℚ) / 272, ⟨580, 18, (115 : ℚ) / 136⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (13 : ℚ) / 190], (44039 : ℚ) / 154, ⟨571, 18, (72 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (13 : ℚ) / 343, (52 : ℚ) / 1029], (75485 : ℚ) / 264, ⟨571, 18, (113 : ℚ) / 132⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (17 : ℚ) / 672, (11 : ℚ) / 326, (22 : ℚ) / 489], (72475 : ℚ) / 254, ⟨570, 18, (85 : ℚ) / 127⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (6 : ℚ) / 337, (8 : ℚ) / 337, (12 : ℚ) / 379, (16 : ℚ) / 379], (39647 : ℚ) / 140, ⟨566, 18, (27 : ℚ) / 70⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (5 : ℚ) / 391, (14 : ℚ) / 821, (50 : ℚ) / 2199, (200 : ℚ) / 6597, (800 : ℚ) / 19791], (17983 : ℚ) / 64, ⟨561, 18, (31 : ℚ) / 32⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (80 : ℚ) / 2721, (55 : ℚ) / 1403], (39077 : ℚ) / 140, ⟨558, 18, (17 : ℚ) / 70⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (10 : ℚ) / 341, (7 : ℚ) / 179], (48803 : ℚ) / 175, ⟨557, 18, (131 : ℚ) / 175⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295], (18015 : ℚ) / 64, ⟨562, 18, (31 : ℚ) / 32⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295], (49741 : ℚ) / 176, ⟨565, 18, (21 : ℚ) / 88⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (10 : ℚ) / 197], (25591 : ℚ) / 90, ⟨568, 18, (31 : ℚ) / 45⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (13 : ℚ) / 457, (11 : ℚ) / 290], (59414 : ℚ) / 211, ⟨563, 18, (35 : ℚ) / 211⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (7 : ℚ) / 370, (14 : ℚ) / 555, (26 : ℚ) / 773], (13983 : ℚ) / 50, ⟨559, 18, (8 : ℚ) / 25⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (3 : ℚ) / 227, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (25813 : ℚ) / 93, ⟨555, 18, (11 : ℚ) / 93⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 429, (7 : ℚ) / 563, (13 : ℚ) / 784, (13 : ℚ) / 588, (27 : ℚ) / 877], (14331 : ℚ) / 52, ⟨551, 18, (5 : ℚ) / 26⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (27 : ℚ) / 877], (17363 : ℚ) / 63, ⟨551, 18, (13 : ℚ) / 63⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641], (23821 : ℚ) / 88, ⟨541, 18, (17 : ℚ) / 44⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641], (24705 : ℚ) / 88, ⟨561, 18, (21 : ℚ) / 44⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 281], (20029 : ℚ) / 73, ⟨548, 18, (54 : ℚ) / 73⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (3 : ℚ) / 149, (4 : ℚ) / 149], (27888 : ℚ) / 101, ⟨552, 18, (24 : ℚ) / 101⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (12 : ℚ) / 899, (16 : ℚ) / 899, (36 : ℚ) / 1517], (150769 : ℚ) / 550, ⟨548, 18, (69 : ℚ) / 275⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 429, (7 : ℚ) / 563, (13 : ℚ) / 784, (13 : ℚ) / 588], (33753 : ℚ) / 124, ⟨544, 18, (25 : ℚ) / 62⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140], (37459 : ℚ) / 138, ⟨542, 18, (61 : ℚ) / 69⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351], (8283 : ℚ) / 31, ⟨534, 18, (12 : ℚ) / 31⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351], (72993 : ℚ) / 272, ⟨536, 18, (97 : ℚ) / 136⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (20 : ℚ) / 741], (28385 : ℚ) / 106, ⟨535, 18, (30 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (10 : ℚ) / 669, (23 : ℚ) / 1154], (7607 : ℚ) / 28, ⟨543, 18, (5 : ℚ) / 14⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 813, (14 : ℚ) / 1067, (13 : ℚ) / 743], (89177 : ℚ) / 331, ⟨538, 18, (276 : ℚ) / 331⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (6 : ℚ) / 857, (8 : ℚ) / 857, (32 : ℚ) / 2571, (97 : ℚ) / 5845], (39671 : ℚ) / 148, ⟨536, 18, (7 : ℚ) / 74⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881], (29515 : ℚ) / 116, ⟨508, 18, (51 : ℚ) / 58⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881], (15854 : ℚ) / 61, ⟨519, 18, (49 : ℚ) / 61⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (9 : ℚ) / 467], (12475 : ℚ) / 48, ⟨519, 18, (19 : ℚ) / 24⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 751, (32 : ℚ) / 2253], (14818 : ℚ) / 57, ⟨519, 18, (53 : ℚ) / 57⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (7 : ℚ) / 967, (5 : ℚ) / 518, (10 : ℚ) / 777], (104711 : ℚ) / 400, ⟨523, 18, (111 : ℚ) / 200⟩⟩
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
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179, (5 : ℚ) / 87], (65291 : ℚ) / 220, ⟨593, 18, (61 : ℚ) / 110⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179, (5 : ℚ) / 87], (55265 : ℚ) / 184, ⟨600, 18, (65 : ℚ) / 92⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179, (3 : ℚ) / 20], (20261 : ℚ) / 69, ⟨587, 18, (19 : ℚ) / 69⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877, (16 : ℚ) / 199, (46 : ℚ) / 429], (31385 : ℚ) / 108, ⟨581, 18, (11 : ℚ) / 54⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (17 : ℚ) / 320, (17 : ℚ) / 240, (17 : ℚ) / 180], (34627 : ℚ) / 120, ⟨577, 18, (7 : ℚ) / 60⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (11 : ℚ) / 310, (15 : ℚ) / 317, (20 : ℚ) / 317, (16 : ℚ) / 173], (13741 : ℚ) / 48, ⟨572, 18, (13 : ℚ) / 24⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 281, (10 : ℚ) / 301, (7 : ℚ) / 158, (14 : ℚ) / 237, (16 : ℚ) / 173], (27869 : ℚ) / 98, ⟨568, 18, (37 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (6 : ℚ) / 337, (8 : ℚ) / 337, (12 : ℚ) / 379, (16 : ℚ) / 379, (5 : ℚ) / 87, (16 : ℚ) / 173], (81913 : ℚ) / 290, ⟨564, 18, (133 : ℚ) / 145⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179], (28103 : ℚ) / 97, ⟨579, 18, (43 : ℚ) / 97⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (10 : ℚ) / 341, (7 : ℚ) / 179], (21078 : ℚ) / 71, ⟨593, 18, (53 : ℚ) / 71⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877, (31 : ℚ) / 326], (118731 : ℚ) / 404, ⟨587, 18, (157 : ℚ) / 202⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (13 : ℚ) / 241, (10 : ℚ) / 139], (68895 : ℚ) / 238, ⟨578, 18, (113 : ℚ) / 119⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (11 : ℚ) / 310, (15 : ℚ) / 317, (20 : ℚ) / 317], (24809 : ℚ) / 86, ⟨576, 18, (41 : ℚ) / 43⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 281, (10 : ℚ) / 301, (7 : ℚ) / 158, (14 : ℚ) / 237], (3439 : ℚ) / 12, ⟨573, 18, (1 : ℚ) / 6⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (6 : ℚ) / 337, (8 : ℚ) / 337, (12 : ℚ) / 379, (16 : ℚ) / 379, (5 : ℚ) / 87], (55145 : ℚ) / 194, ⟨568, 18, (49 : ℚ) / 97⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (5 : ℚ) / 391, (14 : ℚ) / 821, (50 : ℚ) / 2199, (200 : ℚ) / 6597, (800 : ℚ) / 19791, (5 : ℚ) / 87], (32153 : ℚ) / 114, ⟨564, 18, (5 : ℚ) / 57⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (80 : ℚ) / 2721, (55 : ℚ) / 1403, (5 : ℚ) / 87], (24131 : ℚ) / 86, ⟨561, 18, (8 : ℚ) / 43⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (10 : ℚ) / 341, (7 : ℚ) / 179, (5 : ℚ) / 87], (4746 : ℚ) / 17, ⟨558, 18, (6 : ℚ) / 17⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877], (20653 : ℚ) / 72, ⟨573, 18, (25 : ℚ) / 36⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (27 : ℚ) / 877], (78995 : ℚ) / 272, ⟨580, 18, (115 : ℚ) / 136⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295, (13 : ℚ) / 190], (44039 : ℚ) / 154, ⟨571, 18, (72 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (13 : ℚ) / 343, (52 : ℚ) / 1029], (75485 : ℚ) / 264, ⟨571, 18, (113 : ℚ) / 132⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (17 : ℚ) / 672, (11 : ℚ) / 326, (22 : ℚ) / 489], (72475 : ℚ) / 254, ⟨570, 18, (85 : ℚ) / 127⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (6 : ℚ) / 337, (8 : ℚ) / 337, (12 : ℚ) / 379, (16 : ℚ) / 379], (39647 : ℚ) / 140, ⟨566, 18, (27 : ℚ) / 70⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (5 : ℚ) / 391, (14 : ℚ) / 821, (50 : ℚ) / 2199, (200 : ℚ) / 6597, (800 : ℚ) / 19791], (17983 : ℚ) / 64, ⟨561, 18, (31 : ℚ) / 32⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (2 : ℚ) / 215, (8 : ℚ) / 645, (15 : ℚ) / 907, (20 : ℚ) / 907, (80 : ℚ) / 2721, (55 : ℚ) / 1403], (39077 : ℚ) / 140, ⟨558, 18, (17 : ℚ) / 70⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (10 : ℚ) / 341, (7 : ℚ) / 179], (48803 : ℚ) / 175, ⟨557, 18, (131 : ℚ) / 175⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295], (18015 : ℚ) / 64, ⟨562, 18, (31 : ℚ) / 32⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (7 : ℚ) / 459, (6 : ℚ) / 295], (49741 : ℚ) / 176, ⟨565, 18, (21 : ℚ) / 88⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641, (10 : ℚ) / 197], (25591 : ℚ) / 90, ⟨568, 18, (31 : ℚ) / 45⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (13 : ℚ) / 457, (11 : ℚ) / 290], (59414 : ℚ) / 211, ⟨563, 18, (35 : ℚ) / 211⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (7 : ℚ) / 370, (14 : ℚ) / 555, (26 : ℚ) / 773], (13983 : ℚ) / 50, ⟨559, 18, (8 : ℚ) / 25⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (3 : ℚ) / 227, (4 : ℚ) / 227, (16 : ℚ) / 681, (25 : ℚ) / 798], (25813 : ℚ) / 93, ⟨555, 18, (11 : ℚ) / 93⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 429, (7 : ℚ) / 563, (13 : ℚ) / 784, (13 : ℚ) / 588, (27 : ℚ) / 877], (14331 : ℚ) / 52, ⟨551, 18, (5 : ℚ) / 26⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140, (27 : ℚ) / 877], (17363 : ℚ) / 63, ⟨551, 18, (13 : ℚ) / 63⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641], (23821 : ℚ) / 88, ⟨541, 18, (17 : ℚ) / 44⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 641], (24705 : ℚ) / 88, ⟨561, 18, (21 : ℚ) / 44⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351, (10 : ℚ) / 281], (20029 : ℚ) / 73, ⟨548, 18, (54 : ℚ) / 73⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (3 : ℚ) / 149, (4 : ℚ) / 149], (27888 : ℚ) / 101, ⟨552, 18, (24 : ℚ) / 101⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (12 : ℚ) / 899, (16 : ℚ) / 899, (36 : ℚ) / 1517], (150769 : ℚ) / 550, ⟨548, 18, (69 : ℚ) / 275⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 429, (7 : ℚ) / 563, (13 : ℚ) / 784, (13 : ℚ) / 588], (33753 : ℚ) / 124, ⟨544, 18, (25 : ℚ) / 62⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (2 : ℚ) / 295, (8 : ℚ) / 885, (27 : ℚ) / 2240, (9 : ℚ) / 560, (3 : ℚ) / 140], (37459 : ℚ) / 138, ⟨542, 18, (61 : ℚ) / 69⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351], (8283 : ℚ) / 31, ⟨534, 18, (12 : ℚ) / 31⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (4 : ℚ) / 351], (72993 : ℚ) / 272, ⟨536, 18, (97 : ℚ) / 136⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881, (20 : ℚ) / 741], (28385 : ℚ) / 106, ⟨535, 18, (30 : ℚ) / 53⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (10 : ℚ) / 669, (23 : ℚ) / 1154], (7607 : ℚ) / 28, ⟨543, 18, (5 : ℚ) / 14⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 813, (14 : ℚ) / 1067, (13 : ℚ) / 743], (89177 : ℚ) / 331, ⟨538, 18, (276 : ℚ) / 331⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025, (5476 : ℚ) / 119025], [(1 : ℚ) / 1590, (6 : ℚ) / 857, (8 : ℚ) / 857, (32 : ℚ) / 2571, (97 : ℚ) / 5845], (39671 : ℚ) / 148, ⟨536, 18, (7 : ℚ) / 74⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881], (29515 : ℚ) / 116, ⟨508, 18, (51 : ℚ) / 58⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225], [(1 : ℚ) / 1590, (4 : ℚ) / 895, (16 : ℚ) / 2685, (7 : ℚ) / 881], (15854 : ℚ) / 61, ⟨519, 18, (49 : ℚ) / 61⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (9 : ℚ) / 467], (12475 : ℚ) / 48, ⟨519, 18, (19 : ℚ) / 24⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (8 : ℚ) / 751, (32 : ℚ) / 2253], (14818 : ℚ) / 57, ⟨519, 18, (53 : ℚ) / 57⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (14884 : ℚ) / 783225, (1156 : ℚ) / 38025], [(1 : ℚ) / 1590, (7 : ℚ) / 967, (5 : ℚ) / 518, (10 : ℚ) / 777], (104711 : ℚ) / 400, ⟨523, 18, (111 : ℚ) / 200⟩⟩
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

def cells_14_P_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (9 : ℚ) / 205, (12 : ℚ) / 205], (53215 : ℚ) / 178, ⟨597, 18, (82 : ℚ) / 89⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (9 : ℚ) / 205, (12 : ℚ) / 205], (33279 : ℚ) / 110, ⟨605, 18, (4 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (13 : ℚ) / 289, (3 : ℚ) / 20], (20113 : ℚ) / 68, ⟨591, 18, (19 : ℚ) / 34⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (31 : ℚ) / 371, (41 : ℚ) / 368], (5577 : ℚ) / 19, ⟨587, 18, (1 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (11 : ℚ) / 476, (17 : ℚ) / 320, (17 : ℚ) / 240, (17 : ℚ) / 180], (19428 : ℚ) / 67, ⟨579, 18, (63 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (17 : ℚ) / 469, (29 : ℚ) / 600, (29 : ℚ) / 450, (16 : ℚ) / 173], (10955 : ℚ) / 38, ⟨576, 18, (11 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (14 : ℚ) / 555, (26 : ℚ) / 773, (37 : ℚ) / 825, (83 : ℚ) / 1388, (16 : ℚ) / 173], (29741 : ℚ) / 104, ⟨571, 18, (49 : ℚ) / 52⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355, (9 : ℚ) / 205, (12 : ℚ) / 205, (16 : ℚ) / 173], (31803 : ℚ) / 112, ⟨567, 18, (51 : ℚ) / 56⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (13 : ℚ) / 289], (40569 : ℚ) / 139, ⟨583, 18, (101 : ℚ) / 139⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (13 : ℚ) / 289], (20034 : ℚ) / 67, ⟨598, 18, (2 : ℚ) / 67⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451, (21 : ℚ) / 205], (13951 : ℚ) / 47, ⟨593, 18, (31 : ℚ) / 47⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (11 : ℚ) / 476, (13 : ℚ) / 241, (10 : ℚ) / 139], (15417 : ℚ) / 53, ⟨581, 18, (41 : ℚ) / 53⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (17 : ℚ) / 469, (29 : ℚ) / 600, (29 : ℚ) / 450], (59261 : ℚ) / 204, ⟨580, 18, (101 : ℚ) / 102⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (14 : ℚ) / 555, (26 : ℚ) / 773, (37 : ℚ) / 825, (83 : ℚ) / 1388], (37463 : ℚ) / 130, ⟨576, 18, (23 : ℚ) / 65⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355, (9 : ℚ) / 205, (12 : ℚ) / 205], (178879 : ℚ) / 626, ⟨571, 18, (156 : ℚ) / 313⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (4 : ℚ) / 331, (16 : ℚ) / 993, (11 : ℚ) / 512, (11 : ℚ) / 384, (9 : ℚ) / 205, (12 : ℚ) / 205], (33385 : ℚ) / 118, ⟨565, 18, (50 : ℚ) / 59⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1264, (11 : ℚ) / 948, (11 : ℚ) / 711, (19 : ℚ) / 921, (76 : ℚ) / 2763, (9 : ℚ) / 205, (12 : ℚ) / 205], (66553 : ℚ) / 236, ⟨564, 18, (1 : ℚ) / 118⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (16 : ℚ) / 1053, (14 : ℚ) / 691, (56 : ℚ) / 2073, (9 : ℚ) / 205, (12 : ℚ) / 205], (11231 : ℚ) / 40, ⟨561, 18, (11 : ℚ) / 20⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451], (15967 : ℚ) / 55, ⟨580, 18, (34 : ℚ) / 55⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (8 : ℚ) / 401, (12 : ℚ) / 451], (25568 : ℚ) / 87, ⟨587, 18, (67 : ℚ) / 87⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (11 : ℚ) / 476, (13 : ℚ) / 190], (8334 : ℚ) / 29, ⟨574, 18, (22 : ℚ) / 29⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (35 : ℚ) / 892, (35 : ℚ) / 669], (15547 : ℚ) / 54, ⟨575, 18, (22 : ℚ) / 27⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 349, (12 : ℚ) / 349, (16 : ℚ) / 349], (98972 : ℚ) / 345, ⟨573, 18, (259 : ℚ) / 345⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355, (13 : ℚ) / 289], (15371 : ℚ) / 54, ⟨569, 18, (8 : ℚ) / 27⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (4 : ℚ) / 331, (16 : ℚ) / 993, (11 : ℚ) / 512, (11 : ℚ) / 384, (13 : ℚ) / 289], (42837 : ℚ) / 152, ⟨563, 18, (49 : ℚ) / 76⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1264, (11 : ℚ) / 948, (11 : ℚ) / 711, (19 : ℚ) / 921, (76 : ℚ) / 2763, (13 : ℚ) / 289], (15427 : ℚ) / 55, ⟨560, 18, (54 : ℚ) / 55⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (16 : ℚ) / 1053, (14 : ℚ) / 691, (56 : ℚ) / 2073, (13 : ℚ) / 289], (14302 : ℚ) / 51, ⟨560, 18, (44 : ℚ) / 51⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (11 : ℚ) / 476], (29987 : ℚ) / 106, ⟨565, 18, (42 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (11 : ℚ) / 476], (64191 : ℚ) / 226, ⟨568, 18, (7 : ℚ) / 113⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (19 : ℚ) / 408], (22993 : ℚ) / 80, ⟨574, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 344, (3 : ℚ) / 86], (13950 : ℚ) / 49, ⟨569, 18, (19 : ℚ) / 49⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355], (177619 : ℚ) / 628, ⟨565, 18, (209 : ℚ) / 314⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (4 : ℚ) / 331, (16 : ℚ) / 993, (11 : ℚ) / 512, (11 : ℚ) / 384], (8682 : ℚ) / 31, ⟨560, 18, (4 : ℚ) / 31⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1264, (11 : ℚ) / 948, (11 : ℚ) / 711, (19 : ℚ) / 921, (76 : ℚ) / 2763], (7793 : ℚ) / 28, ⟨556, 18, (9 : ℚ) / 14⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 156, (1 : ℚ) / 117, (4 : ℚ) / 351, (16 : ℚ) / 1053, (14 : ℚ) / 691, (56 : ℚ) / 2073], (28405 : ℚ) / 102, ⟨556, 18, (49 : ℚ) / 51⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (39881 : ℚ) / 146, ⟨546, 18, (23 : ℚ) / 73⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (18125 : ℚ) / 64, ⟨566, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (18 : ℚ) / 479], (19039 : ℚ) / 69, ⟨551, 18, (59 : ℚ) / 69⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (5 : ℚ) / 242, (10 : ℚ) / 363], (14692 : ℚ) / 53, ⟨554, 18, (22 : ℚ) / 53⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (12 : ℚ) / 899, (16 : ℚ) / 899, (36 : ℚ) / 1517], (150769 : ℚ) / 550, ⟨548, 18, (69 : ℚ) / 275⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 771, (5 : ℚ) / 413, (14 : ℚ) / 867, (11 : ℚ) / 476], (98627 : ℚ) / 362, ⟨544, 18, (163 : ℚ) / 181⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (24964 : ℚ) / 378225], [(1 : ℚ) / 1590, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453, (11 : ℚ) / 476], (22305 : ℚ) / 82, ⟨544, 18, (1 : ℚ) / 41⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (18301 : ℚ) / 68, ⟨538, 18, (9 : ℚ) / 34⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (11893 : ℚ) / 44, ⟨540, 18, (13 : ℚ) / 22⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (6 : ℚ) / 239], (28053 : ℚ) / 104, ⟨539, 18, (25 : ℚ) / 52⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (13 : ℚ) / 955, (52 : ℚ) / 2865], (24023 : ℚ) / 88, ⟨545, 18, (43 : ℚ) / 44⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 771, (5 : ℚ) / 413, (14 : ℚ) / 867], (54221 : ℚ) / 200, ⟨542, 18, (21 : ℚ) / 100⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453], (5941 : ℚ) / 22, ⟨540, 18, (1 : ℚ) / 11⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (20983 : ℚ) / 82, ⟨511, 18, (32 : ℚ) / 41⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (18556 : ℚ) / 71, ⟨522, 18, (50 : ℚ) / 71⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (11236 : ℚ) / 1010025, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (3 : ℚ) / 667, (4 : ℚ) / 667, (7 : ℚ) / 405], (51089 : ℚ) / 196, ⟨521, 18, (31 : ℚ) / 98⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1123, (9 : ℚ) / 689], (24547 : ℚ) / 94, ⟨522, 18, (13 : ℚ) / 47⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (11236 : ℚ) / 1010025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 148, (1 : ℚ) / 111, (4 : ℚ) / 333], (38431 : ℚ) / 146, ⟨526, 18, (33 : ℚ) / 73⟩⟩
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
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (9 : ℚ) / 205, (12 : ℚ) / 205], (29319 : ℚ) / 98, ⟨598, 18, (17 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (9 : ℚ) / 205, (12 : ℚ) / 205], (77201 : ℚ) / 255, ⟨605, 18, (127 : ℚ) / 255⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (13 : ℚ) / 289, (3 : ℚ) / 20], (37295 : ℚ) / 126, ⟨591, 18, (62 : ℚ) / 63⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (31 : ℚ) / 371, (41 : ℚ) / 368], (52873 : ℚ) / 180, ⟨587, 18, (43 : ℚ) / 90⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (7 : ℚ) / 129, (28 : ℚ) / 387, (41 : ℚ) / 425], (39015 : ℚ) / 134, ⟨582, 18, (21 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (17 : ℚ) / 469, (29 : ℚ) / 600, (29 : ℚ) / 450, (16 : ℚ) / 173], (10955 : ℚ) / 38, ⟨576, 18, (11 : ℚ) / 19⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (14 : ℚ) / 555, (26 : ℚ) / 773, (37 : ℚ) / 825, (83 : ℚ) / 1388, (16 : ℚ) / 173], (29741 : ℚ) / 104, ⟨571, 18, (49 : ℚ) / 52⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355, (9 : ℚ) / 205, (12 : ℚ) / 205, (16 : ℚ) / 173], (31803 : ℚ) / 112, ⟨567, 18, (51 : ℚ) / 56⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (13 : ℚ) / 289], (26871 : ℚ) / 92, ⟨584, 18, (7 : ℚ) / 46⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (13 : ℚ) / 289], (53861 : ℚ) / 180, ⟨598, 18, (41 : ℚ) / 90⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (21 : ℚ) / 205], (13961 : ℚ) / 47, ⟨594, 18, (4 : ℚ) / 47⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (15 : ℚ) / 268, (5 : ℚ) / 67], (73585 : ℚ) / 252, ⟨584, 18, (1 : ℚ) / 126⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (17 : ℚ) / 469, (29 : ℚ) / 600, (29 : ℚ) / 450], (59261 : ℚ) / 204, ⟨580, 18, (101 : ℚ) / 102⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (14 : ℚ) / 555, (26 : ℚ) / 773, (37 : ℚ) / 825, (83 : ℚ) / 1388], (37463 : ℚ) / 130, ⟨576, 18, (23 : ℚ) / 65⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355, (9 : ℚ) / 205, (12 : ℚ) / 205], (178879 : ℚ) / 626, ⟨571, 18, (156 : ℚ) / 313⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (1 : ℚ) / 82, (2 : ℚ) / 123, (8 : ℚ) / 369, (17 : ℚ) / 588, (9 : ℚ) / 205, (12 : ℚ) / 205], (7092 : ℚ) / 25, ⟨567, 18, (9 : ℚ) / 25⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569, (11 : ℚ) / 391, (9 : ℚ) / 205, (12 : ℚ) / 205], (187641 : ℚ) / 665, ⟨564, 18, (222 : ℚ) / 665⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (11 : ℚ) / 391, (9 : ℚ) / 205, (12 : ℚ) / 205], (4217 : ℚ) / 15, ⟨562, 18, (4 : ℚ) / 15⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391], (52875 : ℚ) / 182, ⟨581, 18, (4 : ℚ) / 91⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391], (51173 : ℚ) / 174, ⟨588, 18, (17 : ℚ) / 87⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (25 : ℚ) / 342], (8945 : ℚ) / 31, ⟨577, 18, (3 : ℚ) / 31⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (35 : ℚ) / 892, (35 : ℚ) / 669], (15547 : ℚ) / 54, ⟨575, 18, (22 : ℚ) / 27⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 349, (12 : ℚ) / 349, (16 : ℚ) / 349], (98972 : ℚ) / 345, ⟨573, 18, (259 : ℚ) / 345⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355, (13 : ℚ) / 289], (15371 : ℚ) / 54, ⟨569, 18, (8 : ℚ) / 27⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (1 : ℚ) / 82, (2 : ℚ) / 123, (8 : ℚ) / 369, (17 : ℚ) / 588, (13 : ℚ) / 289], (50299 : ℚ) / 178, ⟨565, 18, (14 : ℚ) / 89⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569, (11 : ℚ) / 391, (13 : ℚ) / 289], (35643 : ℚ) / 127, ⟨561, 18, (39 : ℚ) / 127⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (11 : ℚ) / 391, (13 : ℚ) / 289], (5335 : ℚ) / 19, ⟨561, 18, (11 : ℚ) / 19⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381], (15080 : ℚ) / 53, ⟨569, 18, (3 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381], (26281 : ℚ) / 92, ⟨571, 18, (15 : ℚ) / 46⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (19 : ℚ) / 408], (22993 : ℚ) / 80, ⟨574, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 344, (3 : ℚ) / 86], (13950 : ℚ) / 49, ⟨569, 18, (19 : ℚ) / 49⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355], (177619 : ℚ) / 628, ⟨565, 18, (209 : ℚ) / 314⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (1 : ℚ) / 82, (2 : ℚ) / 123, (8 : ℚ) / 369, (17 : ℚ) / 588], (18815 : ℚ) / 67, ⟨561, 18, (43 : ℚ) / 67⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569, (11 : ℚ) / 391], (35089 : ℚ) / 126, ⟨556, 18, (61 : ℚ) / 63⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (11 : ℚ) / 391], (8644 : ℚ) / 31, ⟨557, 18, (21 : ℚ) / 31⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (39881 : ℚ) / 146, ⟨546, 18, (23 : ℚ) / 73⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (18125 : ℚ) / 64, ⟨566, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (5 : ℚ) / 152], (17719 : ℚ) / 64, ⟨553, 18, (23 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (5 : ℚ) / 268, (5 : ℚ) / 201], (3065 : ℚ) / 11, ⟨557, 18, (3 : ℚ) / 11⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (4 : ℚ) / 323, (9 : ℚ) / 545, (12 : ℚ) / 545], (10515 : ℚ) / 38, ⟨553, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569], (6587 : ℚ) / 24, ⟨548, 18, (11 : ℚ) / 12⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553], (11784 : ℚ) / 43, ⟨548, 18, (4 : ℚ) / 43⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (18301 : ℚ) / 68, ⟨538, 18, (9 : ℚ) / 34⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (11893 : ℚ) / 44, ⟨540, 18, (13 : ℚ) / 22⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (6 : ℚ) / 239], (28053 : ℚ) / 104, ⟨539, 18, (25 : ℚ) / 52⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (6 : ℚ) / 431, (8 : ℚ) / 431], (22716 : ℚ) / 83, ⟨547, 18, (31 : ℚ) / 83⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 771, (5 : ℚ) / 413, (14 : ℚ) / 867], (54221 : ℚ) / 200, ⟨542, 18, (21 : ℚ) / 100⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453], (5941 : ℚ) / 22, ⟨540, 18, (1 : ℚ) / 11⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (20983 : ℚ) / 82, ⟨511, 18, (32 : ℚ) / 41⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (18556 : ℚ) / 71, ⟨522, 18, (50 : ℚ) / 71⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (13 : ℚ) / 722], (22479 : ℚ) / 86, ⟨522, 18, (33 : ℚ) / 43⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1123, (9 : ℚ) / 689], (24547 : ℚ) / 94, ⟨522, 18, (13 : ℚ) / 47⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 148, (1 : ℚ) / 111, (4 : ℚ) / 333], (38431 : ℚ) / 146, ⟨526, 18, (33 : ℚ) / 73⟩⟩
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

def cells_14_P_baseLcm_i4 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225, (19 : ℚ) / 278], (34793 : ℚ) / 116, ⟨599, 18, (51 : ℚ) / 58⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225, (19 : ℚ) / 278], (19425 : ℚ) / 64, ⟨607, 18, (1 : ℚ) / 32⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225, (23 : ℚ) / 143], (18149 : ℚ) / 61, ⟨595, 18, (3 : ℚ) / 61⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (31 : ℚ) / 371, (41 : ℚ) / 368], (52873 : ℚ) / 180, ⟨587, 18, (43 : ℚ) / 90⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (7 : ℚ) / 129, (28 : ℚ) / 387, (41 : ℚ) / 425], (39015 : ℚ) / 134, ⟨582, 18, (21 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (13 : ℚ) / 376, (13 : ℚ) / 282, (19 : ℚ) / 278, (16 : ℚ) / 173], (14427 : ℚ) / 50, ⟨577, 18, (2 : ℚ) / 25⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316, (19 : ℚ) / 278, (16 : ℚ) / 173], (19219 : ℚ) / 67, ⟨573, 18, (47 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853, (19 : ℚ) / 278, (16 : ℚ) / 173], (8269 : ℚ) / 29, ⟨570, 18, (8 : ℚ) / 29⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225], (21175 : ℚ) / 72, ⟨588, 18, (7 : ℚ) / 36⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225], (52116 : ℚ) / 173, ⟨602, 18, (86 : ℚ) / 173⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (21 : ℚ) / 205], (13961 : ℚ) / 47, ⟨594, 18, (4 : ℚ) / 47⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (15 : ℚ) / 268, (5 : ℚ) / 67], (73585 : ℚ) / 252, ⟨584, 18, (1 : ℚ) / 126⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (13 : ℚ) / 376, (13 : ℚ) / 282, (19 : ℚ) / 278], (17154 : ℚ) / 59, ⟨581, 18, (29 : ℚ) / 59⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316, (19 : ℚ) / 278], (15320 : ℚ) / 53, ⟨578, 18, (6 : ℚ) / 53⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853, (19 : ℚ) / 278], (12625 : ℚ) / 44, ⟨573, 18, (19 : ℚ) / 22⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 767, (11 : ℚ) / 703, (14 : ℚ) / 671, (18 : ℚ) / 647, (24 : ℚ) / 647, (19 : ℚ) / 278], (36461 : ℚ) / 128, ⟨569, 18, (45 : ℚ) / 64⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (13 : ℚ) / 644, (13 : ℚ) / 483, (22 : ℚ) / 613, (19 : ℚ) / 278], (28309 : ℚ) / 100, ⟨566, 18, (9 : ℚ) / 50⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (2 : ℚ) / 75, (8 : ℚ) / 225, (19 : ℚ) / 278], (131929 : ℚ) / 468, ⟨563, 18, (187 : ℚ) / 234⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391], (52875 : ℚ) / 182, ⟨581, 18, (4 : ℚ) / 91⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391], (51173 : ℚ) / 174, ⟨588, 18, (17 : ℚ) / 87⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (14 : ℚ) / 225], (20567 : ℚ) / 71, ⟨579, 18, (25 : ℚ) / 71⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (13 : ℚ) / 376, (13 : ℚ) / 282], (71261 : ℚ) / 246, ⟨579, 18, (44 : ℚ) / 123⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316], (17060 : ℚ) / 59, ⟨578, 18, (18 : ℚ) / 59⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853], (13493 : ℚ) / 47, ⟨574, 18, (8 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 767, (11 : ℚ) / 703, (14 : ℚ) / 671, (18 : ℚ) / 647, (24 : ℚ) / 647], (56431 : ℚ) / 198, ⟨570, 18, (1 : ℚ) / 99⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (13 : ℚ) / 644, (13 : ℚ) / 483, (22 : ℚ) / 613], (48647 : ℚ) / 172, ⟨565, 18, (57 : ℚ) / 86⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (2 : ℚ) / 75, (8 : ℚ) / 225], (37331 : ℚ) / 132, ⟨565, 18, (41 : ℚ) / 66⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381], (15080 : ℚ) / 53, ⟨569, 18, (3 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381], (26281 : ℚ) / 92, ⟨571, 18, (15 : ℚ) / 46⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (19 : ℚ) / 408], (22993 : ℚ) / 80, ⟨574, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 344, (3 : ℚ) / 86], (13950 : ℚ) / 49, ⟨569, 18, (19 : ℚ) / 49⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355], (177619 : ℚ) / 628, ⟨565, 18, (209 : ℚ) / 314⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (1 : ℚ) / 82, (2 : ℚ) / 123, (8 : ℚ) / 369, (17 : ℚ) / 588], (18815 : ℚ) / 67, ⟨561, 18, (43 : ℚ) / 67⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569, (11 : ℚ) / 391], (35089 : ℚ) / 126, ⟨556, 18, (61 : ℚ) / 63⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (11 : ℚ) / 391], (8644 : ℚ) / 31, ⟨557, 18, (21 : ℚ) / 31⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (39881 : ℚ) / 146, ⟨546, 18, (23 : ℚ) / 73⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (18125 : ℚ) / 64, ⟨566, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (5 : ℚ) / 152], (17719 : ℚ) / 64, ⟨553, 18, (23 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (5 : ℚ) / 268, (5 : ℚ) / 201], (3065 : ℚ) / 11, ⟨557, 18, (3 : ℚ) / 11⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (4 : ℚ) / 323, (9 : ℚ) / 545, (12 : ℚ) / 545], (10515 : ℚ) / 38, ⟨553, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569], (6587 : ℚ) / 24, ⟨548, 18, (11 : ℚ) / 12⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553], (11784 : ℚ) / 43, ⟨548, 18, (4 : ℚ) / 43⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (18301 : ℚ) / 68, ⟨538, 18, (9 : ℚ) / 34⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (11893 : ℚ) / 44, ⟨540, 18, (13 : ℚ) / 22⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (6 : ℚ) / 239], (28053 : ℚ) / 104, ⟨539, 18, (25 : ℚ) / 52⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (6 : ℚ) / 431, (8 : ℚ) / 431], (22716 : ℚ) / 83, ⟨547, 18, (31 : ℚ) / 83⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 771, (5 : ℚ) / 413, (14 : ℚ) / 867], (54221 : ℚ) / 200, ⟨542, 18, (21 : ℚ) / 100⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453], (5941 : ℚ) / 22, ⟨540, 18, (1 : ℚ) / 11⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (20983 : ℚ) / 82, ⟨511, 18, (32 : ℚ) / 41⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (18556 : ℚ) / 71, ⟨522, 18, (50 : ℚ) / 71⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (13 : ℚ) / 722], (22479 : ℚ) / 86, ⟨522, 18, (33 : ℚ) / 43⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1123, (9 : ℚ) / 689], (24547 : ℚ) / 94, ⟨522, 18, (13 : ℚ) / 47⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 148, (1 : ℚ) / 111, (4 : ℚ) / 333], (38431 : ℚ) / 146, ⟨526, 18, (33 : ℚ) / 73⟩⟩
]

theorem cells_14_P_baseLcm_i4_ok_p1 :
    (cells_14_P_baseLcm_i4.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i4_ok_p2 :
    (cells_14_P_baseLcm_i4.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i4_ok :
    cells_14_P_baseLcm_i4.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i4 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i4_ok_p1 cells_14_P_baseLcm_i4_ok_p2

def cells_14_P_baseLcm_i5 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225, (19 : ℚ) / 278], (34793 : ℚ) / 116, ⟨599, 18, (51 : ℚ) / 58⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225, (19 : ℚ) / 278], (19425 : ℚ) / 64, ⟨607, 18, (1 : ℚ) / 32⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225, (23 : ℚ) / 143], (18149 : ℚ) / 61, ⟨595, 18, (3 : ℚ) / 61⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (31 : ℚ) / 371, (41 : ℚ) / 368], (52873 : ℚ) / 180, ⟨587, 18, (43 : ℚ) / 90⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (7 : ℚ) / 129, (28 : ℚ) / 387, (41 : ℚ) / 425], (39015 : ℚ) / 134, ⟨582, 18, (21 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (13 : ℚ) / 376, (13 : ℚ) / 282, (19 : ℚ) / 278, (16 : ℚ) / 173], (14427 : ℚ) / 50, ⟨577, 18, (2 : ℚ) / 25⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316, (19 : ℚ) / 278, (16 : ℚ) / 173], (19219 : ℚ) / 67, ⟨573, 18, (47 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853, (19 : ℚ) / 278, (16 : ℚ) / 173], (8269 : ℚ) / 29, ⟨570, 18, (8 : ℚ) / 29⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225], (21175 : ℚ) / 72, ⟨588, 18, (7 : ℚ) / 36⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (2 : ℚ) / 75, (8 : ℚ) / 225], (52116 : ℚ) / 173, ⟨602, 18, (86 : ℚ) / 173⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391, (21 : ℚ) / 205], (13961 : ℚ) / 47, ⟨594, 18, (4 : ℚ) / 47⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (15 : ℚ) / 268, (5 : ℚ) / 67], (73585 : ℚ) / 252, ⟨584, 18, (1 : ℚ) / 126⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (13 : ℚ) / 376, (13 : ℚ) / 282, (19 : ℚ) / 278], (17154 : ℚ) / 59, ⟨581, 18, (29 : ℚ) / 59⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316, (19 : ℚ) / 278], (15320 : ℚ) / 53, ⟨578, 18, (6 : ℚ) / 53⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853, (19 : ℚ) / 278], (12625 : ℚ) / 44, ⟨573, 18, (19 : ℚ) / 22⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 767, (11 : ℚ) / 703, (14 : ℚ) / 671, (18 : ℚ) / 647, (24 : ℚ) / 647, (19 : ℚ) / 278], (36461 : ℚ) / 128, ⟨569, 18, (45 : ℚ) / 64⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (13 : ℚ) / 644, (13 : ℚ) / 483, (22 : ℚ) / 613, (19 : ℚ) / 278], (28309 : ℚ) / 100, ⟨566, 18, (9 : ℚ) / 50⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (2116 : ℚ) / 11025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (2 : ℚ) / 75, (8 : ℚ) / 225, (19 : ℚ) / 278], (131929 : ℚ) / 468, ⟨563, 18, (187 : ℚ) / 234⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391], (52875 : ℚ) / 182, ⟨581, 18, (4 : ℚ) / 91⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (11 : ℚ) / 391], (51173 : ℚ) / 174, ⟨588, 18, (17 : ℚ) / 87⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381, (14 : ℚ) / 225], (20567 : ℚ) / 71, ⟨579, 18, (25 : ℚ) / 71⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (13 : ℚ) / 376, (13 : ℚ) / 282], (71261 : ℚ) / 246, ⟨579, 18, (44 : ℚ) / 123⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 389, (12 : ℚ) / 389, (13 : ℚ) / 316], (17060 : ℚ) / 59, ⟨578, 18, (18 : ℚ) / 59⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853], (13493 : ℚ) / 47, ⟨574, 18, (8 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 767, (11 : ℚ) / 703, (14 : ℚ) / 671, (18 : ℚ) / 647, (24 : ℚ) / 647], (56431 : ℚ) / 198, ⟨570, 18, (1 : ℚ) / 99⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 822, (14 : ℚ) / 1233, (19 : ℚ) / 1255, (13 : ℚ) / 644, (13 : ℚ) / 483, (22 : ℚ) / 613], (48647 : ℚ) / 172, ⟨565, 18, (57 : ℚ) / 86⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (2 : ℚ) / 75, (8 : ℚ) / 225], (37331 : ℚ) / 132, ⟨565, 18, (41 : ℚ) / 66⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381], (15080 : ℚ) / 53, ⟨569, 18, (3 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 661, (28 : ℚ) / 1983, (26 : ℚ) / 1381], (26281 : ℚ) / 92, ⟨571, 18, (15 : ℚ) / 46⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691, (19 : ℚ) / 408], (22993 : ℚ) / 80, ⟨574, 18, (33 : ℚ) / 40⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (9 : ℚ) / 344, (3 : ℚ) / 86], (13950 : ℚ) / 49, ⟨569, 18, (19 : ℚ) / 49⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355], (177619 : ℚ) / 628, ⟨565, 18, (209 : ℚ) / 314⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (1 : ℚ) / 82, (2 : ℚ) / 123, (8 : ℚ) / 369, (17 : ℚ) / 588], (18815 : ℚ) / 67, ⟨561, 18, (43 : ℚ) / 67⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569, (11 : ℚ) / 391], (35089 : ℚ) / 126, ⟨556, 18, (61 : ℚ) / 63⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553, (11 : ℚ) / 391], (8644 : ℚ) / 31, ⟨557, 18, (21 : ℚ) / 31⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (39881 : ℚ) / 146, ⟨546, 18, (23 : ℚ) / 73⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (10 : ℚ) / 691], (18125 : ℚ) / 64, ⟨566, 18, (13 : ℚ) / 32⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035, (5 : ℚ) / 152], (17719 : ℚ) / 64, ⟨553, 18, (23 : ℚ) / 32⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (5 : ℚ) / 268, (5 : ℚ) / 201], (3065 : ℚ) / 11, ⟨557, 18, (3 : ℚ) / 11⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (4 : ℚ) / 323, (9 : ℚ) / 545, (12 : ℚ) / 545], (10515 : ℚ) / 38, ⟨553, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (4 : ℚ) / 465, (6 : ℚ) / 523, (8 : ℚ) / 523, (32 : ℚ) / 1569], (6587 : ℚ) / 24, ⟨548, 18, (11 : ℚ) / 12⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (9 : ℚ) / 1430, (6 : ℚ) / 715, (8 : ℚ) / 715, (32 : ℚ) / 2145, (11 : ℚ) / 553], (11784 : ℚ) / 43, ⟨548, 18, (4 : ℚ) / 43⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (18301 : ℚ) / 68, ⟨538, 18, (9 : ℚ) / 34⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (11 : ℚ) / 1035], (11893 : ℚ) / 44, ⟨540, 18, (13 : ℚ) / 22⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (6 : ℚ) / 239], (28053 : ℚ) / 104, ⟨539, 18, (25 : ℚ) / 52⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (6 : ℚ) / 431, (8 : ℚ) / 431], (22716 : ℚ) / 83, ⟨547, 18, (31 : ℚ) / 83⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (7 : ℚ) / 771, (5 : ℚ) / 413, (14 : ℚ) / 867], (54221 : ℚ) / 200, ⟨542, 18, (21 : ℚ) / 100⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025, (21316 : ℚ) / 497025], [(1 : ℚ) / 1590, (5 : ℚ) / 767, (20 : ℚ) / 2301, (7 : ℚ) / 604, (7 : ℚ) / 453], (5941 : ℚ) / 22, ⟨540, 18, (1 : ℚ) / 11⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (20983 : ℚ) / 82, ⟨511, 18, (32 : ℚ) / 41⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (18556 : ℚ) / 71, ⟨522, 18, (50 : ℚ) / 71⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (676 : ℚ) / 65025, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (13 : ℚ) / 722], (22479 : ℚ) / 86, ⟨522, 18, (33 : ℚ) / 43⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (7396 : ℚ) / 1334025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (2 : ℚ) / 407, (11 : ℚ) / 1123, (9 : ℚ) / 689], (24547 : ℚ) / 94, ⟨522, 18, (13 : ℚ) / 47⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (17956 : ℚ) / 632025], [(1 : ℚ) / 1590, (1 : ℚ) / 148, (1 : ℚ) / 111, (4 : ℚ) / 333], (38431 : ℚ) / 146, ⟨526, 18, (33 : ℚ) / 73⟩⟩
]

theorem cells_14_P_baseLcm_i5_ok_p1 :
    (cells_14_P_baseLcm_i5.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i5_ok_p2 :
    (cells_14_P_baseLcm_i5.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i5_ok :
    cells_14_P_baseLcm_i5.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i5 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i5_ok_p1 cells_14_P_baseLcm_i5_ok_p2

def cells_14_P_baseLcm_i6 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107, (7 : ℚ) / 136], (16977 : ℚ) / 56, ⟨606, 18, (9 : ℚ) / 28⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107, (7 : ℚ) / 136], (33741 : ℚ) / 110, ⟨613, 18, (26 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107, (23 : ℚ) / 143], (56167 : ℚ) / 188, ⟨597, 18, (49 : ℚ) / 94⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (33124 : ℚ) / 189225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (11 : ℚ) / 519, (13 : ℚ) / 460, (31 : ℚ) / 371, (41 : ℚ) / 368], (73719 : ℚ) / 250, ⟨589, 18, (94 : ℚ) / 125⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (12 : ℚ) / 563, (21 : ℚ) / 431, (18 : ℚ) / 277, (7 : ℚ) / 64], (50381 : ℚ) / 172, ⟨585, 18, (71 : ℚ) / 86⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (9 : ℚ) / 274, (6 : ℚ) / 137, (8 : ℚ) / 137, (7 : ℚ) / 64], (20688 : ℚ) / 71, ⟨582, 18, (54 : ℚ) / 71⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (3 : ℚ) / 131, (4 : ℚ) / 131, (9 : ℚ) / 221, (12 : ℚ) / 221, (7 : ℚ) / 64], (30653 : ℚ) / 106, ⟨578, 18, (19 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (64 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (3 : ℚ) / 184, (1 : ℚ) / 46, (2 : ℚ) / 69, (8 : ℚ) / 207, (5 : ℚ) / 97, (7 : ℚ) / 64], (24593 : ℚ) / 86, ⟨571, 18, (40 : ℚ) / 43⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107], (307737 : ℚ) / 1042, ⟨590, 18, (347 : ℚ) / 521⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107], (39323 : ℚ) / 130, ⟨604, 18, (63 : ℚ) / 65⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (11 : ℚ) / 519, (13 : ℚ) / 460, (16 : ℚ) / 187], (34735 : ℚ) / 116, ⟨598, 18, (51 : ℚ) / 58⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (12 : ℚ) / 563, (21 : ℚ) / 431, (18 : ℚ) / 277], (44851 : ℚ) / 152, ⟨590, 18, (11 : ℚ) / 76⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (9 : ℚ) / 274, (6 : ℚ) / 137, (8 : ℚ) / 137], (43035 : ℚ) / 146, ⟨589, 18, (38 : ℚ) / 73⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (3 : ℚ) / 131, (4 : ℚ) / 131, (9 : ℚ) / 221, (12 : ℚ) / 221], (44469 : ℚ) / 152, ⟨585, 18, (9 : ℚ) / 76⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (3 : ℚ) / 184, (1 : ℚ) / 46, (2 : ℚ) / 69, (8 : ℚ) / 207, (5 : ℚ) / 97], (64721 : ℚ) / 224, ⟨577, 18, (97 : ℚ) / 112⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 767, (11 : ℚ) / 703, (14 : ℚ) / 671, (18 : ℚ) / 647, (24 : ℚ) / 647, (7 : ℚ) / 136], (29831 : ℚ) / 104, ⟨573, 18, (35 : ℚ) / 52⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107, (7 : ℚ) / 136], (52838 : ℚ) / 185, ⟨571, 18, (41 : ℚ) / 185⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107, (7 : ℚ) / 136], (43245 : ℚ) / 152, ⟨569, 18, (1 : ℚ) / 76⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (11 : ℚ) / 519, (13 : ℚ) / 460], (36749 : ℚ) / 126, ⟨583, 18, (20 : ℚ) / 63⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (11 : ℚ) / 519, (13 : ℚ) / 460], (28933 : ℚ) / 98, ⟨590, 18, (23 : ℚ) / 49⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (12 : ℚ) / 563, (14 : ℚ) / 225], (55253 : ℚ) / 190, ⟨581, 18, (58 : ℚ) / 95⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (13 : ℚ) / 363, (52 : ℚ) / 1089], (34383 : ℚ) / 118, ⟨582, 18, (45 : ℚ) / 59⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 212, (5 : ℚ) / 159, (13 : ℚ) / 310], (31947 : ℚ) / 110, ⟨580, 18, (47 : ℚ) / 55⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (7 : ℚ) / 429, (22 : ℚ) / 1011, (43 : ℚ) / 1482, (33 : ℚ) / 853], (13493 : ℚ) / 47, ⟨574, 18, (8 : ℚ) / 47⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 767, (11 : ℚ) / 703, (14 : ℚ) / 671, (18 : ℚ) / 647, (24 : ℚ) / 647], (56431 : ℚ) / 198, ⟨570, 18, (1 : ℚ) / 99⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107], (13885 : ℚ) / 49, ⟨566, 18, (36 : ℚ) / 49⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764, (5 : ℚ) / 246, (10 : ℚ) / 369, (40 : ℚ) / 1107], (10487 : ℚ) / 37, ⟨566, 18, (32 : ℚ) / 37⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (12 : ℚ) / 563], (30851 : ℚ) / 108, ⟨571, 18, (17 : ℚ) / 54⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (12 : ℚ) / 563], (37283 : ℚ) / 130, ⟨573, 18, (38 : ℚ) / 65⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372, (9 : ℚ) / 182], (4627 : ℚ) / 16, ⟨578, 18, (3 : ℚ) / 8⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (9 : ℚ) / 334, (6 : ℚ) / 167], (48613 : ℚ) / 170, ⟨571, 18, (78 : ℚ) / 85⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (8 : ℚ) / 459, (32 : ℚ) / 1377, (11 : ℚ) / 355], (177619 : ℚ) / 628, ⟨565, 18, (209 : ℚ) / 314⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (1 : ℚ) / 82, (2 : ℚ) / 123, (8 : ℚ) / 369, (17 : ℚ) / 588], (18815 : ℚ) / 67, ⟨561, 18, (43 : ℚ) / 67⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (11 : ℚ) / 519, (13 : ℚ) / 460], (25117 : ℚ) / 90, ⟨558, 18, (7 : ℚ) / 45⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (27556 : ℚ) / 308025], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764, (11 : ℚ) / 519, (13 : ℚ) / 460], (36317 : ℚ) / 130, ⟨558, 18, (47 : ℚ) / 65⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372], (71041 : ℚ) / 258, ⟨550, 18, (91 : ℚ) / 129⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (5 : ℚ) / 372], (33677 : ℚ) / 118, ⟨570, 18, (47 : ℚ) / 59⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371, (9 : ℚ) / 259], (34491 : ℚ) / 124, ⟨556, 18, (19 : ℚ) / 62⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (5 : ℚ) / 268, (5 : ℚ) / 201], (3065 : ℚ) / 11, ⟨557, 18, (3 : ℚ) / 11⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (4 : ℚ) / 323, (9 : ℚ) / 545, (12 : ℚ) / 545], (10515 : ℚ) / 38, ⟨553, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (12 : ℚ) / 563], (43457 : ℚ) / 158, ⟨550, 18, (7 : ℚ) / 79⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764, (12 : ℚ) / 563], (35693 : ℚ) / 130, ⟨549, 18, (8 : ℚ) / 65⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371], (15707 : ℚ) / 58, ⟨541, 18, (18 : ℚ) / 29⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 250, (2 : ℚ) / 375, (8 : ℚ) / 1125, (13 : ℚ) / 1371], (20398 : ℚ) / 75, ⟨543, 18, (71 : ℚ) / 75⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944, (1 : ℚ) / 45], (18671 : ℚ) / 69, ⟨541, 18, (13 : ℚ) / 69⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (6 : ℚ) / 473, (8 : ℚ) / 473], (24199 : ℚ) / 88, ⟨549, 18, (43 : ℚ) / 44⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531], (4097 : ℚ) / 15, ⟨546, 18, (4 : ℚ) / 15⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764], (28291 : ℚ) / 104, ⟨544, 18, (3 : ℚ) / 52⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (20983 : ℚ) / 82, ⟨511, 18, (32 : ℚ) / 41⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (4 : ℚ) / 225], [(1 : ℚ) / 1590, (4 : ℚ) / 959, (16 : ℚ) / 2877, (7 : ℚ) / 944], (18556 : ℚ) / 71, ⟨522, 18, (50 : ℚ) / 71⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 557], (27787 : ℚ) / 106, ⟨524, 18, (15 : ℚ) / 53⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (4 : ℚ) / 225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (14 : ℚ) / 1527, (5 : ℚ) / 409], (119765 : ℚ) / 456, ⟨525, 18, (65 : ℚ) / 228⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (4 : ℚ) / 225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (5 : ℚ) / 793, (13 : ℚ) / 1546, (21 : ℚ) / 1873], (20380 : ℚ) / 77, ⟨529, 18, (27 : ℚ) / 77⟩⟩
]

theorem cells_14_P_baseLcm_i6_ok_p1 :
    (cells_14_P_baseLcm_i6.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i6_ok_p2 :
    (cells_14_P_baseLcm_i6.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i6_ok :
    cells_14_P_baseLcm_i6.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i6 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i6_ok_p1 cells_14_P_baseLcm_i6_ok_p2

def cells_14_P_baseLcm_i7 : List CellRow := [
  ⟨3, 10, 27, (70560 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (10 : ℚ) / 253, (30 : ℚ) / 569], (23413 : ℚ) / 77, ⟨608, 18, (10 : ℚ) / 77⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (10 : ℚ) / 253, (30 : ℚ) / 569], (19689 : ℚ) / 64, ⟨615, 18, (9 : ℚ) / 32⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (15 : ℚ) / 368, (37 : ℚ) / 278], (15950 : ℚ) / 53, ⟨601, 18, (47 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (12 : ℚ) / 161, (16 : ℚ) / 161], (44217 : ℚ) / 148, ⟨597, 18, (39 : ℚ) / 74⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (12 : ℚ) / 563, (20 : ℚ) / 421, (14 : ℚ) / 221, (31 : ℚ) / 367], (112817 : ℚ) / 382, ⟨590, 18, (127 : ℚ) / 191⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 274, (6 : ℚ) / 137, (8 : ℚ) / 137, (4 : ℚ) / 49], (28781 : ℚ) / 98, ⟨587, 18, (18 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (3 : ℚ) / 131, (4 : ℚ) / 131, (9 : ℚ) / 221, (12 : ℚ) / 221, (4 : ℚ) / 49], (33229 : ℚ) / 114, ⟨582, 18, (55 : ℚ) / 57⟩⟩,
  ⟨3, 10, 45, (117600 : ℚ) / 1123, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 373, (8 : ℚ) / 373, (24 : ℚ) / 839, (10 : ℚ) / 253, (30 : ℚ) / 569, (4 : ℚ) / 49], (32706 : ℚ) / 113, ⟨578, 18, (98 : ℚ) / 113⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (15 : ℚ) / 368], (33470 : ℚ) / 113, ⟨592, 18, (44 : ℚ) / 113⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (15 : ℚ) / 368], (7887 : ℚ) / 26, ⟨606, 18, (9 : ℚ) / 13⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450, (19 : ℚ) / 206], (74699 : ℚ) / 248, ⟨602, 18, (51 : ℚ) / 124⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (12 : ℚ) / 563, (21 : ℚ) / 431, (18 : ℚ) / 277], (66745 : ℚ) / 226, ⟨590, 18, (75 : ℚ) / 113⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 274, (6 : ℚ) / 137, (8 : ℚ) / 137], (29797 : ℚ) / 101, ⟨590, 18, (4 : ℚ) / 101⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (3 : ℚ) / 131, (4 : ℚ) / 131, (9 : ℚ) / 221, (12 : ℚ) / 221], (40409 : ℚ) / 138, ⟨585, 18, (44 : ℚ) / 69⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 373, (8 : ℚ) / 373, (24 : ℚ) / 839, (10 : ℚ) / 253, (30 : ℚ) / 569], (51103 : ℚ) / 176, ⟨580, 18, (63 : ℚ) / 88⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (7 : ℚ) / 627, (6 : ℚ) / 403, (8 : ℚ) / 403, (9 : ℚ) / 340, (10 : ℚ) / 253, (30 : ℚ) / 569], (44293 : ℚ) / 154, ⟨575, 18, (18 : ℚ) / 77⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (4 : ℚ) / 497, (6 : ℚ) / 559, (8 : ℚ) / 559, (32 : ℚ) / 1677, (23 : ℚ) / 904, (10 : ℚ) / 253, (30 : ℚ) / 569], (29825 : ℚ) / 104, ⟨573, 18, (29 : ℚ) / 52⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (3 : ℚ) / 506, (2 : ℚ) / 253, (8 : ℚ) / 759, (13 : ℚ) / 925, (52 : ℚ) / 2775, (42 : ℚ) / 1681, (10 : ℚ) / 253, (30 : ℚ) / 569], (13705 : ℚ) / 48, ⟨571, 18, (1 : ℚ) / 24⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450], (53499 : ℚ) / 182, ⟨587, 18, (82 : ℚ) / 91⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (9 : ℚ) / 491, (11 : ℚ) / 450], (5653 : ℚ) / 19, ⟨595, 18, (1 : ℚ) / 19⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (12 : ℚ) / 563, (14 : ℚ) / 225], (22412 : ℚ) / 77, ⟨582, 18, (10 : ℚ) / 77⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (13 : ℚ) / 363, (52 : ℚ) / 1089], (11374 : ℚ) / 39, ⟨583, 18, (11 : ℚ) / 39⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 212, (5 : ℚ) / 159, (13 : ℚ) / 310], (28778 : ℚ) / 99, ⟨581, 18, (37 : ℚ) / 99⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 373, (8 : ℚ) / 373, (24 : ℚ) / 839, (15 : ℚ) / 368], (55965 : ℚ) / 194, ⟨576, 18, (93 : ℚ) / 97⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (7 : ℚ) / 627, (6 : ℚ) / 403, (8 : ℚ) / 403, (9 : ℚ) / 340, (15 : ℚ) / 368], (49147 : ℚ) / 172, ⟨571, 18, (41 : ℚ) / 86⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (4 : ℚ) / 497, (6 : ℚ) / 559, (8 : ℚ) / 559, (32 : ℚ) / 1677, (23 : ℚ) / 904, (15 : ℚ) / 368], (12233 : ℚ) / 43, ⟨568, 18, (42 : ℚ) / 43⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225, (3364 : ℚ) / 27225], [(1 : ℚ) / 1590, (3 : ℚ) / 506, (2 : ℚ) / 253, (8 : ℚ) / 759, (13 : ℚ) / 925, (52 : ℚ) / 2775, (42 : ℚ) / 1681, (15 : ℚ) / 368], (1422 : ℚ) / 5, ⟨568, 18, (4 : ℚ) / 5⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (12 : ℚ) / 563], (100071 : ℚ) / 350, ⟨571, 18, (146 : ℚ) / 175⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (12 : ℚ) / 563], (22103 : ℚ) / 77, ⟨574, 18, (8 : ℚ) / 77⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (8 : ℚ) / 187], (67387 : ℚ) / 232, ⟨580, 18, (107 : ℚ) / 116⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (2 : ℚ) / 83, (8 : ℚ) / 249], (17267 : ℚ) / 60, ⟨575, 18, (17 : ℚ) / 30⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 373, (8 : ℚ) / 373, (24 : ℚ) / 839], (11153 : ℚ) / 39, ⟨571, 18, (37 : ℚ) / 39⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (7 : ℚ) / 627, (6 : ℚ) / 403, (8 : ℚ) / 403, (9 : ℚ) / 340], (24363 : ℚ) / 86, ⟨566, 18, (25 : ℚ) / 43⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (4 : ℚ) / 497, (6 : ℚ) / 559, (8 : ℚ) / 559, (32 : ℚ) / 1677, (23 : ℚ) / 904], (17461 : ℚ) / 62, ⟨563, 18, (8 : ℚ) / 31⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (3 : ℚ) / 506, (2 : ℚ) / 253, (8 : ℚ) / 759, (13 : ℚ) / 925, (52 : ℚ) / 2775, (42 : ℚ) / 1681], (23386 : ℚ) / 83, ⟨563, 18, (43 : ℚ) / 83⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372], (22049 : ℚ) / 80, ⟨551, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372], (55989 : ℚ) / 196, ⟨571, 18, (31 : ℚ) / 98⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (9 : ℚ) / 259], (12807 : ℚ) / 46, ⟨556, 18, (19 : ℚ) / 23⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (9 : ℚ) / 470, (6 : ℚ) / 235], (39442 : ℚ) / 141, ⟨559, 18, (65 : ℚ) / 141⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (4 : ℚ) / 323, (9 : ℚ) / 545, (12 : ℚ) / 545], (10515 : ℚ) / 38, ⟨553, 18, (8 : ℚ) / 19⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531, (12 : ℚ) / 563], (43457 : ℚ) / 158, ⟨550, 18, (7 : ℚ) / 79⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (676 : ℚ) / 11025], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764, (12 : ℚ) / 563], (35693 : ℚ) / 130, ⟨549, 18, (8 : ℚ) / 65⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403], (27107 : ℚ) / 100, ⟨542, 18, (7 : ℚ) / 50⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403], (47913 : ℚ) / 176, ⟨544, 18, (41 : ℚ) / 88⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (5 : ℚ) / 214], (12770 : ℚ) / 47, ⟨543, 18, (19 : ℚ) / 47⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (6 : ℚ) / 473, (8 : ℚ) / 473], (24199 : ℚ) / 88, ⟨549, 18, (43 : ℚ) / 44⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531], (4097 : ℚ) / 15, ⟨546, 18, (4 : ℚ) / 15⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764], (28291 : ℚ) / 104, ⟨544, 18, (3 : ℚ) / 52⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301], (27279 : ℚ) / 106, ⟨514, 18, (37 : ℚ) / 53⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (13924 : ℚ) / 837225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301], (9724 : ℚ) / 37, ⟨525, 18, (23 : ℚ) / 37⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (676 : ℚ) / 65025, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 239, (4 : ℚ) / 717, (9 : ℚ) / 557], (27787 : ℚ) / 106, ⟨524, 18, (15 : ℚ) / 53⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (14 : ℚ) / 1527, (5 : ℚ) / 409], (119765 : ℚ) / 456, ⟨525, 18, (65 : ℚ) / 228⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (676 : ℚ) / 65025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (5 : ℚ) / 793, (13 : ℚ) / 1546, (21 : ℚ) / 1873], (20380 : ℚ) / 77, ⟨529, 18, (27 : ℚ) / 77⟩⟩
]

theorem cells_14_P_baseLcm_i7_ok_p1 :
    (cells_14_P_baseLcm_i7.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i7_ok_p2 :
    (cells_14_P_baseLcm_i7.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i7_ok :
    cells_14_P_baseLcm_i7.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i7 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i7_ok_p1 cells_14_P_baseLcm_i7_ok_p2

def cells_14_P_baseLcm_i8 : List CellRow := [
  ⟨3, 10, 27, (117600 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 784, (1 : ℚ) / 196, (1 : ℚ) / 147, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969, (43 : ℚ) / 2000, (19 : ℚ) / 329], (63289 : ℚ) / 192, ⟨659, 18, (25 : ℚ) / 96⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 784, (1 : ℚ) / 196, (1 : ℚ) / 147, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969, (43 : ℚ) / 2000, (19 : ℚ) / 329], (75971 : ℚ) / 228, ⟨666, 18, (47 : ℚ) / 114⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 784, (1 : ℚ) / 196, (1 : ℚ) / 147, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969, (43 : ℚ) / 2000, (19 : ℚ) / 329], (75971 : ℚ) / 228, ⟨666, 18, (47 : ℚ) / 114⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (121 : ℚ) / 900, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (8 : ℚ) / 1737, (5 : ℚ) / 814, (10 : ℚ) / 1221, (7 : ℚ) / 641, (28 : ℚ) / 1923, (57 : ℚ) / 2936, (10 : ℚ) / 341, (7 : ℚ) / 179], (51503 : ℚ) / 158, ⟨651, 18, (74 : ℚ) / 79⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (324 : ℚ) / 4225, (121 : ℚ) / 900, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 817, (6 : ℚ) / 919, (7 : ℚ) / 804, (7 : ℚ) / 603, (5 : ℚ) / 323, (3 : ℚ) / 145, (4 : ℚ) / 145, (16 : ℚ) / 435], (17509 : ℚ) / 54, ⟨648, 18, (13 : ℚ) / 27⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (7 : ℚ) / 1427, (9 : ℚ) / 1376, (3 : ℚ) / 344, (1 : ℚ) / 86, (2 : ℚ) / 129, (8 : ℚ) / 387, (32 : ℚ) / 1161, (19 : ℚ) / 517], (37607 : ℚ) / 116, ⟨648, 18, (23 : ℚ) / 58⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (7 : ℚ) / 1427, (9 : ℚ) / 1376, (3 : ℚ) / 344, (1 : ℚ) / 86, (2 : ℚ) / 129, (8 : ℚ) / 387, (32 : ℚ) / 1161, (19 : ℚ) / 517], (37607 : ℚ) / 116, ⟨648, 18, (23 : ℚ) / 58⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (7 : ℚ) / 1427, (9 : ℚ) / 1376, (3 : ℚ) / 344, (1 : ℚ) / 86, (2 : ℚ) / 129, (8 : ℚ) / 387, (32 : ℚ) / 1161, (19 : ℚ) / 517], (37607 : ℚ) / 116, ⟨648, 18, (23 : ℚ) / 58⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 784, (1 : ℚ) / 196, (1 : ℚ) / 147, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969, (43 : ℚ) / 2000], (16163 : ℚ) / 50, ⟨646, 18, (13 : ℚ) / 25⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 784, (1 : ℚ) / 196, (1 : ℚ) / 147, (4 : ℚ) / 441, (16 : ℚ) / 1323, (64 : ℚ) / 3969, (43 : ℚ) / 2000], (85907 : ℚ) / 260, ⟨660, 18, (107 : ℚ) / 130⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (8 : ℚ) / 1737, (5 : ℚ) / 814, (10 : ℚ) / 1221, (7 : ℚ) / 641, (28 : ℚ) / 1923, (57 : ℚ) / 2936, (13 : ℚ) / 190], (38807 : ℚ) / 122, ⟨636, 18, (11 : ℚ) / 61⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 817, (6 : ℚ) / 919, (7 : ℚ) / 804, (7 : ℚ) / 603, (5 : ℚ) / 323, (11 : ℚ) / 403, (19 : ℚ) / 329], (24048 : ℚ) / 77, ⟨624, 18, (48 : ℚ) / 77⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 595, (4 : ℚ) / 595, (9 : ℚ) / 1004, (3 : ℚ) / 251, (9 : ℚ) / 502, (6 : ℚ) / 251, (19 : ℚ) / 329], (17819 : ℚ) / 57, ⟨625, 18, (13 : ℚ) / 57⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549, (10 : ℚ) / 769, (40 : ℚ) / 2307, (43 : ℚ) / 1860, (19 : ℚ) / 329], (44951 : ℚ) / 144, ⟨624, 18, (23 : ℚ) / 72⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (1 : ℚ) / 186, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353, (19 : ℚ) / 329], (8401 : ℚ) / 27, ⟨622, 18, (8 : ℚ) / 27⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (1 : ℚ) / 186, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353, (19 : ℚ) / 329], (8401 : ℚ) / 27, ⟨622, 18, (8 : ℚ) / 27⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (1 : ℚ) / 186, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353, (19 : ℚ) / 329], (19676 : ℚ) / 63, ⟨624, 18, (40 : ℚ) / 63⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (5 : ℚ) / 1279, (20 : ℚ) / 3837, (53 : ℚ) / 7626, (47 : ℚ) / 5072, (47 : ℚ) / 3804, (47 : ℚ) / 2853, (188 : ℚ) / 8559, (19 : ℚ) / 329], (34427 : ℚ) / 112, ⟨614, 18, (43 : ℚ) / 56⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (8 : ℚ) / 1737, (5 : ℚ) / 814, (10 : ℚ) / 1221, (7 : ℚ) / 641, (28 : ℚ) / 1923, (57 : ℚ) / 2936], (27787 : ℚ) / 90, ⟨617, 18, (22 : ℚ) / 45⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (8 : ℚ) / 1737, (5 : ℚ) / 814, (10 : ℚ) / 1221, (7 : ℚ) / 641, (28 : ℚ) / 1923, (57 : ℚ) / 2936], (39977 : ℚ) / 128, ⟨624, 18, (41 : ℚ) / 64⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 817, (6 : ℚ) / 919, (7 : ℚ) / 804, (7 : ℚ) / 603, (5 : ℚ) / 323, (11 : ℚ) / 403], (40161 : ℚ) / 130, ⟨617, 18, (56 : ℚ) / 65⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 595, (4 : ℚ) / 595, (9 : ℚ) / 1004, (3 : ℚ) / 251, (9 : ℚ) / 502, (6 : ℚ) / 251], (32899 : ℚ) / 106, ⟨620, 18, (39 : ℚ) / 53⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549, (10 : ℚ) / 769, (40 : ℚ) / 2307, (43 : ℚ) / 1860], (60971 : ℚ) / 196, ⟨622, 18, (15 : ℚ) / 98⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (1 : ℚ) / 186, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353], (15196 : ℚ) / 49, ⟨620, 18, (12 : ℚ) / 49⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (1 : ℚ) / 186, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353], (15196 : ℚ) / 49, ⟨620, 18, (12 : ℚ) / 49⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (1 : ℚ) / 186, (2 : ℚ) / 279, (5 : ℚ) / 523, (9 : ℚ) / 706, (6 : ℚ) / 353, (8 : ℚ) / 353], (7772 : ℚ) / 25, ⟨621, 18, (19 : ℚ) / 25⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (5 : ℚ) / 1279, (20 : ℚ) / 3837, (53 : ℚ) / 7626, (47 : ℚ) / 5072, (47 : ℚ) / 3804, (47 : ℚ) / 2853, (188 : ℚ) / 8559], (66337 : ℚ) / 216, ⟨614, 18, (25 : ℚ) / 108⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 817, (6 : ℚ) / 919, (7 : ℚ) / 804, (7 : ℚ) / 603, (5 : ℚ) / 323], (19967 : ℚ) / 67, ⟨596, 18, (2 : ℚ) / 67⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 817, (6 : ℚ) / 919, (7 : ℚ) / 804, (7 : ℚ) / 603, (5 : ℚ) / 323], (70001 : ℚ) / 234, ⟨598, 18, (35 : ℚ) / 117⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 595, (4 : ℚ) / 595, (9 : ℚ) / 1004, (3 : ℚ) / 251, (10 : ℚ) / 321], (53103 : ℚ) / 176, ⟨603, 18, (39 : ℚ) / 88⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549, (9 : ℚ) / 491, (11 : ℚ) / 450], (113809 : ℚ) / 380, ⟨598, 18, (189 : ℚ) / 190⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 871, (5 : ℚ) / 653, (2 : ℚ) / 163, (8 : ℚ) / 489, (19 : ℚ) / 871], (19625 : ℚ) / 66, ⟨594, 18, (23 : ℚ) / 33⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (11 : ℚ) / 1662, (7 : ℚ) / 793, (20 : ℚ) / 1699, (45 : ℚ) / 2867, (60 : ℚ) / 2867], (42665 : ℚ) / 144, ⟨592, 18, (41 : ℚ) / 72⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (11 : ℚ) / 1662, (7 : ℚ) / 793, (20 : ℚ) / 1699, (45 : ℚ) / 2867, (60 : ℚ) / 2867], (13645 : ℚ) / 46, ⟨593, 18, (6 : ℚ) / 23⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (4 : ℚ) / 847, (5 : ℚ) / 794, (10 : ℚ) / 1191, (19 : ℚ) / 1697, (66 : ℚ) / 4421, (88 : ℚ) / 4421], (41493 : ℚ) / 142, ⟨584, 18, (29 : ℚ) / 71⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 595, (4 : ℚ) / 595, (9 : ℚ) / 1004, (3 : ℚ) / 251], (33589 : ℚ) / 118, ⟨569, 18, (18 : ℚ) / 59⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 595, (4 : ℚ) / 595, (9 : ℚ) / 1004, (3 : ℚ) / 251], (15619 : ℚ) / 53, ⟨589, 18, (21 : ℚ) / 53⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549, (13 : ℚ) / 497], (23063 : ℚ) / 80, ⟨576, 18, (23 : ℚ) / 40⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 871, (5 : ℚ) / 653, (1 : ℚ) / 69, (4 : ℚ) / 207], (11862 : ℚ) / 41, ⟨578, 18, (26 : ℚ) / 41⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 434, (1 : ℚ) / 102, (2 : ℚ) / 153, (8 : ℚ) / 459], (60999 : ℚ) / 212, ⟨575, 18, (49 : ℚ) / 106⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 549, (15 : ℚ) / 1544, (5 : ℚ) / 386, (10 : ℚ) / 579], (13529 : ℚ) / 47, ⟨575, 18, (33 : ℚ) / 47⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(4 : ℚ) / 7225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 395, (8 : ℚ) / 1185, (11 : ℚ) / 1222, (13 : ℚ) / 1083, (25 : ℚ) / 1562], (15823 : ℚ) / 56, ⟨565, 18, (3 : ℚ) / 28⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549], (31801 : ℚ) / 114, ⟨557, 18, (52 : ℚ) / 57⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (4 : ℚ) / 781, (5 : ℚ) / 732, (5 : ℚ) / 549], (49301 : ℚ) / 176, ⟨560, 18, (21 : ℚ) / 88⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 871, (5 : ℚ) / 653, (7 : ℚ) / 363], (38465 : ℚ) / 138, ⟨557, 18, (32 : ℚ) / 69⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 434, (7 : ℚ) / 634, (10 : ℚ) / 679], (74157 : ℚ) / 262, ⟨566, 18, (11 : ℚ) / 131⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 629, (3 : ℚ) / 283, (4 : ℚ) / 283], (3109 : ℚ) / 11, ⟨565, 18, (3 : ℚ) / 11⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (10 : ℚ) / 1891, (5 : ℚ) / 709, (3 : ℚ) / 319, (4 : ℚ) / 319], (17438 : ℚ) / 63, ⟨553, 18, (37 : ℚ) / 63⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 871, (5 : ℚ) / 653], (14993 : ℚ) / 57, ⟨526, 18, (4 : ℚ) / 57⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (3364 : ℚ) / 216225], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 871, (5 : ℚ) / 653], (41617 : ℚ) / 155, ⟨536, 18, (154 : ℚ) / 155⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (4 : ℚ) / 441, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (3 : ℚ) / 434, (10 : ℚ) / 707], (27457 : ℚ) / 102, ⟨538, 18, (19 : ℚ) / 51⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (3844 : ℚ) / 1782225, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (1 : ℚ) / 624, (5 : ℚ) / 554, (10 : ℚ) / 831], (33065 : ℚ) / 122, ⟨542, 18, (3 : ℚ) / 61⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (4 : ℚ) / 441, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (5 : ℚ) / 907, (20 : ℚ) / 2721, (27 : ℚ) / 2755], (10199 : ℚ) / 38, ⟨536, 18, (15 : ℚ) / 19⟩⟩
]

theorem cells_14_P_baseLcm_i8_ok_p1 :
    (cells_14_P_baseLcm_i8.take 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i8_ok_p2 :
    (cells_14_P_baseLcm_i8.drop 26).all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  decide +kernel

theorem cells_14_P_baseLcm_i8_ok :
    cells_14_P_baseLcm_i8.all (checkCellRow 14 B_scen_14_P_baseLcm) = true :=
  StagedCells.list_all_of_split 26 cells_14_P_baseLcm_i8 (checkCellRow 14 B_scen_14_P_baseLcm) cells_14_P_baseLcm_i8_ok_p1 cells_14_P_baseLcm_i8_ok_p2

def prevCells_14_P_baseLcm_i8_s7 : List CellRow := [
  ⟨3, 10, 27, (117600 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (1 : ℚ) / 361, (4 : ℚ) / 1083, (16 : ℚ) / 3249, (7 : ℚ) / 1066, (14 : ℚ) / 1599, (26 : ℚ) / 2227, (25 : ℚ) / 1606, (50 : ℚ) / 2409], (36053 : ℚ) / 102, ⟨706, 18, (47 : ℚ) / 51⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (1 : ℚ) / 361, (4 : ℚ) / 1083, (16 : ℚ) / 3249, (7 : ℚ) / 1066, (14 : ℚ) / 1599, (26 : ℚ) / 2227, (25 : ℚ) / 1606, (50 : ℚ) / 2409], (29277 : ℚ) / 82, ⟨714, 18, (3 : ℚ) / 41⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (4 : ℚ) / 1217, (6 : ℚ) / 1369, (8 : ℚ) / 1369, (3 : ℚ) / 385, (4 : ℚ) / 385, (11 : ℚ) / 794, (22 : ℚ) / 1191, (13 : ℚ) / 190], (32669 : ℚ) / 96, ⟨680, 18, (29 : ℚ) / 48⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026, (19 : ℚ) / 329], (29385 : ℚ) / 88, ⟨667, 18, (37 : ℚ) / 44⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026, (19 : ℚ) / 329], (29385 : ℚ) / 88, ⟨667, 18, (37 : ℚ) / 44⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026, (19 : ℚ) / 329], (29385 : ℚ) / 88, ⟨667, 18, (37 : ℚ) / 44⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026, (19 : ℚ) / 329], (29385 : ℚ) / 88, ⟨667, 18, (37 : ℚ) / 44⟩⟩,
  ⟨3, 10, 45, (196000 : ℚ) / 2053, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026, (19 : ℚ) / 329], (29385 : ℚ) / 88, ⟨667, 18, (37 : ℚ) / 44⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (4 : ℚ) / 1217, (6 : ℚ) / 1369, (8 : ℚ) / 1369, (3 : ℚ) / 385, (4 : ℚ) / 385, (11 : ℚ) / 794, (22 : ℚ) / 1191], (11604 : ℚ) / 35, ⟨663, 18, (3 : ℚ) / 35⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (4 : ℚ) / 1217, (6 : ℚ) / 1369, (8 : ℚ) / 1369, (3 : ℚ) / 385, (4 : ℚ) / 385, (11 : ℚ) / 794, (22 : ℚ) / 1191], (12193 : ℚ) / 36, ⟨677, 18, (7 : ℚ) / 18⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (19078 : ℚ) / 57, ⟨669, 18, (23 : ℚ) / 57⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (62465 : ℚ) / 188, ⟨664, 18, (49 : ℚ) / 94⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (35349 : ℚ) / 106, ⟨666, 18, (51 : ℚ) / 53⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (35349 : ℚ) / 106, ⟨666, 18, (51 : ℚ) / 53⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (23981 : ℚ) / 72, ⟨666, 18, (5 : ℚ) / 36⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (23981 : ℚ) / 72, ⟨666, 18, (5 : ℚ) / 36⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (3 : ℚ) / 782, (2 : ℚ) / 391, (8 : ℚ) / 1173, (32 : ℚ) / 3519, (128 : ℚ) / 10557, (512 : ℚ) / 31671, (173 : ℚ) / 8026], (29413 : ℚ) / 88, ⟨668, 18, (21 : ℚ) / 44⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(4 : ℚ) / 7225, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225, (324 : ℚ) / 4225], [(1 : ℚ) / 1807, (3 : ℚ) / 1063, (3 : ℚ) / 797, (4 : ℚ) / 797, (7 : ℚ) / 1046, (14 : ℚ) / 1569, (56 : ℚ) / 4707, (25 : ℚ) / 1576, (25 : ℚ) / 1182], (9911 : ℚ) / 30, ⟨660, 18, (11 : ℚ) / 15⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (17650 : ℚ) / 57, ⟨619, 18, (17 : ℚ) / 57⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (68283 : ℚ) / 218, ⟨626, 18, (49 : ℚ) / 109⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (35837 : ℚ) / 114, ⟨628, 18, (41 : ℚ) / 57⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (54475 : ℚ) / 172, ⟨633, 18, (37 : ℚ) / 86⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (13033 : ℚ) / 41, ⟨635, 18, (31 : ℚ) / 41⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (53979 : ℚ) / 170, ⟨635, 18, (4 : ℚ) / 85⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 809, (3 : ℚ) / 364, (1 : ℚ) / 91, (4 : ℚ) / 273, (16 : ℚ) / 819], (53979 : ℚ) / 170, ⟨635, 18, (4 : ℚ) / 85⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (2 : ℚ) / 433, (3 : ℚ) / 487, (4 : ℚ) / 487, (10 : ℚ) / 913, (19 : ℚ) / 1301, (31 : ℚ) / 1592], (44533 : ℚ) / 140, ⟨636, 18, (13 : ℚ) / 70⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(4 : ℚ) / 7225, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (3 : ℚ) / 893, (4 : ℚ) / 893, (5 : ℚ) / 837, (11 : ℚ) / 1381, (13 : ℚ) / 1224, (13 : ℚ) / 918, (24 : ℚ) / 1271], (38373 : ℚ) / 122, ⟨629, 18, (4 : ℚ) / 61⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 754, (10 : ℚ) / 1131, (17 : ℚ) / 1442, (34 : ℚ) / 2163], (33503 : ℚ) / 112, ⟨598, 18, (15 : ℚ) / 56⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 754, (10 : ℚ) / 1131, (17 : ℚ) / 1442, (34 : ℚ) / 2163], (20118 : ℚ) / 67, ⟨600, 18, (36 : ℚ) / 67⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 723, (5 : ℚ) / 542, (10 : ℚ) / 813, (10 : ℚ) / 321], (9995 : ℚ) / 33, ⟨605, 18, (25 : ℚ) / 33⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 555, (16 : ℚ) / 1665, (9 : ℚ) / 491, (11 : ℚ) / 450], (42687 : ℚ) / 142, ⟨601, 18, (16 : ℚ) / 71⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 437, (2 : ℚ) / 163, (8 : ℚ) / 489, (19 : ℚ) / 871], (41827 : ℚ) / 140, ⟨597, 18, (37 : ℚ) / 70⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 435, (16 : ℚ) / 1305, (35 : ℚ) / 2141, (41 : ℚ) / 1881], (30777 : ℚ) / 103, ⟨597, 18, (63 : ℚ) / 103⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (5 : ℚ) / 753, (18 : ℚ) / 2033, (24 : ℚ) / 2033, (32 : ℚ) / 2033, (54 : ℚ) / 2573], (21113 : ℚ) / 71, ⟨594, 18, (52 : ℚ) / 71⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(4 : ℚ) / 7225, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (24964 : ℚ) / 378225], [(1 : ℚ) / 1807, (4 : ℚ) / 847, (5 : ℚ) / 794, (10 : ℚ) / 1191, (19 : ℚ) / 1697, (66 : ℚ) / 4421, (88 : ℚ) / 4421], (41493 : ℚ) / 142, ⟨584, 18, (29 : ℚ) / 71⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 723, (5 : ℚ) / 542, (10 : ℚ) / 813], (64593 : ℚ) / 226, ⟨571, 18, (70 : ℚ) / 113⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (5 : ℚ) / 723, (5 : ℚ) / 542, (10 : ℚ) / 813], (22485 : ℚ) / 76, ⟨591, 18, (27 : ℚ) / 38⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 555, (16 : ℚ) / 1665, (13 : ℚ) / 497], (20837 : ℚ) / 72, ⟨578, 18, (29 : ℚ) / 36⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 437, (1 : ℚ) / 69, (4 : ℚ) / 207], (33725 : ℚ) / 116, ⟨581, 18, (27 : ℚ) / 58⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (3 : ℚ) / 287, (4 : ℚ) / 287, (16 : ℚ) / 861], (50521 : ℚ) / 174, ⟨580, 18, (61 : ℚ) / 87⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (4 : ℚ) / 547, (9 : ℚ) / 923, (11 : ℚ) / 846, (22 : ℚ) / 1269], (46751 : ℚ) / 162, ⟨577, 18, (14 : ℚ) / 81⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(4 : ℚ) / 7225, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1807, (2 : ℚ) / 395, (8 : ℚ) / 1185, (11 : ℚ) / 1222, (13 : ℚ) / 1083, (25 : ℚ) / 1562], (15823 : ℚ) / 56, ⟨565, 18, (3 : ℚ) / 28⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 555, (16 : ℚ) / 1665], (3921 : ℚ) / 14, ⟨560, 18, (1 : ℚ) / 7⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 555, (16 : ℚ) / 1665], (17999 : ℚ) / 64, ⟨562, 18, (15 : ℚ) / 32⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 437, (7 : ℚ) / 363], (17089 : ℚ) / 61, ⟨560, 18, (18 : ℚ) / 61⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (14 : ℚ) / 1149, (11 : ℚ) / 677], (43987 : ℚ) / 154, ⟨571, 18, (20 : ℚ) / 77⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (8 : ℚ) / 1001, (6 : ℚ) / 563, (8 : ℚ) / 563], (3117 : ℚ) / 11, ⟨566, 18, (8 : ℚ) / 11⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(4 : ℚ) / 7225, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1807, (10 : ℚ) / 1891, (5 : ℚ) / 709, (3 : ℚ) / 319, (4 : ℚ) / 319], (17438 : ℚ) / 63, ⟨553, 18, (37 : ℚ) / 63⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 437], (32263 : ℚ) / 122, ⟨528, 18, (55 : ℚ) / 61⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (3364 : ℚ) / 216225], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (4 : ℚ) / 437], (21593 : ℚ) / 80, ⟨539, 18, (33 : ℚ) / 40⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (4 : ℚ) / 625, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (9 : ℚ) / 2035, (11 : ℚ) / 654], (40247 : ℚ) / 148, ⟨543, 18, (65 : ℚ) / 74⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(4 : ℚ) / 7225, (4 : ℚ) / 2025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (2 : ℚ) / 1407, (6 : ℚ) / 659, (8 : ℚ) / 659], (15761 : ℚ) / 58, ⟨543, 18, (14 : ℚ) / 29⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(4 : ℚ) / 7225, (4 : ℚ) / 625, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1807, (5 : ℚ) / 907, (20 : ℚ) / 2721, (27 : ℚ) / 2755], (10199 : ℚ) / 38, ⟨536, 18, (15 : ℚ) / 19⟩⟩
]

theorem prevCells_14_P_baseLcm_i8_s7_ok_p1 :
    (prevCells_14_P_baseLcm_i8_s7.take 26).all (checkCellRow 14 ((29277 : ℚ) / 82)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i8_s7_ok_p2 :
    (prevCells_14_P_baseLcm_i8_s7.drop 26).all (checkCellRow 14 ((29277 : ℚ) / 82)) = true := by
  decide +kernel

theorem prevCells_14_P_baseLcm_i8_s7_ok :
    prevCells_14_P_baseLcm_i8_s7.all (checkCellRow 14 ((29277 : ℚ) / 82)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i8_s7 (checkCellRow 14 ((29277 : ℚ) / 82)) prevCells_14_P_baseLcm_i8_s7_ok_p1 prevCells_14_P_baseLcm_i8_s7_ok_p2

def lam_14_P_baseLcm_i8_s7 : List (ℕ × ℚ) := [(3, (5235268422769110635585494 : ℚ)), (4, (273342321616433394144489 : ℚ)), (5, (11237798103252592948341 : ℚ)), (6, (988092302458288105089 : ℚ)), (7, (277035224988305076193 : ℚ)), (8, (48610237289964213387 : ℚ)), (9, (5149526971166515665 : ℚ))]

theorem lam_14_P_baseLcm_i8_s7_ok_p1_p1 :
    ((prevCells_14_P_baseLcm_i8_s7.take 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i8_s7_ok_p1_p2 :
    ((prevCells_14_P_baseLcm_i8_s7.take 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i8_s7_ok_p1 :
    (prevCells_14_P_baseLcm_i8_s7.take 26).all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i8_s7.take 26) (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) lam_14_P_baseLcm_i8_s7_ok_p1_p1 lam_14_P_baseLcm_i8_s7_ok_p1_p2

theorem lam_14_P_baseLcm_i8_s7_ok_p2_p1 :
    ((prevCells_14_P_baseLcm_i8_s7.drop 26).take 13).all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i8_s7_ok_p2_p2 :
    ((prevCells_14_P_baseLcm_i8_s7.drop 26).drop 13).all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true := by
  decide +kernel

theorem lam_14_P_baseLcm_i8_s7_ok_p2 :
    (prevCells_14_P_baseLcm_i8_s7.drop 26).all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_P_baseLcm_i8_s7.drop 26) (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) lam_14_P_baseLcm_i8_s7_ok_p2_p1 lam_14_P_baseLcm_i8_s7_ok_p2_p2

theorem lam_14_P_baseLcm_i8_s7_ok :
    prevCells_14_P_baseLcm_i8_s7.all (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_P_baseLcm_i8_s7 (checkCellLambdaRow lam_14_P_baseLcm_i8_s7) lam_14_P_baseLcm_i8_s7_ok_p1 lam_14_P_baseLcm_i8_s7_ok_p2

def dmaxW_14_P_baseLcm_i8_s7 : List GcdShiftGen.DmaxWitness := [
  ⟨2, 12, 15, 2, (3844 : ℚ) / 1782225, (1 : ℚ), ⟨637, 18, (1 : ℚ) / 61⟩⟩,
  ⟨3, 11, 26, 6, (4 : ℚ) / 441, (1 : ℚ), ⟨640, 18, (9 : ℚ) / 91⟩⟩
]

theorem dmaxW_14_P_baseLcm_i8_s7_ok :
    dmaxW_14_P_baseLcm_i8_s7.all (checkDmaxWitnessCellRow 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 B_target_14_P_baseLcm lam_14_P_baseLcm_i8_s7) = true := by
  decide +kernel

def B_prior_14_P_baseLcm_i8_s7 : ℚ := (29277 : ℚ) / 82

def pdW_14_P_baseLcm_i8_s7 : List PddWitness := [
  ⟨2, 10, 15, (19 : ℚ), ⟨705, 18, (47 : ℚ) / 65⟩, 358, 1, 96, 100⟩,
  ⟨2, 11, 15, (16 : ℚ), ⟨695, 18, (28 : ℚ) / 139⟩, 358, 1, 96, 100⟩,
  ⟨3, 7, 26, (72 : ℚ), ⟨712, 18, (63 : ℚ) / 88⟩, 358, 16, 6, 100⟩,
  ⟨3, 8, 26, (45 : ℚ), ⟨701, 18, (31 : ℚ) / 44⟩, 358, 1, 96, 100⟩,
  ⟨3, 9, 26, (34 : ℚ), ⟨692, 18, (5 : ℚ) / 47⟩, 358, 1, 96, 100⟩,
  ⟨3, 10, 26, (29 : ℚ), ⟨683, 18, (82 : ℚ) / 117⟩, 358, 1, 96, 100⟩,
  ⟨9, 3, 9, (372256 : ℚ), ⟨712, 18, (16 : ℚ) / 63⟩, 358, 16, 6, 100⟩,
  ⟨9, 4, 9, (115861 : ℚ), ⟨695, 18, (34 : ℚ) / 35⟩, 358, 1, 96, 100⟩,
  ⟨9, 5, 9, (184176 : ℚ), ⟨691, 18, (3 : ℚ) / 40⟩, 358, 1, 96, 100⟩,
  ⟨10, 3, 8, (361330 : ℚ), ⟨713, 18, (33 : ℚ) / 61⟩, 358, 64, 15, 1000⟩,
  ⟨10, 4, 8, (91733 : ℚ), ⟨696, 18, (3 : ℚ) / 52⟩, 358, 1, 96, 100⟩
]

theorem pdW_14_P_baseLcm_i8_s7_ok :
    pdW_14_P_baseLcm_i8_s7.all (checkPddWitnessRow 14 B_prior_14_P_baseLcm_i8_s7 StagedCellsLow.sharpM_14 lam_14_P_baseLcm_i8_s7 NQ_14_P_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def tables_14_P_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (5 : ℚ) / 8, cells_14_P_baseLcm_i0⟩,
  ⟨(5 : ℚ) / 8, (3 : ℚ) / 4, cells_14_P_baseLcm_i1⟩,
  ⟨(3 : ℚ) / 4, (7 : ℚ) / 8, cells_14_P_baseLcm_i2⟩,
  ⟨(7 : ℚ) / 8, (1 : ℚ), cells_14_P_baseLcm_i3⟩,
  ⟨(1 : ℚ), (9 : ℚ) / 8, cells_14_P_baseLcm_i4⟩,
  ⟨(9 : ℚ) / 8, (5 : ℚ) / 4, cells_14_P_baseLcm_i5⟩,
  ⟨(5 : ℚ) / 4, (11 : ℚ) / 8, cells_14_P_baseLcm_i6⟩,
  ⟨(11 : ℚ) / 8, (3 : ℚ) / 2, cells_14_P_baseLcm_i7⟩,
  ⟨(3 : ℚ) / 2, (7 : ℚ), cells_14_P_baseLcm_i8⟩
]

theorem tables_14_P_baseLcm_cover :
    checkWCover 14 (tables_14_P_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_P_baseLcm_all_ok :
    ∀ t ∈ tables_14_P_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_P_baseLcm) = true := by
  intro t ht
  simp only [tables_14_P_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cells_14_P_baseLcm_i0_ok
  · exact cells_14_P_baseLcm_i1_ok
  · exact cells_14_P_baseLcm_i2_ok
  · exact cells_14_P_baseLcm_i3_ok
  · exact cells_14_P_baseLcm_i4_ok
  · exact cells_14_P_baseLcm_i5_ok
  · exact cells_14_P_baseLcm_i6_ok
  · exact cells_14_P_baseLcm_i7_ok
  · exact cells_14_P_baseLcm_i8_ok

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/p_gt_15`
(`D = 360360`, `B_scen = 333.2061`, `B_target = 333.8968`,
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
    334 1 10 100 modulus_14_P_baseLcm_p_gt_15 primes_14_P_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `P/baseLcm/B211`
(`D = 360360`, `B_scen = 333.2061`, `B_target = 333.8968`,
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
    334 1 10 100 modulus_14_P_baseLcm_B211 primes_14_P_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_P_baseLcm
    StagedCellsLow.strictDmaxCells_ok_14 tables_14_P_baseLcm_cover tables_14_P_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_P_baseLcm

/-! ### `n = 14` (`k = 15`) Track `B` / `baseLcm` (`D = 360360`, `B_scen = 309.6635`, `B_target = 309.682`, `3` intervals) -/

section Track_14_B_baseLcm

def B_scen_14_B_baseLcm : ℚ := (32205 : ℚ) / 104
def B_target_14_B_baseLcm : ℚ := (154841 : ℚ) / 500
theorem B_scen_le_target_14_B_baseLcm : B_scen_14_B_baseLcm ≤ B_target_14_B_baseLcm := by decide +kernel

/-- `B/baseLcm` prime list `p_gt_15` (`61` primes, `[17..337]`). -/
def primes_14_B_baseLcm_p_gt_15 : List ℕ := [
  17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337
]
def NQ_14_B_baseLcm_p_gt_15 : ℕ := 866484758458511256380465739294190294950350147839919206476028363772148327503981282740041959809037086468836911486908512675679326371
def modulus_14_B_baseLcm_p_gt_15 : ℕ := 312246447558109116349264633812054414688308179275593285245701581168931371299334695048201520636784604479910069423422351627807802051053560

theorem primes_14_B_baseLcm_p_gt_15_prod_eq : (primes_14_B_baseLcm_p_gt_15.prod : ℕ) = NQ_14_B_baseLcm_p_gt_15 := by decide +kernel

theorem primes_14_B_baseLcm_p_gt_15_primeCert_ok :
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 310 32 99 10000 modulus_14_B_baseLcm_p_gt_15 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_p_gt_15 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_p_gt_15.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_p_gt_15 310 32 99 10000 modulus_14_B_baseLcm_p_gt_15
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
    checkPrimeCert 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 310 1 31 100 modulus_14_B_baseLcm_B211 = true := by
  decide +kernel

theorem log_mul_prod_gt_14_B_baseLcm_B211 :
    (B_target_14_B_baseLcm : ℝ) < Real.log ((360360 * ∏ q ∈ primes_14_B_baseLcm_B211.toFinset, q : ℕ) : ℝ) :=
  (checkPrimeCert_sound 360360 B_target_14_B_baseLcm primes_14_B_baseLcm_B211 310 1 31 100 modulus_14_B_baseLcm_B211
    primes_14_B_baseLcm_B211_primeCert_ok).2.2.2

def cells_14_B_baseLcm_i0 : List CellRow := [
  ⟨3, 10, 27, (30240 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (7 : ℚ) / 288, (7 : ℚ) / 216, (16 : ℚ) / 261], (21353 : ℚ) / 70, ⟨610, 18, (3 : ℚ) / 35⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (7 : ℚ) / 288, (7 : ℚ) / 216, (16 : ℚ) / 261], (36417 : ℚ) / 118, ⟨617, 18, (14 : ℚ) / 59⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (7 : ℚ) / 288, (7 : ℚ) / 216, (181 : ℚ) / 1266], (16648 : ℚ) / 55, ⟨605, 18, (21 : ℚ) / 55⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (5 : ℚ) / 194, (12 : ℚ) / 161, (16 : ℚ) / 161], (77739 : ℚ) / 260, ⟨597, 18, (129 : ℚ) / 130⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (17 : ℚ) / 350, (25 : ℚ) / 386, (50 : ℚ) / 579], (33211 : ℚ) / 112, ⟨593, 18, (3 : ℚ) / 56⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (14 : ℚ) / 443, (56 : ℚ) / 1329, (28 : ℚ) / 457, (54 : ℚ) / 661], (44083 : ℚ) / 150, ⟨587, 18, (58 : ℚ) / 75⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (6 : ℚ) / 283, (8 : ℚ) / 283, (17 : ℚ) / 451, (28 : ℚ) / 457, (54 : ℚ) / 661], (21627 : ℚ) / 74, ⟨584, 18, (19 : ℚ) / 37⟩⟩,
  ⟨3, 10, 45, (50400 : ℚ) / 481, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225, (1444 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 267, (16 : ℚ) / 801, (11 : ℚ) / 413, (19 : ℚ) / 535, (28 : ℚ) / 457, (54 : ℚ) / 661], (83119 : ℚ) / 286, ⟨581, 18, (36 : ℚ) / 143⟩⟩,
  ⟨4, 9, 135, (1058400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (7 : ℚ) / 288, (7 : ℚ) / 216], (12236 : ℚ) / 41, ⟨596, 18, (36 : ℚ) / 41⟩⟩,
  ⟨4, 9, 375, (2940000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (7 : ℚ) / 288, (7 : ℚ) / 216], (57451 : ℚ) / 188, ⟨611, 18, (17 : ℚ) / 94⟩⟩,
  ⟨4, 9, 625, (4900000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (5 : ℚ) / 194, (19 : ℚ) / 206], (36775 : ℚ) / 122, ⟨602, 18, (53 : ℚ) / 61⟩⟩,
  ⟨4, 9, 441, (3457440 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (13 : ℚ) / 257, (23 : ℚ) / 341], (28757 : ℚ) / 97, ⟨592, 18, (90 : ℚ) / 97⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (14 : ℚ) / 443, (56 : ℚ) / 1329, (16 : ℚ) / 261], (49597 : ℚ) / 168, ⟨590, 18, (37 : ℚ) / 84⟩⟩,
  ⟨4, 9, 525, (4116000 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (6 : ℚ) / 283, (8 : ℚ) / 283, (17 : ℚ) / 451, (16 : ℚ) / 261], (17909 : ℚ) / 61, ⟨587, 18, (11 : ℚ) / 61⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 267, (16 : ℚ) / 801, (11 : ℚ) / 413, (19 : ℚ) / 535, (16 : ℚ) / 261], (43149 : ℚ) / 148, ⟨583, 18, (7 : ℚ) / 74⟩⟩,
  ⟨4, 9, 495, (352800 : ℚ) / 241, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (7 : ℚ) / 649, (15 : ℚ) / 1043, (7 : ℚ) / 365, (19 : ℚ) / 743, (49 : ℚ) / 1437, (16 : ℚ) / 261], (45753 : ℚ) / 158, ⟨579, 18, (12 : ℚ) / 79⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (3 : ℚ) / 383, (4 : ℚ) / 383, (5 : ℚ) / 359, (6 : ℚ) / 323, (8 : ℚ) / 323, (32 : ℚ) / 969, (16 : ℚ) / 261], (20443 : ℚ) / 71, ⟨575, 18, (61 : ℚ) / 71⟩⟩,
  ⟨4, 9, 585, (4586400 : ℚ) / 2651, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025, (33124 : ℚ) / 189225], [(1 : ℚ) / 1590, (4 : ℚ) / 689, (6 : ℚ) / 775, (7 : ℚ) / 678, (11 : ℚ) / 799, (21 : ℚ) / 1144, (7 : ℚ) / 286, (14 : ℚ) / 429, (16 : ℚ) / 261], (43575 : ℚ) / 152, ⟨573, 18, (27 : ℚ) / 76⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (5 : ℚ) / 194], (19710 : ℚ) / 67, ⟨588, 18, (24 : ℚ) / 67⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (5 : ℚ) / 194], (30371 : ℚ) / 102, ⟨595, 18, (26 : ℚ) / 51⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031, (19 : ℚ) / 335], (58087 : ℚ) / 198, ⟨586, 18, (73 : ℚ) / 99⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (14 : ℚ) / 443, (56 : ℚ) / 1329], (21711 : ℚ) / 74, ⟨586, 18, (29 : ℚ) / 37⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (6 : ℚ) / 283, (8 : ℚ) / 283, (17 : ℚ) / 451], (11717 : ℚ) / 40, ⟨585, 18, (17 : ℚ) / 20⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 267, (16 : ℚ) / 801, (11 : ℚ) / 413, (19 : ℚ) / 535], (52951 : ℚ) / 182, ⟨581, 18, (80 : ℚ) / 91⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (7 : ℚ) / 649, (15 : ℚ) / 1043, (7 : ℚ) / 365, (19 : ℚ) / 743, (49 : ℚ) / 1437], (27163 : ℚ) / 94, ⟨577, 18, (44 : ℚ) / 47⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (3 : ℚ) / 383, (4 : ℚ) / 383, (5 : ℚ) / 359, (6 : ℚ) / 323, (8 : ℚ) / 323, (32 : ℚ) / 969], (35003 : ℚ) / 122, ⟨573, 18, (50 : ℚ) / 61⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (4 : ℚ) / 689, (6 : ℚ) / 775, (7 : ℚ) / 678, (11 : ℚ) / 799, (21 : ℚ) / 1144, (7 : ℚ) / 286, (14 : ℚ) / 429], (31551 : ℚ) / 110, ⟨573, 18, (36 : ℚ) / 55⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031], (55789 : ℚ) / 194, ⟨575, 18, (14 : ℚ) / 97⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 611, (8 : ℚ) / 611, (18 : ℚ) / 1031], (16745 : ℚ) / 58, ⟨577, 18, (12 : ℚ) / 29⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372, (8 : ℚ) / 187], (67387 : ℚ) / 232, ⟨580, 18, (107 : ℚ) / 116⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (2 : ℚ) / 83, (8 : ℚ) / 249], (17267 : ℚ) / 60, ⟨575, 18, (17 : ℚ) / 30⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (6 : ℚ) / 373, (8 : ℚ) / 373, (24 : ℚ) / 839], (11153 : ℚ) / 39, ⟨571, 18, (37 : ℚ) / 39⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (7 : ℚ) / 621, (15 : ℚ) / 998, (10 : ℚ) / 499, (26 : ℚ) / 973], (29824 : ℚ) / 105, ⟨568, 18, (8 : ℚ) / 105⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (16 : ℚ) / 2001, (9 : ℚ) / 844, (3 : ℚ) / 211, (4 : ℚ) / 211, (5 : ℚ) / 194], (39441 : ℚ) / 140, ⟨563, 18, (31 : ℚ) / 70⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025, (6724 : ℚ) / 81225], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433, (5 : ℚ) / 194], (6769 : ℚ) / 24, ⟨564, 18, (1 : ℚ) / 12⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372], (22049 : ℚ) / 80, ⟨551, 18, (9 : ℚ) / 40⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (5 : ℚ) / 372], (55989 : ℚ) / 196, ⟨571, 18, (31 : ℚ) / 98⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403, (7 : ℚ) / 230], (12291 : ℚ) / 44, ⟨558, 18, (15 : ℚ) / 22⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (1 : ℚ) / 25, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (5 : ℚ) / 289, (20 : ℚ) / 867], (42735 : ℚ) / 152, ⟨562, 18, (23 : ℚ) / 76⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (14 : ℚ) / 1217, (41 : ℚ) / 2673, (164 : ℚ) / 8019], (23459 : ℚ) / 84, ⟨558, 18, (23 : ℚ) / 42⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (16 : ℚ) / 2001, (9 : ℚ) / 844, (3 : ℚ) / 211, (4 : ℚ) / 211], (23552 : ℚ) / 85, ⟨554, 18, (14 : ℚ) / 85⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25, (23716 : ℚ) / 416025], [(1 : ℚ) / 1590, (9 : ℚ) / 1540, (3 : ℚ) / 385, (4 : ℚ) / 385, (6 : ℚ) / 433, (8 : ℚ) / 433], (3043 : ℚ) / 11, ⟨553, 18, (3 : ℚ) / 11⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403], (27107 : ℚ) / 100, ⟨542, 18, (7 : ℚ) / 50⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (4 : ℚ) / 403], (47913 : ℚ) / 176, ⟨544, 18, (41 : ℚ) / 88⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301, (5 : ℚ) / 214], (12770 : ℚ) / 47, ⟨543, 18, (19 : ℚ) / 47⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (13 : ℚ) / 1002, (5 : ℚ) / 289], (43007 : ℚ) / 156, ⟨551, 18, (29 : ℚ) / 78⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (1 : ℚ) / 118, (2 : ℚ) / 177, (8 : ℚ) / 531], (4097 : ℚ) / 15, ⟨546, 18, (4 : ℚ) / 15⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225, (1 : ℚ) / 25], [(1 : ℚ) / 1590, (3 : ℚ) / 494, (2 : ℚ) / 247, (8 : ℚ) / 741, (11 : ℚ) / 764], (28291 : ℚ) / 104, ⟨544, 18, (3 : ℚ) / 52⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301], (27279 : ℚ) / 106, ⟨514, 18, (37 : ℚ) / 53⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (4 : ℚ) / 771, (9 : ℚ) / 1301], (9724 : ℚ) / 37, ⟨525, 18, (23 : ℚ) / 37⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (8 : ℚ) / 475], (9726 : ℚ) / 37, ⟨525, 18, (27 : ℚ) / 37⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (14 : ℚ) / 1527, (5 : ℚ) / 409], (119765 : ℚ) / 456, ⟨525, 18, (65 : ℚ) / 228⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (13924 : ℚ) / 837225, (484 : ℚ) / 18225], [(1 : ℚ) / 1590, (5 : ℚ) / 793, (13 : ℚ) / 1546, (21 : ℚ) / 1873], (20380 : ℚ) / 77, ⟨529, 18, (27 : ℚ) / 77⟩⟩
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
  ⟨3, 10, 27, (529200 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (49 : ℚ) / 1373, (66 : ℚ) / 1387], (17447 : ℚ) / 57, ⟨612, 18, (10 : ℚ) / 57⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (49 : ℚ) / 1373, (66 : ℚ) / 1387], (32205 : ℚ) / 104, ⟨619, 18, (17 : ℚ) / 52⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (1 : ℚ) / 27, (30 : ℚ) / 253], (24241 : ℚ) / 80, ⟨606, 18, (1 : ℚ) / 40⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (4 : ℚ) / 25, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (79 : ℚ) / 1184, (79 : ℚ) / 888], (52959 : ℚ) / 176, ⟨601, 18, (71 : ℚ) / 88⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (7396 : ℚ) / 65025, (4 : ℚ) / 25, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (14 : ℚ) / 321, (31 : ℚ) / 533, (124 : ℚ) / 1599], (30451 : ℚ) / 102, ⟨597, 18, (4 : ℚ) / 51⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (19 : ℚ) / 637, (7 : ℚ) / 176, (7 : ℚ) / 132, (11 : ℚ) / 152], (69793 : ℚ) / 236, ⟨591, 18, (55 : ℚ) / 118⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (21 : ℚ) / 1007, (28 : ℚ) / 1007, (37 : ℚ) / 998, (61 : ℚ) / 1234, (11 : ℚ) / 152], (6166 : ℚ) / 21, ⟨587, 18, (5 : ℚ) / 21⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 471, (9 : ℚ) / 454, (6 : ℚ) / 227, (49 : ℚ) / 1373, (66 : ℚ) / 1387, (11 : ℚ) / 152], (9913 : ℚ) / 34, ⟨583, 18, (2 : ℚ) / 17⟩⟩,
  ⟨4, 9, 135, (2116800 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (1 : ℚ) / 27], (48545 : ℚ) / 162, ⟨599, 18, (26 : ℚ) / 81⟩⟩,
  ⟨4, 9, 375, (5880000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (1 : ℚ) / 27], (76703 : ℚ) / 250, ⟨613, 18, (78 : ℚ) / 125⟩⟩,
  ⟨4, 9, 625, (9800000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (114 : ℚ) / 1369], (20416 : ℚ) / 67, ⟨609, 18, (29 : ℚ) / 67⟩⟩,
  ⟨4, 9, 441, (6914880 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (11 : ℚ) / 240, (11 : ℚ) / 180], (41973 : ℚ) / 140, ⟨599, 18, (43 : ℚ) / 70⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (19 : ℚ) / 637, (7 : ℚ) / 176, (7 : ℚ) / 132], (43571 : ℚ) / 146, ⟨596, 18, (63 : ℚ) / 73⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (21 : ℚ) / 1007, (28 : ℚ) / 1007, (37 : ℚ) / 998, (61 : ℚ) / 1234], (18668 : ℚ) / 63, ⟨592, 18, (40 : ℚ) / 63⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 471, (9 : ℚ) / 454, (6 : ℚ) / 227, (49 : ℚ) / 1373, (66 : ℚ) / 1387], (24683 : ℚ) / 84, ⟨587, 18, (29 : ℚ) / 42⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (5 : ℚ) / 484, (5 : ℚ) / 363, (9 : ℚ) / 490, (6 : ℚ) / 245, (49 : ℚ) / 1373, (66 : ℚ) / 1387], (19509 : ℚ) / 67, ⟨582, 18, (24 : ℚ) / 67⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085, (10 : ℚ) / 423, (49 : ℚ) / 1373, (66 : ℚ) / 1387], (35969 : ℚ) / 124, ⟨580, 18, (9 : ℚ) / 62⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (4 : ℚ) / 25], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815, (10 : ℚ) / 423, (49 : ℚ) / 1373, (66 : ℚ) / 1387], (13309 : ℚ) / 46, ⟨578, 18, (15 : ℚ) / 23⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423], (19953 : ℚ) / 67, ⟨595, 18, (41 : ℚ) / 67⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423], (16576 : ℚ) / 55, ⟨602, 18, (42 : ℚ) / 55⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (21 : ℚ) / 346], (159203 : ℚ) / 538, ⟨591, 18, (224 : ℚ) / 269⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (11 : ℚ) / 336, (11 : ℚ) / 252], (16244 : ℚ) / 55, ⟨590, 18, (38 : ℚ) / 55⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (4 : ℚ) / 185, (16 : ℚ) / 555, (64 : ℚ) / 1665], (38867 : ℚ) / 132, ⟨588, 18, (59 : ℚ) / 66⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 471, (9 : ℚ) / 454, (6 : ℚ) / 227, (1 : ℚ) / 27], (9937 : ℚ) / 34, ⟨584, 18, (9 : ℚ) / 17⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (5 : ℚ) / 484, (5 : ℚ) / 363, (9 : ℚ) / 490, (6 : ℚ) / 245, (1 : ℚ) / 27], (38227 : ℚ) / 132, ⟨579, 18, (13 : ℚ) / 66⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085, (10 : ℚ) / 423, (1 : ℚ) / 27], (7202 : ℚ) / 25, ⟨576, 18, (4 : ℚ) / 25⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815, (10 : ℚ) / 423, (1 : ℚ) / 27], (91167 : ℚ) / 316, ⟨577, 18, (1 : ℚ) / 158⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432], (30803 : ℚ) / 106, ⟨581, 18, (10 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432], (14003 : ℚ) / 48, ⟨583, 18, (11 : ℚ) / 24⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (12 : ℚ) / 305], (62221 : ℚ) / 212, ⟨586, 18, (105 : ℚ) / 106⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (1 : ℚ) / 45, (4 : ℚ) / 135], (44791 : ℚ) / 154, ⟨581, 18, (54 : ℚ) / 77⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 471, (9 : ℚ) / 454, (6 : ℚ) / 227], (42207 : ℚ) / 146, ⟨578, 18, (13 : ℚ) / 73⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (5 : ℚ) / 484, (5 : ℚ) / 363, (9 : ℚ) / 490, (6 : ℚ) / 245], (43545 : ℚ) / 152, ⟨572, 18, (73 : ℚ) / 76⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085, (10 : ℚ) / 423], (5691 : ℚ) / 20, ⟨569, 18, (1 : ℚ) / 10⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815, (10 : ℚ) / 423], (34223 : ℚ) / 120, ⟨570, 18, (23 : ℚ) / 60⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121], (32255 : ℚ) / 116, ⟨556, 18, (7 : ℚ) / 58⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121], (19015 : ℚ) / 66, ⟨576, 18, (7 : ℚ) / 33⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (11 : ℚ) / 390], (39453 : ℚ) / 140, ⟨563, 18, (43 : ℚ) / 70⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (11 : ℚ) / 685, (10 : ℚ) / 467], (17870 : ℚ) / 63, ⟨567, 18, (19 : ℚ) / 63⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (9 : ℚ) / 854, (6 : ℚ) / 427, (8 : ℚ) / 427], (32047 : ℚ) / 114, ⟨562, 18, (13 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085], (44689 : ℚ) / 160, ⟨558, 18, (49 : ℚ) / 80⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815], (99947 : ℚ) / 358, ⟨558, 18, (65 : ℚ) / 179⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755], (72619 : ℚ) / 266, ⟨546, 18, (1 : ℚ) / 133⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755], (1645 : ℚ) / 6, ⟨548, 18, (1 : ℚ) / 3⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (17 : ℚ) / 781], (15051 : ℚ) / 55, ⟨547, 18, (17 : ℚ) / 55⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (13 : ℚ) / 1099, (5 : ℚ) / 317], (13849 : ℚ) / 50, ⟨553, 18, (24 : ℚ) / 25⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 639, (13 : ℚ) / 1246, (17 : ℚ) / 1222], (75847 : ℚ) / 276, ⟨549, 18, (85 : ℚ) / 138⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (3 : ℚ) / 530, (2 : ℚ) / 265, (8 : ℚ) / 795, (17 : ℚ) / 1267], (552931 : ℚ) / 2018, ⟨547, 18, (1008 : ℚ) / 1009⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704], (9317 : ℚ) / 36, ⟨517, 18, (11 : ℚ) / 18⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704], (22727 : ℚ) / 86, ⟨528, 18, (23 : ℚ) / 43⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (6 : ℚ) / 397], (16081 : ℚ) / 61, ⟨527, 18, (15 : ℚ) / 61⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 593, (18 : ℚ) / 1601], (38517 : ℚ) / 146, ⟨527, 18, (46 : ℚ) / 73⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (8 : ℚ) / 1359, (32 : ℚ) / 4077, (74 : ℚ) / 7071], (15435 : ℚ) / 58, ⟨532, 18, (7 : ℚ) / 29⟩⟩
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

def prevCells_14_B_baseLcm_i1_s2 : List CellRow := [
  ⟨3, 10, 27, (529200 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 1105, (6 : ℚ) / 1243, (8 : ℚ) / 1243, (17 : ℚ) / 1981, (13 : ℚ) / 1136, (13 : ℚ) / 852, (13 : ℚ) / 639, (22 : ℚ) / 811, (88 : ℚ) / 2433], (16552 : ℚ) / 53, ⟨624, 18, (32 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (4 : ℚ) / 1105, (6 : ℚ) / 1243, (8 : ℚ) / 1243, (17 : ℚ) / 1981, (13 : ℚ) / 1136, (13 : ℚ) / 852, (13 : ℚ) / 639, (22 : ℚ) / 811, (88 : ℚ) / 2433], (15478 : ℚ) / 49, ⟨631, 18, (37 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (1 : ℚ) / 27, (17 : ℚ) / 175], (14916 : ℚ) / 49, ⟨608, 18, (40 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (13 : ℚ) / 226, (26 : ℚ) / 339], (15755 : ℚ) / 52, ⟨605, 18, (25 : ℚ) / 26⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (7396 : ℚ) / 65025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (3 : ℚ) / 86, (2 : ℚ) / 43, (13 : ℚ) / 170], (29573 : ℚ) / 98, ⟨603, 18, (26 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (3 : ℚ) / 127, (4 : ℚ) / 127, (16 : ℚ) / 381, (13 : ℚ) / 170], (40233 : ℚ) / 134, ⟨600, 18, (33 : ℚ) / 67⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (7 : ℚ) / 414, (14 : ℚ) / 621, (15 : ℚ) / 499, (19 : ℚ) / 474, (13 : ℚ) / 170], (24809041 : ℚ) / 82944, ⟨598, 20, (8785 : ℚ) / 41472⟩⟩,
  ⟨3, 10, 45, (882000 : ℚ) / 13429, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900, (3844 : ℚ) / 18225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 568, (6 : ℚ) / 365, (8 : ℚ) / 365, (23 : ℚ) / 787, (62 : ℚ) / 1591, (13 : ℚ) / 170], (27407 : ℚ) / 92, ⟨595, 18, (37 : ℚ) / 46⟩⟩,
  ⟨4, 9, 135, (2116800 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (1 : ℚ) / 27], (48545 : ℚ) / 162, ⟨599, 18, (26 : ℚ) / 81⟩⟩,
  ⟨4, 9, 375, (5880000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (1 : ℚ) / 27], (76703 : ℚ) / 250, ⟨613, 18, (78 : ℚ) / 125⟩⟩,
  ⟨4, 9, 625, (9800000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423, (19 : ℚ) / 329], (24275 : ℚ) / 79, ⟨614, 18, (44 : ℚ) / 79⟩⟩,
  ⟨4, 9, 441, (6914880 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (3 : ℚ) / 86, (2 : ℚ) / 43], (18825 : ℚ) / 62, ⟨607, 18, (8 : ℚ) / 31⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (3 : ℚ) / 127, (4 : ℚ) / 127, (16 : ℚ) / 381], (37613 : ℚ) / 124, ⟨606, 18, (41 : ℚ) / 62⟩⟩,
  ⟨4, 9, 525, (8232000 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (7 : ℚ) / 414, (14 : ℚ) / 621, (15 : ℚ) / 499, (19 : ℚ) / 474], (39889 : ℚ) / 132, ⟨604, 18, (25 : ℚ) / 66⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 568, (6 : ℚ) / 365, (8 : ℚ) / 365, (23 : ℚ) / 787, (62 : ℚ) / 1591], (40277 : ℚ) / 134, ⟨601, 18, (10 : ℚ) / 67⟩⟩,
  ⟨4, 9, 495, (7761600 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (8 : ℚ) / 889, (3 : ℚ) / 250, (2 : ℚ) / 125, (8 : ℚ) / 375, (13 : ℚ) / 457, (11 : ℚ) / 290], (31611 : ℚ) / 106, ⟨596, 18, (23 : ℚ) / 53⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (3 : ℚ) / 452, (1 : ℚ) / 113, (4 : ℚ) / 339, (9 : ℚ) / 572, (3 : ℚ) / 143, (4 : ℚ) / 143, (16 : ℚ) / 429], (46381 : ℚ) / 156, ⟨594, 18, (49 : ℚ) / 78⟩⟩,
  ⟨4, 9, 585, (9172800 : ℚ) / 6169, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025, (121 : ℚ) / 900], [(1 : ℚ) / 1590, (5 : ℚ) / 1008, (5 : ℚ) / 756, (5 : ℚ) / 567, (20 : ℚ) / 1701, (9 : ℚ) / 574, (6 : ℚ) / 287, (8 : ℚ) / 287, (10 : ℚ) / 269], (18701 : ℚ) / 63, ⟨593, 18, (43 : ℚ) / 63⟩⟩,
  ⟨5, 8, 1875, (3675000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423], (19953 : ℚ) / 67, ⟨595, 18, (41 : ℚ) / 67⟩⟩,
  ⟨5, 8, 3125, (6125000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (10 : ℚ) / 423], (16576 : ℚ) / 55, ⟨602, 18, (42 : ℚ) / 55⟩⟩,
  ⟨5, 8, 3675, (7203000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432, (21 : ℚ) / 346], (159203 : ℚ) / 538, ⟨591, 18, (224 : ℚ) / 269⟩⟩,
  ⟨5, 8, 5145, (10084200 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (11 : ℚ) / 336, (11 : ℚ) / 252], (16244 : ℚ) / 55, ⟨590, 18, (38 : ℚ) / 55⟩⟩,
  ⟨5, 8, 6075, (11907000 : ℚ) / 517, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (4 : ℚ) / 185, (16 : ℚ) / 555, (64 : ℚ) / 1665], (38867 : ℚ) / 132, ⟨588, 18, (59 : ℚ) / 66⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 471, (9 : ℚ) / 454, (6 : ℚ) / 227, (1 : ℚ) / 27], (9937 : ℚ) / 34, ⟨584, 18, (9 : ℚ) / 17⟩⟩,
  ⟨5, 8, 5775, (1029000 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (5 : ℚ) / 484, (5 : ℚ) / 363, (9 : ℚ) / 490, (6 : ℚ) / 245, (1 : ℚ) / 27], (38227 : ℚ) / 132, ⟨579, 18, (13 : ℚ) / 66⟩⟩,
  ⟨5, 8, 6435, (1146600 : ℚ) / 47, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085, (10 : ℚ) / 423, (1 : ℚ) / 27], (7202 : ℚ) / 25, ⟨576, 18, (4 : ℚ) / 25⟩⟩,
  ⟨5, 8, 7605, (14905800 : ℚ) / 517, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225, (7396 : ℚ) / 65025], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815, (10 : ℚ) / 423, (1 : ℚ) / 27], (91167 : ℚ) / 316, ⟨577, 18, (1 : ℚ) / 158⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432], (30803 : ℚ) / 106, ⟨581, 18, (10 : ℚ) / 53⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 768, (7 : ℚ) / 576, (7 : ℚ) / 432], (14003 : ℚ) / 48, ⟨583, 18, (11 : ℚ) / 24⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121, (12 : ℚ) / 305], (62221 : ℚ) / 212, ⟨586, 18, (105 : ℚ) / 106⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (1 : ℚ) / 45, (4 : ℚ) / 135], (44791 : ℚ) / 154, ⟨581, 18, (54 : ℚ) / 77⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 471, (9 : ℚ) / 454, (6 : ℚ) / 227], (42207 : ℚ) / 146, ⟨578, 18, (13 : ℚ) / 73⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (5 : ℚ) / 484, (5 : ℚ) / 363, (9 : ℚ) / 490, (6 : ℚ) / 245], (43545 : ℚ) / 152, ⟨572, 18, (73 : ℚ) / 76⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085, (10 : ℚ) / 423], (5691 : ℚ) / 20, ⟨569, 18, (1 : ℚ) / 10⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225, (324 : ℚ) / 4225], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815, (10 : ℚ) / 423], (34223 : ℚ) / 120, ⟨570, 18, (23 : ℚ) / 60⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121], (32255 : ℚ) / 116, ⟨556, 18, (7 : ℚ) / 58⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (14 : ℚ) / 1121], (19015 : ℚ) / 66, ⟨576, 18, (7 : ℚ) / 33⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755, (11 : ℚ) / 390], (39453 : ℚ) / 140, ⟨563, 18, (43 : ℚ) / 70⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (11 : ℚ) / 685, (10 : ℚ) / 467], (17870 : ℚ) / 63, ⟨567, 18, (19 : ℚ) / 63⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (9 : ℚ) / 854, (6 : ℚ) / 427, (8 : ℚ) / 427], (32047 : ℚ) / 114, ⟨562, 18, (13 : ℚ) / 57⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 677, (11 : ℚ) / 1117, (7 : ℚ) / 533, (19 : ℚ) / 1085], (44689 : ℚ) / 160, ⟨558, 18, (49 : ℚ) / 80⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225, (1444 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 184, (1 : ℚ) / 138, (2 : ℚ) / 207, (8 : ℚ) / 621, (14 : ℚ) / 815], (99947 : ℚ) / 358, ⟨558, 18, (65 : ℚ) / 179⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755], (72619 : ℚ) / 266, ⟨546, 18, (1 : ℚ) / 133⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 755], (1645 : ℚ) / 6, ⟨548, 18, (1 : ℚ) / 3⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (17 : ℚ) / 781], (15051 : ℚ) / 55, ⟨547, 18, (17 : ℚ) / 55⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (13 : ℚ) / 1099, (5 : ℚ) / 317], (13849 : ℚ) / 50, ⟨553, 18, (24 : ℚ) / 25⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 639, (13 : ℚ) / 1246, (17 : ℚ) / 1222], (75847 : ℚ) / 276, ⟨549, 18, (85 : ℚ) / 138⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225, (20164 : ℚ) / 540225], [(1 : ℚ) / 1590, (3 : ℚ) / 530, (2 : ℚ) / 265, (8 : ℚ) / 795, (17 : ℚ) / 1267], (552931 : ℚ) / 2018, ⟨547, 18, (1008 : ℚ) / 1009⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704], (9317 : ℚ) / 36, ⟨517, 18, (11 : ℚ) / 18⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704], (22727 : ℚ) / 86, ⟨528, 18, (23 : ℚ) / 43⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (6 : ℚ) / 397], (16081 : ℚ) / 61, ⟨527, 18, (15 : ℚ) / 61⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 593, (18 : ℚ) / 1601], (38517 : ℚ) / 146, ⟨527, 18, (46 : ℚ) / 73⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (676 : ℚ) / 27225], [(1 : ℚ) / 1590, (8 : ℚ) / 1359, (32 : ℚ) / 4077, (74 : ℚ) / 7071], (15435 : ℚ) / 58, ⟨532, 18, (7 : ℚ) / 29⟩⟩
]

theorem prevCells_14_B_baseLcm_i1_s2_ok_p1 :
    (prevCells_14_B_baseLcm_i1_s2.take 26).all (checkCellRow 14 ((15478 : ℚ) / 49)) = true := by
  decide +kernel

theorem prevCells_14_B_baseLcm_i1_s2_ok_p2 :
    (prevCells_14_B_baseLcm_i1_s2.drop 26).all (checkCellRow 14 ((15478 : ℚ) / 49)) = true := by
  decide +kernel

theorem prevCells_14_B_baseLcm_i1_s2_ok :
    prevCells_14_B_baseLcm_i1_s2.all (checkCellRow 14 ((15478 : ℚ) / 49)) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_B_baseLcm_i1_s2 (checkCellRow 14 ((15478 : ℚ) / 49)) prevCells_14_B_baseLcm_i1_s2_ok_p1 prevCells_14_B_baseLcm_i1_s2_ok_p2

def lam_14_B_baseLcm_i1_s2 : List (ℕ × ℚ) := [(3, (21271339364106136932599 : ℚ)), (4, (3575707306390385453121 : ℚ)), (5, (1032499070234305829929 : ℚ)), (6, (258601617039592897398 : ℚ)), (7, (91570408656642730882 : ℚ)), (8, (14127848706226063982 : ℚ)), (9, (2242762496263525924 : ℚ))]

theorem lam_14_B_baseLcm_i1_s2_ok_p1_p1 :
    ((prevCells_14_B_baseLcm_i1_s2.take 26).take 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s2_ok_p1_p2 :
    ((prevCells_14_B_baseLcm_i1_s2.take 26).drop 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s2_ok_p1 :
    (prevCells_14_B_baseLcm_i1_s2.take 26).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_B_baseLcm_i1_s2.take 26) (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) lam_14_B_baseLcm_i1_s2_ok_p1_p1 lam_14_B_baseLcm_i1_s2_ok_p1_p2

theorem lam_14_B_baseLcm_i1_s2_ok_p2_p1 :
    ((prevCells_14_B_baseLcm_i1_s2.drop 26).take 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s2_ok_p2_p2 :
    ((prevCells_14_B_baseLcm_i1_s2.drop 26).drop 13).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true := by
  decide +kernel

theorem lam_14_B_baseLcm_i1_s2_ok_p2 :
    (prevCells_14_B_baseLcm_i1_s2.drop 26).all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true :=
  StagedCells.list_all_of_split 13 (prevCells_14_B_baseLcm_i1_s2.drop 26) (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) lam_14_B_baseLcm_i1_s2_ok_p2_p1 lam_14_B_baseLcm_i1_s2_ok_p2_p2

theorem lam_14_B_baseLcm_i1_s2_ok :
    prevCells_14_B_baseLcm_i1_s2.all (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) = true :=
  StagedCells.list_all_of_split 26 prevCells_14_B_baseLcm_i1_s2 (checkCellLambdaRow lam_14_B_baseLcm_i1_s2) lam_14_B_baseLcm_i1_s2_ok_p1 lam_14_B_baseLcm_i1_s2_ok_p2

def B_prior_14_B_baseLcm_i1_s2 : ℚ := (15478 : ℚ) / 49

def pdW_14_B_baseLcm_i1_s2 : List PddWitness := [
  ⟨10, 2, 10, (3639 : ℚ), ⟨627, 18, (34 : ℚ) / 47⟩, 316, 1, 12, 100⟩,
  ⟨10, 3, 10, (6980 : ℚ), ⟨617, 20, (3012031 : ℚ) / 3012608⟩, 316, 1, 12, 100⟩,
  ⟨10, 4, 10, (19000 : ℚ), ⟨613, 18, (27 : ℚ) / 79⟩, 316, 1, 12, 100⟩,
  ⟨11, 2, 6, (3851 : ℚ), ⟨627, 18, (5 : ℚ) / 28⟩, 316, 1, 12, 100⟩,
  ⟨11, 3, 6, (8450 : ℚ), ⟨617, 18, (94 : ℚ) / 95⟩, 316, 1, 12, 100⟩
]

theorem pdW_14_B_baseLcm_i1_s2_ok :
    pdW_14_B_baseLcm_i1_s2.all (checkPddWitnessRow 14 B_prior_14_B_baseLcm_i1_s2 StagedCellsLow.sharpM_14 lam_14_B_baseLcm_i1_s2 NQ_14_B_baseLcm_p_gt_15 facsBase_14) = true := by
  decide +kernel

def cells_14_B_baseLcm_i2 : List CellRow := [
  ⟨3, 10, 27, (20160 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (9 : ℚ) / 443, (12 : ℚ) / 443, (9 : ℚ) / 181], (22933 : ℚ) / 75, ⟨611, 18, (41 : ℚ) / 75⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (9 : ℚ) / 443, (12 : ℚ) / 443, (9 : ℚ) / 181], (32791 : ℚ) / 106, ⟨618, 18, (37 : ℚ) / 53⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (9 : ℚ) / 443, (12 : ℚ) / 443, (37 : ℚ) / 273], (30233 : ℚ) / 100, ⟨604, 18, (33 : ℚ) / 50⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (31684 : ℚ) / 216225, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (22 : ℚ) / 1013, (17 : ℚ) / 246, (34 : ℚ) / 369], (35165 : ℚ) / 118, ⟨596, 18, (1 : ℚ) / 59⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (196 : ℚ) / 2025, (31684 : ℚ) / 216225, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (34 : ℚ) / 817, (46 : ℚ) / 829, (20 : ℚ) / 233], (12706 : ℚ) / 43, ⟨590, 18, (42 : ℚ) / 43⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (15 : ℚ) / 1291, (19 : ℚ) / 716, (19 : ℚ) / 537, (9 : ℚ) / 181, (20 : ℚ) / 233], (35468 : ℚ) / 121, ⟨586, 18, (30 : ℚ) / 121⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (9 : ℚ) / 503, (12 : ℚ) / 503, (16 : ℚ) / 503, (9 : ℚ) / 181, (20 : ℚ) / 233], (14288 : ℚ) / 49, ⟨583, 18, (9 : ℚ) / 49⟩⟩,
  ⟨3, 10, 45, (33600 : ℚ) / 1151, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225, (8836 : ℚ) / 38025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (5 : ℚ) / 399, (13 : ℚ) / 778, (17 : ℚ) / 763, (62 : ℚ) / 2087, (9 : ℚ) / 181, (20 : ℚ) / 233], (315283 : ℚ) / 1090, ⟨578, 18, (273 : ℚ) / 545⟩⟩,
  ⟨4, 9, 135, (378000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (9 : ℚ) / 443, (12 : ℚ) / 443], (32495 : ℚ) / 108, ⟨601, 18, (41 : ℚ) / 54⟩⟩,
  ⟨4, 9, 375, (1050000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (9 : ℚ) / 443, (12 : ℚ) / 443], (9857 : ℚ) / 32, ⟨616, 18, (1 : ℚ) / 16⟩⟩,
  ⟨4, 9, 625, (1750000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (22 : ℚ) / 1013, (19 : ℚ) / 252], (11855 : ℚ) / 39, ⟨607, 18, (37 : ℚ) / 39⟩⟩,
  ⟨4, 9, 441, (1234800 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (34 : ℚ) / 817, (46 : ℚ) / 829], (18845 : ℚ) / 63, ⟨598, 18, (16 : ℚ) / 63⟩⟩,
  ⟨4, 9, 525, (1470000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (15 : ℚ) / 1291, (19 : ℚ) / 716, (19 : ℚ) / 537, (9 : ℚ) / 181], (17879 : ℚ) / 60, ⟨595, 18, (29 : ℚ) / 30⟩⟩,
  ⟨4, 9, 525, (1470000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (9 : ℚ) / 503, (12 : ℚ) / 503, (16 : ℚ) / 503, (9 : ℚ) / 181], (24309 : ℚ) / 82, ⟨592, 18, (37 : ℚ) / 41⟩⟩,
  ⟨4, 9, 495, (1386000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (5 : ℚ) / 399, (13 : ℚ) / 778, (17 : ℚ) / 763, (62 : ℚ) / 2087, (9 : ℚ) / 181], (12629 : ℚ) / 43, ⟨587, 18, (17 : ℚ) / 43⟩⟩,
  ⟨4, 9, 495, (1386000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (4 : ℚ) / 443, (16 : ℚ) / 1329, (7 : ℚ) / 436, (7 : ℚ) / 327, (28 : ℚ) / 981, (9 : ℚ) / 181], (45473 : ℚ) / 156, ⟨582, 18, (77 : ℚ) / 78⟩⟩,
  ⟨4, 9, 585, (1638000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (4 : ℚ) / 605, (7 : ℚ) / 794, (14 : ℚ) / 1191, (5 : ℚ) / 319, (13 : ℚ) / 622, (17 : ℚ) / 610, (9 : ℚ) / 181], (1163 : ℚ) / 4, ⟨581, 18, (1 : ℚ) / 2⟩⟩,
  ⟨4, 9, 585, (1638000 : ℚ) / 2159, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025, (31684 : ℚ) / 216225], [(1 : ℚ) / 1590, (5 : ℚ) / 1013, (10 : ℚ) / 1519, (13 : ℚ) / 1481, (25 : ℚ) / 2136, (25 : ℚ) / 1602, (50 : ℚ) / 2403, (45 : ℚ) / 1622, (9 : ℚ) / 181], (12484 : ℚ) / 43, ⟨580, 18, (28 : ℚ) / 43⟩⟩,
  ⟨5, 8, 1875, (49000000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (22 : ℚ) / 1013], (40585 : ℚ) / 136, ⟨596, 18, (57 : ℚ) / 68⟩⟩,
  ⟨5, 8, 3125, (245000000 : ℚ) / 30237, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (22 : ℚ) / 1013], (57983 : ℚ) / 192, ⟨603, 18, (95 : ℚ) / 96⟩⟩,
  ⟨5, 8, 3675, (96040000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669, (10 : ℚ) / 211], (145857 : ℚ) / 490, ⟨595, 18, (82 : ℚ) / 245⟩⟩,
  ⟨5, 8, 5145, (134456000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (15 : ℚ) / 1291, (19 : ℚ) / 716, (19 : ℚ) / 537], (94105 : ℚ) / 316, ⟨595, 18, (95 : ℚ) / 158⟩⟩,
  ⟨5, 8, 6075, (158760000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (9 : ℚ) / 503, (12 : ℚ) / 503, (16 : ℚ) / 503], (43425 : ℚ) / 146, ⟨594, 18, (63 : ℚ) / 73⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (5 : ℚ) / 399, (13 : ℚ) / 778, (17 : ℚ) / 763, (62 : ℚ) / 2087], (10021 : ℚ) / 34, ⟨589, 18, (8 : ℚ) / 17⟩⟩,
  ⟨5, 8, 5775, (150920000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (4 : ℚ) / 443, (16 : ℚ) / 1329, (7 : ℚ) / 436, (7 : ℚ) / 327, (28 : ℚ) / 981], (32471 : ℚ) / 111, ⟨585, 18, (7 : ℚ) / 111⟩⟩,
  ⟨5, 8, 6435, (168168000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (4 : ℚ) / 605, (7 : ℚ) / 794, (14 : ℚ) / 1191, (5 : ℚ) / 319, (13 : ℚ) / 622, (17 : ℚ) / 610], (79837 : ℚ) / 274, ⟨582, 18, (103 : ℚ) / 137⟩⟩,
  ⟨5, 8, 7605, (198744000 : ℚ) / 10079, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225, (196 : ℚ) / 2025], [(1 : ℚ) / 1590, (5 : ℚ) / 1013, (10 : ℚ) / 1519, (13 : ℚ) / 1481, (25 : ℚ) / 2136, (25 : ℚ) / 1602, (50 : ℚ) / 2403, (45 : ℚ) / 1622], (26583 : ℚ) / 91, ⟨584, 18, (22 : ℚ) / 91⟩⟩,
  ⟨6, 7, 21875, (85750000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669], (82703 : ℚ) / 282, ⟨586, 18, (77 : ℚ) / 141⟩⟩,
  ⟨6, 7, 25725, (100842000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (5 : ℚ) / 446, (10 : ℚ) / 669], (22375 : ℚ) / 76, ⟨588, 18, (31 : ℚ) / 38⟩⟩,
  ⟨6, 7, 84035, (329417200 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (15 : ℚ) / 1291, (12 : ℚ) / 331], (18367 : ℚ) / 62, ⟨592, 18, (15 : ℚ) / 31⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (11 : ℚ) / 536, (11 : ℚ) / 402], (55203 : ℚ) / 188, ⟨587, 18, (25 : ℚ) / 94⟩⟩,
  ⟨6, 7, 76545, (300056400 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (25 : ℚ) / 1851, (17 : ℚ) / 944, (11 : ℚ) / 458], (37261 : ℚ) / 128, ⟨582, 18, (13 : ℚ) / 64⟩⟩,
  ⟨6, 7, 77175, (302526000 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (5 : ℚ) / 528, (5 : ℚ) / 396, (5 : ℚ) / 297, (11 : ℚ) / 490], (34959 : ℚ) / 121, ⟨577, 18, (101 : ℚ) / 121⟩⟩,
  ⟨6, 7, 81081, (317837520 : ℚ) / 799, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 733, (12 : ℚ) / 1319, (16 : ℚ) / 1319, (23 : ℚ) / 1422, (22 : ℚ) / 1013], (8621 : ℚ) / 30, ⟨574, 18, (11 : ℚ) / 15⟩⟩,
  ⟨6, 7, 98865, (387550800 : ℚ) / 799, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81, (16 : ℚ) / 225], [(1 : ℚ) / 1590, (5 : ℚ) / 989, (3 : ℚ) / 445, (4 : ℚ) / 445, (16 : ℚ) / 1335, (26 : ℚ) / 1627, (22 : ℚ) / 1013], (24795 : ℚ) / 86, ⟨576, 18, (27 : ℚ) / 43⟩⟩,
  ⟨7, 6, 180075, (705894000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (15 : ℚ) / 1291], (17935 : ℚ) / 64, ⟨560, 18, (15 : ℚ) / 32⟩⟩,
  ⟨7, 6, 756315, (2964754800 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (15 : ℚ) / 1291], (7257 : ℚ) / 25, ⟨580, 18, (14 : ℚ) / 25⟩⟩,
  ⟨7, 6, 694575, (2722734000 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421, (13 : ℚ) / 497], (80657 : ℚ) / 284, ⟨568, 18, (1 : ℚ) / 142⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (1 : ℚ) / 69, (4 : ℚ) / 207], (22807 : ℚ) / 80, ⟨570, 18, (7 : ℚ) / 40⟩⟩,
  ⟨7, 6, 1188495, (4658900400 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (3 : ℚ) / 311, (4 : ℚ) / 311, (10 : ℚ) / 583], (9621 : ℚ) / 34, ⟨565, 18, (16 : ℚ) / 17⟩⟩,
  ⟨7, 6, 1240029, (4860913680 : ℚ) / 611, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 733, (12 : ℚ) / 1319, (16 : ℚ) / 1319, (23 : ℚ) / 1422], (48423 : ℚ) / 172, ⟨563, 18, (5 : ℚ) / 86⟩⟩,
  ⟨7, 6, 1355211, (408648240 : ℚ) / 47, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625, (4 : ℚ) / 81], [(1 : ℚ) / 1590, (5 : ℚ) / 989, (3 : ℚ) / 445, (4 : ℚ) / 445, (16 : ℚ) / 1335, (26 : ℚ) / 1627], (19438 : ℚ) / 69, ⟨563, 18, (29 : ℚ) / 69⟩⟩,
  ⟨8, 5, 5294205, (494125800 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421], (16755 : ℚ) / 61, ⟨549, 18, (21 : ℚ) / 61⟩⟩,
  ⟨8, 5, 6251175, (583443000 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 287, (4 : ℚ) / 861, (5 : ℚ) / 807, (20 : ℚ) / 2421], (23446 : ℚ) / 85, ⟨551, 18, (57 : ℚ) / 85⟩⟩,
  ⟨8, 5, 13640319, (115736040 : ℚ), [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (196 : ℚ) / 5625], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704, (7 : ℚ) / 363], (55175 : ℚ) / 201, ⟨549, 18, (1 : ℚ) / 201⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (7 : ℚ) / 650, (11 : ℚ) / 766], (35065 : ℚ) / 126, ⟨556, 18, (37 : ℚ) / 63⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (2 : ℚ) / 277, (7 : ℚ) / 727, (9 : ℚ) / 701], (24055 : ℚ) / 87, ⟨552, 18, (86 : ℚ) / 87⟩⟩,
  ⟨8, 5, 33480783, (3124873080 : ℚ) / 11, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025, (196 : ℚ) / 5625], [(1 : ℚ) / 1590, (2 : ℚ) / 379, (8 : ℚ) / 1137, (7 : ℚ) / 746, (13 : ℚ) / 1039], (48017 : ℚ) / 174, ⟨551, 18, (80 : ℚ) / 87⟩⟩,
  ⟨9, 4, 56260575, (110270727000 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704], (9317 : ℚ) / 36, ⟨517, 18, (11 : ℚ) / 18⟩⟩,
  ⟨9, 4, 122762871, (240615227160 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225], [(1 : ℚ) / 1590, (2 : ℚ) / 551, (5 : ℚ) / 1033, (11 : ℚ) / 1704], (22727 : ℚ) / 86, ⟨528, 18, (23 : ℚ) / 43⟩⟩,
  ⟨9, 4, 301327047, (590601012120 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (1156 : ℚ) / 119025, (256 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 257, (3 : ℚ) / 578, (15 : ℚ) / 1111], (21153 : ℚ) / 80, ⟨528, 18, (33 : ℚ) / 40⟩⟩,
  ⟨9, 4, 435250179, (853090350840 : ℚ) / 173, [(1444 : ℚ) / 2295225, (196 : ℚ) / 38025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 221, (5 : ℚ) / 646, (8 : ℚ) / 775], (21731 : ℚ) / 82, ⟨530, 18, (1 : ℚ) / 41⟩⟩,
  ⟨9, 4, 682050985, (1336819930600 : ℚ) / 173, [(1444 : ℚ) / 2295225, (1156 : ℚ) / 119025, (3364 : ℚ) / 216225, (256 : ℚ) / 11025], [(1 : ℚ) / 1590, (1 : ℚ) / 182, (2 : ℚ) / 273, (8 : ℚ) / 819], (13646 : ℚ) / 51, ⟨535, 18, (7 : ℚ) / 51⟩⟩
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

def tables_14_B_baseLcm : List WIntervalCells := [
  ⟨(1 : ℚ) / 2, (2 : ℚ), cells_14_B_baseLcm_i0⟩,
  ⟨(2 : ℚ), (3 : ℚ), cells_14_B_baseLcm_i1⟩,
  ⟨(3 : ℚ), (7 : ℚ), cells_14_B_baseLcm_i2⟩
]

theorem tables_14_B_baseLcm_cover :
    checkWCover 14 (tables_14_B_baseLcm.map fun t => (t.lo, t.hi)) = true := by
  decide +kernel

theorem tables_14_B_baseLcm_all_ok :
    ∀ t ∈ tables_14_B_baseLcm, t.rows.all (checkCellRow 14 B_scen_14_B_baseLcm) = true := by
  intro t ht
  simp only [tables_14_B_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cells_14_B_baseLcm_i0_ok
  · exact cells_14_B_baseLcm_i1_ok
  · exact cells_14_B_baseLcm_i2_ok

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `B/baseLcm/p_gt_15`
(`D = 360360`, `B_scen = 309.6635`, `B_target = 309.682`,
`61` primes in `[17..337]`). -/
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
    310 32 99 10000 modulus_14_B_baseLcm_p_gt_15 primes_14_B_baseLcm_p_gt_15_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- End-to-end `LonelyRunnerPosInt 14` W-sliced `PB → PD` endpoint for `B/baseLcm/B211`
(`D = 360360`, `B_scen = 309.6635`, `B_target = 309.682`,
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
    310 1 31 100 modulus_14_B_baseLcm_B211 primes_14_B_baseLcm_B211_primeCert_ok le_rfl B_scen_le_target_14_B_baseLcm
    StagedCellsLow.allokCells_ok_14 tables_14_B_baseLcm_cover tables_14_B_baseLcm_all_ok hD hq
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end Track_14_B_baseLcm

end LonelyRunner.StagedCellsWLow
