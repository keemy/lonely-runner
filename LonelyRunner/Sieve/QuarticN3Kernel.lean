module

public import LonelyRunner.Sieve.QuarticN2Kernel
public import LonelyRunner.Sieve.QuarticStage0Boost
public import LonelyRunner.Sieve.Hkz3VoronoiN3
public import LonelyRunner.Sieve.Rank3FlatShiftN3
public import LonelyRunner.Sieve.QuarticBoostN2Fusion

@[expose] public section

/-! # Wave N3 Unified Pure-Kernel Checker (`QuarticN3Kernel`)

100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`,
zero `native_decide`) additive Wave N3 checker combining ALL three Phase A mathematical upgrades:

1. **§1  Upgraded `Vor2D` N3 Pooling (`Hkz3VoronoiN3.checkPoolVor2DNatN3` / `vor2dCert16N3`):**
   - `checkCellRowVor2DN3` and `checkCellRowN3` swap `Voronoi2DPooling.checkPoolVor2DNat` for
     `Hkz3VoronoiN3.checkPoolVor2DNatN3` (`2.92x..11.82x` tighter constants for `L = 9..16`),
     sounded by `log_speedProd_lt_of_checkCellRowVor2DN3` and `prod_lb_of_checkCellRowVor2DN3`.
2. **§2  Rank-3 Anisotropic `s = j - 2` (`aniso3`) & Multi-Level Prefix Coupling (`QuarticRppN3Entry`):**
   - `RppN3WfCell` adds:
     - `.aniso3 c` (`s = j - 2, lam = 0`, `Rank3FlatShiftN3.checkRppN3Sjm2Aniso3SkipQ` +
       `liftAniso3Hkz3ExactQ`, sounded by `rpp_sjm2_aniso3_skip_sound`),
     - `.aniso1Coupled c cells` (`j ≥ 2, s = j - 1, d₁ = 1`, `Rank3FlatShiftN3.checkLiftCoupledD1Hkz3Q`,
       sounded by `lift_coupled_d1_hkz3_sound`),
     - `.aniso1CoupledJ2 c A1 B1 cells` (`j = 2, s = 1, d₁ = 1`,
       `QuarticN2Kernel.checkLiftJ2Hkz3CoupledQ`, sounded by `lift_j2_hkz3_coupled_sound`),
     - `.aniso2CoupledJ3 c cells` (`j = 3, d₁ = 2`, `Rank3FlatShiftN3.checkLiftJ3D2CoupledQ`,
       sounded by `lift_j3_d2_hkz3_coupled_sound`).
   - `QuarticRppN3Entry` unifies `.ign` (with **unconditional Edmonds** via
     `QuarticBoostN2Fusion.rpp_entry_closure_boost_uncond`), `.n2` (`QuarticRppN2Entry` passthrough),
     and `.anisoN3` (full Wave N3 anisotropic `R++`).
3. **§3  Boost + Early-N2 + Branch-Coupled Fusion (`QuarticStage2WitnessFused` + `WTailLayerN3`):**
   - Fuses unconditional Edmonds Boost, Sharp Quadratic Branch A + `W_C`-split Branch B,
     Branch-Coupled Boost–Lagrange (`stage2_branch_coupled_{dmax,pdd}_eta_closed`),
     Coupled `TailLe` 4-block Lagrange (`stage2_lagrange_tailLe_coupled_{dmax,pdd}_eta_closed`),
     and all Wave N2 witnesses inside bi-directional telescoping `WTailLayerN3` regions.
4. **§4  Sharded Descending-`B` Ladder & Exported Top-Level Endpoints:**
   - `N3Shard`, `N3ShardedRound`, `N3ShardedRoundValid`, `N3ShardedLadderValid`,
   - PDD monotonicity transfer (`n3Shard_check_mono_pdd`, `n3ShardedLadderValid_mono_pdd`),
   - `lonelyRunnerPosInt_of_n3_ladder_primeCert` and `lonelyRunnerPosInt_of_n3_ladder_primeCert_noImproper`.
-/

namespace LonelyRunner.QuarticN3Kernel

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.FlagGeometry LonelyRunner.TorusRpp LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus LonelyRunner.GenumCaps LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.Voronoi2DPooling LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticIgnitionBridge LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost LonelyRunner.Hkz3VoronoiN3
open LonelyRunner.Rank3FlatShiftN3 LonelyRunner.QuarticBoostN2Fusion

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Upgraded `Vor2D` N3 Cell-Row Checker (`vor2dCert16N3`) -/

section Vor2DN3CellRow

/-- Pure-kernel Wave N3 row checker for `Vor2D` cells, upgrading `checkPoolVor2DNat` to
`Hkz3VoronoiN3.checkPoolVor2DNatN3` (`vor2dCert16N3`, `2.92x..11.82x` tighter for `L = 9..16`). -/
def checkCellRowVor2DN3 (n : ℕ) (B_scen : ℚ) (row : CellRowHkz3) : Bool :=
  if hm : 0 < row.m ∧ row.m ≤ 16 then
    decide (row.Fs.length = row.m ∧ row.FsNat.length = row.m ∧ row.PsNat.length = row.m ∧
      row.B' ≤ B_scen) &&
    checkFsNatLe row.m (listToFinNat row.m row.FsNat) (LinearMetricW.listToFin row.m row.Fs) &&
    checkPoolVor2DNatN3 row.m (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat) &&
    Staged.checkRatLogCert n
      (cellRatioHkz3 n row.r row.m row.X
        (((listToFinNat row.m row.PsNat ⟨row.m - 1, by omega⟩ : ℕ) : ℚ) /
          (hkz3Scale : ℚ) ^ row.m))
      row.B' row.cert
  else
    false

/-- Unified Wave N3 cell-row checker dispatching `.vor2D` to `checkCellRowVor2DN3` and `.hkz3` to
`checkCellRowHkz3`. -/
def checkCellRowN3 (mode : QuarticPoolMode) (n : ℕ) (B_scen : ℚ) (row : CellRowHkz3) : Bool :=
  match mode with
  | .vor2D => checkCellRowVor2DN3 n B_scen row
  | .hkz3 => checkCellRowHkz3 n B_scen row

/-- Soundness of `checkCellRowVor2DN3`: any `v` satisfying `SectionBoundHoldsVor2D` and
`Fs ≤ tVor` obeys `Real.log (speedProd v : ℝ) < (B_scen : ℝ)`. -/
theorem log_speedProd_lt_of_checkCellRowVor2DN3 {n : ℕ} (_hn : 0 < n) (v : Fin n → ℕ)
    {row : CellRowHkz3} {tVor : Fin row.m → ℝ} {B_scen : ℚ}
    (hsec : SectionBoundHoldsVor2D v row.r row.m row.X tVor)
    (hsat : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ tVor j)
    (hchk : checkCellRowVor2DN3 n B_scen row = true) :
    Real.log (speedProd v : ℝ) < (B_scen : ℝ) := by
  unfold checkCellRowVor2DN3 at hchk
  split_ifs at hchk with hm
  rcases hm with ⟨hm0, hm16⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _, _, hBB⟩, hfs_le⟩, hpool_nat⟩, hrat⟩
  rcases hsec with ⟨_, t, ht_pos, ht2, ht3, htVor, hlog_t⟩
  have hfs_le' : ∀ j : Fin row.m,
      ((listToFinNat row.m row.FsNat j : ℝ) / (hkz3Scale : ℝ)) ≤ dpVorPrefix t j := by
    intro j
    have h1 : (listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) ≤ LinearMetricW.listToFin row.m row.Fs j :=
      decide_eq_true_eq.mp hfs_le j
    have h1R : (((listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) : ℚ) : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs j : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    exact (h1R.trans (hsat j)).trans (htVor j)
  have hprod_ge := prod_ge_of_checkPoolVor2DNatN3
    (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat)
    hm0 hm16 hpool_nat t ht_pos ht2 ht3 hfs_le'
  set P_last : ℚ :=
    ((listToFinNat row.m row.PsNat ⟨row.m - 1, by omega⟩ : ℕ) : ℚ) / (hkz3Scale : ℚ) ^ row.m
  have hP_le : (P_last : ℝ) ≤ ∏ i : Fin row.m, t i := by
    simpa [P_last, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hprod_ge
  have hP_pos : 0 < (P_last : ℝ) := by
    unfold checkPoolVor2DNatN3 at hpool_nat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpool_nat
    have hp := hpool_nat.1.2 ⟨row.m - 1, by omega⟩
    have hS : (0 : ℝ) < (hkz3Scale : ℝ) ^ row.m := by
      have : (0 : ℝ) < (hkz3Scale : ℝ) := by norm_num [hkz3Scale]
      positivity
    dsimp [P_last]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
    exact div_pos (Nat.cast_pos.mpr hp) hS
  have hlt_B' : ((n : ℝ) / 2) * Real.log ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) <
      (row.B' : ℝ) := Staged.half_mul_log_lt_of_checkRatLogCert hrat
  have hrat_pos : 0 < ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) := by
    unfold Staged.checkRatLogCert at hrat
    rcases decide_eq_true_eq.mp hrat with ⟨h0, _, _, _⟩
    exact_mod_cast h0
  have hprod_t_pos : 0 < ∏ j : Fin row.m, t j := Finset.prod_pos fun j _ => ht_pos j
  have hcr_cast : ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) =
      (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
        ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
          (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
    unfold cellRatioHkz3; push_cast; rfl
  have hcr_pos' : 0 < (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
      ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
        (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by rwa [← hcr_cast]
  have hratio_id :
      ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) =
        ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) * ((P_last : ℝ) / ∏ j : Fin row.m, t j) := by
    field_simp [hP_pos.ne', hprod_t_pos.ne']
  have hterm_pos :
      0 < ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) := by
    rw [hratio_id]; exact mul_pos hcr_pos' (div_pos hP_pos hprod_t_pos)
  have hratio_mono :
      ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) ≤
        ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) := by
    rw [hcr_cast, hratio_id]
    exact mul_le_of_le_one_right hcr_pos'.le ((div_le_one hprod_t_pos).mpr hP_le)
  have hlog_mono := mul_le_mul_of_nonneg_left (Real.log_le_log hterm_pos hratio_mono)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hBB_R : (row.B' : ℝ) ≤ (B_scen : ℝ) := by exact_mod_cast hBB
  linarith

/-- Product lower bound extracted from a verified `checkCellRowVor2DN3` row. -/
theorem prod_lb_of_checkCellRowVor2DN3 {n r m : ℕ}
    (hmr : m + r = n - 1)
    {q : Fin n → ℝ} {bStar : Fin (n - 1) → (Fin n → ℝ)}
    (hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i))
    (ht_kz : ∀ (i : Fin m) (h : i.1 + 1 < m),
      3 * wNormSq q (bStar ⟨i.1, by omega⟩) ≤ 4 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (wNormSq q (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩) * wNormSq q (bStar ⟨i.1 + 2, by omega⟩))
    {row : CellRowHkz3} {B_stage : ℚ}
    (hrm : row.m = m)
    (hrow_ok : checkCellRowVor2DN3 n B_stage row = true)
    (hsat : ∀ jIdx : Fin m,
      (row.Fs.getD jIdx.1 0 : ℝ) ≤ dpVorPrefix (fun l : Fin m => wNormSq q (bStar ⟨l.1, by omega⟩)) jIdx) :
    ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
      ∏ l : Fin m, wNormSq q (bStar ⟨l.1, by omega⟩) := by
  unfold checkCellRowVor2DN3 at hrow_ok
  split_ifs at hrow_ok with hm
  rcases hm with ⟨hm0, hm16⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨_, hfs_le⟩, hpool⟩, _⟩
  let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
  cases hrm
  have hfs' : ∀ k : Fin row.m,
      ((listToFinNat row.m row.FsNat k : ℕ) : ℝ) / (hkz3Scale : ℝ) ≤ dpVorPrefix tSeq k := by
    intro k
    have h1 : (listToFinNat row.m row.FsNat k : ℚ) / (hkz3Scale : ℚ) ≤ LinearMetricW.listToFin row.m row.Fs k :=
      decide_eq_true_eq.mp hfs_le k
    have h1R : (((listToFinNat row.m row.FsNat k : ℚ) / (hkz3Scale : ℚ) : ℚ) : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs k : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    exact h1R.trans (by simpa [LinearMetricW.listToFin] using hsat k)
  have hprod := prod_ge_of_checkPoolVor2DNatN3
    (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat)
    hm0 hm16 hpool tSeq (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 hfs'
  simpa [listToFinNat] using hprod

end Vor2DN3CellRow

/-! ## §2  Wave N3 `R++` Entry (`RppN3WfCell`, `QuarticRppN3Entry`) -/

section RppN3

/-- Wave N3 `W_F`-partitioned cell supporting:
- `.iso`, `.aniso1`, `.aniso2` (from `RppN2WfCell`),
- `.aniso3` (`s = j - 2, lam = 0`, `Rank3FlatShiftN3.checkRppN3Sjm2Aniso3SkipQ` + `liftAniso3Hkz3ExactQ`),
- `.aniso1Coupled` (`j ≥ 2, s = j - 1, d₁ = 1`, `Rank3FlatShiftN3.checkLiftCoupledD1Hkz3Q`),
- `.aniso1CoupledJ2` (`j = 2, s = 1, d₁ = 1`, `QuarticN2Kernel.checkLiftJ2Hkz3CoupledQ`),
- `.aniso2CoupledJ3` (`j = 3, d₁ = 2`, `Rank3FlatShiftN3.checkLiftJ3D2CoupledQ`). -/
inductive RppN3WfCell where
  | iso (wLo wHi lam : ℚ)
  | aniso1 (c : RppN2CellQ)
  | aniso2 (c : RppN2CellQ)
  | aniso3 (c : RppN2CellQ)
  | aniso1Coupled (c : RppN2CellQ) (cells : List CoupledD1CellQ)
  | aniso1CoupledJ2 (c : RppN2CellQ) (A1 B1 : ℚ) (cells : List CoupledJ2CellQ)
  | aniso2CoupledJ3 (c : RppN2CellQ) (cells : List CoupledJ3D2CellQ)
  deriving DecidableEq, Repr

def RppN3WfCell.wLo : RppN3WfCell → ℚ
  | .iso wLo _ _ => wLo
  | .aniso1 c => c.wLo
  | .aniso2 c => c.wLo
  | .aniso3 c => c.wLo
  | .aniso1Coupled c _ => c.wLo
  | .aniso1CoupledJ2 c _ _ _ => c.wLo
  | .aniso2CoupledJ3 c _ => c.wLo

def RppN3WfCell.wHi : RppN3WfCell → ℚ
  | .iso _ wHi _ => wHi
  | .aniso1 c => c.wHi
  | .aniso2 c => c.wHi
  | .aniso3 c => c.wHi
  | .aniso1Coupled c _ => c.wHi
  | .aniso1CoupledJ2 c _ _ _ => c.wHi
  | .aniso2CoupledJ3 c _ => c.wHi

def checkRppN3WfCoverAux (hi cur : ℚ) : List RppN3WfCell → Bool
  | [] => decide (hi ≤ cur)
  | c :: rest => decide (c.wLo ≤ cur ∧ c.wLo ≤ c.wHi) && checkRppN3WfCoverAux hi (max cur c.wHi) rest

def checkRppN3WfCoverQ (lo hi : ℚ) (cells : List RppN3WfCell) : Bool :=
  if hi < lo then true
  else match cells with
    | [] => false
    | c0 :: rest => decide (c0.wLo ≤ lo ∧ c0.wLo ≤ c0.wHi) && checkRppN3WfCoverAux hi c0.wHi rest

private theorem exists_rppN3WfCell_of_coverAux {hi : ℚ} :
    ∀ {cells : List RppN3WfCell} {cur : ℚ},
      checkRppN3WfCoverAux hi cur cells = true →
      ∀ {x : ℝ}, (cur : ℝ) ≤ x → x ≤ (hi : ℝ) →
        x ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (c.wLo : ℝ) ≤ x ∧ x ≤ (c.wHi : ℝ)
  | [], cur, hchk, x, _, hx_hi => by
    unfold checkRppN3WfCoverAux at hchk
    exact Or.inl (hx_hi.trans (Rat.cast_le.mpr (decide_eq_true_eq.mp hchk)))
  | c :: rest, cur, hchk, x, hx_lo, hx_hi => by
    unfold checkRppN3WfCoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hxc : x ≤ (c.wHi : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hx_lo, hxc⟩
    · push Not at hxc
      have hmax : ((max cur c.wHi : ℚ) : ℝ) ≤ x := by rw [Rat.cast_max]; exact max_le hx_lo hxc.le
      rcases exists_rppN3WfCell_of_coverAux hrest hmax hx_hi with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (c.wHi : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

theorem exists_rppN3WfCell_of_cover {lo hi : ℚ} {cells : List RppN3WfCell}
    (hchk : checkRppN3WfCoverQ lo hi cells = true)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ c ∈ cells, (c.wLo : ℝ) ≤ x ∧ x ≤ (c.wHi : ℝ) := by
  unfold checkRppN3WfCoverQ at hchk
  split_ifs at hchk with hlt
  · have : (hi : ℝ) < (lo : ℝ) := Rat.cast_lt.mpr hlt; linarith
  · cases cells with
    | nil => simp at hchk
    | cons c0 rest =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlo0, _⟩, hrest⟩
      by_cases hx0 : x ≤ (c0.wHi : ℝ)
      · exact ⟨c0, List.mem_cons_self, (Rat.cast_le.mpr hlo0).trans hx_lo, hx0⟩
      · push Not at hx0
        rcases exists_rppN3WfCell_of_coverAux hrest hx0.le hx_hi with hle | hex
        · linarith
        · rcases hex with ⟨c', hc', h1, h2⟩
          exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Pure-rational check for an `s = j - 1` `RppN3WfCell`. -/
def checkRppN3Sjm1WfCellQ (n j : ℕ) (g r_rad W_hi : ℚ) (caseA : Bool) : RppN3WfCell → Bool
  | .iso wLo wHi lam => checkColoopLambdaTangCellSkipQ n j (j - 1) g r_rad W_hi (n + 1) caseA ⟨wLo, wHi, lam⟩
  | .aniso1 c => checkRppN2Sjm1Aniso1Q n j W_hi caseA c
  | .aniso2 c => checkRppN2Sjm1Aniso2Q n j W_hi caseA c
  | .aniso3 _ => false
  | .aniso1Coupled c _ => checkRppN2Sjm1Aniso1Q n j W_hi caseA c
  | .aniso1CoupledJ2 c _ _ _ => decide (j = 2) && checkRppN2Sjm1Aniso1Q n j W_hi caseA c
  | .aniso2CoupledJ3 c _ => decide (j = 3) && checkRppN2Sjm1Aniso2Q n j W_hi caseA c

/-- Pure-rational check for an `s = j - 2` `RppN3WfCell` (including Wave N3 `.aniso3`!). -/
def checkRppN3Sjm2WfCellQ (n j s2Skip : ℕ) (g r_rad W_hi : ℚ) (caseA : Bool) : RppN3WfCell → Bool
  | .iso wLo wHi lam => checkColoopLambdaTangCellSkipQ n j (j - 2) g r_rad W_hi s2Skip caseA ⟨wLo, wHi, lam⟩
  | .aniso1 _ => false
  | .aniso2 c => checkRppN2Sjm2Aniso2SkipQ n j s2Skip W_hi caseA c
  | .aniso3 c => checkRppN3Sjm2Aniso3SkipQ n j s2Skip W_hi caseA c
  | .aniso1Coupled _ _ => false
  | .aniso1CoupledJ2 _ _ _ _ => false
  | .aniso2CoupledJ3 c _ => decide (j = 3) && checkRppN2Sjm2Aniso2SkipQ n j s2Skip W_hi caseA c

/-- Pure-rational `Fj` lift check for `RppN3WfCell`. -/
def checkRppN3WfCellFjQ (j : ℕ) (Fj : ℚ) (prevFs : List ℚ) : RppN3WfCell → Bool
  | .iso _ _ _ => true
  | .aniso1 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso2 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso3 c => decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)
  | .aniso1Coupled c cells =>
    decide (2 ≤ j ∧ 4 * c.r1 ^ 2 ≤ Fj) &&
    cells.all (fun cl => decide (cl.sPrevLb ≤ prevFs.getD (j - 2) 0)) &&
    checkLiftCoupledD1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq Fj prevFs cells
  | .aniso1CoupledJ2 c A1 B1 cells =>
    decide (j = 2 ∧ 4 * c.r1 ^ 2 ≤ Fj) &&
    checkLiftJ2Hkz3CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq A1 B1 0 Fj cells
  | .aniso2CoupledJ3 c cells =>
    decide (j = 3 ∧ 4 * c.r1 ^ 2 ≤ Fj) &&
    cells.all (fun cl => decide (cl.t0Lb ≤ prevFs.getD 0 0)) &&
    checkLiftJ3D2CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq Fj cells

/-! ### §2.1  Soundness of Coupled `s = j - 1` / `s = j - 2` Anisotropic Cells -/

set_option maxHeartbeats 600000 in
/-- Generic `s = j - 1, d₁ = 1` closure given ANY proof that `α² S_j + (1 - α²) ∑ p_i t_i ≤ 4 r₁²`. -/
private theorem rpp_n3_sjm1_aniso1_of_bound {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (hS_eq : (coloopSet V).card = j - 1)
    {W_hi : ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n j W_hi caseA c = true)
    (hbound_p : ∀ p : Fin j → ℝ, (∀ i, 0 ≤ p i) → (∑ i : Fin j, p i ≤ 1) →
      (c.alphaSq : ℝ) * (∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) +
        (1 - (c.alphaSq : ℝ)) *
          (∑ i : Fin j, p i * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ≤
        4 * (c.r1 : ℝ) ^ 2) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm1Aniso1Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, _, hwLo_pos, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud, h2gF⟩, hchkF⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR (coloopSet V)ᶜ 1 k =
      shiftedLeverage q hq V u (coloopSet V)ᶜ 1 k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u (coloopSet V)ᶜ 1 hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 2 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - (j - 1) := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 1
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) := flatShiftActiveSubspace_le q hq V vR F 1
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 1 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 1).2 hF_ne rfl
    rw [hrk_F] at h; omega
  have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := (Real.sqrt_le_sqrt hα1R).trans_eq Real.sqrt_one
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    let p : Fin j → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
    have hp_sum1 : ∑ i : Fin j, p i ≤ 1 := by rw [hp_sum]; exact_mod_cast hE₁_dim
    have hcomb := hbound_p p (fun i => (hp_b i).1) hp_sum1
    have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · rw [hα_sq] at hnorm1
      have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
          (c.r1 : ℝ) ^ 2 := by linarith
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · rw [hα_sq] at hnorm2
      have hle_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
          (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) :=
        hnorm2.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
      have hdiv_le : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hy_sq : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by linarith
      rw [← Real.sqrt_sq hr2_nnR]; exact Real.sqrt_le_sqrt hy_sq
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
  have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 1) le_rfl zero_le_one le_rfl (Or.inr hF_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ)) hr1_nnR hr2_nnR
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ↓reduceIte]
      have hlev1 : shiftedLeverage q hq V vR F 1 k ≤ 1 := by
        rw [hlev_scale]
        have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hkF'
        have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
          div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
        linarith
      exact mul_le_of_le_one_right hr1_nnR ((Real.sqrt_le_sqrt hlev1).trans_eq Real.sqrt_one))
    hround
    (fun i hi => by
      rw [hlev_scale]
      have hiF : i ∉ F := Finset.notMem_compl.mpr hi
      have hlev_le : shiftedLeverage q hq V u F 1 i ≤ 1 + (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        have h1 := shiftedLeverage_le_off_subset hq V (fun s => (hu s).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
        have hwi : coordWeight q u i ≤ 1 / 2 := by
          simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
        have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
          rw [hWF_eq]
          exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
            (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
        have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
            coordWeight q u i / subsetWeight q u F := by ring
        linarith
      have hq2 : q i ≤ 2 := speedWeightQuartic_le_qMax (hu i).2
      have hqh : q i * shiftedLeverage q hq V u F 1 i ≤ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul hq2 hlev_le (shiftedLeverage_nonneg q hq V u F 1 i) (by norm_num)
      have hbudR : 8 * (c.r2 : ℝ) ^ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud; push_cast at h; exact h
      have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u F 1 i))]
        nlinarith [sq_nonneg (c.r2 : ℝ)]
      have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) :=
        mul_nonneg hr2_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => by
      rw [hlev_scale]
      have hlev1 : shiftedLeverage q hq V u F 1 k ≤ 1 := by
        have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hk
        have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
          div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
        linarith
      have hq2 : q k ≤ 2 := speedWeightQuartic_le_qMax (hu k).2
      have hqh : q k * shiftedLeverage q hq V u F 1 k ≤ 2 :=
        (mul_le_mul_of_nonneg_left hlev1 (hq k).le).trans (by linarith)
      have hbudR : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V u F 1 k))]
        nlinarith [sq_nonneg (c.r1 : ℝ)]
      have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) :=
        mul_nonneg hr1_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    (by
      intro H hHF hH_rk2
      have hH_rk_eq : matroidRank V H = 2 := le_antisymm (hrk_F ▸ matroidRank_mono V hHF) hH_rk2
      rw [hH_rk_eq]
      have hmono : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) ≤
          ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
        have hcongr : ∀ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
            2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
            (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := fun k hk => by
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hHF hk)), hlev_scale k]; push_cast; rfl
        rw [Finset.sum_congr rfl hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
      refine hmono.trans ?_
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
      rw [hrk_F] at hsum_lev
      have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((1 : ℚ) : ℝ) := by push_cast; linarith
      have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        refine le_min ?_ ?_
        · have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
            calc ∑ i ∈ F, rppWQuartic (u i)
                ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          push_cast; exact h1
        · cases hcA : caseA with
          | true =>
            simp only [↓reduceIte, Rat.cast_min]
            exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
            refine le_min hWF_hi ?_
            have hk0_notF : k₀ ∉ F := hcaseB hcA
            have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
            rw [hk₀, rppWQuartic_one] at h1
            have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
              Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
            unfold totalWQuartic at hW_hi; push_cast; linarith
      have hchkF' : checkTangEdgeQ caseA F.card c.r1
          (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
          1 ((2 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by simpa [hF_card] using hchkF
      have h2gF' : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by simpa [hF_card] using h2gF
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn (by norm_num) h2gF' hwHi_F
        (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_F hchkF')

/-- Soundness of `.aniso1Coupled` (`checkLiftCoupledD1Hkz3Q` for `j = 2, 3, 4, ...`). -/
theorem rpp_n3_sjm1_aniso1_coupled_closure_qC {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = j - 1)
    {W_hi Fj : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ} {cells : List CoupledD1CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n j W_hi caseA c = true)
    (hsPrev : ∀ cl ∈ cells, cl.sPrevLb ≤ prevFs.getD (j - 2) 0)
    (hlift : checkLiftCoupledD1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq Fj prevFs cells = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  refine rpp_n3_sjm1_aniso1_of_bound hj2 hjn hprev hv k₀ hmax z B_int V hV_intSpan hV_span_z
    hV_dim hvV hzV bStar hb_pos horth hgs hS_eq hcaseA hcaseB hW_hi hWF_lo hWF_hi hchk ?_
  intro p hp0 hpsum
  by_contra hgt; push Not at hgt
  have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) *
      (∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) +
      (1 - (c.alphaSq : ℝ)) *
        (∑ i : Fin j, p i * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) := by
    push_cast; exact hgt.le
  have hcouple : ∀ cl ∈ cells, cl.qHi ≤ 1 / 2 →
      (∑ i : Fin (j - 1), p ⟨i.1, by omega⟩) ≤ (cl.qHi : ℝ) →
      (cl.sPrevLb : ℝ) ≤ ∑ i : Fin (j - 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
    intro cl hcl _ _
    have h1 : (cl.sPrevLb : ℝ) ≤ (prevFs.getD (j - 2) 0 : ℝ) := Rat.cast_le.mpr (hsPrev cl hcl)
    have h2 := hprevF (j - 2) (by omega)
    have hsum_eq : ∑ i : Fin (j - 2 + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) =
        ∑ i : Fin (j - 1),
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    exact h1.trans (h2.trans_eq hsum_eq)
  have hlb := lift_coupled_d1_hkz3_sound hlift hb_pos ht_kz ht_hkz3 hp0 hpsum hprevF hcouple hbind
  linarith

/-- Soundness of `.aniso1CoupledJ2` (`QuarticN2Kernel.checkLiftJ2Hkz3CoupledQ` at `j = 2`). -/
theorem rpp_n3_sjm1_aniso1_coupledJ2_closure_qC {n : ℕ} (hjn : 2 ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin 2 → Fin n → ℤ)
    (B_int : Fin 3 → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin 3 => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin 2 => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = 3)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin 2, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin 2 → Fin n → ℝ)
    (hb_pos : ∀ i : Fin 2, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin 2⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin 2,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin 2 | i < k}))
    (ht_kz : ∀ (i : Fin 2) (h : i.1 + 1 < 2),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (hS_eq : (coloopSet V).card = 1)
    {W_hi Fj A1 B1 : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ} {cells : List CoupledJ2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < 2),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin 2, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hchk : checkRppN2Sjm1Aniso1Q n 2 W_hi caseA c = true)
    (hlift : checkLiftJ2Hkz3CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq A1 B1 0 Fj cells = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - 2 ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  refine rpp_n3_sjm1_aniso1_of_bound le_rfl hjn hprev hv k₀ hmax z B_int V hV_intSpan hV_span_z
    hV_dim hvV hzV bStar hb_pos horth hgs hS_eq hcaseA hcaseB hW_hi hWF_lo hWF_hi hchk ?_
  intro p hp0 hpsum
  by_contra hgt; push Not at hgt
  simp only [Fin.sum_univ_two] at hpsum hgt hS_lt
  set t0 := wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar 0)
  set t1 := wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar 1)
  have hF1 : (prevFs.getD 0 0 : ℝ) ≤ t0 := by simpa [t0] using hprevF 0 (by decide)
  have hA1 : (0 : ℝ) ≤ (A1 : ℝ) := by
    unfold checkLiftJ2Hkz3CoupledQ at hlift
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlift; exact_mod_cast hlift.1.1.1
  have hB1 : (0 : ℝ) ≤ (B1 : ℝ) := by
    unfold checkLiftJ2Hkz3CoupledQ at hlift
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlift; exact_mod_cast hlift.1.1.2.1
  have hα1 : (c.alphaSq : ℝ) ≤ 1 := by
    unfold checkLiftJ2Hkz3CoupledQ at hlift
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlift; exact_mod_cast hlift.1.1.2.2.2.2.2
  have hp1_le : p 1 ≤ 1 - p 0 := by linarith
  have hpt_le : p 0 * t0 + p 1 * t1 ≤ p 0 * t0 + (1 - p 0) * t1 := by
    nlinarith [hb_pos 1]
  have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (t0 + t1) +
      (1 - (c.alphaSq : ℝ)) * (p 0 * t0 + (1 - p 0) * t1) := by
    have hmul := mul_le_mul_of_nonneg_left hpt_le (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
    push_cast; linarith
  have hcouple : ((0 : ℚ) : ℝ) ≤ ((A1 : ℝ) * Real.sqrt (p 0) + (B1 : ℝ) * Real.sqrt (1 - p 0)) * Real.sqrt t0 := by
    rw [Rat.cast_zero]; positivity
  have hlb := lift_j2_hkz3_coupled_sound hlift (hb_pos 0) (hb_pos 1) (ht_kz 0 (by decide))
    (hp0 0) (by linarith [hp0 1]) hF1 hcouple hbind
  linarith

set_option maxHeartbeats 600000 in
/-- Soundness of `.aniso2CoupledJ3` at `s = j - 1` (`j = 3, d₁ = 2`, `checkLiftJ3D2CoupledQ`). -/
theorem rpp_n3_sjm1_aniso2_coupledJ3_closure_qC {n : ℕ} (hjn : 3 ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin 3 → Fin n → ℤ)
    (B_int : Fin 4 → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin 4 => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin 3 => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = 4)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin 3, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin 3 → Fin n → ℝ)
    (hb_pos : ∀ i : Fin 3, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin 3⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin 3,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin 3 | i < k}))
    (ht_kz : ∀ (i : Fin 3) (h : i.1 + 1 < 3),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin 3) (h : i.1 + 2 < 3),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = 2)
    {W_hi Fj : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ} {cells : List CoupledJ3D2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < 3),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin 3, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hchk : checkRppN2Sjm1Aniso2Q n 3 W_hi caseA c = true)
    (ht0Lb : ∀ cl ∈ cells, cl.t0Lb ≤ prevFs.getD 0 0)
    (hlift : checkLiftJ3D2CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq Fj cells = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - 3 ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm1Aniso2Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, _, hwLo_nn, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud, hhF_nn, h2gF⟩, hchkF⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR (coloopSet V)ᶜ 0 k =
      shiftedLeverage q hq V u (coloopSet V)ᶜ 0 k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u (coloopSet V)ᶜ 0 hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 2 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 0
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR F 0
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 0).1
    exact h.trans hrk_F.le
  have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := (Real.sqrt_le_sqrt hα1R).trans_eq Real.sqrt_one
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin 3 → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    let p : Fin 3 → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
    have hp_sum2 : ∑ i : Fin 3, p i ≤ 2 := by rw [hp_sum]; exact_mod_cast hE₁_dim
    have hcomb : (c.alphaSq : ℝ) * (∑ i : Fin 3, t i) + (1 - (c.alphaSq : ℝ)) * (∑ i : Fin 3, p i * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      simp only [Fin.sum_univ_three] at hp_sum2 hgt hS_lt
      have hF1 : (prevFs.getD 0 0 : ℝ) ≤ t 0 := by simpa [t] using hprevF 0 (by decide)
      have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (t 0 + t 1 + t 2) +
          (1 - (c.alphaSq : ℝ)) * (p 0 * t 0 + p 1 * t 1 + p 2 * t 2) := by
        push_cast; exact hgt.le
      have hlb := lift_j3_d2_hkz3_coupled_sound hlift (hb_pos 0) (hb_pos 1) (hb_pos 2)
        (ht_kz 0 (by decide)) (ht_kz 1 (by decide)) (ht_hkz3 0 (by decide))
        (hp_b 0).1 (hp_b 0).2 (hp_b 1).1 (hp_b 1).2 (hp_b 2).1 (hp_b 2).2 hp_sum2 hF1
        (fun cl hcl _ => (Rat.cast_le.mpr (ht0Lb cl hcl)).trans hF1) hbind
      linarith
    have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · rw [hα_sq] at hnorm1
      have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
          (c.r1 : ℝ) ^ 2 := by linarith
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · rw [hα_sq] at hnorm2
      have hle_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
          (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) :=
        hnorm2.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
      have hdiv_le : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hy_sq : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by linarith
      rw [← Real.sqrt_sq hr2_nnR]; exact Real.sqrt_le_sqrt hy_sq
  have hlev_le1 : ∀ k, shiftedLeverage q hq V vR F 0 k ≤ 1 := fun k => by
    rw [shiftedLeverage_zero]; exact leverageScore_le_one q hq _ k
  have h1m2g_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
  have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 0) le_rfl le_rfl zero_le_one (Or.inl rfl)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ)) hr1_nnR hr2_nnR
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ite_true]
      exact mul_le_of_le_one_right hr1_nnR ((Real.sqrt_le_sqrt (hlev_le1 k)).trans_eq Real.sqrt_one))
    hround
    (fun i _ => by
      have hqh : q i * shiftedLeverage q hq V vR F 0 i ≤ 2 :=
        (mul_le_mul_of_nonneg_left (hlev_le1 i) (hq i).le).trans (by linarith [speedWeightQuartic_le_qMax (hu i).2])
      have hbudR : 8 * (c.r2 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud; push_cast at h; exact h
      have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR F 0 i))]
        linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
      have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i) :=
        mul_nonneg hr2_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR F 0 i) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k _ => by
      have hqh : q k * shiftedLeverage q hq V vR F 0 k ≤ 2 :=
        (mul_le_mul_of_nonneg_left (hlev_le1 k) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
      have hbudR : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR F 0 k))]
        linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
      have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k) :=
        mul_nonneg hr1_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    (by
      intro H hHF hH_rk2
      have hH_rk_eq : matroidRank V H = 2 := le_antisymm (hrk_F ▸ matroidRank_mono V hHF) hH_rk2
      rw [hH_rk_eq]
      have hmono : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) ≤
          ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 0 k)) := by
        have hcongr : ∀ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
            2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 0 k)) =
            (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 0 k)) := fun k hk => by
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hHF hk)), hlev_scale k]; push_cast; rfl
        rw [Finset.sum_congr rfl hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
      refine hmono.trans ?_
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 0
      rw [hrk_F] at hsum_lev
      have hW_tot : wNormSq q u = totalWQuartic u := by
        unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
      have hW_pos : 0 < totalWQuartic u :=
        Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ subsetWeight q u F / wNormSq q u := by
        rw [hW_tot, hWF_eq]
        exact (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
      have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 0 k ≤ ((2 - c.wLo / W_hi : ℚ) : ℝ) := by
        push_cast; linarith
      have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        refine le_min ?_ ?_
        · have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
            calc ∑ i ∈ F, rppWQuartic (u i)
                ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          push_cast; exact h1
        · cases hcA : caseA with
          | true =>
            simp only [↓reduceIte, Rat.cast_min]
            exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
            refine le_min hWF_hi ?_
            have hk0_notF : k₀ ∉ F := hcaseB hcA
            have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
            rw [hk₀, rppWQuartic_one] at h1
            have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
              Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
            unfold totalWQuartic at hW_hi; push_cast; linarith
      have hchkF' : checkTangEdgeQ caseA F.card c.r1
          (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
          (2 - c.wLo / W_hi)
          ((2 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by simpa [hF_card] using hchkF
      have h2gF' : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by simpa [hF_card] using h2gF
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhF_nn h2gF' hwHi_F
        (fun i _ => shiftedLeverage_nonneg q hq V u F 0 i) hlev_F hchkF')

set_option maxHeartbeats 600000 in
/-- Soundness of `.aniso2CoupledJ3` at `s = j - 2` (`j = 3, s = 1, d₁ = 2`, `checkLiftJ3D2CoupledQ`). -/
theorem rpp_n3_sjm2_aniso2_coupledJ3_closure_qC {n s2Skip : ℕ} (hjn : 3 ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin 3 → Fin n → ℤ)
    (B_int : Fin 4 → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin 4 => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin 3 => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = 4)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin 3, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin 3 → Fin n → ℝ)
    (hb_pos : ∀ i : Fin 3, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin 3⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin 3,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin 3 | i < k}))
    (ht_kz : ∀ (i : Fin 3) (h : i.1 + 1 < 3),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin 3) (h : i.1 + 2 < 3),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = 1)
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip)
    {W_hi Fj : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ} {cells : List CoupledJ3D2CellQ}
    (hcaseA : caseA = true → k₀ ∈ (coloopSet V)ᶜ)
    (hcaseB : caseA = false → k₀ ∉ (coloopSet V)ᶜ)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < 3),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin 3, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hchk : checkRppN2Sjm2Aniso2SkipQ n 3 s2Skip W_hi caseA c = true)
    (ht0Lb : ∀ cl ∈ cells, cl.t0Lb ≤ prevFs.getD 0 0)
    (hlift : checkLiftJ3D2CoupledQ (prevFs.getD 0 0) (4 * c.r1 ^ 2) c.alphaSq Fj cells = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - 3 ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2Sjm2Aniso2SkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨_, _, hwLo_pos, _, _, hr1_nn, hr2_nn, hα0, hα1, _, hr12_sq, hr2_bud, hr1_bud, h2g2, h2gF⟩, hchkF⟩, hchk2⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR (coloopSet V)ᶜ 1 k =
      shiftedLeverage q hq V u (coloopSet V)ᶜ 1 k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u (coloopSet V)ᶜ 1 hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = 3 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - 1 := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 1
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) := flatShiftActiveSubspace_le q hq V vR F 1
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV F 1).2 hF_ne rfl
    rw [hrk_F] at h; omega
  have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := (Real.sqrt_le_sqrt hα1R).trans_eq Real.sqrt_one
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin 3 → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    let p : Fin 3 → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
    have hp_sum2 : ∑ i : Fin 3, p i ≤ 2 := by rw [hp_sum]; exact_mod_cast hE₁_dim
    have hcomb : (c.alphaSq : ℝ) * (∑ i : Fin 3, t i) + (1 - (c.alphaSq : ℝ)) * (∑ i : Fin 3, p i * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      simp only [Fin.sum_univ_three] at hp_sum2 hgt hS_lt
      have hF1 : (prevFs.getD 0 0 : ℝ) ≤ t 0 := by simpa [t] using hprevF 0 (by decide)
      have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (t 0 + t 1 + t 2) +
          (1 - (c.alphaSq : ℝ)) * (p 0 * t 0 + p 1 * t 1 + p 2 * t 2) := by
        push_cast; exact hgt.le
      have hlb := lift_j3_d2_hkz3_coupled_sound hlift (hb_pos 0) (hb_pos 1) (hb_pos 2)
        (ht_kz 0 (by decide)) (ht_kz 1 (by decide)) (ht_hkz3 0 (by decide))
        (hp_b 0).1 (hp_b 0).2 (hp_b 1).1 (hp_b 1).2 (hp_b 2).1 (hp_b 2).2 hp_sum2 hF1
        (fun cl hcl _ => (Rat.cast_le.mpr (ht0Lb cl hcl)).trans hF1) hbind
      linarith
    have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · rw [hα_sq] at hnorm1
      have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
          (c.r1 : ℝ) ^ 2 := by linarith
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · rw [hα_sq] at hnorm2
      have hle_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
          (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) :=
        hnorm2.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
      have hdiv_le : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hy_sq : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by linarith
      rw [← Real.sqrt_sq hr2_nnR]; exact Real.sqrt_le_sqrt hy_sq
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hr1_nnR : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
  have hr2_nnR : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
  refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    (Gstar := F) (lam := 1) le_rfl zero_le_one le_rfl (Or.inr hF_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ)) hr1_nnR hr2_nnR
    (fun k hkF => by
      have hkF' : k ∈ F := hkF
      simp only [hkF', ↓reduceIte]
      have hlev1 : shiftedLeverage q hq V vR F 1 k ≤ 1 := by
        rw [hlev_scale]
        have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hkF'
        have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
          div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
        linarith
      exact mul_le_of_le_one_right hr1_nnR ((Real.sqrt_le_sqrt hlev1).trans_eq Real.sqrt_one))
    hround
    (fun i hi => by
      rw [hlev_scale]
      have hiF : i ∉ F := Finset.notMem_compl.mpr hi
      have hlev_le : shiftedLeverage q hq V u F 1 i ≤ 1 + (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        have h1 := shiftedLeverage_le_off_subset hq V (fun s => (hu s).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
        have hwi : coordWeight q u i ≤ 1 / 2 := by
          simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
        have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
          rw [hWF_eq]
          exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
            (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
        have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
            coordWeight q u i / subsetWeight q u F := by ring
        linarith
      have hq2 : q i ≤ 2 := speedWeightQuartic_le_qMax (hu i).2
      have hqh : q i * shiftedLeverage q hq V u F 1 i ≤ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul hq2 hlev_le (shiftedLeverage_nonneg q hq V u F 1 i) (by norm_num)
      have hbudR : 8 * (c.r2 : ℝ) ^ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud; push_cast at h; exact h
      have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u F 1 i))]
        nlinarith [sq_nonneg (c.r2 : ℝ)]
      have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) :=
        mul_nonneg hr2_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => by
      rw [hlev_scale]
      have hlev1 : shiftedLeverage q hq V u F 1 k ≤ 1 := by
        have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV (G := F) (lam := 1) zero_le_one le_rfl hk
        have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
          div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
        linarith
      have hq2 : q k ≤ 2 := speedWeightQuartic_le_qMax (hu k).2
      have hqh : q k * shiftedLeverage q hq V u F 1 k ≤ 2 :=
        (mul_le_mul_of_nonneg_left hlev1 (hq k).le).trans (by linarith)
      have hbudR : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k)) ^ 2 ≤
          (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V u F 1 k))]
        nlinarith [sq_nonneg (c.r1 : ℝ)]
      have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) :=
        mul_nonneg hr1_nnR (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) - (1 / 2 - 1 / ((n : ℝ) + 1)))])
    (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
    (by
      intro H hHF hH_rk2
      have hH_rk_le : matroidRank V H ≤ 3 := hrk_F ▸ matroidRank_mono V hHF
      have hWF_le_cell : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2) : ℚ) : ℝ) := by
        cases hcA : caseA with
        | true =>
          simp only [↓reduceIte, Rat.cast_min]
          exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
            fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
          refine le_min hWF_hi ?_
          have hk0_notF : k₀ ∉ F := hcaseB hcA
          have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
          rw [hk₀, rppWQuartic_one] at h1
          have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
            Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          unfold totalWQuartic at hW_hi; push_cast; linarith
      have hsum_congr : ∀ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) * Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
          (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := fun k hk => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hHF hk)), hlev_scale k]; push_cast; rfl
      rw [Finset.sum_congr rfl hsum_congr]
      by_cases hH_rk3 : matroidRank V H = 3
      · rw [hH_rk3]
        have hmono : ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) ≤
            ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
        refine hmono.trans ?_
        have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
        rw [hrk_F] at hsum_lev
        have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) := by push_cast; linarith
        have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
            ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
          rw [Rat.cast_min]
          refine le_min ?_ hWF_le_cell
          have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
            calc ∑ i ∈ F, rppWQuartic (u i)
                ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          push_cast; exact h1
        have hchkF' : checkTangEdgeQ caseA F.card c.r1
            (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
            2 ((3 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by simpa [hF_card] using hchkF
        have h2gF' : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by simpa [hF_card] using h2gF
        simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn (by norm_num) h2gF' hwHi_F
          (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_F hchkF'
      · have hH_rk_eq : matroidRank V H = 2 := by omega
        rw [hH_rk_eq]
        have hH_card_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
        have hH_lt_s2 : H.card < s2Skip := hno_big2 H hHF hH_rk_eq
        have hH_le_nj : H.card ≤ n - 3 := by
          have hlt := card_le_of_subset_core_rank_lt V hV_dim hHF (by rw [hH_rk_eq, hrk_F]; decide)
          omega
        have hH_le_lim : H.card ≤ min (s2Skip - 1) (n - 3) := by omega
        have hpair := hchk2 (H.card - 2) (by omega)
        have hadd2 : H.card - 2 + 2 = H.card := by omega
        rw [hadd2] at hpair
        have hsum_lev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) := by
          have h := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
          rw [hrk_F] at h; norm_num at h ⊢; exact h
        have hlev_2 : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => shiftedLeverage_nonneg q hq V u F 1 k).trans hsum_lev_F
        have hwHi_H : ∑ i ∈ H, rppWQuartic (u i) ≤
            ((min ((H.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
          rw [Rat.cast_min]
          refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hHF fun i _ _ => rppWQuartic_nonneg (u i)).trans hWF_le_cell)
          have h1 : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
            calc ∑ i ∈ H, rppWQuartic (u i)
                ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          push_cast; exact h1
        have h2g_H : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
          have hk_le : (H.card : ℚ) ≤ ((min (s2Skip - 1) (n - 3) : ℕ) : ℚ) := by exact_mod_cast hH_le_lim
          have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
          nlinarith
        by_cases hk0H : k₀ ∈ H
        · have hcA_true : caseA = true := by
            cases hc : caseA
            · exact (hcaseB hc (hHF hk0H)).elim
            · rfl
          have hchk_use := hpair.1
          rw [hcA_true] at hchk_use hwHi_H
          simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_nn (by norm_num) h2g_H hwHi_H
            (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_2 hchk_use
        · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => False.elim (Bool.false_ne_true h))
            hr1_nn (by norm_num) h2g_H hwHi_H
            (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_2 hpair.2)

/-! ### §2.2  Unified Wave N3 `R++` Entry (`QuarticRppN3Entry`) -/

/-- Unified Wave N3 `R++` table entry:
- `.ign e`: isotropic `QuarticRppEntryIgnition` (dispatched via **unconditional Edmonds**
  `QuarticBoostN2Fusion.rpp_entry_closure_boost_uncond`, unlocking ALL Boost/Sharp/BranchCoupled witnesses!),
- `.n2 e`: frozen Wave N2 `QuarticRppN2Entry` passthrough,
- `.anisoN3`: full Wave N3 anisotropic `R++` with `RppN3WfCell` (`.aniso3`, `.aniso1Coupled`,
  `.aniso1CoupledJ2`, `.aniso2CoupledJ3`)! -/
inductive QuarticRppN3Entry where
  | ign (e : QuarticRppEntryIgnition)
  | n2 (e : QuarticRppN2Entry)
  | anisoN3 (j sMax : ℕ) (r_rad r_t3w_sq : ℚ)
      (s0Skip : ℕ) (s0Rank2 : List RppN2Rank2Entry)
      (coloopRows : List ((List ColoopWfCell × List ColoopWfCell) × ℕ × List RppN2Rank2Entry))
      (sjm2Row : Option ((List RppN3WfCell × List RppN3WfCell) × ℕ × List RppN2Rank2Entry))
      (sjm1Row : Option (List RppN3WfCell × List RppN3WfCell))
  deriving DecidableEq, Repr

def QuarticRppN3Entry.j : QuarticRppN3Entry → ℕ
  | .ign e => e.j
  | .n2 e => e.j
  | .anisoN3 j _ _ _ _ _ _ _ _ => j

def QuarticRppN3Entry.sMax : QuarticRppN3Entry → ℕ
  | .ign e => e.sMax
  | .n2 e => e.sMax
  | .anisoN3 _ sMax _ _ _ _ _ _ _ => sMax

def QuarticRppN3Entry.effT3wFj (Fj : ℚ) : QuarticRppN3Entry → ℚ
  | .ign _ => Fj
  | .n2 e => e.effT3wFj Fj
  | .anisoN3 _ _ _ r_t3w_sq _ _ _ _ _ => max Fj (4 * r_t3w_sq)

def QuarticRppN3Entry.isIgn : QuarticRppN3Entry → Bool
  | .ign _ => true
  | _ => false

def sDirectMaxAnisoN3 (j sMax : ℕ)
    (sjm2Row : Option ((List RppN3WfCell × List RppN3WfCell) × ℕ × List RppN2Rank2Entry))
    (sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)) : ℕ :=
  min sMax (if sjm1Row.isSome && sjm2Row.isSome then j - 3
    else if sjm1Row.isSome then j - 2
    else if sjm2Row.isSome && sMax < j - 1 then j - 3
    else j - 1)

def QuarticRppN3Entry.check (n : ℕ) (W_lo W_hi : ℚ) (geList : List (ℕ × ℚ)) :
    QuarticRppN3Entry → Bool
  | .ign e => e.check n W_lo W_hi (tailGeListHead geList)
  | .n2 e => e.check n W_lo W_hi geList
  | .anisoN3 j sMax r_rad r_t3w_sq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row =>
    let g : ℚ := 1 / ((n : ℚ) + 1)
    let sDirectMax := sDirectMaxAnisoN3 j sMax sjm2Row sjm1Row
    decide (1 ≤ j ∧ j ≤ n - 2 ∧ 0 ≤ r_rad ∧ 0 ≤ r_t3w_sq ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
      2 * r_rad ^ 2 ≤ (1 / 2 - g) ^ 2) &&
    checkRppS0TangSkipQ n j g r_rad W_lo W_hi s0Skip &&
    checkRppN2Rank2CoverQ n j 0 W_lo W_hi r_t3w_sq geList s0Skip s0Rank2 &&
    (List.range sDirectMax).all (fun idx =>
      let s := idx + 1
      let row := coloopRows.getD idx (([], []), n, [])
      let wfFloor := tailGeListWfFloor geList s
      checkColoopLambdaTangRowSkipQ n j s g r_rad W_lo W_hi wfFloor row.2.1 row.1.1 row.1.2 &&
      checkRppN2Rank2CoverQ n j s W_lo W_hi r_t3w_sq geList row.2.1 row.2.2) &&
    (match sjm2Row with
      | none => true
      | some ((cellsA, cellsB), s2Skip, s2Rank2) =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          let s := j - 2
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN3WfCoverQ loA hiA cellsA &&
          cellsA.all (checkRppN3Sjm2WfCellQ n j s2Skip g r_rad W_hi true) &&
          checkRppN3WfCoverQ loB hiB cellsB &&
          cellsB.all (checkRppN3Sjm2WfCellQ n j s2Skip g r_rad W_hi false) &&
          checkRppN2Rank2CoverQ n j s W_lo W_hi r_t3w_sq geList s2Skip s2Rank2
        else true) &&
    (match sjm1Row with
      | none => true
      | some (cellsA, cellsB) =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          let s := j - 1
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN3WfCoverQ loA hiA cellsA &&
          cellsA.all (checkRppN3Sjm1WfCellQ n j g r_rad W_hi true) &&
          checkRppN3WfCoverQ loB hiB cellsB &&
          cellsB.all (checkRppN3Sjm1WfCellQ n j g r_rad W_hi false)
        else true)

def QuarticRppN3Entry.checkFjBound (Fj : ℚ) (prevFs : List ℚ) : QuarticRppN3Entry → Bool
  | .ign e => decide (0 ≤ Fj ∧ Fj ≤ 4 * e.r_rad ^ 2)
  | .n2 e => e.checkFjBound Fj prevFs
  | .anisoN3 j sMax r_rad _ _ s0Rank2 coloopRows sjm2Row sjm1Row =>
    decide (0 ≤ Fj ∧ Fj ≤ 4 * r_rad ^ 2) &&
    checkRppN2Rank2FjQ j Fj prevFs s0Rank2 &&
    coloopRows.all (fun row => checkRppN2Rank2FjQ j Fj prevFs row.2.2) &&
    (match sjm2Row with
      | none => true
      | some ((cA, cB), _, s2Rank2) =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          (cA ++ cB).all (checkRppN3WfCellFjQ j Fj prevFs) &&
          checkRppN2Rank2FjQ j Fj prevFs s2Rank2
        else true) &&
    (match sjm1Row with
      | none => true
      | some (cA, cB) =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          (cA ++ cB).all (checkRppN3WfCellFjQ j Fj prevFs)
        else true)

/-- Helper: rank-2 flat closure of any rank-2 subset `G ⊆ F` inside `F`. -/
private theorem exists_rank2_flat_superset_n3 {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {F G : Finset (Fin n)}
    (hGF : G ⊆ F) (hGrk : matroidRank V G = 2) :
    ∃ Gstar : Finset (Fin n), G ⊆ Gstar ∧ Gstar ⊆ F ∧ matroidRank V Gstar = 2 ∧
      ∀ x ∈ F, matroidRank V (insert x Gstar) = 2 → x ∈ Gstar := by
  let Gstar := F.filter (fun x => matroidRank V (insert x G) = 2)
  have hG_sub : G ⊆ Gstar := fun x hx => Finset.mem_filter.mpr ⟨hGF hx, by rw [Finset.insert_eq_of_mem hx]; exact hGrk⟩
  have hGstar_sub : Gstar ⊆ F := Finset.filter_subset _ _
  have hrk_le : ∀ S : Finset (Fin n), S ⊆ Gstar → matroidRank V (G ∪ S) = 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hGrk
    | insert a S ha ih =>
      intro hsub
      have ha_mem : a ∈ Gstar := hsub (Finset.mem_insert_self a S)
      have ha_rk : matroidRank V (insert a G) = 2 := (Finset.mem_filter.mp ha_mem).2
      have hS_rk : matroidRank V (G ∪ S) = 2 := ih (Finset.Subset.trans (Finset.subset_insert a S) hsub)
      have hsm := submodular_subspace_rank V (insert a G) (G ∪ S)
      have hunion : insert a G ∪ (G ∪ S) = G ∪ insert a S := by ext x; simp
      have hinter : G ⊆ insert a G ∩ (G ∪ S) :=
        Finset.subset_inter (Finset.subset_insert a G) Finset.subset_union_left
      have hge1 : 2 ≤ matroidRank V (insert a G ∩ (G ∪ S)) := hGrk ▸ matroidRank_mono V hinter
      have hge2 : 2 ≤ matroidRank V (G ∪ insert a S) :=
        hGrk ▸ matroidRank_mono V Finset.subset_union_left
      rw [hunion, ha_rk, hS_rk] at hsm; omega
  have hGstar_rk : matroidRank V Gstar = 2 := by
    have h := hrk_le Gstar Finset.Subset.rfl
    rwa [Finset.union_eq_right.mpr hG_sub] at h
  refine ⟨Gstar, hG_sub, hGstar_sub, hGstar_rk, fun x hxF hx_rk => Finset.mem_filter.mpr ⟨hxF, ?_⟩⟩
  have h1 : 2 ≤ matroidRank V (insert x G) := hGrk ▸ matroidRank_mono V (Finset.subset_insert x G)
  have h2 : matroidRank V (insert x G) ≤ 2 := hx_rk ▸ matroidRank_mono V (Finset.insert_subset_insert x hG_sub)
  omega

/-- Local copy of rank-2 cover closure (reusing public `rpp_n2_rank2_closure_qC`). -/
private theorem rpp_n3_rank2_cover_closure_qC {n j s skipMinK : ℕ} (_hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hs_lt : s < j)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (G : Finset (Fin n)) (hGF : G ⊆ (coloopSet V)ᶜ) (hG_rk : matroidRank V G = 2) (hG_skip : skipMinK ≤ G.card)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)} {entries : List RppN2Rank2Entry}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcov : checkRppN2Rank2CoverQ n j s W_lo W_hi rT3wSq geList skipMinK entries = true)
    (hFj : checkRppN2Rank2FjQ j Fj prevFs entries = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨Gstar, hG_sub, hGstarF, hGstar_rk, hGstar_flat⟩ := exists_rank2_flat_superset_n3 hGF hG_rk
  have hGstar_ge2 : 2 ≤ Gstar.card := by have := matroidRank_le_card V Gstar; omega
  have hGstar_ge_skip : skipMinK ≤ Gstar.card := hG_skip.trans (Finset.card_le_card hG_sub)
  have hGstar_le_n : Gstar.card ≤ n := (Finset.card_le_univ Gstar).trans_eq (Fintype.card_fin n)
  have hnot_gt_n : ¬ (skipMinK > n) := by omega
  unfold checkRppN2Rank2CoverQ at hcov
  simp only [hnot_gt_n, ↓reduceIte] at hcov
  have hjs3 : 2 ≤ j - s := by by_contra h; simp [h] at hcov
  have ht7 := subspace_proper_flat_card_le V hV_dim hS_eq.symm hs_lt.le hGstarF hGstar_rk (by omega : 2 < j - s + 1)
  have hGstar_le : Gstar.card ≤ n - j := by omega
  have hnot_gt : ¬ (skipMinK > n - j) := by omega
  simp only [hjs3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt,
    List.all_eq_true, List.mem_range] at hcov
  set kLo := max 2 skipMinK
  have hent_chk := hcov (Gstar.card - kLo) (by omega)
  have hkG_eq : kLo + (Gstar.card - kLo) = Gstar.card := by omega
  rw [hkG_eq] at hent_chk
  cases hfind : entries.find? (fun e => e.kG == Gstar.card) with
  | none => simp [hfind] at hent_chk
  | some ent =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hent_chk
    rcases hent_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
    have hent_mem : ent ∈ entries := List.mem_of_find?_eq_some hfind
    unfold checkRppN2Rank2FjQ at hFj
    simp only [List.all_eq_true, decide_eq_true_eq] at hFj
    have hFj_ent := hFj ent hent_mem
    set M_v : ℝ := (v k₀ : ℝ)
    have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
    let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
    have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
       (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
    have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
    have hWG_le_kG : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (Gstar.card : ℝ) / 2 := by
      calc ∑ i ∈ Gstar, rppWQuartic (u i)
          ≤ ∑ _i ∈ Gstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (Gstar.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hWG_ge_W : (W_lo : ℝ) - ((n - Gstar.card : ℕ) : ℝ) / 2 ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
      have hcompl_card : Gstarᶜ.card = n - Gstar.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gstarᶜ, rppWQuartic (u i) ≤ ((n - Gstar.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Gstarᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gstarᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - Gstar.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : ∑ i ∈ Gstar, rppWQuartic (u i) + ∑ i ∈ Gstarᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl Gstar (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    have hWG_le_W : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
    have hlift_cell : ∀ {C : Finset (Fin n)} {c : RppN2CellQ},
        (0 : ℚ) ≤ c.r2 → (c.lam = 0 ∨ 0 < c.wLo) →
        c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq →
        (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
          ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then (1 : ℝ) else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
            1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) →
        ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
          ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
      intro C c hr2_nn hlam_w hsq_le hnot qC hqC hle
      have hr_le : (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then (1 : ℝ) else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) ≤
          Real.sqrt (rT3wSq : ℝ) := by
        have h1 : (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then (1 : ℝ) else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) =
            Real.sqrt ((c.r2 : ℝ) ^ 2 * (if c.lam = 0 then (1 : ℝ) else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by exact_mod_cast hr2_nn)]
        rw [h1]; refine Real.sqrt_le_sqrt ?_
        have h := Rat.cast_le (K := ℝ).mpr hsq_le
        split_ifs at h ⊢ <;> (push_cast at h; exact h)
      exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg _)).trans hle)
    by_cases hk0G : k₀ ∈ Gstar
    · have hWG_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (1 / 2) (W_lo - ((n - Gstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le (by push_cast; exact hWG_ge_half) (by push_cast; exact hWG_ge_W)
      have hhiA : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((min ((Gstar.card : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWG_le_kG) hWG_le_W
      rcases exists_rppN2Cell_of_cover hcovA hloA hhiA with ⟨c, hc_mem, hc_lo, hc_hi⟩
      have ⟨hc_ok, hc_t3w⟩ := hallA c hc_mem
      have hc_Fj := hFj_ent c (List.mem_append_left ent.cellsB hc_mem)
      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_closure_qC hjs3 hjn hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq
        Gstar hGstarF hGstar_rk hGstar_flat rfl (caseA := true) (fun _ => hk0G) (fun h => by cases h)
        hW_hi hc_lo hc_hi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hc_Fj)) hc_ok
      have hc_meta : (0 : ℚ) ≤ c.r2 ∧ (c.lam = 0 ∨ 0 < c.wLo) := by
        unfold checkRppN2CellQ at hc_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
        exact ⟨hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
      exact ⟨C, h1, h2, h3, h4, hlift_cell hc_meta.1 hc_meta.2 hc_t3w hnot⟩
    · have hWG_ge_fl : ((tailGeListWfFloor geList (n - Gstar.card) : ℚ) : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        unfold tailGeListWfFloor
        have hfold : ∀ (l : List (ℕ × ℚ)) (acc : ℚ), TailGeListValid u k₀ l →
            (acc : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) →
            ((l.foldl (fun a p => if n - Gstar.card ≤ p.1 then max a p.2 else a) acc : ℚ) : ℝ) ≤
              ∑ i ∈ Gstar, rppWQuartic (u i) := by
          intro l
          induction l with
          | nil => intro acc _ hacc; exact hacc
          | cons p rest ih =>
            intro acc hval hacc
            refine ih _ (fun q hq => hval q (List.mem_cons_of_mem p hq)) ?_
            dsimp only; split_ifs with hle
            · rw [Rat.cast_max]; refine max_le hacc ?_
              have hp := hval p List.mem_cons_self
              obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (by omega : n - p.1 ≤ Gstar.card)
              have hk0_notT : k₀ ∉ T := fun hk => hk0G (hT_sub hk)
              exact (hp.2.2.2 T hT_card hk0_notT).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ => rppWQuartic_nonneg (u i))
            · exact hacc
        exact hfold geList 0 hge (by simpa using Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))
      have hWG_le_sub : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Gstar ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0G (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; linarith
      have hloB : ((max (tailGeListWfFloor geList (n - Gstar.card)) (W_lo - ((n - Gstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Gstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le hWG_ge_fl (by push_cast; exact hWG_ge_W)
      have hhiB : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((min ((Gstar.card : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWG_le_kG) (by push_cast; exact hWG_le_sub)
      rcases exists_rppN2Cell_of_cover hcovB hloB hhiB with ⟨c, hc_mem, hc_lo, hc_hi⟩
      have ⟨hc_ok, hc_t3w⟩ := hallB c hc_mem
      have hc_Fj := hFj_ent c (List.mem_append_right ent.cellsA hc_mem)
      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_closure_qC hjs3 hjn hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq
        Gstar hGstarF hGstar_rk hGstar_flat rfl (caseA := false) (fun h => by cases h) (fun _ => hk0G)
        hW_hi hc_lo hc_hi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hc_Fj)) hc_ok
      have hc_meta : (0 : ℚ) ≤ c.r2 ∧ (c.lam = 0 ∨ 0 < c.wLo) := by
        unfold checkRppN2CellQ at hc_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
        exact ⟨hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
      exact ⟨C, h1, h2, h3, h4, hlift_cell hc_meta.1 hc_meta.2 hc_t3w hnot⟩

set_option maxHeartbeats 1200000 in
/-- **Unified `qC`-aware Soundness of `QuarticRppN3Entry.anisoN3` (`rpp_anisoN3_closure_qC`):**
Dispatches `s = j - 1` (`iso | aniso1 | aniso2 | aniso1Coupled | aniso1CoupledJ2 | aniso2CoupledJ3`),
`s = j - 2` (`iso | aniso2 | aniso3 | aniso2CoupledJ3` + `s2Rank2` cover), `1 ≤ s ≤ sDirectMax`,
and `s = 0`! -/
theorem rpp_anisoN3_closure_qC {n j sMax : ℕ} {r_rad r_t3w_sq : ℚ}
    {s0Skip : ℕ} {s0Rank2 : List RppN2Rank2Entry}
    {coloopRows : List ((List ColoopWfCell × List ColoopWfCell) × ℕ × List RppN2Rank2Entry)}
    {sjm2Row : Option ((List RppN3WfCell × List RppN3WfCell) × ℕ × List RppN2Rank2Entry)}
    {sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ sMax)
    {W_lo W_hi Fj : ℚ} {prevFs : List ℚ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {geList : List (ℕ × ℚ)} (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun k => (z_sum k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z_sum k : ℝ))) ≤ R ^ 2)
    (hchk : (QuarticRppN3Entry.anisoN3 j sMax r_rad r_t3w_sq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row).check n W_lo W_hi geList = true)
    (hFj_ok : (QuarticRppN3Entry.anisoN3 j sMax r_rad r_t3w_sq s0Skip s0Rank2 coloopRows sjm2Row sjm1Row).checkFjBound Fj prevFs = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold QuarticRppN3Entry.check at hchk
  unfold QuarticRppN3Entry.checkFjBound at hFj_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk hFj_ok
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _, hr_rad_nn, hrt3w_nn, hWlo_pos, hWlo_hi, hQ2⟩, hs0_chk⟩, hs0_r2⟩, hrows_chk⟩, hsjm2_chk⟩, hsjm1_chk⟩
  rcases hFj_ok with ⟨⟨⟨⟨⟨hFj_nn, hFj_4r⟩, hs0_Fj⟩, hrows_Fj⟩, hsjm2_Fj⟩, hsjm1_Fj⟩
  have hlift_t3w : ∀ {C : Finset (Fin n)} {r0 : ℝ}, r0 ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) →
      (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * r0 ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) →
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
    intro C r0 hr0 hnot qC hqC hle
    exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr0 (Real.sqrt_nonneg _)).trans hle)
  have hrt3w_le_eff : Real.sqrt (r_t3w_sq : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : (4 * r_t3w_sq : ℚ) ≤ max Fj (4 * r_t3w_sq) := le_max_right _ _
    have h2 : (4 * (r_t3w_sq : ℝ)) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr h1
      simp only [Rat.cast_mul, Rat.cast_ofNat] at h
      exact h
    linarith
  have hR_le_eff : R ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
    rw [← Real.sqrt_sq hR0]; refine Real.sqrt_le_sqrt ?_
    have h2 : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
    linarith [hR_sq]
  have hRR_global : R ≤ (r_rad : ℝ) := by
    have h4r : (Fj : ℝ) / 4 ≤ (r_rad : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hFj_4r; push_cast at h; linarith
    have hrR : (0 : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast hr_rad_nn
    nlinarith [sq_nonneg (R - (r_rad : ℝ)), hR_sq]
  have hQ_col_global : Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hsq : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr_rad_nn)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hr1_le_eff : ∀ {r1 : ℚ}, 0 ≤ r1 → 4 * r1 ^ 2 ≤ Fj →
      (r1 : ℝ) ≤ Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) := by
    intro r1 hr1_0 h4r1
    have hr1R : (0 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr1_0
    rw [← Real.sqrt_sq hr1R]
    refine Real.sqrt_le_sqrt ?_
    have h1 := Rat.cast_le (K := ℝ).mpr h4r1; push_cast at h1
    have h2 : (Fj : ℝ) ≤ ((max Fj (4 * r_t3w_sq) : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left _ _)
    linarith
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  have hq_le : ∀ k, q k ≤ (2 : ℝ) := fun k => speedWeightQuartic_le_qMax (hu k).2
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • (fun k => (v k : ℝ)) := by ext k; simp [u, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ (F' : Finset (Fin n)) (lam : ℝ) (k : Fin n),
      shiftedLeverage q hq V (fun i => (v i : ℝ)) F' lam k = shiftedLeverage q hq V u F' lam k := fun F' lam k => by
    have hv_eq : (fun i => (v i : ℝ)) = M_v • u := by ext i; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u F' lam hMv_pos.ne' k
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
  have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_eq_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
  have hg2 : 2 * (1 / ((n : ℚ) + 1)) ≤ 1 := by
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [mul_div_assoc', mul_one, div_le_one (by linarith)]; linarith
  -- Helper for `W_F` bounds at a given `s = (coloopSet V).card`
  have hWF_bounds_of : ∀ (s : ℕ), (coloopSet V).card = s →
      ((tailGeListWfFloor geList s : ℚ) : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ∧
      (W_lo : ℝ) - (s : ℝ) / 2 ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ∧
      ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((n - s : ℕ) : ℝ) / 2 := by
    intro s hSeq
    have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hSeq]
    refine ⟨by rw [← hSeq]; exact tailGeListWfFloor_le hk₀ V hge, ?_, ?_⟩
    · have hS_le_w : ∑ i ∈ coloopSet V, rppWQuartic (u i) ≤ (s : ℝ) / 2 := by
        calc ∑ i ∈ coloopSet V, rppWQuartic (u i)
            ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (s : ℝ) / 2 := by simp [hSeq, div_eq_mul_inv]
      have hsplit : ∑ i ∈ coloopSet V, rppWQuartic (u i) + ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl (coloopSet V) (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    · calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
          ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
  -- 1. `s = j - 1` branch
  by_cases hbr1 : (coloopSet V).card = j - 1 ∧ 2 ≤ j ∧ j - 1 ≤ sMax ∧ sjm1Row.isSome
  · rcases hbr1 with ⟨hSeq, hj2, hsle1, hsome1⟩
    cases sjm1Row with
    | none => simp at hsome1
    | some p1 =>
      rcases p1 with ⟨cellsA, cellsB⟩
      simp only [hj2, hsle1, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm1_chk hsjm1_Fj
      rcases hsjm1_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
      have hS1 : 1 ≤ (coloopSet V).card := by omega
      have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
      have hdispatch1 : ∀ (caseA : Bool) (cell : RppN3WfCell),
          (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
          (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
          ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
          checkRppN3Sjm1WfCellQ n j (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
          checkRppN3WfCellFjQ j Fj prevFs cell = true →
          ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
            matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
              ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
        intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
        cases cell with
        | iso wLo wHi lam =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
            (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
            (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wLo] using hclo))
            (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
          have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
              intro _
              refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
              · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
              · intro G hGF hG2; simp_rw [hlev_scale]
                have hns : ¬ (matroidRank V G = 2 ∧ n + 1 ≤ G.card) := fun h => by
                  have hle : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n); omega
                simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
          rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
        | aniso1 c1 =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjQ at hcell_Fj
          simp only [decide_eq_true_eq] at hcell_Fj
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm1_aniso1_closure_qC hj2 hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso1Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
        | aniso2 c1 =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjQ at hcell_Fj
          simp only [decide_eq_true_eq] at hcell_Fj
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm1_aniso2_closure_qC hj2 hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso2Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
        | aniso3 _ => simp [checkRppN3Sjm1WfCellQ] at hcell_ok
        | aniso1Coupled c1 cells =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjQ at hcell_Fj
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell_Fj
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm1_aniso1_coupled_closure_qC hj2 hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.1.2 hcell_Fj.2
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso1Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.1.2) hnot⟩
        | aniso1CoupledJ2 c1 A1 B1 cells =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjQ at hcell_Fj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok hcell_Fj
          rcases hcell_ok with ⟨hj_eq2, hcell_ok⟩
          subst hj_eq2
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm1_aniso1_coupledJ2_closure_qC hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz hSeq
            hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.2
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso1Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.2) hnot⟩
        | aniso2CoupledJ3 c1 cells =>
          unfold checkRppN3Sjm1WfCellQ at hcell_ok
          unfold checkRppN3WfCellFjQ at hcell_Fj
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell_ok hcell_Fj
          rcases hcell_ok with ⟨hj_eq3, hcell_ok⟩
          subst hj_eq3
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm1_aniso2_coupledJ3_closure_qC hjn hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq
            hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.1.2 hcell_Fj.2
          have hr1_0 : 0 ≤ c1.r1 := by
            unfold checkRppN2Sjm1Aniso2Q at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
            exact hcell_ok.1.2.2.2.2.2.1
          exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.1.2) hnot⟩
      obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 1) hSeq
      by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
      · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
          rw [hk₀, rppWQuartic_one] at h1; exact h1
        have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 1))) (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [Rat.cast_max, Rat.cast_max]
          exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
        have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 1) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
        rcases exists_rppN3WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
        exact hdispatch1 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
          (hallA cell hcell_mem) (hsjm1_Fj cell (List.mem_append_left cellsB hcell_mem))
      · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 1))) (W_lo - ((j - 1 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
            ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
          rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
          exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
        have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 1) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
          have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
          rw [hk₀, rppWQuartic_one] at h1
          have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
            Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          unfold totalWQuartic at hW_hi; push_cast; linarith
        rcases exists_rppN3WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
        exact hdispatch1 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
          (hallB cell hcell_mem) (hsjm1_Fj cell (List.mem_append_right cellsA hcell_mem))
  -- 2. `s = j - 2` branch (with `.aniso3` + `.aniso2CoupledJ3` + rank-2 cover!)
  · by_cases hbr2 : (coloopSet V).card = j - 2 ∧ 3 ≤ j ∧ j - 2 ≤ sMax ∧ sjm2Row.isSome
    · rcases hbr2 with ⟨hSeq, hj3, hsle2, hsome2⟩
      cases sjm2Row with
      | none => simp at hsome2
      | some p2 =>
        rcases p2 with ⟨⟨cellsA, cellsB⟩, s2Skip, s2Rank2⟩
        simp only [hj3, hsle2, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm2_chk hsjm2_Fj
        rcases hsjm2_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, hs2_r2⟩
        rcases hsjm2_Fj with ⟨hs2_wfFj, hs2_r2Fj⟩
        by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
        · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_rank2_cover_closure_qC hj1 hjn (by omega) hprev hv k₀ hmax
            z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
            hSeq G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hs2_r2 hs2_r2Fj
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
        · have hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip := by
            intro G hGF hGrk; by_contra hle; exact hG_big ⟨G, hGF, hGrk, by omega⟩
          have hS1 : 1 ≤ (coloopSet V).card := by omega
          have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
          have hdispatch2 : ∀ (caseA : Bool) (cell : RppN3WfCell),
              (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
              (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
              ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
              checkRppN3Sjm2WfCellQ n j s2Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
              checkRppN3WfCellFjQ j Fj prevFs cell = true →
              ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
                matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                  ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                    1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
            intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
            cases cell with
            | iso wLo wHi lam =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
                (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
                (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wLo] using hclo))
                (hWF_eq.symm ▸ (by simpa [RppN3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
              have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                  intro _
                  refine ⟨(lam : ℝ), hres.1, fun hemp => (hS_ne hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) := fun h => by
                      have := hno_big2 G hGF h.1; omega
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
            | aniso1 _ => simp [checkRppN3Sjm2WfCellQ] at hcell_ok
            | aniso2 c2 =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              unfold checkRppN3WfCellFjQ at hcell_Fj
              simp only [decide_eq_true_eq] at hcell_Fj
              obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_sjm2_skip_closure_qC hj3 hjn hprev hv k₀ hmax z B_int V
                hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq hG_big
                hca hcb hW_hi hclo hchi hprevF (hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj.2)) hcell_ok
              have hr1_0 : 0 ≤ c2.r1 := by
                unfold checkRppN2Sjm2Aniso2SkipQ at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                exact hcell_ok.1.1.2.2.2.2.2.1
              exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
            | aniso3 c3 =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              unfold checkRppN3WfCellFjQ at hcell_Fj
              simp only [decide_eq_true_eq] at hcell_Fj
              have hres := rpp_sjm2_aniso3_skip_sound hprev hv hMv_pos hu (fun _ => rfl) hk₀
                B_int V hV_intSpan hV_dim hvV hSeq hno_big2 z hzV hV_span_z bStar hb_pos horth hgs
                ht_kz ht_hkz3 hprevF hW_hi (by cases caseA <;> simp_all) hclo hchi hcell_ok
              rcases hres with hge_lift | ⟨C, h1, h2, h3, h4, hnot⟩
              · have hle_lift : (Fj : ℝ) ≤ (liftAniso3Hkz3ExactQ j (4 * c3.r1 ^ 2) c3.alphaSq prevFs : ℝ) :=
                  Rat.cast_le.mpr hcell_Fj.2
                linarith
              · have hr1_0 : 0 ≤ c3.r1 := by
                  unfold checkRppN3Sjm2Aniso3SkipQ at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                  exact hcell_ok.1.1.2.2.2.2.2.1
                exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
            | aniso1Coupled _ _ => simp [checkRppN3Sjm2WfCellQ] at hcell_ok
            | aniso1CoupledJ2 _ _ _ _ => simp [checkRppN3Sjm2WfCellQ] at hcell_ok
            | aniso2CoupledJ3 c2 cells =>
              unfold checkRppN3Sjm2WfCellQ at hcell_ok
              unfold checkRppN3WfCellFjQ at hcell_Fj
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcell_ok hcell_Fj
              rcases hcell_ok with ⟨hj_eq3, hcell_ok⟩
              subst hj_eq3
              obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_sjm2_aniso2_coupledJ3_closure_qC hjn hprev hv k₀ hmax z B_int V
                hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hSeq hno_big2
                hca hcb hW_hi hclo hchi hprevF hS_lt hcell_ok hcell_Fj.1.2 hcell_Fj.2
              have hr1_0 : 0 ≤ c2.r1 := by
                unfold checkRppN2Sjm2Aniso2SkipQ at hcell_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                exact hcell_ok.1.1.2.2.2.2.2.1
              exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1.1.2) hnot⟩
          obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 2) hSeq
          by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
          · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
              rw [hk₀, rppWQuartic_one] at h1; exact h1
            have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 2))) (W_lo - ((j - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max]
              exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 2) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
              rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
            rcases exists_rppN3WfCell_of_cover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
            exact hdispatch2 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
              (hallA cell hcell_mem) (hs2_wfFj cell (List.mem_append_left cellsB hcell_mem))
          · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 2))) (W_lo - ((j - 2 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
              rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
              exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
            have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 2) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            rcases exists_rppN3WfCell_of_cover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
            exact hdispatch2 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
              (hallB cell hcell_mem) (hs2_wfFj cell (List.mem_append_right cellsA hcell_mem))
    -- 3. `s = 0` or `1 ≤ s ≤ sDirectMax` (coloop-tangent + rank-2 flat shift cover!)
    · by_cases hS_lt_j : (coloopSet V).card < j
      · by_cases hS_emp : coloopSet V = ∅
        · by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s0Skip ≤ G.card
          · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
            have hSeq0 : (coloopSet V).card = 0 := by rw [hS_emp, Finset.card_empty]
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_rank2_cover_closure_qC hj1 hjn (by omega) hprev hv k₀ hmax
              z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              hSeq0 G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hs0_r2 hs0_Fj
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
          · have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
              B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                intro _
                refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
                  fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
                intro G hGF hG2; simp_rw [shiftedLeverage_zero]
                have hns : ¬ (matroidRank V G = 2 ∧ s0Skip ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                simpa [hg_cast, q, u, M_v] using
                  checkRppS0TangSkipQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2 hns)
            rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
        · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
          have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt_j
          have hidx : (coloopSet V).card - 1 < sDirectMaxAnisoN3 j sMax sjm2Row sjm1Row := by
            unfold sDirectMaxAnisoN3
            cases sjm1Row <;> cases sjm2Row <;> simp only [Option.isSome_some, Option.isSome_none,
              Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
              Bool.false_eq_true, and_true, ite_true, ite_false] at hbr1 hbr2 ⊢
            · omega
            · by_cases hlt : sMax < j - 1
              · simp only [hlt, decide_true, ite_true]; omega
              · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; omega
            · omega
            · omega
          have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
          have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
          rw [hs_eq] at hrow_chk
          set s := (coloopSet V).card
          set row := coloopRows.getD (s - 1) (([], []), n, [])
          have hrow_Fj : checkRppN2Rank2FjQ j Fj prevFs row.2.2 = true := by
            by_cases hlt : s - 1 < coloopRows.length
            · have hmem : row ∈ coloopRows := by
                dsimp only [row]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
              exact hrows_Fj row hmem
            · have hdef : row = (([], []), n, []) := by
                dsimp only [row]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [hdef]; rfl
          by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ row.2.1 ≤ G.card
          · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
            obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_rank2_cover_closure_qC hj1 hjn hS_lt_j hprev hv k₀ hmax
              z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              rfl G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hrow_chk.2 hrow_Fj
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
          · have hrow_tang := hrow_chk.1
            unfold checkColoopLambdaTangRowSkipQ at hrow_tang
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_tang
            rcases hrow_tang with ⟨⟨⟨⟨_, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
            obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of s rfl
            have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
              B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                intro _
                by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
                · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                    have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                    rw [hk₀, rppWQuartic_one] at h1; exact h1
                  have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList s)) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
                      subsetWeight q u (coloopSet V)ᶜ := by
                    rw [hWF_eq, Rat.cast_max, Rat.cast_max]
                    exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
                  have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                    rw [hWF_eq, Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
                  rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                  have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                    (caseA := true) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                    (hallA cell hcell_mem)
                  refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ row.2.1 ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns
                · have hWF_le_sub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
                    rw [hWF_eq]
                    have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
                    rw [hk₀, rppWQuartic_one] at h1
                    have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                      Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
                    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
                    unfold totalWQuartic at hW_hi; linarith
                  have hloB : ((max (max 0 (tailGeListWfFloor geList s)) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
                      subsetWeight q u (coloopSet V)ᶜ := by
                    rw [hWF_eq, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                    exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
                  have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                    rw [Rat.cast_min]; exact le_min (by rw [hWF_eq]; push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_sub)
                  rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
                  have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
                    (caseA := false) (by simp [hk0F]) hg0 hg2 hr_rad_nn hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
                    (hallB cell hcell_mem)
                  refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_emp hemp).elim, ?_, ?_⟩
                  · intro i hi; rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hres.2.1 i hi
                  · intro G hGF hG2; simp_rw [hlev_scale]
                    have hns : ¬ (matroidRank V G = 2 ∧ row.2.1 ≤ G.card) := fun h => hG_big ⟨G, hGF, h.1, h.2⟩
                    simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
            rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
            exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
      · -- `(coloopSet V).card = j`: `C = (coloopSet V)ᶜ` closes directly via `rpp_closure_of_coloopLambda_qC`!
        have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
          B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (fun hlt => (hS_lt_j hlt).elim)
        rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
        exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩

end RppN3

/-! ## §3  Unified Wave N3 Sharded Ladder Types & Checkers -/

section N3ShardedLadder

/-- Returns `true` iff a `QuarticStage2WitnessFused` requires unconditional Boost (`hnot_pt` with
`1 - ρ_C` + unconditional Edmonds `hnot_ed`), which is provided by `.ign` entries via
`QuarticBoostN2Fusion.rpp_entry_closure_boost_uncond`. -/
def witnessRequiresUncondBoost : QuarticStage2WitnessFused → Bool
  | .n2 _ => false
  | .tailLeLagrangeCoupledDmax _ _ => false
  | .tailLeLagrangeCoupledPdd _ _ => false
  | _ => true

/-- Single-coordinate (`j = jIdx + 1`) stage advance in Wave N3. -/
structure QuarticLevelAdvanceN3 where
  jIdx : ℕ
  rppIdx : ℕ
  s2Certs : List (ℕ × QuarticStage2WitnessFused)
  deriving DecidableEq, Repr

/-- Pure-rational check for `QuarticLevelAdvanceN3`. -/
def checkQuarticLevelAdvanceN3 (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (prevFs : List ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppN3Entry) (adv : QuarticLevelAdvanceN3) : Bool :=
  let j := adv.jIdx + 1
  let kMax := if sMax < j then n - j - 1 else n - j
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    let modeOk := match rpp with
      | .ign _ => true
      | .n2 (.ign _) => true
      | .n2 _ => mode == .hkz3
      | .anisoN3 _ _ _ _ _ _ _ _ _ => mode == .hkz3
    let effFj := rpp.effT3wFj Fj
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax) && modeOk &&
    rpp.checkFjBound Fj prevFs &&
    (List.range (kMax - 1)).all fun off =>
      let k := off + 2
      checkT3wFjClosedQ n k effFj ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) =>
        let boostOk := !witnessRequiresUncondBoost w || rpp.isIgn
        let rhoOk := match w with
          | .n2 (.ign (.rhoT3wDmax _)) | .n2 (.ign (.rhoT3wPdd _ _)) => decide (effFj ≤ Fj)
          | _ => true
        boostOk && rhoOk &&
        w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList pddCtx

structure QuarticStageStepN3 where
  next : QuarticStageRow
  advances : List QuarticLevelAdvanceN3
  deriving DecidableEq, Repr

structure QuarticLadderRoundN3 where
  B_mid : ℚ
  steps : List QuarticStageStepN3
  deriving DecidableEq, Repr

structure QuarticCellChainN3Cert where
  mode : QuarticPoolMode
  r : ℕ
  a : ℕ
  dCell : ℕ
  sMax : ℕ
  hwIdx : ℕ
  initStage : QuarticStageRow
  rounds : List QuarticLadderRoundN3 := []
  steps : List QuarticStageStepN3
  deriving DecidableEq, Repr

def checkQuarticStageStepN3 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3Entry)
    (curr : QuarticStageRow) (step : QuarticStageStepN3) : Bool :=
  let pPrevNat := curr.row.PsNat.getD (m - 1) 0
  let B0 := min bPrior curr.B_stage
  decide (step.next.row.r = r ∧ step.next.row.m = m ∧ step.next.row.X = X) &&
  checkCellRowN3 mode n step.next.B_stage step.next.row &&
  (List.range m).all fun jIdx =>
    let fPrev := curr.row.Fs.getD jIdx 0
    let fNext := step.next.row.Fs.getD jIdx 0
    decide (fNext ≤ fPrev) ||
    match step.advances.find? (fun a => a.jIdx == jIdx) with
    | none => false
    | some adv =>
      decide (adv.jIdx = jIdx) &&
      checkQuarticLevelAdvanceN3 mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        curr.row.Fs tailLeCtx geList pddCtx rppTable adv

def checkQuarticStageStepsN3 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3Entry)
    (curr : QuarticStageRow) : List QuarticStageStepN3 → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepN3 mode n r m dCell sMax X W_lo W_hi bPrior B_lower tailLeCtx geList pddCtx rppTable curr step &&
    checkQuarticStageStepsN3 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower tailLeCtx geList pddCtx rppTable
      step.next rest

def checkQuarticLadderRoundsN3 (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3Entry)
    (initStage : QuarticStageRow) (finalSteps : List QuarticStageStepN3)
    (bPrior : ℚ) : List QuarticLadderRoundN3 → Bool
  | [] =>
    checkQuarticStageStepsN3 mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsN3 mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid
      tailLeCtx geList pddCtx rppTable initStage rd.steps &&
    checkQuarticLadderRoundsN3 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps (min bPrior rd.B_mid) rest

def checkQuarticCellChainN3 (n : ℕ) (W_lo W_hi : ℚ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntryIgnition) (rppTable : List QuarticRppN3Entry)
    (c : QuarticCellChainN3Cert) : Bool :=
  let m := n - 1 - c.r
  let bPrior0 := effBPrior bPrior c.initStage.B_stage
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ n - 2 ∧ 0 < m ∧ m + c.r = n - 1 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (n : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    checkCellRowN3 c.mode n c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤
        ((20 : ℚ) / 27) * Staged.flagFdelta n (jIdx + 1) 0)) &&
    checkQuarticLadderRoundsN3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

/-- Complete sound Wave N3 certificate for one `W`-interval `[lo, hi]`. -/
structure WIntervalChainN3 where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntryIgnition
  rppTable : List QuarticRppN3Entry
  cells : List QuarticCellChainN3Cert
  overflowCell : QuarticCellChainN3Cert
  deriving DecidableEq, Repr

def checkCapCoverN3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (iv : WIntervalChainN3) : Bool :=
  decide (cap 0 0 = 0 ∧ 1 ≤ r_hi ∧ r_hi ≤ n - 2) &&
  (List.range r_hi).all (fun rIdx =>
    let r := rIdx + 1
    (List.range (n - r)).all fun aOff =>
      let a := r + 1 + aOff
      let d := cap r a
      decide (d = 0) ||
      iv.cells.any (fun c => decide (c.r = r ∧ d ≤ c.dCell ∧ n - a ≤ c.sMax))) &&
  decide (iv.overflowCell.r = r_hi ∧ (maxOddLe n) ^ r_hi ≤ iv.overflowCell.dCell ∧
    n - 1 - r_hi ≤ iv.overflowCell.sMax)

def checkWIntervalChainN3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainN3) : Bool :=
  iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) &&
  iv.rppTable.all (QuarticRppN3Entry.check n iv.lo iv.hi geList) &&
  checkCapCoverN3 n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainN3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainN3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable iv.overflowCell

theorem checkWIntervalChainN3_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {iv : WIntervalChainN3}
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) = true)
    (hrpp : iv.rppTable.all (QuarticRppN3Entry.check n iv.lo iv.hi geList) = true)
    (hcov : checkCapCoverN3 n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChainN3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChainN3 n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true := by
  unfold checkWIntervalChainN3; simp [hhw, hrpp, hcov, hcells, hover]

/-- Single layer in a bi-directional telescoping `TailLe / TailGe` cascade over `[reg.lo, reg.hi]`. -/
structure WTailLayerN3 where
  s_cut : ℕ
  w_cut : ℚ
  closeTailLe : Bool := false
  chains : List WIntervalChainN3
  deriving DecidableEq, Repr

structure WRegionN3 where
  lo : ℚ
  hi : ℚ
  layers : List WTailLayerN3
  deriving DecidableEq, Repr

def WRegionN3.uncut (lo hi : ℚ) (chains : List WIntervalChainN3) : WRegionN3 :=
  ⟨lo, hi, [⟨0, 0, false, chains⟩]⟩

def checkWTailLayersN3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (regLo regHi : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)) :
    List WTailLayerN3 → Bool
  | [] => false
  | layer :: rest =>
    if layer.s_cut = 0 then
      let effHi := effRegHi regHi tailLeCtx
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx)
    else if layer.closeTailLe then
      let leCtx := some (layer.s_cut, layer.w_cut)
      let effHi := effRegHi regHi leCtx
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower leCtx geList pddCtx) &&
      checkWTailLayersN3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
        ((layer.s_cut, layer.w_cut) :: geList) rest
    else
      let effHi := effRegHi regHi tailLeCtx
      let geNext := (layer.s_cut, layer.w_cut) :: geList
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower tailLeCtx geNext pddCtx) &&
      checkWTailLayersN3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi
        (some (layer.s_cut, layer.w_cut)) geList rest

def checkWRegionN3 (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (reg : WRegionN3) : Bool :=
  checkWTailLayersN3 n r_hi cap bPrior B_scen B_lower pddCtx reg.lo reg.hi none [] reg.layers

/-- Independent Wave N3 `W`-interval shard. -/
structure N3Shard where
  regions : List WRegionN3
  deriving DecidableEq, Repr

def N3Shard.check (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (sh : N3Shard) : Bool :=
  sh.regions.all (checkWRegionN3 n r_hi cap bPrior B_scen B_round pddCtx)

/-- Single global descending-`B` Wave N3 round composed from an arbitrary list of `N3Shard`s. -/
structure N3ShardedRound where
  r_hi : ℕ
  B_scen : ℚ
  B_round : ℚ
  shards : List N3Shard
  deriving DecidableEq, Repr

def N3ShardedRound.allRegions (rd : N3ShardedRound) : List WRegionN3 :=
  rd.shards.flatMap (·.regions)

def N3ShardedRoundValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bPrior : Option ℚ) (rd : N3ShardedRound) : Prop :=
  1 ≤ rd.r_hi ∧ rd.r_hi ≤ n - 2 ∧ rd.B_scen ≤ rd.B_round ∧
  checkWCoverQuartic n (rd.allRegions.map fun reg => (reg.lo, reg.hi)) = true ∧
  ∀ sh ∈ rd.shards, sh.check n rd.r_hi cap bPrior rd.B_scen rd.B_round pddCtx = true

def N3ShardedLadderValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (B_final : ℚ) : Option ℚ → List N3ShardedRound → Prop
  | none, [] => False
  | some bPrior, [] => bPrior ≤ B_final
  | bPrior, rd :: rest =>
    N3ShardedRoundValid n cap pddCtx bPrior rd ∧
    N3ShardedLadderValid n cap pddCtx B_final (some rd.B_round) rest

/-! ### §3.1  PDD Monotonicity Transfer (`N1 ≤ N2`) -/

private theorem checkPddLogCertQ_mono_n3 {k N1 N2 gVal m_c k_c c_c d_c : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bThresh : ℚ}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkPddLogCertQ k N1 facs1 gVal bThresh m_c k_c c_c d_c = true) :
    checkPddLogCertQ k N2 facs2 gVal bThresh m_c k_c c_c d_c = true := by
  unfold checkPddLogCertQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hk, hg, hd, hpos⟩, hB⟩, hlt⟩
  have hpdd_le : gVal ^ (k - 1) * N1 * pddBonusList facs1 k ≤
      gVal ^ (k - 1) * N2 * pddBonusList facs2 k := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (gVal ^ (k - 1)) hle
  refine ⟨⟨⟨hk, hg, hd, lt_of_lt_of_le hpos hpdd_le⟩, hB⟩, ?_⟩
  exact lt_of_lt_of_le hlt (by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ m_c * (c_c + d_c) ^ k_c) hpdd_le)

private theorem checkStage2LagrangePddRowEtaQ_mono_n3 {n k r j M N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangePddRow}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    checkStage2LagrangePddRowEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B0 B_tgt row = true := by
  unfold checkStage2LagrangePddRowEtaQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hk, hGp, hdc, hpos, hth, hlag, hlam⟩, hB0⟩, hlt⟩, hsp⟩, huc⟩
  have hpdd_le : row.Gp ^ (k - 1) * N1 * pddBonusList facs1 k ≤
      row.Gp ^ (k - 1) * N2 * pddBonusList facs2 k := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (row.Gp ^ (k - 1)) hle
  refine ⟨⟨⟨⟨⟨hk, hGp, hdc, lt_of_lt_of_le hpos hpdd_le, hth, hlag, hlam⟩, hB0⟩, ?_⟩, hsp⟩, huc⟩
  exact lt_of_lt_of_le hlt (by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c) hpdd_le)

private theorem checkPddLadderBucketsEtaQ_mono_n3 {n k r j M N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B_lower : ℚ}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curD gTop : ℕ} {bs : List Stage2LagrangePddBucket},
      checkPddLadderBucketsEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B_lower curD gTop bs = true →
      checkPddLadderBucketsEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B_lower curD gTop bs = true
  | _, _, [], h => h
  | curD, gTop, b :: rest, h => by
    unfold checkPddLadderBucketsEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hsp⟩, huc⟩, hrest⟩
    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_n3 hle hrest⟩
    split_ifs at hpdd ⊢ with hd1
    · exact hpdd
    · exact checkPddLogCertQ_mono_n3 hle hpdd

private theorem witness_fused_check_mono {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {w : QuarticStage2WitnessFused}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList (some (N1, facs1)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList (some (N2, facs2)) = true := by
  cases w with
  | n2 w2 =>
    cases w2 with
    | ign w0 =>
      cases w0 with
      | dmax _ _ => exact h
      | rhoT3wDmax _ => exact h
      | wComplDmax _ => exact h
      | coloopComplement => exact h
      | pdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_n3 hle h.2⟩
      | rhoT3wPdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkPddLogCertQ_mono_n3 hle h.1.2⟩, h.2⟩
      | wComplPdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkPddLogCertQ_mono_n3 hle h.1.2⟩, h.2⟩
      | pddLadder _ row =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_n3 hle h.2⟩
        cases ht : row.topPdd with
        | none => simpa [ht] using h.1.2
        | some p =>
          rcases p with ⟨mT, kT, cT, dT⟩
          rw [ht] at h; exact checkPddLogCertQ_mono_n3 hle h.1.2
    | tailGeDmax _ _ _ => exact h
    | tailGePdd _ _ _ _ =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        checkStage2TailGePddRowEtaQ, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_n3 hle h.2.1.2⟩, h.2.2⟩⟩
    | tailLeLagrangeDmax _ _ => exact h
    | tailLeLagrangePdd _ _ =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        checkStage2LagrangeTailLePddEtaQ, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_n3 hle h.2.1.2⟩, h.2.2⟩⟩
  | t3wBoostUncond _ => exact h
  | t3wBoostSharp _ _ => exact h
  | rhoT3wBoostSharpDmax _ _ _ => exact h
  | rhoT3wBoostSharpPdd _ _ _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkRhoT3wBoostSharpPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_n3 hle h.1.2⟩, h.2⟩
  | branchCoupledDmax _ _ => exact h
  | branchCoupledPdd _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkStage2BranchCoupledPddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_n3 hle h.2.1.2⟩, h.2.2⟩⟩
  | tailLeLagrangeCoupledDmax _ _ => exact h
  | tailLeLagrangeCoupledPdd _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkStage2LagrangeTailLeCoupledPddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_n3 hle h.2.1.2⟩, h.2.2⟩⟩

private theorem checkStageStepsN3_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN3Entry}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepN3},
      checkQuarticStageStepsN3 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable curr steps = true →
      checkQuarticStageStepsN3 mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkQuarticStageStepsN3 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkStageStepsN3_mono hle h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepN3 at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have hc := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with h1 | h2
    · exact Or.inl h1
    · right
      cases hfind : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hfind] at h2
      | some adv =>
        simp only [hfind, Bool.and_eq_true] at h2 ⊢
        refine ⟨h2.1, ?_⟩
        have ha := h2.2
        unfold checkQuarticLevelAdvanceN3 at ha ⊢
        cases hrpp : rppTable[adv.rppIdx]? with
        | none => simp [hrpp] at ha
        | some rpp =>
          simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht | hw
          · exact Or.inl ht
          · right
            cases hwf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hwf] at hw
            | some pw =>
              simp only [hwf, Bool.and_eq_true] at hw ⊢
              exact ⟨hw.1, witness_fused_check_mono (hle (off + 2)) hw.2⟩

private theorem checkLadderRoundsN3_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN3Entry}
    {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepN3}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundN3},
      checkQuarticLadderRoundsN3 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsN3 mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => checkStageStepsN3_mono hle h
  | bPrior, rd :: rest, h => by
    unfold checkQuarticLadderRoundsN3 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkStageStepsN3_mono hle h.1, checkLadderRoundsN3_mono hle h.2⟩

private theorem checkCellChainN3_mono {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}
    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3Entry}
    {c : QuarticCellChainN3Cert}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkQuarticCellChainN3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList (some (N1, facs1)) hwTable rppTable c = true) :
    checkQuarticCellChainN3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList (some (N2, facs2)) hwTable rppTable c = true := by
  unfold checkQuarticCellChainN3 at h ⊢
  cases hhw : hwTable[c.hwIdx]? with
  | none => simp [hhw] at h
  | some hw =>
    simp only [hhw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkLadderRoundsN3_mono hle h.2⟩

private theorem checkWIntervalChainN3_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {iv : WIntervalChainN3}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList (some (N1, facs1)) iv = true) :
    checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList (some (N2, facs2)) iv = true := by
  unfold checkWIntervalChainN3 at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => checkCellChainN3_mono hle (h.1.2 c hc)⟩, checkCellChainN3_mono hle h.2⟩

private theorem checkWTailLayersN3_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {layers : List WTailLayerN3},
      checkWTailLayersN3 n r_hi cap bPrior B_scen B_lower (some (N1, facs1)) regLo regHi tailLeCtx geList layers = true →
      checkWTailLayersN3 n r_hi cap bPrior B_scen B_lower (some (N2, facs2)) regLo regHi tailLeCtx geList layers = true
  | _, _, [], h => h
  | tailLeCtx, geList, layer :: rest, h => by
    unfold checkWTailLayersN3 at h ⊢
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun iv hiv => checkWIntervalChainN3_mono hle (h.2 iv hiv)⟩
    · simp only [hs0, ite_false] at h ⊢
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN3_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN3_mono hle h.2⟩
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN3_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN3_mono hle h.2⟩

theorem n3Shard_check_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_round : ℚ} {sh : N3Shard}
    (hN : N1 ≤ N2)
    (h : sh.check n r_hi cap bPrior B_scen B_round (some (N1, facs)) = true) :
    sh.check n r_hi cap bPrior B_scen B_round (some (N2, facs)) = true := by
  unfold N3Shard.check at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun reg hreg => checkWTailLayersN3_mono (fun k => Nat.mul_le_mul_right _ hN) (h reg hreg)

theorem n3ShardedLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {B_final : ℚ} (hN : N1 ≤ N2) :
    ∀ {bPrior : Option ℚ} {rounds : List N3ShardedRound},
      N3ShardedLadderValid n cap (some (N1, facs)) B_final bPrior rounds →
      N3ShardedLadderValid n cap (some (N2, facs)) B_final bPrior rounds
  | none, [], h => h
  | some _, [], h => h
  | bPrior, rd :: rest, h => by
    cases bPrior <;> (
      unfold N3ShardedLadderValid at h ⊢
      rcases h with ⟨⟨h1, h2, h3, h4, h5⟩, hrest⟩
      exact ⟨⟨h1, h2, h3, h4, fun sh hsh => n3Shard_check_mono_pdd hN (h5 sh hsh)⟩,
        n3ShardedLadderValid_mono_pdd hN hrest⟩)

/-! ## §4  Soundness Proofs & Exported Top-Level Wave N3 Endpoints -/

private theorem gcd_le_subsetDmaxN3_n {n : ℕ} (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ∀ e : ℕ, e < (subsetDmaxTableN2 n).length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ (subsetDmaxTableN2 n).getD e 1 := by
  by_cases h17 : n = 17
  · subst h17; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_17_ok
  by_cases h18 : n = 18
  · subst h18; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_18_ok
  by_cases h19 : n = 19
  · subst h19; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_19_ok
  by_cases h20 : n = 20
  · subst h20; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_20_ok
  have htab : subsetDmaxTableN2 n = subsetDmaxTable n := by
    unfold subsetDmaxTableN2; split <;> first | omega | rfl
  rw [htab]; exact gcd_le_subsetDmax_n hn11 hn20 hprev hv hprim hce

private theorem lamHi_le_of_prod_lb_n3 {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ}
    (hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hp_posR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hlamQ; push_cast at h; exact h
  rw [div_le_iff₀ hprod_pos]
  have h1 : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    have h2 : (dCell : ℝ) ≤ (lamHi : ℝ) * (pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m :=
      (le_div_iff₀ hS_pos).mpr hlamR
    linarith [show (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) =
      (lamHi : ℝ) * (pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m by ring]
  have hlam_nn : 0 ≤ (lamHi : ℝ) := by
    have h3 : (0 : ℝ) ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := hD_nn.trans h1
    exact nonneg_of_mul_nonneg_left h3 (div_pos hp_posR hS_pos)
  exact h1.trans (mul_le_mul_of_nonneg_left hprod_lb hlam_nn)

private theorem hgs_restrict_n3 {n j : ℕ} (hjn : j ≤ n - 1)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ l : Fin (n - 1),
      wProjOff q vR (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l})) :
    ∀ k : Fin j,
      wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
        Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}) := by
  intro k
  have h1 := hgs ⟨k.1, by omega⟩
  have heq : (fun i : Fin (n - 1) => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < ⟨k.1, by omega⟩} =
      (fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k} := by
    ext x; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, lt_trans hi k.isLt⟩, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, by omega⟩, hi, rfl⟩
  rwa [heq] at h1

private theorem hgauss_restrict_n3 {n m j : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)) (hm : m ≤ n - 1)
    (hgauss : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) :
    ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩) := by
  intro i hi
  obtain ⟨r_i, μ, hmem, hμ, hgl⟩ := hgauss ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩ (by dsimp; omega)
  refine ⟨r_i, μ, ?_, hμ, hgl⟩
  have heq : (fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩} =
      (fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i} := by
    ext x; constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_trans hl i.isLt⟩, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_of_lt_of_le l.isLt hjm⟩, hl, rfl⟩
  rwa [heq] at hmem

private theorem sum_Iic_eq_sum_prefix_n3 {m : ℕ} (f : Fin m → ℝ) (jIdx : Fin m) :
    ∑ l ∈ Finset.Iic jIdx, f l = ∑ i : Fin (jIdx.1 + 1), f ⟨i.1, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
    (fun i _ => Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega)))
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun x hx => ⟨⟨x.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hx))⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

set_option maxHeartbeats 1600000 in
private theorem cell_chain_contradiction_n3 {n r m : ℕ}
    (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3Entry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN3Entry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN3Cert} (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hc_ok : checkQuarticCellChainN3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  unfold checkQuarticCellChainN3 at hc_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hc_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc_ok
    rcases hc_ok with ⟨⟨⟨⟨hc_r1, hc_rle, hm_pos, hm_eq, hhw_r, hinit_r, hinit_m, hX_posQ, hX_ineq⟩,
      hinit_ok⟩, hinit_fs⟩, hrounds_ok⟩
    have hm_val : n - 1 - c.r = m := by omega
    rw [hm_val] at hinit_m hinit_fs hrounds_ok
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    let q : Fin n → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
    have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
    obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
      exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
    let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
    let tBound : Fin m → ℝ := fun jIdx =>
      match c.mode with
      | .vor2D => dpVorPrefix tSeq jIdx
      | .hkz3 => ∑ l ∈ Finset.Iic jIdx, tSeq l
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := Rat.cast_pos.mpr hX_posQ
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : 4 * (n : ℝ) ^ 2 * D_cell ≤ 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have h2 : 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hX_ineq; push_cast at h'; exact h'
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2DN3 (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2DN3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN3) (curr : QuarticStageRow) (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb → Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) → (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr _ B_end B_lb hBend _ hBlb hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkQuarticStageStepsN3 at hlast
        have hBle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hlast
        have hlt_curr := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr (hBle.trans hBend)
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkQuarticStageStepsN3 at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN3 at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        have hcurr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hcurr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l :=
          hrow_prod_lb curr.row curr.B_stage hcm hcurr_ok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hcoord := hadv_all jIdx.1 jIdx.2
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcoord
          rcases hcoord with hmono | hadv_branch
          · exact (Rat.cast_le.mpr hmono).trans (hcurr_sat jIdx)
          · cases hfind : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind] at hadv_branch
            | some adv =>
              simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              by_contra hlt_tb; push Not at hlt_tb
              unfold checkQuarticLevelAdvanceN3 at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                let j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := by omega
                have hjm : j ≤ m := by omega
                have hjn2 : j ≤ n - 2 := by omega
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                have hrpp_j_eq : rpp.j = j := by omega
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    rw [h2]; exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 => simp only [tBound, hmode]; exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (hgauss_restrict_n3 hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                -- Extract violating rank-1 class `C` (with unconditional Boost/Edmonds when `rpp = .ign _`)!
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                    (rpp.isIgn = true →
                      (R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4) ∧
                      (∀ qEff : ℝ,
                        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
                        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                      (∀ qSumEff : ℝ,
                        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1))) := by
                  cases hrpp_c : rpp with
                  | ign e0 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                    simp only [QuarticRppN3Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                    have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                    have hRR : R ≤ (e0.r_rad : ℝ) := by
                      have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                        have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                      nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                    obtain ⟨C, h1, h2, h3, _, h5, hnot_pt, hnot_ed⟩ :=
                      rpp_entry_closure_boost_uncond e0 hj1 hjn2 hprev hv k₀ hmax B_int Vj
                        hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                        (tailGeListHead_valid hge) hround hrpp_ok
                    have hnot_qC : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                        ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                      intro qC hqC
                      refine hnot_pt qC (fun i hi => ?_)
                      have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                        have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                          unfold classWeightShareQuartic
                          exact div_nonneg (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                            (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                        linarith
                      nlinarith [hqC i hi, speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                    exact ⟨C, h1, h2, h3, h5, R, hR0, by simpa [QuarticRppN3Entry.effT3wFj] using hR_sq_Fj,
                      hnot_qC, fun _ => ⟨hR_sq_Fj, hnot_pt, hnot_ed⟩⟩
                  | n2 e2 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    cases he2 : e2 with
                    | ign e0 =>
                      rw [he2] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                      simp only [QuarticRppN3Entry.checkFjBound, QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                      have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                      have hRR : R ≤ (e0.r_rad : ℝ) := by
                        have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                          have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                        nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                        hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                        (tailGeListHead_valid hge) hround hrpp_ok
                      exact ⟨C, h1, h2, h3, h4, R, hR0,
                        by simpa [QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj] using hR_sq_Fj,
                        hnot, fun h => by simp [QuarticRppN3Entry.isIgn] at h⟩
                    | aniso _ _ _ _ _ _ =>
                      rw [he2] at hmodeOk
                      have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [he2] at hFj_ok
                        unfold QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot, fun h => by simp [QuarticRppN3Entry.isIgn] at h⟩
                      rw [he2]
                      dsimp only [QuarticRppN2Entry.effT3wFj]
                      exact (Real.sq_sqrt (div_nonneg hFj_nn (by norm_num))).le
                    | anisoFull _ _ _ _ _ _ _ _ _ =>
                      rw [he2] at hmodeOk
                      have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [he2] at hFj_ok
                        unfold QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                      have heff_nn : (0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                          rw [he2]; simp [QuarticRppN2Entry.effT3wFj]
                        linarith
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot, fun h => by simp [QuarticRppN3Entry.isIgn] at h⟩
                      rw [he2]; exact (Real.sq_sqrt (by rw [← he2]; linarith)).le
                  | anisoN3 j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                    simp only [QuarticRppN3Entry.j] at hrpp_j_eq
                    subst hrpp_j_eq
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq jIdx
                    have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb
                    have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                        (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                      have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq ⟨k, by omega⟩
                      rwa [hsum_k] at hsat_k
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                      (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                      hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_n3 (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                    have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      unfold QuarticRppN3Entry.checkFjBound at hFj_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                    have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                      have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                        Rat.cast_le.mpr (le_max_left _ _)
                      linarith
                    refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                      Real.sqrt_nonneg _, ?_, hnot, fun h => by simp [QuarticRppN3Entry.isIgn] at h⟩
                    simp only [QuarticRppN3Entry.effT3wFj]
                    exact (Real.sq_sqrt (by linarith)).le
                rcases hC_exists with ⟨C, _, hC2, hC_le, hC_rk, R_eff, hReff0, hReff_sq, hC_not_qC, hC_boost⟩
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                have hC_le_kMax : C.card ≤ (if c.sMax < j then n - j - 1 else n - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1 hcol_Vj C hC_le hC_rk
                  · exact hC_le
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
                      ((C.gcd v : ℕ) : ℝ) ^ 2 *
                        (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                  intro M_th2 hMth
                  cases hmode : c.mode with
                  | vor2D =>
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hdp_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_n3 tSeq jIdx
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => speedWeightQuartic_le_qMax
                    ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)))
                    (t3w_fj_closed_of_check hReff0 hReff_sq ht3w_ok)
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find, Bool.and_eq_true] at hs2_branch
                    rcases hs2_branch with ⟨⟨hboostOk, hrhoOk⟩, hs2_branch⟩
                    have hprod_pos : 0 < ∏ l : Fin m, tSeq l := Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    cases hw_c : pw.2 with
                    | n2 w2 =>
                      rw [hw_c] at hrhoOk hs2_branch
                      cases hw2 : w2 with
                      | ign w0 =>
                        rw [hw2] at hrhoOk hs2_branch
                        cases hw0 : w0 with
                        | dmax M_th2 row =>
                          rw [hw0] at hs2_branch
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                          have hlam_le := lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                          rw [hr_eq, hj_eq_adv] at hrow_dmax
                          have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                            (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                          exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                            bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                            hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_dmax
                        | pdd M_th2 row =>
                          rw [hw0] at hs2_branch
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check,
                              hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                            rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                            have hlam_le := lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                            rw [hr_eq, hj_eq_adv] at hrow_pdd
                            exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                              Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                              h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                              (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
                        | rhoT3wDmax M_th2 =>
                          rw [hw0] at hrhoOk hs2_branch
                          simp only [decide_eq_true_eq] at hrhoOk
                          have hReff_sq_Fj : R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 :=
                            hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
                          rw [hj_eq_adv] at hrho_ok
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2RhoT3wEtaQ at hrho_ok; exact (decide_eq_true_eq.mp hrho_ok).2.2.2.2.1
                          have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                            (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                          exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hReff0 hReff_sq_Fj hW_hi hd_le
                            (hshare_fn M_th2 hMth_pos) hC_not_qC hrho_ok
                        | rhoT3wPdd M_th2 row =>
                          rw [hw0] at hrhoOk hs2_branch
                          simp only [decide_eq_true_eq] at hrhoOk
                          have hReff_sq_Fj : R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 :=
                            hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                              QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                            rw [hj_eq_adv] at hs2_branch
                            have hMth_pos : 0 < M_th2 := by
                              unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hs2_branch
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch; exact hs2_branch.2.2.2.2.2.1
                            exact stage2_rhoT3w_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                              facs hfacs_pdd hdvd_pdd C rfl hReff0 hReff_sq_Fj hW_hi
                              (hshare_fn M_th2 hMth_pos) hC_not_qC hB0_log hs2_branch
                        | pddLadder M_th2 row =>
                          rw [hw0] at hs2_branch
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
                              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs2_branch
                            rcases hs2_branch with ⟨⟨⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, ⟨_, _⟩⟩, htop_ok⟩, hbuckets⟩
                            rw [hr_eq, hj_eq_adv] at hbuckets
                            have hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                              fun b hb => lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb (hlam_allQ b hb)
                            by_cases hge_g : row.gTop ≤ C.gcd v
                            · cases htp : row.topPdd with
                              | none =>
                                rw [htp] at htop_ok
                                rcases decide_eq_true_eq.mp htop_ok with ⟨hn11, hn20, _, _, he_lt, hgTop_eq⟩
                                have hdle := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                                  (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                                omega
                              | some tc =>
                                rcases tc with ⟨mT, kT, cT, dT⟩
                                rw [htp] at htop_ok
                                have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                  facs hfacs_pdd hdvd_pdd C rfl hge_g htop_ok
                                linarith
                            · have hd_pos : 1 ≤ C.gcd v := by
                                rcases hC_ne with ⟨i₀, hi₀⟩
                                exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv.1 i₀)
                              rcases exists_bucket_of_checkPddLadderBucketsEtaQ hd_pos (by omega) hbuckets with
                                ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
                              have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
                                by_cases h1 : b.dLo ≤ 1
                                · simp only [h1, ↓reduceIte] at hpdd_ok
                                  exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hBlb
                                · simp only [h1, ↓reduceIte] at hpdd_ok
                                  exact (pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                    facs hfacs_pdd hdvd_pdd C rfl hdlo_le hpdd_ok).le
                              let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
                              exact stage2_lagrange_dmax_eta_closed (row := drow) (by omega) hmr v hv.1 k₀ hmax z hdet bStar horth hgs
                                h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi hdhi_ge (hshare_fn M_th2 hMth_pos)
                                (hlam_all b hb_mem) hb_lb hdrow_ok
                        | wComplDmax M_th2 =>
                          rw [hw0] at hs2_branch
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hwc_ok⟩
                          rw [hj_eq_adv] at hwc_ok
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2WComplEtaQ at hwc_ok; exact (decide_eq_true_eq.mp hwc_ok).2.2.2.2.1
                          have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                            (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                          exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
                            (hshare_fn M_th2 hMth_pos) hwc_ok
                        | wComplPdd M_th2 row =>
                          rw [hw0] at hs2_branch
                          cases hpdd_eq : pddCtx with
                          | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                          | some ctx =>
                            rcases ctx with ⟨N_Q, facs⟩
                            rw [hpdd_eq] at hpdd
                            obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                            simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                              QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                            rw [hj_eq_adv] at hs2_branch
                            have hMth_pos : 0 < M_th2 := by
                              unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hs2_branch
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch; exact hs2_branch.2.2.2.2.2.1
                            exact stage2_wCompl_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                              facs hfacs_pdd hdvd_pdd C rfl hW_lo (hshare_fn M_th2 hMth_pos) hB0_log hs2_branch
                        | coloopComplement =>
                          rw [hw0] at hs2_branch
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                            QuarticStage2WitnessIgnition.check, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨hC_eq, hsj⟩
                          rw [hj_eq_adv] at hC_eq hsj
                          have hge_c := coloopSet_card_ge_of_rank_one_max_card (by omega) Vj hVj_props.2.1 C hC_eq hC_rk
                          omega
                      | tailGeDmax M_th2 s_t W_cut =>
                        rw [hw2] at hs2_branch
                        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hn11, hn20, he_lt, hmem_ge⟩, hcut_ok⟩
                        rw [hj_eq_adv] at hcut_ok
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2TailGeDmaxEtaQ at hcut_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.1.1
                        have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_tailGe_dmax_eta_closed hv.1 k₀ hmax C rfl (hge _ hmem_ge).2.2.2 hW_hi
                          hd_le (hshare_fn M_th2 hMth_pos) hcut_ok
                      | tailGePdd M_th2 s_t W_cut row =>
                        rw [hw2] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨hmem_ge, hcut_ok⟩
                          rw [hj_eq_adv] at hcut_ok
                          have hMth_pos : 0 < M_th2 := by
                            unfold checkStage2TailGePddRowEtaQ checkStage2TailGeDmaxEtaQ at hcut_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.2.1.1
                          exact stage2_tailGe_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd
                            C rfl (hge _ hmem_ge).2.2.2 hW_hi (hshare_fn M_th2 hMth_pos) hB0_log hcut_ok
                      | tailLeLagrangeDmax M_th2 row =>
                        rw [hw2] at hs2_branch
                        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
                        have hlam_le := lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                        have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_lagrange_tailLe_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                          bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                          hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
                      | tailLeLagrangePdd M_th2 row =>
                        rw [hw2] at hs2_branch
                        cases hpdd_eq : pddCtx with
                        | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hs2_branch
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpdd_eq] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
                            Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
                          have hlam_le := lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                          rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                          exact stage2_lagrange_tailLe_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                            Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                            h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                            (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_ok
                    | t3wBoostUncond cuts =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      exact t3wBoost_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hnot_pt (fun _ => hnot_ed) hs2_branch
                    | t3wBoostSharp cutsA cutsB =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      exact t3wBoostSharp_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hnot_pt (fun _ => hnot_ed) hs2_branch
                    | rhoT3wBoostSharpDmax M_th2 cutsA cutsB =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
                      rw [hj_eq_adv] at hrho_ok
                      have hM_pos : 0 < M_th2 := by
                        unfold checkRhoT3wBoostSharpEtaQ at hrho_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_ok; exact hrho_ok.1.1.2.2.2.2.1
                      have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact rhoT3wBoostSharp_eta_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hd_le
                        (hshare_fn M_th2 hM_pos) hnot_pt (fun _ => hnot_ed) hrho_ok
                    | rhoT3wBoostSharpPdd M_th2 cutsA cutsB row =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        simp only [hpdd_eq] at hs2_branch
                        unfold checkRhoT3wBoostSharpPddRowEtaQ at hs2_branch
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hGp2, hpdd_cert⟩, hrho_ok⟩
                        rw [hj_eq_adv] at hrho_ok
                        have hM_pos : 0 < M_th2 := by
                          unfold checkRhoT3wBoostSharpEtaQ at hrho_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_ok; exact hrho_ok.1.1.2.2.2.2.1
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        by_cases hge_g : row.Gp ≤ C.gcd v
                        · have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hge_g hpdd_cert
                          linarith
                        · exact rhoT3wBoostSharp_eta_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi (by omega)
                            (hshare_fn M_th2 hM_pos) hnot_pt (fun _ => hnot_ed) hrho_ok
                    | branchCoupledDmax M_th2 row =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨⟨hM_pos, hn11, hn20, _, _, he_lt, hp_pos⟩, hlam_both⟩, hbr_ok⟩
                      rw [hr_eq, hj_eq_adv] at hbr_ok
                      unfold Stage2BranchCoupledRow.checkLamHi at hlam_both
                      simp only [Bool.and_eq_true] at hlam_both
                      have hlam_a : ∀ lagB cert lamHi uCert, row.branchA = .lagMemC lagB cert lamHi uCert →
                          D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                        intro lagB cert lamHi uCert heq
                        have hq := hlam_both.1; rw [heq] at hq
                        exact lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                      have hlam_b : ∀ lagB cert lamHi uCert, row.lagNotC = some (lagB, cert, lamHi, uCert) →
                          D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                        intro lagB cert lamHi uCert heq
                        have hq := hlam_both.2; rw [heq] at hq
                        exact lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                      have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_branch_coupled_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj hW_lo hW_hi
                        hd_le (hshare_fn M_th2 hM_pos) hlam_a hlam_b hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
                    | branchCoupledPdd M_th2 row =>
                      rw [hw_c] at hboostOk hs2_branch
                      have hign : rpp.isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
                      obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
                      unfold QuarticStage2WitnessFused.check at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨⟨hM_pos, hp_pos⟩, hlam_both⟩, hbr_ok⟩
                        rw [hr_eq, hj_eq_adv] at hbr_ok
                        unfold Stage2BranchCoupledRow.checkLamHi at hlam_both
                        simp only [Bool.and_eq_true] at hlam_both
                        have hlam_a : ∀ lagB cert lamHi uCert, row.core.branchA = .lagMemC lagB cert lamHi uCert →
                            D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                          intro lagB cert lamHi uCert heq
                          have hq := hlam_both.1; rw [heq] at hq
                          exact lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                        have hlam_b : ∀ lagB cert lamHi uCert, row.core.lagNotC = some (lagB, cert, lamHi, uCert) →
                            D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                          intro lagB cert lamHi uCert heq
                          have hq := hlam_both.2; rw [heq] at hq
                          exact lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                        exact stage2_branch_coupled_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj hW_lo hW_hi
                          (hshare_fn M_th2 hM_pos) hlam_a hlam_b hB0_log hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
                    | tailLeLagrangeCoupledDmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessFused.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
                      have hlam_le := lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                      have hd_le := gcd_le_subsetDmaxN3_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_lagrange_tailLe_coupled_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                        hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
                    | tailLeLagrangeCoupledPdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessFused.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessFused.check, hpdd_eq,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
                        have hlam_le := lamHi_le_of_prod_lb_n3 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                        exact stage2_lagrange_tailLe_coupled_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
                          (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_ok
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundN3) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsN3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPriorCur rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbCur hok
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbCur hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hok
      | cons rd rest ih =>
        intro bPriorCur hbCur hok
        unfold checkQuarticLadderRoundsN3 at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge_mid; push Not at hge_mid
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbCur hge_mid
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hmin_lt : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbCur hlt_mid
        exact ih (min bPriorCur rd.B_mid) hmin_lt hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

private theorem interval_contradiction_n3 {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {iv : WIntervalChainN3}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN3 at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN3 at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hcov_ra
    have ha_sub' : r + 1 + (a - (r + 1)) = a := by omega
    rw [ha_sub'] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_s⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (n - 1 - r) + r = n - 1 := by omega
      have hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (n - 1 - r)), ∑ i : Fin n, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm Vj
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin n, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin n, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin n, (b c₀ k : ℝ) * (z ⟨l.1, by omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_n3 hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior_glob hlog_lb
        htailLe hge hpdd hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)), ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_n3 hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n3 {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {regLo regHi : ℚ}
    (hW_lo : (regLo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (regHi : ℝ)) :
    ∀ (layers : List WTailLayerN3) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN3] at hchk
  | layer :: rest, tailLeCtx, geList, hsn_opt, htailLe, hge, hchk => by
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
    have heff_hi : ∀ ctx, tailLeBoundValid n ctx → TailLeValid u k₀ ctx →
        totalWQuartic u ≤ ((effRegHi regHi ctx : ℚ) : ℝ) := fun ctx hsn htl => by
      cases ctx with
      | none => exact hW_hi
      | some sw =>
        rcases sw with ⟨s, wc⟩
        simp only [effRegHi, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact le_min hW_hi (totalWQuartic_le_of_tailLe hu k₀ hsn htl)
    unfold checkWTailLayersN3 at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
        hB_scen hprior_glob hlog_lb htailLe hge hpdd hI_lo hI_hi (hall iv hiv_mem)
    · simp only [hs0, ite_false] at hchk
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          exact tailLayers_contradiction_n3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb (tailLeCtx := some (layer.s_cut, layer.w_cut)) hle_c hge hpdd hI_lo hI_hi (hall iv hiv_mem)
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n3 hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- **Wave N3 Sharded Round Soundness (`log_speedProd_lt_of_n3_sharded_round`):** -/
theorem log_speedProd_lt_of_n3_sharded_round {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N3ShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N3ShardedRoundValid n cap pddCtx bPrior rd)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) := by
  rcases hvalid with ⟨hr1, hrle, hB_scen, hcover, hshards⟩
  by_contra hge; push Not at hge
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  rcases List.mem_flatMap.mp hreg_mem with ⟨sh, hsh_mem, hreg_sh⟩
  have hsh_ok := hshards sh hsh_mem
  unfold N3Shard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n3 hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- **Wave N3 Multi-Round Sharded Ladder Soundness (`log_speedProd_lt_of_n3_sharded_ladder`):** -/
theorem log_speedProd_lt_of_n3_sharded_ladder {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) :
    ∀ (rounds : List N3ShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N3ShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N3ShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n3_sharded_round hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n3_sharded_ladder hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

private theorem lonelyRunnerPosInt_N3_core {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3ShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N3ShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidIgnition v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n3_sharded_ladder hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- **Wave N3 Top-Level Endpoint 1 (`lonelyRunnerPosInt_of_n3_ladder_log_lb`):** -/
theorem lonelyRunnerPosInt_of_n3_ladder_log_lb {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3ShardedRound)
    (B_target : ℚ)
    (hladder : N3ShardedLadderValid n cap none B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_N3_core hn hprev cap hcap rounds B_target none hladder
    (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Wave N3 Top-Level Endpoint 2 (`lonelyRunnerPosInt_of_n3_ladder_primeCert`):**
100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`), zero-`hcell`, zero-`hcone`
sharded Wave N3 theorem accepting arbitrary `pc.D`, `facs`, `cap : HasCapSound n cap`, `B_target`,
and `rounds : List N3ShardedRound` (unifying Boost, Sharp Boost, Branch-Coupled Boost–Lagrange,
`Vor2D` N3 `L = 9..16`, `aniso3` `s = j - 2`, multi-level prefix coupling, and bi-directional
`WTailLayerN3` cascades!). -/
theorem lonelyRunnerPosInt_of_n3_ladder_primeCert {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_N3_core hn hprev cap hcap rounds B_target
    (some (pc.primes.prod, facs)) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩⟩

/-- **Wave N3 Top-Level Endpoint 3 (`lonelyRunnerPosInt_of_n3_ladder_primeCert_noImproper`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_of_n3_ladder_primeCert_noImproper {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_of_n3_ladder_primeCert hn hprev cap hcap rounds B_target pc facs
    hprime hfacs hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end N3ShardedLadder

/-! ## §5  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsN3

theorem smoke_n3_wf_cover_and_aniso3 :
    checkRppN3WfCoverQ (1 / 2) 4 [.aniso3 ⟨0, 4, 0, 1 / 4, 1 / 100, 1 / 50⟩] = true ∧
    checkRppN3WfCellFjQ 4 (1 / 2500) [1 / 10000, 1 / 5000, 3 / 10000]
      (.aniso3 ⟨0, 4, 0, 1 / 4, 1 / 100, 1 / 50⟩) = true := by
  decide +kernel

theorem smoke_n3_vor2d_pool_9 :
    checkPoolVor2DNatN3 9
      (fun i : Fin 9 => (i.1 + 1) * hkz3Scale)
      (fun _ : Fin 9 => 1) = true := by
  decide +kernel

end SmokeTestsN3

end LonelyRunner.QuarticN3Kernel
