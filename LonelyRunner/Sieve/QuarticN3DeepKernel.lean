module

public import LonelyRunner.Sieve.QuarticN3Kernel
public import LonelyRunner.Sieve.Rank3DeepShiftN3

@[expose] public section

/-! # Wave N3-W2 Deep Rank-3 Pure-Kernel Checker (`QuarticN3DeepKernel`)

100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`,
zero `native_decide`) strictly additive Wave N3-W2 checker extending `QuarticN3Kernel` with all
4 `Rank3DeepShiftN3` checkers while keeping all `QCert1` and `QCert3` modules untouched:

1. **§1  Deep Rank-2 & Rank-3 Flat-Shift Cell Covers (`RppN3Rank2CellDeep`, `RppN3Rank3CellDeep`):**
   - `RppN3Rank2CellDeep`: `.base` (`QuarticN2Kernel.checkRppN2CellQ`) and `.sharp`
     (`Rank3DeepShiftN3.checkRppN2CellSharpQ`, sounded by `rpp_n2_rank2_cell_sharp_sound` with
     `checkSharpRk1DropQ`, `s3Skip` handoff, and `exists_max_card_rank_flat` max-card cap).
   - `RppN3Rank3CellDeep`: `.base` (`Rank3FlatShiftN3.checkRppN3Rank3CellQ` + `checkSharpRk1DropQ`,
     sounded by `rpp_rank3_cell_sound`) and `.sharp` (`Rank3DeepShiftN3.checkRppN3Rank3CellSharpQ`,
     sounded by `rpp_rank3_cell_sharp_sound` with `checkSharpRk1DropQ`, `skip2` handoff, and
     `exists_max_card_rank_flat` max-card cap).
   - `rank3First : Bool` per-row flat-cascade ordering so either Rank-3 flats fire first (with
     `skip2 = n + 1`) and hand off `hno_big3` (`s3Skip`) to Rank-2 flats, OR Rank-2 flats fire
     first (with `s3Skip = n + 1`) and hand off `hno_big2` (`s2Skip`) to Rank-3 flats.
2. **§2  `s = j - 3` (`λ = 1, d₁ = 3`) `R++` Cells (`RppN3Sjm3WfCell`) & `QuarticRppN3DeepEntry`:**
   - `RppN3Sjm3WfCell`: `.iso` (`checkColoopLambdaTangCellSkipQ`) and `.aniso3Sjm3`
     (`Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ`, sounded by `rpp_sjm3_aniso3_skip_sound`).
   - `QuarticRppN3DeepEntry`: `.n3` (full `QuarticRppN3Entry` passthrough: `.ign`, `.n2`, `.anisoN3`)
     and `.anisoN3Deep` (full Wave N3-W2 dispatch across `s = 0`, `1 ≤ s ≤ sDirectMax`, `s = j - 3`,
     `s = j - 2`, `s = j - 1`).
3. **§3  Sharded Descending-`B` Ladder & Exported Top-Level Endpoints:**
   - Reuses `QuarticLevelAdvanceN3`, `QuarticStageStepN3`, `QuarticLadderRoundN3`,
     `QuarticCellChainN3Cert`, `QuarticStage2WitnessFused`, and `checkCellRowN3` verbatim!
   - `WIntervalChainN3Deep`, `WTailLayerN3Deep`, `WRegionN3Deep`, `N3DeepShard`,
     `N3DeepShardedRound`, `N3DeepShardedRoundValid`, `N3DeepShardedLadderValid`,
   - PDD monotonicity transfer (`n3DeepShard_check_mono_pdd`, `n3DeepShardedLadderValid_mono_pdd`),
   - `log_speedProd_lt_of_n3Deep_sharded_round`, `log_speedProd_lt_of_n3Deep_sharded_ladder`,
   - `lonelyRunnerPosInt_of_n3Deep_ladder_log_lb`, `lonelyRunnerPosInt_of_n3Deep_ladder_primeCert`,
     and `lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper`.
-/

namespace LonelyRunner.QuarticN3DeepKernel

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
open LonelyRunner.QuarticN3Kernel LonelyRunner.Rank3DeepShiftN3

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Deep Rank-2 & Rank-3 Flat-Shift Cell Covers -/

section DeepFlatCovers

/-- Wave N3-W2 Rank-2 flat cell: either base `checkRppN2CellQ` or sharpened
`checkRppN2CellSharpQ` (`m1Drop < 1`, `s3Skip` handoff, `useMaxCard` cap). -/
inductive RppN3Rank2CellDeep where
  | base (c : RppN2CellQ)
  | sharp (c : RppN2CellQ) (m1Drop : ℚ) (useMaxCard : Bool)
  deriving DecidableEq, Repr

def RppN3Rank2CellDeep.cell : RppN3Rank2CellDeep → RppN2CellQ
  | .base c => c
  | .sharp c _ _ => c

structure RppN3Rank2EntryDeep where
  kG : ℕ
  cellsA : List RppN3Rank2CellDeep
  cellsB : List RppN3Rank2CellDeep
  deriving DecidableEq, Repr

/-- Wave N3-W2 Rank-3 flat cell: either base `checkRppN3Rank3CellQ` (+ `checkSharpRk1DropQ` at `1`)
or sharpened `checkRppN3Rank3CellSharpQ` (`m1Drop < 1`, `skip2` handoff, `useMaxCard` cap). -/
inductive RppN3Rank3CellDeep where
  | base (c : RppN2CellQ)
  | sharp (c : RppN2CellQ) (m1Drop : ℚ) (useMaxCard : Bool)
  deriving DecidableEq, Repr

def RppN3Rank3CellDeep.cell : RppN3Rank3CellDeep → RppN2CellQ
  | .base c => c
  | .sharp c _ _ => c

structure RppN3Rank3EntryDeep where
  kH : ℕ
  cellsA : List RppN3Rank3CellDeep
  cellsB : List RppN3Rank3CellDeep
  deriving DecidableEq, Repr

/-- Generic `W`-interval cover checker for any cell list with `wLo`/`wHi` accessors. -/
def checkCellListCoverAux {α : Type*} (wLo wHi : α → ℚ) (hi cur : ℚ) : List α → Bool
  | [] => decide (hi ≤ cur)
  | c :: rest =>
    decide (wLo c ≤ cur ∧ wLo c ≤ wHi c) && checkCellListCoverAux wLo wHi hi (max cur (wHi c)) rest

def checkCellListCoverQ {α : Type*} (wLo wHi : α → ℚ) (lo hi : ℚ) (cells : List α) : Bool :=
  if hi < lo then true
  else match cells with
    | [] => false
    | c0 :: rest =>
      decide (wLo c0 ≤ lo ∧ wLo c0 ≤ wHi c0) && checkCellListCoverAux wLo wHi hi (wHi c0) rest

private theorem exists_cell_of_cellListCoverAux {α : Type*} {wLo wHi : α → ℚ} {hi : ℚ} :
    ∀ {cells : List α} {cur : ℚ},
      checkCellListCoverAux wLo wHi hi cur cells = true →
      ∀ {x : ℝ}, (cur : ℝ) ≤ x → x ≤ (hi : ℝ) →
        x ≤ (cur : ℝ) ∨ ∃ c ∈ cells, (wLo c : ℝ) ≤ x ∧ x ≤ (wHi c : ℝ)
  | [], cur, hchk, x, _, hx_hi => by
    unfold checkCellListCoverAux at hchk
    exact Or.inl (hx_hi.trans (Rat.cast_le.mpr (decide_eq_true_eq.mp hchk)))
  | c :: rest, cur, hchk, x, hx_lo, hx_hi => by
    unfold checkCellListCoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    by_cases hxc : x ≤ (wHi c : ℝ)
    · exact Or.inr ⟨c, List.mem_cons_self, (Rat.cast_le.mpr hlo).trans hx_lo, hxc⟩
    · push Not at hxc
      have hmax : ((max cur (wHi c) : ℚ) : ℝ) ≤ x := by rw [Rat.cast_max]; exact max_le hx_lo hxc.le
      rcases exists_cell_of_cellListCoverAux hrest hmax hx_hi with hle | ⟨c', hc', h1, h2⟩
      · rw [Rat.cast_max] at hle
        rcases le_total (cur : ℝ) (wHi c : ℝ) with h1 | h2
        · rw [max_eq_right h1] at hle; linarith
        · rw [max_eq_left h2] at hle; exact Or.inl hle
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

theorem exists_cell_of_cellListCover {α : Type*} {wLo wHi : α → ℚ} {lo hi : ℚ} {cells : List α}
    (hchk : checkCellListCoverQ wLo wHi lo hi cells = true)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ c ∈ cells, (wLo c : ℝ) ≤ x ∧ x ≤ (wHi c : ℝ) := by
  unfold checkCellListCoverQ at hchk
  split_ifs at hchk with hlt
  · have : (hi : ℝ) < (lo : ℝ) := Rat.cast_lt.mpr hlt; linarith
  · cases cells with
    | nil => simp at hchk
    | cons c0 rest =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlo0, _⟩, hrest⟩
      by_cases hx0 : x ≤ (wHi c0 : ℝ)
      · exact ⟨c0, List.mem_cons_self, (Rat.cast_le.mpr hlo0).trans hx_lo, hx0⟩
      · push Not at hx0
        rcases exists_cell_of_cellListCoverAux hrest hx0.le hx_hi with hle | hex
        · linarith
        · rcases hex with ⟨c', hc', h1, h2⟩
          exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

def checkRppN3Rank2CellCoverQ (lo hi : ℚ) (cells : List RppN3Rank2CellDeep) : Bool :=
  checkCellListCoverQ (fun c => c.cell.wLo) (fun c => c.cell.wHi) lo hi cells

def checkRppN3Rank3CellCoverQ (lo hi : ℚ) (cells : List RppN3Rank3CellDeep) : Bool :=
  checkCellListCoverQ (fun c => c.cell.wLo) (fun c => c.cell.wHi) lo hi cells

def checkRppN3Rank2CellDeepQ (n j s kG s3Skip : ℕ) (W_hi rT3wSq : ℚ) (caseA : Bool) :
    RppN3Rank2CellDeep → Bool
  | .base c =>
    checkRppN2CellQ n j s kG W_hi caseA c &&
    decide (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq)
  | .sharp c m1Drop useMaxCard =>
    checkRppN2CellSharpQ n j s kG s3Skip W_hi m1Drop caseA useMaxCard c &&
    decide (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq)

def checkRppN3Rank2CoverDeepQ (n j s s3Skip : ℕ) (W_lo W_hi rT3wSq : ℚ) (geList : List (ℕ × ℚ))
    (skipMinK : ℕ) (entries : List RppN3Rank2EntryDeep) : Bool :=
  if skipMinK > n then true
  else if !(2 ≤ j - s) then false
  else if skipMinK > n - j then true
  else
    let kLo := max 2 skipMinK
    let kHi := n - j
    (List.range (kHi + 1 - kLo)).all fun off =>
      let kG := kLo + off
      match entries.find? (fun e => e.kG == kG) with
      | none => false
      | some ent =>
        let loA := max (1 / 2) (W_lo - ((n - kG : ℕ) : ℚ) / 2)
        let hiA := min ((kG : ℚ) / 2) W_hi
        let loB := max (tailGeListWfFloor geList (n - kG)) (W_lo - ((n - kG : ℕ) : ℚ) / 2)
        let hiB := min ((kG : ℚ) / 2) (W_hi - 1 / 2)
        checkRppN3Rank2CellCoverQ loA hiA ent.cellsA &&
        ent.cellsA.all (checkRppN3Rank2CellDeepQ n j s kG s3Skip W_hi rT3wSq true) &&
        checkRppN3Rank2CellCoverQ loB hiB ent.cellsB &&
        ent.cellsB.all (checkRppN3Rank2CellDeepQ n j s kG s3Skip W_hi rT3wSq false)

def checkRppN3Rank2FjDeepQ (j : ℕ) (Fj : ℚ) (prevFs : List ℚ)
    (entries : List RppN3Rank2EntryDeep) : Bool :=
  entries.all fun ent =>
    (ent.cellsA ++ ent.cellsB).all fun c =>
      let cc := c.cell
      decide (Fj ≤ (if cc.lam = 1 then liftAniso1Hkz3Q j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
        else liftAniso2Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs))

def checkRppN3Rank3CellDeepQ (n j s kH skip2 : ℕ) (W_hi rT3wSq : ℚ) (caseA : Bool) :
    RppN3Rank3CellDeep → Bool
  | .base c =>
    let hOffSingle : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
    checkRppN3Rank3CellQ n j s kH skip2 W_hi caseA c &&
    checkSharpRk1DropQ n kH c.r1 (c.r2 ^ 2 * hOffSingle) 1 &&
    decide (c.r2 ^ 2 * hOffSingle ≤ rT3wSq)
  | .sharp c m1Drop useMaxCard =>
    checkRppN3Rank3CellSharpQ n j s kH skip2 W_hi m1Drop caseA useMaxCard c &&
    decide (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq)

def checkRppN3Rank3CoverDeepQ (n j s skip2 : ℕ) (W_lo W_hi rT3wSq : ℚ) (geList : List (ℕ × ℚ))
    (skipMinK : ℕ) (entries : List RppN3Rank3EntryDeep) : Bool :=
  if skipMinK > n then true
  else if !(3 ≤ j - s) then false
  else if skipMinK > n - j + 1 then true
  else
    let kLo := max 3 skipMinK
    let kHi := n - j + 1
    (List.range (kHi + 1 - kLo)).all fun off =>
      let kH := kLo + off
      match entries.find? (fun e => e.kH == kH) with
      | none => false
      | some ent =>
        let loA := max (1 / 2) (W_lo - ((n - kH : ℕ) : ℚ) / 2)
        let hiA := min ((kH : ℚ) / 2) W_hi
        let loB := max (tailGeListWfFloor geList (n - kH)) (W_lo - ((n - kH : ℕ) : ℚ) / 2)
        let hiB := min ((kH : ℚ) / 2) (W_hi - 1 / 2)
        checkRppN3Rank3CellCoverQ loA hiA ent.cellsA &&
        ent.cellsA.all (checkRppN3Rank3CellDeepQ n j s kH skip2 W_hi rT3wSq true) &&
        checkRppN3Rank3CellCoverQ loB hiB ent.cellsB &&
        ent.cellsB.all (checkRppN3Rank3CellDeepQ n j s kH skip2 W_hi rT3wSq false)

def checkRppN3Rank3FjDeepQ (j : ℕ) (Fj : ℚ) (prevFs : List ℚ)
    (entries : List RppN3Rank3EntryDeep) : Bool :=
  entries.all fun ent =>
    (ent.cellsA ++ ent.cellsB).all fun c =>
      let cc := c.cell
      decide (Fj ≤ (if cc.lam = 1 then liftAniso2Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
        else liftAniso3Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs))

private theorem tailGeListWfFloor_le_subset_not_k0 {n : ℕ} {u : Fin n → ℝ} {k₀ : Fin n}
    {geList : List (ℕ × ℚ)} (hge : TailGeListValid u k₀ geList)
    {H : Finset (Fin n)} (hk0H : k₀ ∉ H) :
    ((tailGeListWfFloor geList (n - H.card) : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
  unfold tailGeListWfFloor
  have hfold : ∀ (l : List (ℕ × ℚ)) (acc : ℚ),
      TailGeListValid u k₀ l →
      (acc : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) →
      ((l.foldl (fun a p => if n - H.card ≤ p.1 then max a p.2 else a) acc : ℚ) : ℝ) ≤
        ∑ i ∈ H, rppWQuartic (u i) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hval hacc
      refine ih _ (fun q hq => hval q (List.mem_cons_of_mem p hq)) ?_
      dsimp only; split_ifs with hle
      · rw [Rat.cast_max]; refine max_le hacc ?_
        have hp := hval p List.mem_cons_self
        have hH_le : H.card ≤ n := (Finset.card_le_univ H).trans_eq (Fintype.card_fin n)
        have hcard_le : n - p.1 ≤ H.card := by omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_le
        have hk0_notT : k₀ ∉ T := fun hk => hk0H (hT_sub hk)
        exact (hp.2.2.2 T hT_card hk0_notT).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ => rppWQuartic_nonneg (u i))
      · exact hacc
  exact hfold geList 0 hge (by simpa using Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))

private theorem lift_t3w_cell_radius {n : ℕ} {v : Fin n → ℕ} {k₀ : Fin n} {C : Finset (Fin n)}
    {c : RppN2CellQ} {rT3wSq : ℚ}
    (hr2_nn : (0 : ℚ) ≤ c.r2)
    (hlam_c : c.lam = 0 ∨ 0 < c.wLo)
    (hle : c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) ≤ rT3wSq)
    (hnot : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
        1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) :
    ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  intro qC hqC hqle
  have hh_nn : (0 : ℝ) ≤ if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by
    by_cases h0 : c.lam = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hlam_c.resolve_left h0
      positivity
  have hr_le : (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) ≤
      Real.sqrt (rT3wSq : ℝ) := by
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hh_nn]
    have hR : ((c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo) : ℚ) : ℝ) ≤ (rT3wSq : ℝ) :=
      Rat.cast_le.mpr hle
    by_cases h0 : c.lam = 0
    · simp only [h0, ite_true, mul_one] at hR ⊢; exact_mod_cast hR
    · simp only [h0, ite_false] at hR ⊢
      push_cast at hR; exact hR
  exact hnot qC hqC ((mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg _)).trans hqle)

/-- Soundness of `checkRppN3Rank2CoverDeepQ` (supporting both `.base` and `.sharp` rank-2 cells,
using `exists_max_card_rank_flat` to supply `hmax2` automatically!). -/
theorem rpp_n3_deep_rank2_cover_closure_qC {n j s s3Skip skipMinK : ℕ}
    (_hj1 : 1 ≤ j) (hjn : j ≤ n - 2) (hs_lt : s < j)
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
    (hno_big3 : 3 ≤ j - s → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    (G : Finset (Fin n)) (hGF : G ⊆ (coloopSet V)ᶜ) (hG_rk : matroidRank V G = 2) (hG_skip : skipMinK ≤ G.card)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)}
    {entries : List RppN3Rank2EntryDeep}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcov : checkRppN3Rank2CoverDeepQ n j s s3Skip W_lo W_hi rT3wSq geList skipMinK entries = true)
    (hFj : checkRppN3Rank2FjDeepQ j Fj prevFs entries = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨Gstar, hGstarF, hGstar_rk, hG_le_star, hGstar_flat, hGstar_max⟩ :=
    exists_max_card_rank_flat hGF hG_rk
  have hGstar_ge2 : 2 ≤ Gstar.card := by have := matroidRank_le_card V Gstar; omega
  have hGstar_ge_skip : skipMinK ≤ Gstar.card := hG_skip.trans hG_le_star
  have hGstar_le_n : Gstar.card ≤ n := (Finset.card_le_univ Gstar).trans_eq (Fintype.card_fin n)
  have hnot_gt_n : ¬ (skipMinK > n) := by omega
  unfold checkRppN3Rank2CoverDeepQ at hcov
  simp only [hnot_gt_n, ↓reduceIte] at hcov
  have hjs2 : 2 ≤ j - s := by by_contra h; simp [h] at hcov
  have hrk_F : matroidRank V (coloopSet V)ᶜ = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V at h
    omega
  have hGstar_le : Gstar.card ≤ n - j := by
    have hlt := card_le_of_subset_core_rank_lt V hV_dim hGstarF (by rw [hGstar_rk, hrk_F]; omega)
    omega
  have hnot_gt : ¬ (skipMinK > n - j) := by omega
  simp only [hjs2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt,
    List.all_eq_true, List.mem_range] at hcov
  set kLo := max 2 skipMinK
  have hoff : Gstar.card - kLo < (n - j) + 1 - kLo := by omega
  have hent_chk := hcov (Gstar.card - kLo) hoff
  have hkG_eq : kLo + (Gstar.card - kLo) = Gstar.card := by omega
  rw [hkG_eq] at hent_chk
  cases hfind : entries.find? (fun e => e.kG == Gstar.card) with
  | none => simp [hfind] at hent_chk
  | some ent =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true] at hent_chk
    rcases hent_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
    have hent_mem : ent ∈ entries := List.mem_of_find?_eq_some hfind
    unfold checkRppN3Rank2FjDeepQ at hFj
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
    have hdispatch : ∀ (caseA : Bool) (c : RppN3Rank2CellDeep),
        (caseA = true → k₀ ∈ Gstar) → (caseA = false → k₀ ∉ Gstar) →
        (c.cell.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) →
        ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (c.cell.wHi : ℝ) →
        checkRppN3Rank2CellDeepQ n j s Gstar.card s3Skip W_hi rT3wSq caseA c = true →
        Fj ≤ (if c.cell.lam = 1 then liftAniso1Hkz3Q j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs
              else liftAniso2Hkz3ExactQ j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs) →
        ∃ C : Finset (Fin n),
          Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
          ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
            ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
      intro caseA c hca hcb hlo hhi hcell_ok hcell_Fj
      cases c with
      | base cc =>
        unfold checkRppN3Rank2CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨hc_ok, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso1Hkz3Q j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso2Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_closure_qC hjs2 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq Gstar
          hGstarF hGstar_rk hGstar_flat rfl hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN2CellQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius hc_meta.1 hc_meta.2 hc_t3w hnot⟩
      | sharp cc m1Drop useMaxCard =>
        unfold checkRppN3Rank2CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨hc_ok, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso1Hkz3Q j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso2Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n2_rank2_cell_sharp_sound hjs2 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big3 Gstar
          hGstarF hGstar_rk hGstar_flat rfl (fun _ => hGstar_max) hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN2CellSharpQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius hc_meta.1 hc_meta.2 hc_t3w hnot⟩
    by_cases hk0G : k₀ ∈ Gstar
    · have hWG_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (1 / 2) (W_lo - ((n - Gstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Gstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le (by push_cast; exact hWG_ge_half) (by push_cast; exact hWG_ge_W)
      have hhiA : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((min ((Gstar.card : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWG_le_kG) hWG_le_W
      rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch true c (fun _ => hk0G) (fun h => by cases h) hclo hchi
        (hallA c hc_mem) (hFj_ent c (List.mem_append_left ent.cellsB hc_mem))
    · have hWG_ge_fl := tailGeListWfFloor_le_subset_not_k0 hge hk0G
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
      rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch false c (fun h => by cases h) (fun _ => hk0G) hclo hchi
        (hallB c hc_mem) (hFj_ent c (List.mem_append_right ent.cellsA hc_mem))

/-- Soundness of `checkRppN3Rank3CoverDeepQ` (supporting both `.base` and `.sharp` rank-3 cells,
using `exists_max_card_rank_flat` to supply `hmax3` automatically!). -/
theorem rpp_n3_deep_rank3_cover_closure_qC {n j s skip2 skipMinK : ℕ}
    (_hj1 : 1 ≤ j) (hjn : j ≤ n - 2) (_hs_lt : s < j)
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
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < skip2)
    (H : Finset (Fin n)) (hHF : H ⊆ (coloopSet V)ᶜ) (hH_rk : matroidRank V H = 3) (hH_skip : skipMinK ≤ H.card)
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)}
    {entries : List RppN3Rank3EntryDeep}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcov : checkRppN3Rank3CoverDeepQ n j s skip2 W_lo W_hi rT3wSq geList skipMinK entries = true)
    (hFj : checkRppN3Rank3FjDeepQ j Fj prevFs entries = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨Hstar, hHstarF, hHstar_rk, hH_le_star, hHstar_flat, hHstar_max⟩ :=
    exists_max_card_rank_flat hHF hH_rk
  have hHstar_ge3 : 3 ≤ Hstar.card := by have := matroidRank_le_card V Hstar; omega
  have hHstar_ge_skip : skipMinK ≤ Hstar.card := hH_skip.trans hH_le_star
  have hHstar_le_n : Hstar.card ≤ n := (Finset.card_le_univ Hstar).trans_eq (Fintype.card_fin n)
  have hnot_gt_n : ¬ (skipMinK > n) := by omega
  unfold checkRppN3Rank3CoverDeepQ at hcov
  simp only [hnot_gt_n, ↓reduceIte] at hcov
  have hjs3 : 3 ≤ j - s := by by_contra h; simp [h] at hcov
  have hrk_F : matroidRank V (coloopSet V)ᶜ = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V at h
    omega
  have hHstar_le : Hstar.card ≤ n - j + 1 := by
    have hlt := card_le_of_subset_core_rank_lt V hV_dim hHstarF (by rw [hHstar_rk, hrk_F]; omega)
    omega
  have hnot_gt : ¬ (skipMinK > n - j + 1) := by omega
  simp only [hjs3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt,
    List.all_eq_true, List.mem_range] at hcov
  set kLo := max 3 skipMinK
  have hoff : Hstar.card - kLo < (n - j + 1) + 1 - kLo := by omega
  have hent_chk := hcov (Hstar.card - kLo) hoff
  have hkH_eq : kLo + (Hstar.card - kLo) = Hstar.card := by omega
  rw [hkH_eq] at hent_chk
  cases hfind : entries.find? (fun e => e.kH == Hstar.card) with
  | none => simp [hfind] at hent_chk
  | some ent =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true] at hent_chk
    rcases hent_chk with ⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩
    have hent_mem : ent ∈ entries := List.mem_of_find?_eq_some hfind
    unfold checkRppN3Rank3FjDeepQ at hFj
    simp only [List.all_eq_true, decide_eq_true_eq] at hFj
    have hFj_ent := hFj ent hent_mem
    set M_v : ℝ := (v k₀ : ℝ)
    have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
    let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
    have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
       (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
    have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
    have hWH_le_kH : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (Hstar.card : ℝ) / 2 := by
      calc ∑ i ∈ Hstar, rppWQuartic (u i)
          ≤ ∑ _i ∈ Hstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (Hstar.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hWH_ge_W : (W_lo : ℝ) - ((n - Hstar.card : ℕ) : ℝ) / 2 ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := by
      have hcompl_card : Hstarᶜ.card = n - Hstar.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Hstarᶜ, rppWQuartic (u i) ≤ ((n - Hstar.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Hstarᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Hstarᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - Hstar.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : ∑ i ∈ Hstar, rppWQuartic (u i) + ∑ i ∈ Hstarᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl Hstar (fun i => rppWQuartic (u i))
      linarith [hW_lo]
    have hWH_le_W : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (W_hi : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Hstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
    have hdispatch : ∀ (caseA : Bool) (c : RppN3Rank3CellDeep),
        (caseA = true → k₀ ∈ Hstar) → (caseA = false → k₀ ∉ Hstar) →
        (c.cell.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) →
        ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (c.cell.wHi : ℝ) →
        checkRppN3Rank3CellDeepQ n j s Hstar.card skip2 W_hi rT3wSq caseA c = true →
        Fj ≤ (if c.cell.lam = 1 then liftAniso2Hkz3ExactQ j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs
              else liftAniso3Hkz3ExactQ j (4 * c.cell.r1 ^ 2) c.cell.alphaSq prevFs) →
        ∃ C : Finset (Fin n),
          Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
          ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
            ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
      intro caseA c hca hcb hlo hhi hcell_ok hcell_Fj
      cases c with
      | base cc =>
        unfold checkRppN3Rank3CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨⟨hc_ok, hm1_ok⟩, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso2Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso3Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_rank3_cell_sound hjs3 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big2 Hstar
          hHstarF hHstar_rk hHstar_flat rfl hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok hm1_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN3Rank3CellQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius hc_meta.1 hc_meta.2 hc_t3w hnot⟩
      | sharp cc m1Drop useMaxCard =>
        unfold checkRppN3Rank3CellDeepQ at hcell_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
        rcases hcell_ok with ⟨hc_ok, hc_t3w⟩
        have hlt_lift : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
            ((if cc.lam = 1 then liftAniso2Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs
              else liftAniso3Hkz3ExactQ j (4 * cc.r1 ^ 2) cc.alphaSq prevFs : ℚ) : ℝ) :=
          hS_lt.trans_le (Rat.cast_le.mpr hcell_Fj)
        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_rank3_cell_sharp_sound hjs3 hjn hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big2 Hstar
          hHstarF hHstar_rk hHstar_flat rfl (fun _ => hHstar_max) hca hcb hW_hi hlo hhi hprevF hlt_lift hc_ok
        have hc_meta : (0 : ℚ) ≤ cc.r2 ∧ (cc.lam = 0 ∨ 0 < cc.wLo) := by
          unfold checkRppN3Rank3CellSharpQ at hc_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
          exact ⟨hc_ok.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hc_ok.1.1.1.1.1.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨C, h1, h2, h3, h4, lift_t3w_cell_radius hc_meta.1 hc_meta.2 hc_t3w hnot⟩
    by_cases hk0H : k₀ ∈ Hstar
    · have hWH_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (1 / 2) (W_lo - ((n - Hstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Hstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le (by push_cast; exact hWH_ge_half) (by push_cast; exact hWH_ge_W)
      have hhiA : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ ((min ((Hstar.card : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWH_le_kH) hWH_le_W
      rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch true c (fun _ => hk0H) (fun h => by cases h) hclo hchi
        (hallA c hc_mem) (hFj_ent c (List.mem_append_left ent.cellsB hc_mem))
    · have hWH_ge_fl := tailGeListWfFloor_le_subset_not_k0 hge hk0H
      have hWH_le_sub : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Hstar ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; linarith
      have hloB : ((max (tailGeListWfFloor geList (n - Hstar.card)) (W_lo - ((n - Hstar.card : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
          ∑ i ∈ Hstar, rppWQuartic (u i) := by
        rw [Rat.cast_max]; exact max_le hWH_ge_fl (by push_cast; exact hWH_ge_W)
      have hhiB : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ ((min ((Hstar.card : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; exact hWH_le_kH) (by push_cast; exact hWH_le_sub)
      rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨c, hc_mem, hclo, hchi⟩
      exact hdispatch false c (fun h => by cases h) (fun _ => hk0H) hclo hchi
        (hallB c hc_mem) (hFj_ent c (List.mem_append_right ent.cellsA hc_mem))

/-- Pure-rational check for the `(s2Skip, s2Rank2, s3Skip, s3Rank3, rank3First)` flat cascade. -/
def checkDeepFlatCascadeQ (n j s : ℕ) (W_lo W_hi rT3wSq : ℚ) (geList : List (ℕ × ℚ))
    (s2Skip : ℕ) (s2Rank2 : List RppN3Rank2EntryDeep)
    (s3Skip : ℕ) (s3Rank3 : List RppN3Rank3EntryDeep) (rank3First : Bool) : Bool :=
  if rank3First then
    checkRppN3Rank3CoverDeepQ n j s (n + 1) W_lo W_hi rT3wSq geList s3Skip s3Rank3 &&
    checkRppN3Rank2CoverDeepQ n j s s3Skip W_lo W_hi rT3wSq geList s2Skip s2Rank2
  else
    checkRppN3Rank2CoverDeepQ n j s (n + 1) W_lo W_hi rT3wSq geList s2Skip s2Rank2 &&
    checkRppN3Rank3CoverDeepQ n j s s2Skip W_lo W_hi rT3wSq geList s3Skip s3Rank3

/-- Soundness of the bi-directional `rank3First` flat cascade: either closes via a heavy rank-2
or rank-3 flat cover, OR establishes BOTH `hno_big2` (`|G| < s2Skip`) and `hno_big3` (`|H| < s3Skip`). -/
theorem rpp_n3_deep_flat_cascade_qC {n j s s2Skip s3Skip : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) (hs_lt : s < j)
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
    {W_lo W_hi Fj rT3wSq : ℚ} {prevFs : List ℚ} {geList : List (ℕ × ℚ)}
    {s2Rank2 : List RppN3Rank2EntryDeep} {s3Rank3 : List RppN3Rank3EntryDeep} {rank3First : Bool}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hge : TailGeListValid (fun k => (v k : ℝ) / (v k₀ : ℝ)) k₀ geList)
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) < (Fj : ℝ))
    (hcas : checkDeepFlatCascadeQ n j s W_lo W_hi rT3wSq geList s2Skip s2Rank2 s3Skip s3Rank3 rank3First = true)
    (hFj2 : checkRppN3Rank2FjDeepQ j Fj prevFs s2Rank2 = true)
    (hFj3 : checkRppN3Rank3FjDeepQ j Fj prevFs s3Rank3 = true) :
    (∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt (rT3wSq : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∨
    ((∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip) ∧
     (∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)) := by
  unfold checkDeepFlatCascadeQ at hcas
  cases rank3First with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true] at hcas
    rcases hcas with ⟨hcov3, hcov2⟩
    by_cases hH_big : ∃ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ ∧ matroidRank V H = 3 ∧ s3Skip ≤ H.card
    · rcases hH_big with ⟨H, hHF, hHrk, hHskip⟩
      have htriv2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < n + 1 :=
        fun G _ _ => Nat.lt_succ_of_le ((Finset.card_le_univ G).trans_eq (Fintype.card_fin n))
      exact Or.inl (rpp_n3_deep_rank3_cover_closure_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq htriv2
        H hHF hHrk hHskip hW_lo hW_hi hge hprevF hS_lt hcov3 hFj3)
    · have hno3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip := by
        intro H hHF hHrk; by_contra hle; exact hH_big ⟨H, hHF, hHrk, by omega⟩
      by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
      · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
        exact Or.inl (rpp_n3_deep_rank2_cover_closure_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq (fun _ => hno3)
          G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hcov2 hFj2)
      · have hno2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip := by
          intro G hGF hGrk; by_contra hle; exact hG_big ⟨G, hGF, hGrk, by omega⟩
        exact Or.inr ⟨hno2, hno3⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcas
    rcases hcas with ⟨hcov2, hcov3⟩
    by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
    · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
      have htriv3 : 3 ≤ j - s → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < n + 1 :=
        fun _ H _ _ => Nat.lt_succ_of_le ((Finset.card_le_univ H).trans_eq (Fintype.card_fin n))
      exact Or.inl (rpp_n3_deep_rank2_cover_closure_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
        hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq htriv3
        G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hcov2 hFj2)
    · have hno2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip := by
        intro G hGF hGrk; by_contra hle; exact hG_big ⟨G, hGF, hGrk, by omega⟩
      by_cases hH_big : ∃ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ ∧ matroidRank V H = 3 ∧ s3Skip ≤ H.card
      · rcases hH_big with ⟨H, hHF, hHrk, hHskip⟩
        exact Or.inl (rpp_n3_deep_rank3_cover_closure_qC hj1 hjn hs_lt hprev hv k₀ hmax z B_int V
          hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno2
          H hHF hHrk hHskip hW_lo hW_hi hge hprevF hS_lt hcov3 hFj3)
      · have hno3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip := by
          intro H hHF hHrk; by_contra hle; exact hH_big ⟨H, hHF, hHrk, by omega⟩
        exact Or.inr ⟨hno2, hno3⟩

end DeepFlatCovers

/-! ## §2  Wave N3-W2 `R++` Entry (`RppN3Sjm3WfCell`, `QuarticRppN3DeepEntry`) -/

section RppN3Deep

/-- Wave N3-W2 `s = j - 3` (`rk(F) = 4`) `W_F`-partitioned cell supporting:
- `.iso`: isotropic coloop-tangent shift (`checkColoopLambdaTangCellSkipQ`),
- `.aniso3Sjm3`: anisotropic `λ = 1, dim E₁(F, 1) ≤ 3` (`Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ`,
  sounded by `Rank3DeepShiftN3.rpp_sjm3_aniso3_skip_sound`). -/
inductive RppN3Sjm3WfCell where
  | iso (wLo wHi lam : ℚ)
  | aniso3Sjm3 (c : RppN2CellQ)
  deriving DecidableEq, Repr

def RppN3Sjm3WfCell.wLo : RppN3Sjm3WfCell → ℚ
  | .iso wLo _ _ => wLo
  | .aniso3Sjm3 c => c.wLo

def RppN3Sjm3WfCell.wHi : RppN3Sjm3WfCell → ℚ
  | .iso _ wHi _ => wHi
  | .aniso3Sjm3 c => c.wHi

def checkRppN3Sjm3WfCoverQ (lo hi : ℚ) (cells : List RppN3Sjm3WfCell) : Bool :=
  checkCellListCoverQ RppN3Sjm3WfCell.wLo RppN3Sjm3WfCell.wHi lo hi cells

def checkRppN3Sjm3WfCellQ (n j s2Skip s3Skip : ℕ) (g r_rad W_hi : ℚ) (caseA : Bool) :
    RppN3Sjm3WfCell → Bool
  | .iso wLo wHi lam =>
    checkColoopLambdaTangCellSkipQ n j (j - 3) g r_rad W_hi s2Skip caseA ⟨wLo, wHi, lam⟩
  | .aniso3Sjm3 c =>
    checkRppN3Sjm3Aniso3SkipQ n j s2Skip s3Skip W_hi caseA c

def checkRppN3Sjm3WfCellFjQ (j : ℕ) (Fj : ℚ) (prevFs : List ℚ) : RppN3Sjm3WfCell → Bool
  | .iso _ _ _ => true
  | .aniso3Sjm3 c =>
    decide (4 * c.r1 ^ 2 ≤ Fj ∧ Fj ≤ liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs)

/-- Single `1 ≤ s ≤ sDirectMax` coloop row in `QuarticRppN3DeepEntry.anisoN3Deep`. -/
structure RppN3DeepColoopRow where
  cellsA : List ColoopWfCell
  cellsB : List ColoopWfCell
  s2Skip : ℕ
  s2Rank2 : List RppN3Rank2EntryDeep
  s3Skip : ℕ
  s3Rank3 : List RppN3Rank3EntryDeep
  rank3First : Bool
  deriving DecidableEq, Repr

/-- `s = j - 3` (`rk(F) = 4`) row in `QuarticRppN3DeepEntry.anisoN3Deep`. -/
structure RppN3DeepSjm3Row where
  cellsA : List RppN3Sjm3WfCell
  cellsB : List RppN3Sjm3WfCell
  s2Skip : ℕ
  s2Rank2 : List RppN3Rank2EntryDeep
  s3Skip : ℕ
  s3Rank3 : List RppN3Rank3EntryDeep
  rank3First : Bool
  deriving DecidableEq, Repr

/-- `s = j - 2` (`rk(F) = 3`) row in `QuarticRppN3DeepEntry.anisoN3Deep`. -/
structure RppN3DeepSjm2Row where
  cellsA : List RppN3WfCell
  cellsB : List RppN3WfCell
  s2Skip : ℕ
  s2Rank2 : List RppN3Rank2EntryDeep
  deriving DecidableEq, Repr

/-- Unified Wave N3-W2 `R++` table entry:
- `.n3 e`: full `QuarticRppN3Entry` passthrough (`.ign`, `.n2`, `.anisoN3`), preserving 100%
  of `QCert3` semantics and unconditional Boost support on `.n3 (.ign e)`!
- `.anisoN3Deep`: full Wave N3-W2 deep anisotropic `R++` with `s = j - 3` (`checkRppN3Sjm3Aniso3SkipQ`),
  heavy rank-3 flat covers (`checkRppN3Rank3CellQ` + `checkRppN3Rank3CellSharpQ`), and sharpened
  heavy rank-2 flat covers (`checkRppN2CellSharpQ`) across ALL `s ∈ [0, min sMax (j - 1)]`! -/
inductive QuarticRppN3DeepEntry where
  | n3 (e : QuarticRppN3Entry)
  | anisoN3Deep (j sMax : ℕ) (r_rad r_t3w_sq : ℚ)
      (s0Skip2 : ℕ) (s0Rank2 : List RppN3Rank2EntryDeep)
      (s0Skip3 : ℕ) (s0Rank3 : List RppN3Rank3EntryDeep) (s0Rank3First : Bool)
      (coloopRows : List RppN3DeepColoopRow)
      (sjm3Row : Option RppN3DeepSjm3Row)
      (sjm2Row : Option RppN3DeepSjm2Row)
      (sjm1Row : Option (List RppN3WfCell × List RppN3WfCell))
  deriving DecidableEq, Repr

def QuarticRppN3DeepEntry.j : QuarticRppN3DeepEntry → ℕ
  | .n3 e => e.j
  | .anisoN3Deep j _ _ _ _ _ _ _ _ _ _ _ _ => j

def QuarticRppN3DeepEntry.sMax : QuarticRppN3DeepEntry → ℕ
  | .n3 e => e.sMax
  | .anisoN3Deep _ sMax _ _ _ _ _ _ _ _ _ _ _ => sMax

def QuarticRppN3DeepEntry.effT3wFj (Fj : ℚ) : QuarticRppN3DeepEntry → ℚ
  | .n3 e => e.effT3wFj Fj
  | .anisoN3Deep _ _ _ r_t3w_sq _ _ _ _ _ _ _ _ _ => max Fj (4 * r_t3w_sq)

def QuarticRppN3DeepEntry.isIgn : QuarticRppN3DeepEntry → Bool
  | .n3 e => e.isIgn
  | .anisoN3Deep _ _ _ _ _ _ _ _ _ _ _ _ _ => false

def sDirectMaxAnisoN3Deep (j sMax : ℕ)
    (sjm3Row : Option RppN3DeepSjm3Row)
    (sjm2Row : Option RppN3DeepSjm2Row)
    (sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)) : ℕ :=
  let hi := min sMax (j - 1)
  let hi1 := if hi = j - 1 && 2 ≤ j && sjm1Row.isSome then hi - 1 else hi
  let hi2 := if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1
  let hi3 := if hi2 = j - 3 && 4 ≤ j && sjm3Row.isSome then hi2 - 1 else hi2
  hi3

def QuarticRppN3DeepEntry.check (n : ℕ) (W_lo W_hi : ℚ) (geList : List (ℕ × ℚ)) :
    QuarticRppN3DeepEntry → Bool
  | .n3 e => e.check n W_lo W_hi geList
  | .anisoN3Deep j sMax r_rad r_t3w_sq s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First
      coloopRows sjm3Row sjm2Row sjm1Row =>
    let g : ℚ := 1 / ((n : ℚ) + 1)
    let sDirectMax := sDirectMaxAnisoN3Deep j sMax sjm3Row sjm2Row sjm1Row
    decide (1 ≤ j ∧ j ≤ n - 2 ∧ 0 ≤ r_rad ∧ 0 ≤ r_t3w_sq ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
      2 * r_rad ^ 2 ≤ (1 / 2 - g) ^ 2) &&
    checkRppS0TangSkipQ n j g r_rad W_lo W_hi s0Skip2 &&
    checkDeepFlatCascadeQ n j 0 W_lo W_hi r_t3w_sq geList s0Skip2 s0Rank2 s0Skip3 s0Rank3 s0Rank3First &&
    (List.range sDirectMax).all (fun idx =>
      let s := idx + 1
      let row := coloopRows.getD idx ⟨[], [], n + 1, [], n + 1, [], false⟩
      let wfFloor := tailGeListWfFloor geList s
      checkColoopLambdaTangRowSkipQ n j s g r_rad W_lo W_hi wfFloor row.s2Skip row.cellsA row.cellsB &&
      checkDeepFlatCascadeQ n j s W_lo W_hi r_t3w_sq geList row.s2Skip row.s2Rank2 row.s3Skip row.s3Rank3 row.rank3First) &&
    (match sjm3Row with
      | none => true
      | some row =>
        if 4 ≤ j ∧ j - 3 ≤ sMax then
          let s := j - 3
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN3Sjm3WfCoverQ loA hiA row.cellsA &&
          row.cellsA.all (checkRppN3Sjm3WfCellQ n j row.s2Skip row.s3Skip g r_rad W_hi true) &&
          checkRppN3Sjm3WfCoverQ loB hiB row.cellsB &&
          row.cellsB.all (checkRppN3Sjm3WfCellQ n j row.s2Skip row.s3Skip g r_rad W_hi false) &&
          checkDeepFlatCascadeQ n j s W_lo W_hi r_t3w_sq geList row.s2Skip row.s2Rank2 row.s3Skip row.s3Rank3 row.rank3First
        else true) &&
    (match sjm2Row with
      | none => true
      | some row =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          let s := j - 2
          let wfFloor := tailGeListWfFloor geList s
          let loA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
          let hiA := min (((n - s : ℕ) : ℚ) / 2) W_hi
          let loB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
          let hiB := min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2)
          checkRppN3WfCoverQ loA hiA row.cellsA &&
          row.cellsA.all (checkRppN3Sjm2WfCellQ n j row.s2Skip g r_rad W_hi true) &&
          checkRppN3WfCoverQ loB hiB row.cellsB &&
          row.cellsB.all (checkRppN3Sjm2WfCellQ n j row.s2Skip g r_rad W_hi false) &&
          checkRppN3Rank2CoverDeepQ n j s (n + 1) W_lo W_hi r_t3w_sq geList row.s2Skip row.s2Rank2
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

def QuarticRppN3DeepEntry.checkFjBound (Fj : ℚ) (prevFs : List ℚ) : QuarticRppN3DeepEntry → Bool
  | .n3 e => e.checkFjBound Fj prevFs
  | .anisoN3Deep j sMax r_rad _ _ s0Rank2 _ s0Rank3 _ coloopRows sjm3Row sjm2Row sjm1Row =>
    decide (0 ≤ Fj ∧ Fj ≤ 4 * r_rad ^ 2) &&
    checkRppN3Rank2FjDeepQ j Fj prevFs s0Rank2 &&
    checkRppN3Rank3FjDeepQ j Fj prevFs s0Rank3 &&
    coloopRows.all (fun row =>
      checkRppN3Rank2FjDeepQ j Fj prevFs row.s2Rank2 &&
      checkRppN3Rank3FjDeepQ j Fj prevFs row.s3Rank3) &&
    (match sjm3Row with
      | none => true
      | some row =>
        if 4 ≤ j ∧ j - 3 ≤ sMax then
          (row.cellsA ++ row.cellsB).all (checkRppN3Sjm3WfCellFjQ j Fj prevFs) &&
          checkRppN3Rank2FjDeepQ j Fj prevFs row.s2Rank2 &&
          checkRppN3Rank3FjDeepQ j Fj prevFs row.s3Rank3
        else true) &&
    (match sjm2Row with
      | none => true
      | some row =>
        if 3 ≤ j ∧ j - 2 ≤ sMax then
          (row.cellsA ++ row.cellsB).all (checkRppN3WfCellFjQ j Fj prevFs) &&
          checkRppN3Rank2FjDeepQ j Fj prevFs row.s2Rank2
        else true) &&
    (match sjm1Row with
      | none => true
      | some (cA, cB) =>
        if 2 ≤ j ∧ j - 1 ≤ sMax then
          (cA ++ cB).all (checkRppN3WfCellFjQ j Fj prevFs)
        else true)

set_option maxHeartbeats 1200000 in
/-- **Master Soundness of `QuarticRppN3DeepEntry.anisoN3Deep` (`rpp_anisoN3Deep_closure_qC`):**
Dispatches `s = j - 1`, `s = j - 2`, `s = j - 3` (including `checkRppN3Sjm3Aniso3SkipQ`),
`s = 0`, and `1 ≤ s ≤ sDirectMax`, with bi-directional `rank3First` heavy rank-2/rank-3
flat cascades (`checkRppN2CellSharpQ`, `checkRppN3Rank3CellQ`, `checkRppN3Rank3CellSharpQ`). -/
theorem rpp_anisoN3Deep_closure_qC {n j sMax : ℕ} {r_rad r_t3w_sq : ℚ}
    {s0Skip2 : ℕ} {s0Rank2 : List RppN3Rank2EntryDeep}
    {s0Skip3 : ℕ} {s0Rank3 : List RppN3Rank3EntryDeep} {s0Rank3First : Bool}
    {coloopRows : List RppN3DeepColoopRow}
    {sjm3Row : Option RppN3DeepSjm3Row}
    {sjm2Row : Option RppN3DeepSjm2Row}
    {sjm1Row : Option (List RppN3WfCell × List RppN3WfCell)}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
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
    (hchk : (QuarticRppN3DeepEntry.anisoN3Deep j sMax r_rad r_t3w_sq s0Skip2 s0Rank2
      s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row).check n W_lo W_hi geList = true)
    (hFj_ok : (QuarticRppN3DeepEntry.anisoN3Deep j sMax r_rad r_t3w_sq s0Skip2 s0Rank2
      s0Skip3 s0Rank3 s0Rank3First coloopRows sjm3Row sjm2Row sjm1Row).checkFjBound Fj prevFs = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold QuarticRppN3DeepEntry.check at hchk
  unfold QuarticRppN3DeepEntry.checkFjBound at hFj_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk hFj_ok
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, _, hr_rad_nn, hrt3w_nn, hWlo_pos, hWlo_hi, hQ2⟩, hs0_chk⟩, hs0_cas⟩, hrows_chk⟩, hsjm3_chk⟩, hsjm2_chk⟩, hsjm1_chk⟩
  rcases hFj_ok with ⟨⟨⟨⟨⟨⟨⟨hFj_nn, hFj_4r⟩, hs0_Fj2⟩, hs0_Fj3⟩, hrows_Fj⟩, hsjm3_Fj⟩, hsjm2_Fj⟩, hsjm1_Fj⟩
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
      simp only [Rat.cast_mul, Rat.cast_ofNat] at h; exact h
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
    rw [← Real.sqrt_sq hr1R]; refine Real.sqrt_le_sqrt ?_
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
  -- 2. `s = j - 2` branch (with sharpened rank-2 cover!)
  · by_cases hbr2 : (coloopSet V).card = j - 2 ∧ 3 ≤ j ∧ j - 2 ≤ sMax ∧ sjm2Row.isSome
    · rcases hbr2 with ⟨hSeq, hj3, hsle2, hsome2⟩
      cases sjm2Row with
      | none => simp at hsome2
      | some p2 =>
        rcases p2 with ⟨cellsA, cellsB, s2Skip, s2Rank2⟩
        simp only [hj3, hsle2, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm2_chk hsjm2_Fj
        rcases hsjm2_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, hs2_r2⟩
        rcases hsjm2_Fj with ⟨hs2_wfFj, hs2_r2Fj⟩
        by_cases hG_big : ∃ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ ∧ matroidRank V G = 2 ∧ s2Skip ≤ G.card
        · rcases hG_big with ⟨G, hGF, hGrk, hGskip⟩
          have htriv3 : 3 ≤ j - (j - 2) → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < n + 1 :=
            fun _ H _ _ => Nat.lt_succ_of_le ((Finset.card_le_univ H).trans_eq (Fintype.card_fin n))
          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_n3_deep_rank2_cover_closure_qC hj1 hjn (by omega) hprev hv k₀ hmax
            z B_int V hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
            hSeq htriv3 G hGF hGrk hGskip hW_lo hW_hi hge hprevF hS_lt hs2_r2 hs2_r2Fj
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
    -- 3. `s = j - 3` branch (Wave N3-W2: `checkRppN3Sjm3Aniso3SkipQ` + Rank-2/Rank-3 cascade!)
    · by_cases hbr3 : (coloopSet V).card = j - 3 ∧ 4 ≤ j ∧ j - 3 ≤ sMax ∧ sjm3Row.isSome
      · rcases hbr3 with ⟨hSeq, hj4, hsle3, hsome3⟩
        cases sjm3Row with
        | none => simp at hsome3
        | some p3 =>
          rcases p3 with ⟨cellsA, cellsB, s2Skip, s2Rank2, s3Skip, s3Rank3, r3First⟩
          simp only [hj4, hsle3, and_self, ite_true, Bool.and_eq_true, List.all_eq_true] at hsjm3_chk hsjm3_Fj
          rcases hsjm3_chk with ⟨⟨⟨⟨hcovA, hallA⟩, hcovB⟩, hallB⟩, hs3_cas⟩
          rcases hsjm3_Fj with ⟨⟨hs3_wfFj, hs3_r2Fj⟩, hs3_r3Fj⟩
          rcases rpp_n3_deep_flat_cascade_qC hj1 hjn (by omega) hprev hv k₀ hmax z B_int V
            hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
            hSeq hW_lo hW_hi hge hprevF hS_lt hs3_cas hs3_r2Fj hs3_r3Fj with
            ⟨C, h1, h2, h3, h4, hnot⟩ | ⟨hno_big2, hno_big3⟩
          · exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
          · have hS1 : 1 ≤ (coloopSet V).card := by omega
            have hS_ne : coloopSet V ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.Nonempty.ne_empty
            have hdispatch3 : ∀ (caseA : Bool) (cell : RppN3Sjm3WfCell),
                (caseA = true → k₀ ∈ (coloopSet V)ᶜ) → (caseA = false → k₀ ∉ (coloopSet V)ᶜ) →
                (cell.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) →
                ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (cell.wHi : ℝ) →
                checkRppN3Sjm3WfCellQ n j s2Skip s3Skip (1 / ((n : ℚ) + 1)) r_rad W_hi caseA cell = true →
                checkRppN3Sjm3WfCellFjQ j Fj prevFs cell = true →
                ∃ C : Finset (Fin n), Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
                  matroidRank V C = 1 ∧ ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                    ¬ (Real.sqrt qC * Real.sqrt ((max Fj (4 * r_t3w_sq) : ℚ) / 4 : ℝ) ≤
                      1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
              intro caseA cell hca hcb hclo hchi hcell_ok hcell_Fj
              cases cell with
              | iso wLo wHi lam =>
                unfold checkRppN3Sjm3WfCellQ at hcell_ok
                have hres := checkColoopLambdaTangCellSkipQ_sound hu hk₀ V huV hV_dim hS1 (by omega : (coloopSet V).card < j) hjn
                  (caseA := caseA) (by cases caseA <;> simp_all) hg0 hg2 hr_rad_nn hWhi_pos
                  (cell := ⟨wLo, wHi, lam⟩) (hWF_eq.symm ▸ (by simpa [RppN3Sjm3WfCell.wLo] using hclo))
                  (hWF_eq.symm ▸ (by simpa [RppN3Sjm3WfCell.wHi] using hchi)) (hW_eq_tot.symm ▸ hW_hi) (by rw [hSeq]; exact hcell_ok)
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
              | aniso3Sjm3 c3 =>
                unfold checkRppN3Sjm3WfCellQ at hcell_ok
                unfold checkRppN3Sjm3WfCellFjQ at hcell_Fj
                simp only [decide_eq_true_eq] at hcell_Fj
                have hres := rpp_sjm3_aniso3_skip_sound hprev hv hMv_pos hu (fun _ => rfl) hk₀
                  B_int V hV_intSpan hV_dim hvV hSeq hno_big2 hno_big3 z hzV hV_span_z bStar
                  hb_pos horth hgs ht_kz ht_hkz3 hprevF hW_hi (by cases caseA <;> simp_all) hclo hchi hcell_ok
                rcases hres with hge_lift | ⟨C, h1, h2, h3, h4, hnot⟩
                · have hle_lift : (Fj : ℝ) ≤ (liftAniso3Hkz3ExactQ j (4 * c3.r1 ^ 2) c3.alphaSq prevFs : ℝ) :=
                    Rat.cast_le.mpr hcell_Fj.2
                  linarith
                · have hr1_0 : 0 ≤ c3.r1 := by
                    unfold checkRppN3Sjm3Aniso3SkipQ at hcell_ok
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_ok
                    exact hcell_ok.1.1.1.2.2.2.2.2.1
                  exact ⟨C, h1, h2, h3, h4, hlift_t3w (hr1_le_eff hr1_0 hcell_Fj.1) hnot⟩
            obtain ⟨hwf_fl, hWF_ge_W, hWF_le_kF⟩ := hWF_bounds_of (j - 3) hSeq
            by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
            · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
                rw [hk₀, rppWQuartic_one] at h1; exact h1
              have hloA : ((max (max (1 / 2) (tailGeListWfFloor geList (j - 3))) (W_lo - ((j - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                  ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                rw [Rat.cast_max, Rat.cast_max]
                exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
              have hhiA : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 3) : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
                rw [Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
              rcases exists_cell_of_cellListCover hcovA hloA hhiA with ⟨cell, hcell_mem, hclo, hchi⟩
              exact hdispatch3 true cell (fun _ => hk0F) (fun h => by cases h) hclo hchi
                (hallA cell hcell_mem) (hs3_wfFj cell (List.mem_append_left cellsB hcell_mem))
            · have hloB : ((max (max 0 (tailGeListWfFloor geList (j - 3))) (W_lo - ((j - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ) ≤
                  ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
                rw [Rat.cast_max, Rat.cast_max, Rat.cast_zero]
                exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
              have hhiB : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ ((min (((n - (j - 3) : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
                rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) ?_
                have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
                rw [hk₀, rppWQuartic_one] at h1
                have hsub : (coloopSet V)ᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
                  Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
                have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
                unfold totalWQuartic at hW_hi; push_cast; linarith
              rcases exists_cell_of_cellListCover hcovB hloB hhiB with ⟨cell, hcell_mem, hclo, hchi⟩
              exact hdispatch3 false cell (fun h => by cases h) (fun _ => hk0F) hclo hchi
                (hallB cell hcell_mem) (hs3_wfFj cell (List.mem_append_right cellsA hcell_mem))
      -- 4. `s = 0` or `1 ≤ s ≤ sDirectMax` (coloop-tangent + deep rank-2/rank-3 cascade!)
      · by_cases hS_lt_j : (coloopSet V).card < j
        · by_cases hS_emp : coloopSet V = ∅
          · have hSeq0 : (coloopSet V).card = 0 := by rw [hS_emp, Finset.card_empty]
            rcases rpp_n3_deep_flat_cascade_qC hj1 hjn (by omega) hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              hSeq0 hW_lo hW_hi hge hprevF hS_lt hs0_cas hs0_Fj2 hs0_Fj3 with
              ⟨C, h1, h2, h3, h4, hnot⟩ | ⟨hno_big2, _⟩
            · exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
            · have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
                B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (by
                  intro _
                  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
                    fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
                  intro G hGF hG2; simp_rw [shiftedLeverage_zero]
                  have hns : ¬ (matroidRank V G = 2 ∧ s0Skip2 ≤ G.card) := fun h => by
                    have := hno_big2 G hGF h.1; omega
                  simpa [hg_cast, q, u, M_v] using
                    checkRppS0TangSkipQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
          · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
            have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt_j
            have hidx : (coloopSet V).card - 1 < sDirectMaxAnisoN3Deep j sMax sjm3Row sjm2Row sjm1Row := by
              unfold sDirectMaxAnisoN3Deep
              dsimp only
              have hle_hi : (coloopSet V).card ≤ min sMax (j - 1) := by omega
              have hle1 : (coloopSet V).card ≤
                  (if min sMax (j - 1) = j - 1 && 2 ≤ j && sjm1Row.isSome then min sMax (j - 1) - 1 else min sMax (j - 1)) := by
                split_ifs with h1
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  have hne : (coloopSet V).card ≠ j - 1 := fun heq => hbr1 ⟨heq, h1.1.2, by omega, h1.2⟩
                  omega
                · exact hle_hi
              set hi1 := if min sMax (j - 1) = j - 1 && 2 ≤ j && sjm1Row.isSome then min sMax (j - 1) - 1 else min sMax (j - 1)
              have hle2 : (coloopSet V).card ≤
                  (if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1) := by
                split_ifs with h2
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                  have hne : (coloopSet V).card ≠ j - 2 := fun heq => hbr2 ⟨heq, h2.1.2, by omega, h2.2⟩
                  omega
                · exact hle1
              set hi2 := if hi1 = j - 2 && 3 ≤ j && sjm2Row.isSome then hi1 - 1 else hi1
              have hle3 : (coloopSet V).card ≤
                  (if hi2 = j - 3 && 4 ≤ j && sjm3Row.isSome then hi2 - 1 else hi2) := by
                split_ifs with h3
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
                  have hne : (coloopSet V).card ≠ j - 3 := fun heq => hbr3 ⟨heq, h3.1.2, by omega, h3.2⟩
                  omega
                · exact hle2
              omega
            have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
            have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
            rw [hs_eq] at hrow_chk
            set s := (coloopSet V).card
            set row := coloopRows.getD (s - 1) ⟨[], [], n + 1, [], n + 1, [], false⟩
            have hrow_Fj : checkRppN3Rank2FjDeepQ j Fj prevFs row.s2Rank2 = true ∧
                checkRppN3Rank3FjDeepQ j Fj prevFs row.s3Rank3 = true := by
              by_cases hlt : s - 1 < coloopRows.length
              · have hmem : row ∈ coloopRows := by
                  dsimp only [row]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
                exact hrows_Fj row hmem
              · have hdef : row = ⟨[], [], n + 1, [], n + 1, [], false⟩ := by
                  dsimp only [row]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                rw [hdef]; exact ⟨rfl, rfl⟩
            rcases rpp_n3_deep_flat_cascade_qC hj1 hjn hS_lt_j hprev hv k₀ hmax z B_int V
              hV_intSpan hV_span_z hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3
              rfl hW_lo hW_hi hge hprevF hS_lt hrow_chk.2 hrow_Fj.1 hrow_Fj.2 with
              ⟨C, h1, h2, h3, h4, hnot⟩ | ⟨hno_big2, _⟩
            · exact ⟨C, h1, h2, h3, h4, hlift_t3w hrt3w_le_eff hnot⟩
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
                      have hns : ¬ (matroidRank V G = 2 ∧ row.s2Skip ≤ G.card) := fun h => by
                        have := hno_big2 G hGF h.1; omega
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
                      have hns : ¬ (matroidRank V G = 2 ∧ row.s2Skip ≤ G.card) := fun h => by
                        have := hno_big2 G hGF h.1; omega
                      simpa [hg_cast, q, u, M_v] using hres.2.2 G hGF hG2 hns)
              rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
              exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩
        · have hcol_res := rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le
            B_int V hV_intSpan hV_dim hvV hR0 hRR_global hQ_col_global hround (fun hlt => (hS_lt_j hlt).elim)
          rcases hcol_res with ⟨C, h1, h2, h3, h4, hnot⟩
          exact ⟨C, h1, h2, h3, h4, hlift_t3w hR_le_eff hnot⟩

end RppN3Deep

/-! ## §3  Unified Wave N3-W2 Sharded Ladder Types & Checkers -/

section N3DeepShardedLadder

/-- Pure-rational check for `QuarticLevelAdvanceN3` against a `QuarticRppN3DeepEntry` table. -/
def checkQuarticLevelAdvanceN3Deep (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (prevFs : List ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppN3DeepEntry) (adv : QuarticLevelAdvanceN3) : Bool :=
  let j := adv.jIdx + 1
  let kMax := if sMax < j then n - j - 1 else n - j
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    let modeOk := match rpp with
      | .n3 (.ign _) => true
      | .n3 (.n2 (.ign _)) => true
      | .n3 _ => mode == .hkz3
      | .anisoN3Deep _ _ _ _ _ _ _ _ _ _ _ _ _ => mode == .hkz3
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

def checkQuarticStageStepN3Deep (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3DeepEntry)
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
      checkQuarticLevelAdvanceN3Deep mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        curr.row.Fs tailLeCtx geList pddCtx rppTable adv

def checkQuarticStageStepsN3Deep (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3DeepEntry)
    (curr : QuarticStageRow) : List QuarticStageStepN3 → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepN3Deep mode n r m dCell sMax X W_lo W_hi bPrior B_lower tailLeCtx geList pddCtx rppTable curr step &&
    checkQuarticStageStepsN3Deep mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower tailLeCtx geList pddCtx rppTable
      step.next rest

def checkQuarticLadderRoundsN3Deep (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppN3DeepEntry)
    (initStage : QuarticStageRow) (finalSteps : List QuarticStageStepN3)
    (bPrior : ℚ) : List QuarticLadderRoundN3 → Bool
  | [] =>
    checkQuarticStageStepsN3Deep mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsN3Deep mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid
      tailLeCtx geList pddCtx rppTable initStage rd.steps &&
    checkQuarticLadderRoundsN3Deep mode n r m dCell sMax X W_lo W_hi B_scen B_lower
      tailLeCtx geList pddCtx rppTable initStage finalSteps (min bPrior rd.B_mid) rest

def checkQuarticCellChainN3Deep (n : ℕ) (W_lo W_hi : ℚ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntryIgnition) (rppTable : List QuarticRppN3DeepEntry)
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
    checkQuarticLadderRoundsN3Deep c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

/-- Complete sound Wave N3-W2 certificate for one `W`-interval `[lo, hi]`. -/
structure WIntervalChainN3Deep where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntryIgnition
  rppTable : List QuarticRppN3DeepEntry
  cells : List QuarticCellChainN3Cert
  overflowCell : QuarticCellChainN3Cert
  deriving DecidableEq, Repr

def checkCapCoverN3Deep (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (iv : WIntervalChainN3Deep) : Bool :=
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

def checkWIntervalChainN3Deep (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainN3Deep) : Bool :=
  iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) &&
  iv.rppTable.all (QuarticRppN3DeepEntry.check n iv.lo iv.hi geList) &&
  checkCapCoverN3Deep n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainN3Deep n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainN3Deep n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable iv.overflowCell

theorem checkWIntervalChainN3Deep_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} {iv : WIntervalChainN3Deep}
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) = true)
    (hrpp : iv.rppTable.all (QuarticRppN3DeepEntry.check n iv.lo iv.hi geList) = true)
    (hcov : checkCapCoverN3Deep n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChainN3Deep n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChainN3Deep n iv.lo iv.hi bPrior B_scen B_lower tailLeCtx geList pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true := by
  unfold checkWIntervalChainN3Deep; simp [hhw, hrpp, hcov, hcells, hover]

/-- Single layer in a bi-directional telescoping `TailLe / TailGe` cascade over `[reg.lo, reg.hi]`. -/
structure WTailLayerN3Deep where
  s_cut : ℕ
  w_cut : ℚ
  closeTailLe : Bool := false
  chains : List WIntervalChainN3Deep
  deriving DecidableEq, Repr

structure WRegionN3Deep where
  lo : ℚ
  hi : ℚ
  layers : List WTailLayerN3Deep
  deriving DecidableEq, Repr

def WRegionN3Deep.uncut (lo hi : ℚ) (chains : List WIntervalChainN3Deep) : WRegionN3Deep :=
  ⟨lo, hi, [⟨0, 0, false, chains⟩]⟩

def checkWTailLayersN3Deep (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (regLo regHi : ℚ) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)) :
    List WTailLayerN3Deep → Bool
  | [] => false
  | layer :: rest =>
    if layer.s_cut = 0 then
      let effHi := effRegHi regHi tailLeCtx
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx)
    else if layer.closeTailLe then
      let leCtx := some (layer.s_cut, layer.w_cut)
      let effHi := effRegHi regHi leCtx
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower leCtx geList pddCtx) &&
      checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
        ((layer.s_cut, layer.w_cut) :: geList) rest
    else
      let effHi := effRegHi regHi tailLeCtx
      let geNext := (layer.s_cut, layer.w_cut) :: geList
      decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) &&
      checkWSubCoverQ regLo effHi (layer.chains.map fun iv => (iv.lo, iv.hi)) &&
      layer.chains.all (checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geNext pddCtx) &&
      checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi
        (some (layer.s_cut, layer.w_cut)) geList rest

def checkWRegionN3Deep (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (reg : WRegionN3Deep) : Bool :=
  checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower pddCtx reg.lo reg.hi none [] reg.layers

/-- Independent Wave N3-W2 `W`-interval shard. -/
structure N3DeepShard where
  regions : List WRegionN3Deep
  deriving DecidableEq, Repr

def N3DeepShard.check (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (sh : N3DeepShard) : Bool :=
  sh.regions.all (checkWRegionN3Deep n r_hi cap bPrior B_scen B_round pddCtx)

/-- Single global descending-`B` Wave N3-W2 round composed from an arbitrary list of `N3DeepShard`s. -/
structure N3DeepShardedRound where
  r_hi : ℕ
  B_scen : ℚ
  B_round : ℚ
  shards : List N3DeepShard
  deriving DecidableEq, Repr

def N3DeepShardedRound.allRegions (rd : N3DeepShardedRound) : List WRegionN3Deep :=
  rd.shards.flatMap (·.regions)

def N3DeepShardedRoundValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bPrior : Option ℚ) (rd : N3DeepShardedRound) : Prop :=
  1 ≤ rd.r_hi ∧ rd.r_hi ≤ n - 2 ∧ rd.B_scen ≤ rd.B_round ∧
  checkWCoverQuartic n (rd.allRegions.map fun reg => (reg.lo, reg.hi)) = true ∧
  ∀ sh ∈ rd.shards, sh.check n rd.r_hi cap bPrior rd.B_scen rd.B_round pddCtx = true

def N3DeepShardedLadderValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (B_final : ℚ) : Option ℚ → List N3DeepShardedRound → Prop
  | none, [] => False
  | some bPrior, [] => bPrior ≤ B_final
  | bPrior, rd :: rest =>
    N3DeepShardedRoundValid n cap pddCtx bPrior rd ∧
    N3DeepShardedLadderValid n cap pddCtx B_final (some rd.B_round) rest

/-! ### §3.1  PDD Monotonicity Transfer (`N1 ≤ N2`) -/

private theorem checkPddLogCertQ_mono_deep {k N1 N2 gVal m_c k_c c_c d_c : ℕ}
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

private theorem checkStage2LagrangePddRowEtaQ_mono_deep {n k r j M N1 N2 : ℕ}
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

private theorem checkPddLadderBucketsEtaQ_mono_deep {n k r j M N1 N2 : ℕ}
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
    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_deep hle hrest⟩
    split_ifs at hpdd ⊢ with hd1
    · exact hpdd
    · exact checkPddLogCertQ_mono_deep hle hpdd

private theorem witness_fused_check_mono_deep {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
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
        exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_deep hle h.2⟩
      | rhoT3wPdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkPddLogCertQ_mono_deep hle h.1.2⟩, h.2⟩
      | wComplPdd _ _ =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkPddLogCertQ_mono_deep hle h.1.2⟩, h.2⟩
      | pddLadder _ row =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_deep hle h.2⟩
        cases ht : row.topPdd with
        | none => simpa [ht] using h.1.2
        | some p =>
          rcases p with ⟨mT, kT, cT, dT⟩
          rw [ht] at h; exact checkPddLogCertQ_mono_deep hle h.1.2
    | tailGeDmax _ _ _ => exact h
    | tailGePdd _ _ _ _ =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        checkStage2TailGePddRowEtaQ, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_deep hle h.2.1.2⟩, h.2.2⟩⟩
    | tailLeLagrangeDmax _ _ => exact h
    | tailLeLagrangePdd _ _ =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        checkStage2LagrangeTailLePddEtaQ, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_deep hle h.2.1.2⟩, h.2.2⟩⟩
  | t3wBoostUncond _ => exact h
  | t3wBoostSharp _ _ => exact h
  | rhoT3wBoostSharpDmax _ _ _ => exact h
  | rhoT3wBoostSharpPdd _ _ _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkRhoT3wBoostSharpPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_deep hle h.1.2⟩, h.2⟩
  | branchCoupledDmax _ _ => exact h
  | branchCoupledPdd _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkStage2BranchCoupledPddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_deep hle h.2.1.2⟩, h.2.2⟩⟩
  | tailLeLagrangeCoupledDmax _ _ => exact h
  | tailLeLagrangeCoupledPdd _ _ =>
    simp only [QuarticStage2WitnessFused.check, checkStage2LagrangeTailLeCoupledPddEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ⟨⟨h.2.1.1, checkPddLogCertQ_mono_deep hle h.2.1.2⟩, h.2.2⟩⟩

private theorem checkStageStepsN3Deep_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN3DeepEntry}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepN3},
      checkQuarticStageStepsN3Deep mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable curr steps = true →
      checkQuarticStageStepsN3Deep mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkQuarticStageStepsN3Deep at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkStageStepsN3Deep_mono hle h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepN3Deep at hs ⊢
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
        unfold checkQuarticLevelAdvanceN3Deep at ha ⊢
        cases hrpp : rppTable[adv.rppIdx]? with
        | none => simp [hrpp] at ha
        | some rpp =>
          simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht3w | hw
          · exact Or.inl ht3w
          · right
            cases hwf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hwf] at hw
            | some pw =>
              simp only [hwf, Bool.and_eq_true] at hw ⊢
              exact ⟨hw.1, witness_fused_check_mono_deep (hle (off + 2)) hw.2⟩

private theorem checkLadderRoundsN3Deep_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {rppTable : List QuarticRppN3DeepEntry}
    {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepN3}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundN3},
      checkQuarticLadderRoundsN3Deep mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N1, facs1)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsN3Deep mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        tailLeCtx geList (some (N2, facs2)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => checkStageStepsN3Deep_mono hle h
  | bPrior, rd :: rest, h => by
    unfold checkQuarticLadderRoundsN3Deep at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkStageStepsN3Deep_mono hle h.1, checkLadderRoundsN3Deep_mono hle h.2⟩

private theorem checkCellChainN3Deep_mono {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}
    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepEntry}
    {c : QuarticCellChainN3Cert}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkQuarticCellChainN3Deep n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList
      (some (N1, facs1)) hwTable rppTable c = true) :
    checkQuarticCellChainN3Deep n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList
      (some (N2, facs2)) hwTable rppTable c = true := by
  unfold checkQuarticCellChainN3Deep at h ⊢
  cases hhw : hwTable[c.hwIdx]? with
  | none => simp [hhw] at h
  | some hw =>
    simp only [hhw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkLadderRoundsN3Deep_mono hle h.2⟩

private theorem checkWIntervalChainN3Deep_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {iv : WIntervalChainN3Deep}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geList
      (some (N1, facs1)) iv = true) :
    checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geList
      (some (N2, facs2)) iv = true := by
  unfold checkWIntervalChainN3Deep at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun c hc => checkCellChainN3Deep_mono hle (h.1.2 c hc)⟩,
    checkCellChainN3Deep_mono hle h.2⟩

private theorem checkWTailLayersN3Deep_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)} {layers : List WTailLayerN3Deep},
      checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower (some (N1, facs1)) regLo regHi tailLeCtx geList layers = true →
      checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower (some (N2, facs2)) regLo regHi tailLeCtx geList layers = true
  | _, _, [], h => h
  | tailLeCtx, geList, layer :: rest, h => by
    unfold checkWTailLayersN3Deep at h ⊢
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun iv hiv => checkWIntervalChainN3Deep_mono hle (h.2 iv hiv)⟩
    · simp only [hs0, ite_false] at h ⊢
      cases hcl : layer.closeTailLe
      · simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN3Deep_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN3Deep_mono hle h.2⟩
      · simp only [hcl, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainN3Deep_mono hle (h.1.2 iv hiv)⟩,
          checkWTailLayersN3Deep_mono hle h.2⟩

theorem n3DeepShard_check_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_round : ℚ} {sh : N3DeepShard}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : sh.check n r_hi cap bPrior B_scen B_round (some (N1, facs1)) = true) :
    sh.check n r_hi cap bPrior B_scen B_round (some (N2, facs2)) = true := by
  unfold N3DeepShard.check checkWRegionN3Deep at h ⊢
  simp only [List.all_eq_true] at h ⊢
  exact fun reg hreg => checkWTailLayersN3Deep_mono hle (h reg hreg)

theorem n3DeepShardedLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {B_final : ℚ}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : Option ℚ} {rounds : List N3DeepShardedRound},
      N3DeepShardedLadderValid n cap (some (N1, facs1)) B_final bPrior rounds →
      N3DeepShardedLadderValid n cap (some (N2, facs2)) B_final bPrior rounds
  | none, [], h => h
  | some _, [], h => h
  | bPrior, rd :: rest, h => by
    cases bPrior <;> (
      unfold N3DeepShardedLadderValid at h ⊢
      rcases h with ⟨⟨hr1, hrle, hB, hcov, hsh⟩, hrest⟩
      exact ⟨⟨hr1, hrle, hB, hcov, fun sh hm => n3DeepShard_check_mono_pdd hle (hsh sh hm)⟩,
        n3DeepShardedLadderValid_mono_pdd hle hrest⟩)

/-! ## §4  Master Wave N3-W2 Soundness Proof -/

private theorem hgs_restrict_deep {n j m : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (hm_le : m ≤ n - 1) (k : Fin j) :
    wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
      Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}) := by
  have hk := hgs ⟨k.1, by omega⟩
  refine Submodule.span_mono ?_ hk
  rintro x ⟨i, hi, rfl⟩
  have hik : i.1 < k.1 := hi
  exact ⟨⟨i.1, by omega⟩, Fin.lt_def.mpr hik, rfl⟩

private theorem sum_Iic_eq_sum_prefix_deep {m : ℕ} (tSeq : Fin m → ℝ) (jIdx : Fin m) :
    ∑ i ∈ Finset.Iic jIdx, tSeq i = ∑ i : Fin (jIdx.1 + 1), tSeq ⟨i.1, by omega⟩ := by
  refine Finset.sum_bij (fun i _ => ⟨i.1, by have := Finset.mem_Iic.mp (by assumption : i ∈ Finset.Iic jIdx); omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; refine ⟨⟨b.1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)), Fin.ext rfl⟩

private theorem gcd_le_subsetDmaxN3_deep {n : ℕ} (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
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

private theorem lamHi_le_of_prod_lb_deep {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ}
    (_hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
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
  have hlam_nn : (0 : ℝ) ≤ (lamHi : ℝ) := by
    have h0 : (0 : ℝ) ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := le_trans (by positivity) hlamR
    exact nonneg_of_mul_nonneg_left h0 hp_posR
  exact h1.trans (mul_le_mul_of_nonneg_left hprod_lb hlam_nn)

private theorem hgauss_restrict_deep {n m j : ℕ} (hjm : j ≤ m)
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

set_option maxHeartbeats 1600000 in
private theorem cell_chain_contradiction_n3Deep {n r m : ℕ}
    (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun c : Fin r => fun i : Fin n => (h c i : ℝ)))
    (hh_v : ∀ c : Fin r, ∑ i : Fin n, h c i * (v i : ℤ) = 0)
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
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepEntry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN3DeepEntry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN3Cert}
    (hr_eq : c.r = r)
    (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (c₀ : Fin r) (l : Fin m), ∑ i : Fin n, h c₀ i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hcell_ok : checkQuarticCellChainN3Deep n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  have hm_eq : n - 1 - c.r = m := by omega
  unfold checkQuarticCellChainN3Deep at hcell_ok
  rw [hm_eq] at hcell_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hcell_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcell_ok
    rcases hcell_ok with ⟨⟨⟨⟨_, _, hm0, _, hwr, hinit_r, hinit_m, hX_posQ, hXH_ge⟩, hinit_ok⟩, hinit_Fs⟩, hrounds_ok⟩
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    let q : Fin n → ℝ := fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos _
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
        have h' := Rat.cast_le (K := ℝ).mpr hXH_ge; push_cast at h'; exact h'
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
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2DN3 (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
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
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_Fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_deep (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_deep (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_deep (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_deep (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN3) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN3Deep c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcok hcsat hsteps
        unfold checkQuarticStageStepsN3Deep at hsteps
        have hle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hsteps
        have hlt := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcsat
        have h1 : (curr.B_stage : ℝ) ≤ (B_end : ℝ) := Rat.cast_le.mpr hle
        have h2 : (B_end : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr hBend
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcok hcurr_sat hsteps
        unfold checkQuarticStageStepsN3Deep at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN3Deep at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hall_j⟩
        have hB_curr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hB_curr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, tSeq l := hrow_prod_lb curr.row curr.B_stage hcm hcok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hj_branch := hall_j jIdx.1 jIdx.isLt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hj_branch
          rcases hj_branch with hle | hadv_branch
          · exact (Rat.cast_le.mpr hle).trans (hcurr_sat jIdx)
          · by_contra hlt_tb; push Not at hlt_tb
            cases hfind_adv : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind_adv] at hadv_branch
            | some adv =>
              simp only [hfind_adv, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              unfold checkQuarticLevelAdvanceN3Deep at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j_eq, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                set j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := Nat.succ_pos _
                have hjm : j ≤ m := jIdx.isLt
                have hjn2 : j ≤ n - 2 := by omega
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                have hrpp_j_eq : rpp.j = j := by omega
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
                      (hgs_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (hgauss_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega)) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                -- Dispatch on `rpp : QuarticRppN3DeepEntry`!
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                    (rpp.isIgn = true →
                      R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ∧
                      (∀ qEff : ℝ,
                        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
                        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                      (∀ qSumEff : ℝ,
                        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1))) := by
                  cases hrpp_c : rpp with
                  | n3 e3 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    cases he3 : e3 with
                    | ign e0 =>
                      rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                      simp only [QuarticRppN3DeepEntry.checkFjBound, QuarticRppN3Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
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
                      exact ⟨C, h1, h2, h3, h5, R, hR0,
                        by simpa [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj] using hR_sq_Fj,
                        hnot_qC, fun _ => ⟨hR_sq_Fj, hnot_pt, hnot_ed⟩⟩
                    | n2 e2 =>
                      rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      cases he2 : e2 with
                      | ign e0 =>
                        rw [he2] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                        simp only [QuarticRppN3DeepEntry.checkFjBound, QuarticRppN3Entry.checkFjBound,
                          QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                        have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                        have hRR : R ≤ (e0.r_rad : ℝ) := by
                          have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                            have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                          nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                          hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                          (tailGeListHead_valid hge) hround hrpp_ok
                        exact ⟨C, h1, h2, h3, h4, R, hR0,
                          by simpa [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj] using hR_sq_Fj,
                          hnot, fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                      | aniso _ _ _ _ _ _ =>
                        rw [he2] at hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [he2] at hFj_ok
                          unfold QuarticRppN3DeepEntry.checkFjBound QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                          fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                        rw [he2]; dsimp only [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj]
                        exact (Real.sq_sqrt (div_nonneg hFj_nn (by norm_num))).le
                      | anisoFull _ _ _ _ _ _ _ _ _ =>
                        rw [he2] at hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [he2] at hFj_ok
                          unfold QuarticRppN3DeepEntry.checkFjBound QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                            rw [he2]; simp [QuarticRppN2Entry.effT3wFj]
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                          fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                        rw [he2]; exact (Real.sq_sqrt (by rw [← he2]; linarith)).le
                    | anisoN3 j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                      rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                      simp only [QuarticRppN3DeepEntry.j, QuarticRppN3Entry.j] at hrpp_j_eq
                      subst hrpp_j_eq
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        unfold QuarticRppN3DeepEntry.checkFjBound QuarticRppN3Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                      have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, hnot,
                        fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                      simp only [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj]
                      exact (Real.sq_sqrt (by linarith)).le
                  | anisoN3Deep j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                    simp only [QuarticRppN3DeepEntry.j] at hrpp_j_eq
                    subst hrpp_j_eq
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
                    have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb
                    have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                        (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                      have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq ⟨k, by omega⟩
                      rwa [hsum_k] at hsat_k
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_closure_qC hj1 hjn2 hprev hv k₀ hmax
                      (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                      hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_deep hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                    have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      unfold QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                    have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                      have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                        Rat.cast_le.mpr (le_max_left _ _)
                      linarith
                    refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                      Real.sqrt_nonneg _, ?_, hnot, fun h => by simp [QuarticRppN3DeepEntry.isIgn] at h⟩
                    simp only [QuarticRppN3DeepEntry.effT3wFj]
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
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_deep tSeq jIdx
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
                          have hlam_le := lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                          rw [hr_eq, hj_eq_adv] at hrow_dmax
                          have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                            have hlam_le := lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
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
                          have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                              fun b hb => lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb (hlam_allQ b hb)
                            by_cases hge_g : row.gTop ≤ C.gcd v
                            · cases htp : row.topPdd with
                              | none =>
                                rw [htp] at htop_ok
                                rcases decide_eq_true_eq.mp htop_ok with ⟨hn11, hn20, _, _, he_lt, hgTop_eq⟩
                                have hdle := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                          have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                        have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                        have hlam_le := lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                        have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                          have hlam_le := lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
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
                      have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                        exact lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                      have hlam_b : ∀ lagB cert lamHi uCert, row.lagNotC = some (lagB, cert, lamHi, uCert) →
                          D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                        intro lagB cert lamHi uCert heq
                        have hq := hlam_both.2; rw [heq] at hq
                        exact lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                      have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                          exact lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                        have hlam_b : ∀ lagB cert lamHi uCert, row.core.lagNotC = some (lagB, cert, lamHi, uCert) →
                            D_cell / (∏ i : Fin m, tSeq i) ≤ (lamHi : ℝ) := by
                          intro lagB cert lamHi uCert heq
                          have hq := hlam_both.2; rw [heq] at hq
                          exact lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
                        exact stage2_branch_coupled_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj hW_lo hW_hi
                          (hshare_fn M_th2 hM_pos) hlam_a hlam_b hB0_log hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
                    | tailLeLagrangeCoupledDmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessFused.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
                      have hlam_le := lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      rw [hr_eq, hj_eq_adv] at hrow_ok; rw [htle_eq] at htailLe
                      have hd_le := gcd_le_subsetDmaxN3_deep hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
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
                        have hlam_le := lamHi_le_of_prod_lb_deep hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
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
        checkQuarticLadderRoundsN3Deep c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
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
        unfold checkQuarticLadderRoundsN3Deep at hok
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

private theorem interval_contradiction_n3Deep {n r_hi : ℕ}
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
    {iv : WIntervalChainN3Deep}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN3Deep at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN3Deep at hcov_ok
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
      exact cell_chain_contradiction_n3Deep hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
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
    exact cell_chain_contradiction_n3Deep hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n3Deep {n r_hi : ℕ}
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
    ∀ (layers : List WTailLayerN3Deep) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN3Deep] at hchk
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
    unfold checkWTailLayersN3Deep at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n3Deep hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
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
          exact tailLayers_contradiction_n3Deep hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3Deep hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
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
          exact interval_contradiction_n3Deep hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n3Deep hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- **Wave N3-W2 Sharded Round Soundness (`log_speedProd_lt_of_n3Deep_sharded_round`):** -/
theorem log_speedProd_lt_of_n3Deep_sharded_round {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N3DeepShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N3DeepShardedRoundValid n cap pddCtx bPrior rd)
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
  unfold N3DeepShard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n3Deep hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- **Wave N3-W2 Multi-Round Sharded Ladder Soundness (`log_speedProd_lt_of_n3Deep_sharded_ladder`):** -/
theorem log_speedProd_lt_of_n3Deep_sharded_ladder {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) :
    ∀ (rounds : List N3DeepShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N3DeepShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N3DeepShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n3Deep_sharded_round hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n3Deep_sharded_ladder hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

private theorem lonelyRunnerPosInt_N3Deep_core {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N3DeepShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidIgnition v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n3Deep_sharded_ladder hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- **Wave N3-W2 Top-Level Endpoint 1 (`lonelyRunnerPosInt_of_n3Deep_ladder_log_lb`):** -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_log_lb {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ)
    (hladder : N3DeepShardedLadderValid n cap none B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_N3Deep_core hn hprev cap hcap rounds B_target none hladder
    (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Wave N3-W2 Top-Level Endpoint 2 (`lonelyRunnerPosInt_of_n3Deep_ladder_primeCert`):**
100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`), zero-`hcell`, zero-`hcone`
sharded Wave N3-W2 theorem accepting arbitrary `pc.D`, `facs`, `cap : HasCapSound n cap`,
`B_target`, and `rounds : List N3DeepShardedRound` (unifying ALL `QCert3` rules PLUS
`checkRppN3Sjm3Aniso3SkipQ`, `checkRppN3Rank3CellQ`, `checkRppN3Rank3CellSharpQ`, and
`checkRppN2CellSharpQ`). -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_primeCert {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_N3Deep_core hn hprev cap hcap rounds B_target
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

/-- **Wave N3-W2 Top-Level Endpoint 3 (`lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target none rounds)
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
  refine lonelyRunnerPosInt_of_n3Deep_ladder_primeCert hn hprev cap hcap rounds B_target pc facs
    hprime hfacs hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end N3DeepShardedLadder

/-! ## §5  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsN3Deep

theorem smoke_n3Deep_sjm3_and_flat_covers :
    checkRppN3Sjm3WfCoverQ (1 / 2) 4 [.aniso3Sjm3 ⟨1 / 2, 4, 1, 1 / 4, 1 / 100, 1 / 50⟩] = true ∧
    checkRppN3Sjm3WfCellFjQ 5 (1 / 2500) [1 / 10000, 1 / 5000, 3 / 10000, 4 / 10000]
      (.aniso3Sjm3 ⟨1 / 2, 4, 1, 1 / 4, 1 / 100, 1 / 50⟩) = true ∧
    checkRppN3Rank2CellCoverQ (1 / 2) 2 [.sharp ⟨1 / 2, 2, 1, 1 / 4, 1 / 100, 1 / 50⟩ (1 / 2) true] = true ∧
    checkRppN3Rank3CellCoverQ (1 / 2) 3 [.sharp ⟨1 / 2, 3, 1, 1 / 4, 1 / 100, 1 / 50⟩ (1 / 2) true] = true := by
  decide +kernel

end SmokeTestsN3Deep

end LonelyRunner.QuarticN3DeepKernel
