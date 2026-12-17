
import LonelyRunner.Sieve.QuarticN2Kernel
import LonelyRunner.Sieve.QuarticStage0Boost
import LonelyRunner.Sieve.RelationCapsSpecConeV5
import LonelyRunner.Sieve.GenumCapsN2


namespace LonelyRunner.StagedCellsN2Delta21_718

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5
open LonelyRunner.QuarticStage0Boost

def capN2_20 (r a : ℕ) : ℕ :=
  min (RelationCapsSpecConeV5.scCapConeV5_20Full r a)
    (capFromList GenumCapsN2.genumCaps20_n2 RelationCapsSpecConeV5.scCapConeV5_20Full r a)

theorem hasCapSound_capN2_20
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2) :
    HasCapSound 20 capN2_20 :=
  hasCapSound_min RelationCapsSpecConeV5.scCapConeV5_20Full_sound
    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV5.scCapConeV5_20Full_sound)

def B_target_n2_20 : ℚ := (2875 / 4)
def facs_n2_20 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
theorem facs_n2_20_ok : checkDvdFacs 232792560 facs_n2_20 = true := by native_decide
def NQ_floor_n2_20 : ℕ := 5760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nqFloorCert_n2_20 : RatLogCert := ⟨1437, 18, (1 / 2)⟩
theorem nqFloorCert_n2_20_ok : checkRatLogCert 2 ((232792560 * NQ_floor_n2_20 : ℕ) : ℚ) B_target_n2_20 nqFloorCert_n2_20 = true := by native_decide
def pddCtx_n2_20 : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n2_20, facs_n2_20)

theorem checkWTailLayersN2_term_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {regLo regHi : ℚ} {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {layer : WTailLayerN2} {rest : List WTailLayerN2}
    (hs0 : layer.s_cut = 0)
    (hsub : checkWSubCoverQ regLo (effRegHi regHi tailLeCtx) (layer.chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hch : layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx) = true) :
    checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList (layer :: rest) = true := by
  simp only [checkWTailLayersN2, hs0, ↓reduceIte, hsub, hch, Bool.and_true]

theorem checkWTailLayersN2_tailLe_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {regLo regHi : ℚ} {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    {layer : WTailLayerN2} {rest : List WTailLayerN2}
    (hs0 : layer.s_cut ≠ 0) (hcl : layer.closeTailLe = true)
    (hbnd : decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) = true)
    (hsub : checkWSubCoverQ regLo (effRegHi regHi (some (layer.s_cut, layer.w_cut)))
      (layer.chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hch : layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower
      (some (layer.s_cut, layer.w_cut)) geList pddCtx) = true)
    (hrest : checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx
      ((layer.s_cut, layer.w_cut) :: geList) rest = true) :
    checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList (layer :: rest) = true := by
  simp only [checkWTailLayersN2, hs0, ↓reduceIte, hcl, hbnd, hsub, hch, hrest, Bool.and_true]

end LonelyRunner.StagedCellsN2Delta21_718
