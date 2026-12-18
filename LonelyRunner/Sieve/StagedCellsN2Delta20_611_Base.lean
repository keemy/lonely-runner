import LonelyRunner.Sieve.QuarticN2Kernel
import LonelyRunner.Sieve.QuarticStage0Boost
import LonelyRunner.Sieve.SpecConeV5R6K20
import LonelyRunner.Sieve.GenumCapsN2_K20_611

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2 LonelyRunner.GenumCapsN2_K20_611
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5
open LonelyRunner.QuarticStage0Boost

def capN2_19 (r a : ℕ) : ℕ :=
  min (RelationCapsSpecConeV5.scCapConeV5K20_19Full r a)
    (capFromList GenumCapsN2_K20_611.genumCaps19_n2_k20_611 RelationCapsSpecConeV5.scCapConeV5K20_19Full r a)

theorem hasCapSound_capN2_19
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611) :
    HasCapSound 19 capN2_19 :=
  hasCapSound_min RelationCapsSpecConeV5.scCapConeV5K20_19Full_sound
    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV5.scCapConeV5K20_19Full_sound)

def B_target_n2_19 : ℚ := (1223 / 2)
def facs_n2_19 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
theorem facs_n2_19_ok : checkDvdFacs 232792560 facs_n2_19 = true := by native_decide
def NQ_floor_n2_19 : ℕ := 152100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nqFloorCert_n2_19 : RatLogCert := ⟨1223, 18, 0⟩
theorem nqFloorCert_n2_19_ok : checkRatLogCert 2 ((232792560 * NQ_floor_n2_19 : ℕ) : ℚ) B_target_n2_19 nqFloorCert_n2_19 = true := by native_decide
def pddCtx_n2_19 : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n2_19, facs_n2_19)

end LonelyRunner.StagedCellsN2Delta20_611
