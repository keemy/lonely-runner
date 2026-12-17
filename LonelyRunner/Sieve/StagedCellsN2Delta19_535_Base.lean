import LonelyRunner.Sieve.QuarticN2Kernel
import LonelyRunner.Sieve.QuarticStage0Boost
import LonelyRunner.Sieve.RelationCapsSpecConeV5
import LonelyRunner.Sieve.GenumCapsN2_K19_R5_729

namespace LonelyRunner.StagedCellsN2Delta19_535

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2 LonelyRunner.GenumCapsN2_K19_R5_729
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5
open LonelyRunner.QuarticStage0Boost

def capN2_18 (r a : ℕ) : ℕ :=
  min (RelationCapsSpecConeV5.scCapConeV5_18Full r a)
    (capFromList GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729 RelationCapsSpecConeV5.scCapConeV5_18Full r a)

theorem hasCapSound_capN2_18
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729) :
    HasCapSound 18 capN2_18 :=
  hasCapSound_min RelationCapsSpecConeV5.scCapConeV5_18Full_sound
    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV5.scCapConeV5_18Full_sound)

def B_target_n2_18 : ℚ := (5359 / 10)
def facs_n2_18 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
theorem facs_n2_18_ok : checkDvdFacs 232792560 facs_n2_18 = true := by native_decide
def NQ_floor_n2_18 : ℕ := 223700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nqFloorCert_n2_18 : RatLogCert := ⟨1071, 18, (4 / 5)⟩
theorem nqFloorCert_n2_18_ok : checkRatLogCert 2 ((232792560 * NQ_floor_n2_18 : ℕ) : ℚ) B_target_n2_18 nqFloorCert_n2_18 = true := by native_decide
def pddCtx_n2_18 : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n2_18, facs_n2_18)

end LonelyRunner.StagedCellsN2Delta19_535
