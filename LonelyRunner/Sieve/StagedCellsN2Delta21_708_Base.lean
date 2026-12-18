import LonelyRunner.Sieve.QuarticN2Kernel
import LonelyRunner.Sieve.QuarticStage0Boost
import LonelyRunner.Sieve.SpecConeV5R6Hi
import LonelyRunner.Sieve.GenumCapsN2_K21_R5_199

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2 LonelyRunner.GenumCapsN2_K21_R5_199
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5
open LonelyRunner.QuarticStage0Boost

def capN2_20 (r a : ℕ) : ℕ :=
  min (RelationCapsSpecConeV5.scCapConeV5Hi_20Full r a)
    (capFromList GenumCapsN2_K21_R5_199.genumCaps20_n2_r5_199 RelationCapsSpecConeV5.scCapConeV5Hi_20Full r a)

theorem hasCapSound_capN2_20
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_R5_199.genumCaps20_n2_r5_199) :
    HasCapSound 20 capN2_20 :=
  hasCapSound_min RelationCapsSpecConeV5.scCapConeV5Hi_20Full_sound
    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV5.scCapConeV5Hi_20Full_sound)

def B_target_n2_20 : ℚ := (17722 / 25)
def facs_n2_20 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
theorem facs_n2_20_ok : checkDvdFacs 232792560 facs_n2_20 = true := by native_decide
def NQ_floor_n2_20 : ℕ := 297800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nqFloorCert_n2_20 : RatLogCert := ⟨1417, 18, (19 / 25)⟩
theorem nqFloorCert_n2_20_ok : checkRatLogCert 2 ((232792560 * NQ_floor_n2_20 : ℕ) : ℚ) B_target_n2_20 nqFloorCert_n2_20 = true := by native_decide
def pddCtx_n2_20 : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n2_20, facs_n2_20)

end LonelyRunner.StagedCellsN2Delta21_708
