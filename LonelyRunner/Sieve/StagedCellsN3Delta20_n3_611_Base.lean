import LonelyRunner.Sieve.QuarticN3Kernel
import LonelyRunner.Sieve.SpecConeV6R7
import LonelyRunner.Sieve.GenumCapsN2_K20_611

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2 LonelyRunner.GenumCapsN2_K20_611
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV6
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel

def capN3_19 (r a : ℕ) : ℕ :=
  min (RelationCapsSpecConeV6.scCapConeV6_19Full r a)
    (capFromList GenumCapsN2_K20_611.genumCaps19_n2_k20_611 RelationCapsSpecConeV6.scCapConeV6_19Full r a)

theorem hasCapSound_capN3_19
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611) :
    HasCapSound 19 capN3_19 :=
  hasCapSound_min RelationCapsSpecConeV6.scCapConeV6_19Full_sound
    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV6.scCapConeV6_19Full_sound)

def B_target_n3_19 : ℚ := 611
def facs_n3_19 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
theorem facs_n3_19_ok : checkDvdFacs 232792560 facs_n3_19 = true := by native_decide
def NQ_floor_n3_19 : ℕ := 92300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nqFloorCert_n3_19 : RatLogCert := ⟨1222, 18, 0⟩
theorem nqFloorCert_n3_19_ok : checkRatLogCert 2 ((232792560 * NQ_floor_n3_19 : ℕ) : ℚ) B_target_n3_19 nqFloorCert_n3_19 = true := by native_decide
def pddCtx_n3_19 : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n3_19, facs_n3_19)

end LonelyRunner.StagedCellsN3Delta20_n3_611
