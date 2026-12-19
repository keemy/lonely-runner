import LonelyRunner.Sieve.QuarticN3Kernel
import LonelyRunner.Sieve.SpecConeV6R7
import LonelyRunner.Sieve.GenumCapsN2_K19_529

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2 LonelyRunner.GenumCapsN2_K19_529
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV6
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel

def capN3_18 (r a : ℕ) : ℕ :=
  min (RelationCapsSpecConeV6.scCapConeV6_18Full r a)
    (capFromList GenumCapsN2_K19_529.genumCaps18_n2_529 RelationCapsSpecConeV6.scCapConeV6_18Full r a)

theorem hasCapSound_capN3_18
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529) :
    HasCapSound 18 capN3_18 :=
  hasCapSound_min RelationCapsSpecConeV6.scCapConeV6_18Full_sound
    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV6.scCapConeV6_18Full_sound)

def B_target_n3_18 : ℚ := 532
def facs_n3_18 : List (ℕ × ℕ) := [(2, 9), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
theorem facs_n3_18_ok : checkDvdFacs 7449361920 facs_n3_18 = true := by native_decide
def NQ_floor_n3_18 : ℕ := 141500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nqFloorCert_n3_18 : RatLogCert := ⟨1064, 18, 0⟩
theorem nqFloorCert_n3_18_ok : checkRatLogCert 2 ((7449361920 * NQ_floor_n3_18 : ℕ) : ℚ) B_target_n3_18 nqFloorCert_n3_18 = true := by native_decide
def pddCtx_n3_18 : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n3_18, facs_n3_18)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
