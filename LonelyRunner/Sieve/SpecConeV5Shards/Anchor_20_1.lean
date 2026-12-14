module

public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option Elab.async false

def anchorV5_20_1 : G5Anchor :=
  { d0 := 3, d1 := 3, d2 := 5, d3 := 7, d4 := 7, detMin := 1276,
    b3 := 4, b5 := 8, b7 := 32, abTail := 2808872960, mkTail := 133120 }
theorem anchorV5_20_1_ok : anchorV5_20_1.ok 12008 1000 = true := by decide +kernel

end LonelyRunner.RelationCapsSpecConeV5
