module

public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem g4v5_20_ok : exactGram4_v5 16 23708 12008 1000 [3, 3, 3, 5, 15, 15] = true := by decide +kernel
theorem g4v5_10_ok : exactGram4_v5 16 27389 10431 1000 [3, 3, 5, 5, 13, 15] = true := by decide +kernel
theorem g4v5_27_ok : exactGram4_v5 18 26500 12008 1000 [3, 3, 5, 5, 17, 17] = true := by decide +kernel

end LonelyRunner.RelationCapsSpecConeV5
