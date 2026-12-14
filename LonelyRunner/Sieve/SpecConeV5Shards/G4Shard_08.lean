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

theorem g4v5_28_ok : exactGram4_v5 18 26500 12008 1000 [3, 3, 3, 5, 17, 17] = true := by decide +kernel
theorem g4v5_17_ok : exactGram4_v5 14 21000 12008 1000 [3, 3, 5, 5, 13, 13] = true := by decide +kernel

end LonelyRunner.RelationCapsSpecConeV5
