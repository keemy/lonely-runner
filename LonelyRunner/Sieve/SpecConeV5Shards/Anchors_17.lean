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

def anchorsV5_17 : List G5Anchor := []
theorem anchorsV5_17_ok : ∀ g ∈ anchorsV5_17, g.ok 7581 1000 = true := by intro g hg; cases hg

end LonelyRunner.RelationCapsSpecConeV5
