module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_18_0
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_18_1
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_18_2

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option Elab.async false

def anchorsV5_18 : List G5Anchor := [anchorV5_18_0, anchorV5_18_1, anchorV5_18_2]
theorem anchorsV5_18_ok : ∀ g ∈ anchorsV5_18, g.ok 8956 1000 = true := by
  intro g hg; simp only [anchorsV5_18, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact anchorV5_18_0_ok
  · exact anchorV5_18_1_ok
  · exact anchorV5_18_2_ok

end LonelyRunner.RelationCapsSpecConeV5
