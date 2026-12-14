module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_20_0
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_20_1
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_20_2
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_20_3

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option Elab.async false

def anchorsV5_20 : List G5Anchor := [anchorV5_20_0, anchorV5_20_1, anchorV5_20_2, anchorV5_20_3]
theorem anchorsV5_20_ok : ∀ g ∈ anchorsV5_20, g.ok 12008 1000 = true := by
  intro g hg; simp only [anchorsV5_20, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact anchorV5_20_0_ok
  · exact anchorV5_20_1_ok
  · exact anchorV5_20_2_ok
  · exact anchorV5_20_3_ok

end LonelyRunner.RelationCapsSpecConeV5
