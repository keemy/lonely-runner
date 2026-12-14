module

public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_19_0
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_19_1
public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_19_4

@[expose] public section

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone
open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3
open LonelyRunner.SpecConeSound

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def anchorsV5_19 : List G5Anchor := [anchorV5_19_0, anchorV5_19_1, anchorV5_19_4]
theorem anchorsV5_19_ok : ∀ g ∈ anchorsV5_19, g.ok 10431 1000 = true := by
  intro g hg; simp only [anchorsV5_19, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact anchorV5_19_0_ok
  · exact anchorV5_19_1_ok
  · exact anchorV5_19_4_ok

end LonelyRunner.RelationCapsSpecConeV5
