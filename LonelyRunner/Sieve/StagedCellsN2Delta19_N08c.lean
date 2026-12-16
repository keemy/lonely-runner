import LonelyRunner.Sieve.StagedCellsN2Delta19_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N08c=710d3ea60bcd0620

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N08c : String := include_str "CertData19/N08c.cert"
def bounds_N08c : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N08c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N08c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 569) (56299 / 100) 563 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N08c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19
