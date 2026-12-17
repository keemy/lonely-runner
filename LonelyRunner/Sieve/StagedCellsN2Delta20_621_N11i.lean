import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N11i=7af82124d9335c3e

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N11i : String := include_str "CertData20_621/N11i.cert"
def bounds_N11i : List (ℚ × ℚ) := [(1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N11i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N11i ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 642) (6349 / 10) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N11i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
