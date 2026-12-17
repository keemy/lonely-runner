import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15d=7f67fe5abc31e82f

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15d : String := include_str "CertData20_621/N15d.cert"
def bounds_N15d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N15d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 623) (62149 / 100) (1243 / 2) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
