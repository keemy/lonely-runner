import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15i=f234730be087967d

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15i : String := include_str "CertData20_621/N15i.cert"
def bounds_N15i : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5))]

theorem chunk_N15i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15i ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 623) (62149 / 100) (1243 / 2) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
