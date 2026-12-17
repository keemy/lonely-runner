import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N15a=53312e16628c40b0

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15a : String := include_str "CertData20_621/N15a.cert"
def bounds_N15a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100))]

theorem chunk_N15a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 623) (62149 / 100) (1243 / 2) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N15a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
