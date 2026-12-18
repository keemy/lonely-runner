import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N37b=82080c0af0482152

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N37b : String := include_str "CertData19_532_d512/N37b.cert"
def bounds_N37b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N37b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N37b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 535) (2669 / 5) (5339 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N37b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
