import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N37f=5ba4ed4d42c8679a

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N37f : String := include_str "CertData19_532_d512/N37f.cert"
def bounds_N37f : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N37f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N37f ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 535) (2669 / 5) (5339 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N37f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
