import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N33c=664e3ef1f8f710d3

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N33c : String := include_str "CertData19_532_d512/N33c.cert"
def bounds_N33c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N33c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N33c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 546) (5419 / 10) 542 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N33c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
