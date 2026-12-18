import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N32d=a6051a0f43f67f35

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N32d : String := include_str "CertData19_532_d512/N32d.cert"
def bounds_N32d : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N32d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N32d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 552) (5459 / 10) 546 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N32d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
