import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N36d=660f968e57c59efc

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36d : String := include_str "CertData19_532_d512/N36d.cert"
def bounds_N36d : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N36d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 537) (5349 / 10) 535 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N36d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
