import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14d=48c2d5e2e8d3112d

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14d : String := include_str "CertData21_720/N14d.cert"
def bounds_N14d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N14d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14d ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 737) (73099 / 100) 731 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
