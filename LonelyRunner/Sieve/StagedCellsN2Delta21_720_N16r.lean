import LonelyRunner.Sieve.StagedCellsN2Delta21_720_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16r=b03b639b6c7da768

namespace LonelyRunner.StagedCellsN2Delta21_720

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16r : String := include_str "CertData21_720/N16r.cert"
def bounds_N16r : List (ℚ × ℚ) := [((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20))]

theorem chunk_N16r_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16r ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 725) (71999 / 100) 720 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16r) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_720
