import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N37t=1420c515ee1ab268

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N37t : String := include_str "CertData20_611/N37t.cert"
def bounds_N37t : List (ℚ × ℚ) := [((8 / 5), (33 / 20)), ((33 / 20), (17 / 10))]

theorem chunk_N37t_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N37t ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 612) (61149 / 100) (1223 / 2) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N37t) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
