import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25a=a5829e253e17041d

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25a : String := include_str "CertData20_611/N25a.cert"
def bounds_N25a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40))]

theorem chunk_N25a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 656) (6519 / 10) 652 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
