import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25d=54a1ab3ab7a15b94

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25d : String := include_str "CertData20_614/N25d.cert"
def bounds_N25d : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N25d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 629) (6249 / 10) 625 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
