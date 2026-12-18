import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25i=4941edb358dee3b1

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25i : String := include_str "CertData19_532/N25i.cert"
def bounds_N25i : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20))]

theorem chunk_N25i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25i ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 537) (5349 / 10) 535 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
