import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25b=219961af00778a9d

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25b : String := include_str "CertData19_532/N25b.cert"
def bounds_N25b : List (ℚ × ℚ) := [((31 / 50), (13 / 20)), ((13 / 20), (29 / 40))]

theorem chunk_N25b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 537) (5349 / 10) 535 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
