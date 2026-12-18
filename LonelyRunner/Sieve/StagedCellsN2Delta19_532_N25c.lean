import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N25c=278753ddd82d6436

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N25c : String := include_str "CertData19_532/N25c.cert"
def bounds_N25c : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N25c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N25c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 537) (5349 / 10) 535 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N25c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
