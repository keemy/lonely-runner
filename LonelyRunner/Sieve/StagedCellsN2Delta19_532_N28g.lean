import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N28g=b835405d2292b613

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N28g : String := include_str "CertData19_532/N28g.cert"
def bounds_N28g : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N28g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N28g ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some (2667 / 5)) (53289 / 100) (5329 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N28g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
