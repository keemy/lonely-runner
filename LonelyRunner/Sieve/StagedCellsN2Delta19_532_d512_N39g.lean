import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N39g=49c47e60c076568c

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N39g : String := include_str "CertData19_532_d512/N39g.cert"
def bounds_N39g : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N39g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N39g ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some (2667 / 5)) (53289 / 100) (5329 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N39g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
