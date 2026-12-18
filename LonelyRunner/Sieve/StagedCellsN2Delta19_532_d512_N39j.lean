import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N39j=f93391655e4b4dda

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N39j : String := include_str "CertData19_532_d512/N39j.cert"
def bounds_N39j : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N39j_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N39j ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some (2667 / 5)) (53289 / 100) (5329 / 10) pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N39j) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
