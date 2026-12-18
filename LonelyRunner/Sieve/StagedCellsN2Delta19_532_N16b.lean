import LonelyRunner.Sieve.StagedCellsN2Delta19_532_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N16b=30b9cd0b4f2ac9a5

namespace LonelyRunner.StagedCellsN2Delta19_532

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N16b : String := include_str "CertData19_532/N16b.cert"
def bounds_N16b : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25))]

theorem chunk_N16b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N16b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 570) (5669 / 10) 567 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N16b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532
