import LonelyRunner.Sieve.StagedCellsN2Delta20_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B06b=2412821f8d30f5bd

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B06b : String := include_str "CertData20/B06b.cert"
def bounds_B06b : List (ℚ × ℚ) := [((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_B06b_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B06b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 671) (6679 / 10) 668 pddCtx_n2_19 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B06b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20
