import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: B02c=cafa52c572f1363f

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_B02c : String := include_str "CertData21_715/B02c.cert"
def bounds_B02c : List (ℚ × ℚ) := [((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), (241 / 40)), ((241 / 40), (127 / 20)), ((127 / 20), (267 / 40)), ((267 / 40), 7), (7, (41 / 5)), ((41 / 5), 10)]

theorem chunk_B02c_valid :
    ∃ shards : List BoostedShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_B02c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 860) (7999 / 10) 800 pddCtx_n2_20 = true :=
  checkDecodedBoostedShards_sound (blob := blob_B02c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
