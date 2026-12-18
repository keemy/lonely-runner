import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N19b=d01c5c4002ac4010

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N19b : String := include_str "CertData21_708/N19b.cert"
def bounds_N19b : List (ℚ × ℚ) := [((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N19b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N19b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 711) (7099 / 10) 710 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N19b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
