import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N18b=3f17e770d6160bec

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N18b : String := include_str "CertData21_705/N18b.cert"
def bounds_N18b : List (ℚ × ℚ) := [((22 / 25), 1), (1, (28 / 25)), ((28 / 25), (63 / 50)), ((63 / 50), (29 / 20))]

theorem chunk_N18b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N18b ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 731) (7249 / 10) 725 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N18b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
