import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N24n=86e172fe5800f565

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N24n : String := include_str "CertData21_705/N24n.cert"
def bounds_N24n : List (ℚ × ℚ) := [((41 / 40), (21 / 20))]

theorem chunk_N24n_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N24n ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 706) (17631 / 25) (2821 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N24n) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
