import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N24p=187404e01cfcf57c

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N24p : String := include_str "CertData21_705/N24p.cert"
def bounds_N24p : List (ℚ × ℚ) := [((11 / 10), (23 / 20))]

theorem chunk_N24p_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N24p ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 706) (17631 / 25) (2821 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N24p) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
