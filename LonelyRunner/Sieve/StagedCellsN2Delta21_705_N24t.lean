import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N24t=f112131db8b74d9f

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N24t : String := include_str "CertData21_705/N24t.cert"
def bounds_N24t : List (ℚ × ℚ) := [((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10))]

theorem chunk_N24t_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N24t ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 706) (17631 / 25) (2821 / 4) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N24t) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
