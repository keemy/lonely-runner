import LonelyRunner.Sieve.StagedCellsN2Delta21_705_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N08a=3f3296fd247f8511

namespace LonelyRunner.StagedCellsN2Delta21_705

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N08a : String := include_str "CertData21_705/N08a.cert"
def bounds_N08a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N08a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N08a ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some (7781 / 10)) (7761 / 10) (3881 / 5) pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N08a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_705
