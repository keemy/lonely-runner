import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22a=779ed3e1f3d4feb3

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22a : String := include_str "CertData20_611/N22a.cert"
def bounds_N22a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N22a_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 663) (3307 / 5) (1323 / 2) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22a) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
