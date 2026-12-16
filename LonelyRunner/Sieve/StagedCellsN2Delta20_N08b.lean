import LonelyRunner.Sieve.StagedCellsN2Delta20_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N08b=9460d18a73ce9d79

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N08b : String := include_str "CertData20/N08b.cert"
def bounds_N08b : List (ℚ × ℚ) := [((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N08b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N08b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 667) (65099 / 100) 651 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N08b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20
