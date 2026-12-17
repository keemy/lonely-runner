import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10d=d40ef63bf122753b

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10d : String := include_str "CertData20_621/N10d.cert"
def bounds_N10d : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25))]

theorem chunk_N10d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (6419 / 10) 642 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
