import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N28f=8dcf433a4242b40a

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N28f : String := include_str "CertData20_614/N28f.cert"
def bounds_N28f : List (ℚ × ℚ) := [((22 / 25), (183 / 200))]

theorem chunk_N28f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N28f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 618) (6159 / 10) 616 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N28f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
