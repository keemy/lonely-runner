import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12c=fd8bddd11025b36d

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12c : String := include_str "CertData20_625/N12c.cert"
def bounds_N12c : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N12c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 628) (62559 / 100) (3128 / 5) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
