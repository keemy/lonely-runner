import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12d=94ca2f933f334700

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12d : String := include_str "CertData20_625/N12d.cert"
def bounds_N12d : List (ℚ × ℚ) := [(1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N12d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 628) (62559 / 100) (3128 / 5) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
