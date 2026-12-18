import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N28k=c8944eed7db72523

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N28k : String := include_str "CertData20_614/N28k.cert"
def bounds_N28k : List (ℚ × ℚ) := [((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N28k_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N28k ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 618) (6159 / 10) 616 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N28k) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
