import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N20d=47a1bb4134e51672

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N20d : String := include_str "CertData20_618/N20d.cert"
def bounds_N20d : List (ℚ × ℚ) := [(1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N20d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N20d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 622) (6199 / 10) 620 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N20d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
