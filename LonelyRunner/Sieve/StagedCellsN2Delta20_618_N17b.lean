import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17b=48b8bc7832ee3099

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17b : String := include_str "CertData20_618/N17b.cert"
def bounds_N17b : List (ℚ × ℚ) := [((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25))]

theorem chunk_N17b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 635) (6289 / 10) 629 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
