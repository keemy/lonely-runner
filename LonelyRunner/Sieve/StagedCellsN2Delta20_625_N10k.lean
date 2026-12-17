import LonelyRunner.Sieve.StagedCellsN2Delta20_625_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10k=2eff9f6dc77a347f

namespace LonelyRunner.StagedCellsN2Delta20_625

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10k : String := include_str "CertData20_625/N10k.cert"
def bounds_N10k : List (ℚ × ℚ) := [((39 / 40), 1)]

theorem chunk_N10k_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10k ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (63499 / 100) 635 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10k) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_625
