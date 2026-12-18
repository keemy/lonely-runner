import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N29h=cc5a35686378e8b0

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N29h : String := include_str "CertData20_614/N29h.cert"
def bounds_N29h : List (ℚ × ℚ) := [((183 / 200), (19 / 20))]

theorem chunk_N29h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N29h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 616) (6149 / 10) 615 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N29h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
