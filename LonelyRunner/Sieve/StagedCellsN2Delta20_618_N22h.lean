import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N22h=faa80dba7793d34d

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N22h : String := include_str "CertData20_618/N22h.cert"
def bounds_N22h : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10))]

theorem chunk_N22h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N22h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 619) (15452 / 25) (61809 / 100) pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N22h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
