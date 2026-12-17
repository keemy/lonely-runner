import LonelyRunner.Sieve.StagedCellsN2Delta20_618_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N21g=8275cff4c69eb11c

namespace LonelyRunner.StagedCellsN2Delta20_618

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N21g : String := include_str "CertData20_618/N21g.cert"
def bounds_N21g : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10))]

theorem chunk_N21g_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N21g ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 620) (6189 / 10) 619 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N21g) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_618
