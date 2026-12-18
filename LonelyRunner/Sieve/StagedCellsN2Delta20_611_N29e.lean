import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N29e=b97d70f38f596a42

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N29e : String := include_str "CertData20_611/N29e.cert"
def bounds_N29e : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N29e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N29e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 637) (6319 / 10) 632 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N29e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
