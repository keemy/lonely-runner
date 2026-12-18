import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N32f=65a0cfd4c3f1d96b

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N32f : String := include_str "CertData20_611/N32f.cert"
def bounds_N32f : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N32f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N32f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 623) (6189 / 10) 619 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N32f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
