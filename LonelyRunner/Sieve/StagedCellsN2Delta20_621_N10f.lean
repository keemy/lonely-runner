import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N10f=ec8bdc694c6295f6

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N10f : String := include_str "CertData20_621/N10f.cert"
def bounds_N10f : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N10f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N10f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 651) (6419 / 10) 642 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N10f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
