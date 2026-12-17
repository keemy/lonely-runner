import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14f=7e92199beabe7672

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14f : String := include_str "CertData20_621/N14f.cert"
def bounds_N14f : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20))]

theorem chunk_N14f_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14f ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 625) (6229 / 10) 623 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14f) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
