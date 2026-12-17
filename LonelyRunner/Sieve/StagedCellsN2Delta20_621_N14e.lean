import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N14e=84bc684cd7045137

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N14e : String := include_str "CertData20_621/N14e.cert"
def bounds_N14e : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N14e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N14e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 625) (6229 / 10) 623 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N14e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
