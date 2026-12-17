import LonelyRunner.Sieve.StagedCellsN2Delta20_621_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N13i=aad94262f2ed1eca

namespace LonelyRunner.StagedCellsN2Delta20_621

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N13i : String := include_str "CertData20_621/N13i.cert"
def bounds_N13i : List (ℚ × ℚ) := [(7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N13i_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N13i ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 629) (6249 / 10) 625 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N13i) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_621
