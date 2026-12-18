import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N32e=ad863f46faa63208

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N32e : String := include_str "CertData20_611/N32e.cert"
def bounds_N32e : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N32e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N32e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 623) (6189 / 10) 619 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N32e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
