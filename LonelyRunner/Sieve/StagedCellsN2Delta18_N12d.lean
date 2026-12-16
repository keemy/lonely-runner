import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12d=de79acd045cfc9ea

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12d : String := include_str "CertData18/N12d.cert"
def bounds_N12d : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N12d_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12d ∧
      ∀ sh ∈ shards, sh.check 17 13 capN2_17 (some 478) (47099 / 100) 471 pddCtx_n2_17 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12d) (by native_decide)

end LonelyRunner.StagedCellsN2Delta18
