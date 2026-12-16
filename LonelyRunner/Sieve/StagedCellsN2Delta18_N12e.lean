import LonelyRunner.Sieve.StagedCellsN2Delta18_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12e=91f94c30b84c8124

namespace LonelyRunner.StagedCellsN2Delta18

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12e : String := include_str "CertData18/N12e.cert"
def bounds_N12e : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N12e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12e ∧
      ∀ sh ∈ shards, sh.check 17 13 capN2_17 (some 478) (47099 / 100) 471 pddCtx_n2_17 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta18
