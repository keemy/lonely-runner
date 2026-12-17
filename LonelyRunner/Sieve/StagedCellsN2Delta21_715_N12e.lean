import LonelyRunner.Sieve.StagedCellsN2Delta21_715_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12e=f9c3c76fc97081b5

namespace LonelyRunner.StagedCellsN2Delta21_715

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12e : String := include_str "CertData21_715/N12e.cert"
def bounds_N12e : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N12e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12e ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 749) (7429 / 10) 743 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_715
