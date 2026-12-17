import LonelyRunner.Sieve.StagedCellsN2Delta20_624_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N12e=1243330279873623

namespace LonelyRunner.StagedCellsN2Delta20_624

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N12e : String := include_str "CertData20_624/N12e.cert"
def bounds_N12e : List (ℚ × ℚ) := [((21 / 25), (22 / 25))]

theorem chunk_N12e_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N12e ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 635) (62799 / 100) 628 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N12e) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_624
