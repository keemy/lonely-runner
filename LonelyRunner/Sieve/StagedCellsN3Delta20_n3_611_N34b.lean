import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N34b=e939a731601aa35b

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N34b : String := include_str "CertDataN3_20_n3_611/N34b.cert"
def bounds_N34b : List (ℚ × ℚ) := [((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5))]

theorem chunk_N34b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N34b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 616) (6139 / 10) 614 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N34b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
