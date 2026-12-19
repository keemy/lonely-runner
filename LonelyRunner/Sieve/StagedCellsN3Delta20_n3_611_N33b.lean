import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N33b=f09fff4c56048ae6

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N33b : String := include_str "CertDataN3_20_n3_611/N33b.cert"
def bounds_N33b : List (ℚ × ℚ) := [((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5))]

theorem chunk_N33b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N33b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 619) (6159 / 10) 616 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N33b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
