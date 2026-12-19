import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N37a=37bb5f88ecea7477

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N37a : String := include_str "CertDataN3_20_n3_611/N37a.cert"
def bounds_N37a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50))]

theorem chunk_N37a_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N37a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some (1223 / 2)) (61099 / 100) 611 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N37a) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
