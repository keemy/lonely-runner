import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N32a=78fc554d35c82bd9

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N32a : String := include_str "CertDataN3_20_n3_611/N32a.cert"
def bounds_N32a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20))]

theorem chunk_N32a_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N32a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 623) (6189 / 10) 619 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N32a) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
