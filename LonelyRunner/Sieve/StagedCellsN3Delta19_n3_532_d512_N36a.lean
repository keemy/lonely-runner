import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N36a=159296414d5c14c8

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36a : String := include_str "CertDataN3_19_n3_532_d512/N36a.cert"
def bounds_N36a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40))]

theorem chunk_N36a_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36a ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 539) (5369 / 10) 537 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N36a) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
