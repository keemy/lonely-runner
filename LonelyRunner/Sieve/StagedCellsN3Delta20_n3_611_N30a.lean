import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N30a=9061aebe7fd34824

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30a : String := include_str "CertDataN3_20_n3_611/N30a.cert"
def bounds_N30a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40))]

theorem chunk_N30a_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 632) (6269 / 10) 627 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N30a) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
