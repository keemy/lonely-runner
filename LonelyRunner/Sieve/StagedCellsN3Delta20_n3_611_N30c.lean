import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N30c=76e0b29fcfca1d42

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30c : String := include_str "CertDataN3_20_n3_611/N30c.cert"
def bounds_N30c : List (ℚ × ℚ) := [((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N30c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 632) (6269 / 10) 627 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N30c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
