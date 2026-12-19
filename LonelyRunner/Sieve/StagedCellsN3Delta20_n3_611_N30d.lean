import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N30d=480d86835e044a63

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30d : String := include_str "CertDataN3_20_n3_611/N30d.cert"
def bounds_N30d : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4))]

theorem chunk_N30d_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 632) (6269 / 10) 627 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N30d) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
