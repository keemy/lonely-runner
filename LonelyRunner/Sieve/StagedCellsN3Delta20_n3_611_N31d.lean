import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N31d=1ec6eaf62094b1ce

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N31d : String := include_str "CertDataN3_20_n3_611/N31d.cert"
def bounds_N31d : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10)), ((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5))]

theorem chunk_N31d_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N31d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 627) (6229 / 10) 623 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N31d) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
