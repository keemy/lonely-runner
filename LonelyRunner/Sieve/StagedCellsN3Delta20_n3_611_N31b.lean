import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N31b=5abef27ed46928a4

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N31b : String := include_str "CertDataN3_20_n3_611/N31b.cert"
def bounds_N31b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N31b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N31b ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 627) (6229 / 10) 623 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N31b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
