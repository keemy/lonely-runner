import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N31c=92663a41e2a4bbb1

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N31c : String := include_str "CertDataN3_20_n3_611/N31c.cert"
def bounds_N31c : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10))]

theorem chunk_N31c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N31c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 627) (6229 / 10) 623 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N31c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
