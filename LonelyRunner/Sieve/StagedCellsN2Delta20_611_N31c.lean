import LonelyRunner.Sieve.StagedCellsN2Delta20_611_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N31c=53de293eb682bd56

namespace LonelyRunner.StagedCellsN2Delta20_611

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N31c : String := include_str "CertData20_611/N31c.cert"
def bounds_N31c : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N31c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N31c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 627) (6229 / 10) 623 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N31c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_611
