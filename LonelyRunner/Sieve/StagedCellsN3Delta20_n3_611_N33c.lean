import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N33c=f250cac96fe1640a

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N33c : String := include_str "CertDataN3_20_n3_611/N33c.cert"
def bounds_N33c : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N33c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N33c ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 619) (6159 / 10) 616 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N33c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
