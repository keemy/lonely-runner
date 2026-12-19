import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N36b=1654c23747c2495a

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N36b : String := include_str "CertDataN3_19_n3_532_d512/N36b.cert"
def bounds_N36b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N36b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N36b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 539) (5369 / 10) 537 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N36b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
