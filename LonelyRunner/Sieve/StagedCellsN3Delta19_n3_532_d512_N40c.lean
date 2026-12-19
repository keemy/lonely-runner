import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N40c=5e4b609aa4b16044

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N40c : String := include_str "CertDataN3_19_n3_532_d512/N40c.cert"
def bounds_N40c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N40c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N40c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 533) (53199 / 100) 532 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N40c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
