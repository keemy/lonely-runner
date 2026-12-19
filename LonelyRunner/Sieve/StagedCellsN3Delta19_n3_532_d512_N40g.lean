import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N40g=49c66cf6904b34c4

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N40g : String := include_str "CertDataN3_19_n3_532_d512/N40g.cert"
def bounds_N40g : List (ℚ × ℚ) := [((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10))]

theorem chunk_N40g_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N40g ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 533) (53199 / 100) 532 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N40g) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
