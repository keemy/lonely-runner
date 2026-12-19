import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N40d=cb8818efe8d7d075

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N40d : String := include_str "CertDataN3_19_n3_532_d512/N40d.cert"
def bounds_N40d : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N40d_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N40d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 533) (53199 / 100) 532 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N40d) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
