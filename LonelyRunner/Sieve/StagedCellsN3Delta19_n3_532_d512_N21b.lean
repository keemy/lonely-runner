import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N21b=d863fe5caebc7dbd

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N21b : String := include_str "CertDataN3_19_n3_532_d512/N21b.cert"
def bounds_N21b : List (ℚ × ℚ) := [((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N21b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N21b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some (1143 / 2)) (5699 / 10) 570 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N21b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
