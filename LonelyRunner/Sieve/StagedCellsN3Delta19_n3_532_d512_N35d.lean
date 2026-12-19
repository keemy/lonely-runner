import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N35d=fa2814b04a9d5028

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N35d : String := include_str "CertDataN3_19_n3_532_d512/N35d.cert"
def bounds_N35d : List (ℚ × ℚ) := [((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20)), ((29 / 20), (7 / 4)), ((7 / 4), (21 / 10))]

theorem chunk_N35d_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N35d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 542) (5389 / 10) 539 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N35d) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
