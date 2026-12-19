import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N35e=2b0b4b982f563ec4

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N35e : String := include_str "CertDataN3_19_n3_532_d512/N35e.cert"
def bounds_N35e : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N35e_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N35e ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 542) (5389 / 10) 539 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N35e) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
