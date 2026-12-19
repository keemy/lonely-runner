import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N40h=d81cf1cade96713b

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N40h : String := include_str "CertDataN3_19_n3_532_d512/N40h.cert"
def bounds_N40h : List (ℚ × ℚ) := [((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 9)]

theorem chunk_N40h_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N40h ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 533) (53199 / 100) 532 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N40h) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
