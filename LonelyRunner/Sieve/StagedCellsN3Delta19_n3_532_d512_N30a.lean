import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N30a=ac7b244fc95fee27

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30a : String := include_str "CertDataN3_19_n3_532_d512/N30a.cert"
def bounds_N30a : List (ℚ × ℚ) := [((1 / 2), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20)), ((21 / 20), (11 / 10)), ((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N30a_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30a ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some (1125 / 2)) (5609 / 10) 561 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N30a) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
