import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N15a=7df28a073921c361

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N15a : String := include_str "CertDataN3_20_n3_611/N15a.cert"
def bounds_N15a : List (ℚ × ℚ) := [((1 / 2), (13 / 25)), ((13 / 25), (27 / 50)), ((27 / 50), (59 / 100)), ((59 / 100), (31 / 50)), ((31 / 50), (13 / 20)), ((13 / 20), (29 / 40)), ((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N15a_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N15a ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 671) (6699 / 10) 670 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N15a) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
