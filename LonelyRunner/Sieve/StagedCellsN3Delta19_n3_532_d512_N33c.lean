import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N33c=0ee123b6acf84b7d

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N33c : String := include_str "CertDataN3_19_n3_532_d512/N33c.cert"
def bounds_N33c : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N33c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N33c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 552) (5459 / 10) 546 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N33c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
