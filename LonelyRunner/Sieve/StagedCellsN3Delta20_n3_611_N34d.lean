import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N34d=b1c4d9cc60414684

namespace LonelyRunner.StagedCellsN3Delta20_n3_611

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N34d : String := include_str "CertDataN3_20_n3_611/N34d.cert"
def bounds_N34d : List (ℚ × ℚ) := [((22 / 25), (183 / 200)), ((183 / 200), (19 / 20))]

theorem chunk_N34d_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N34d ∧
      ∀ sh ∈ shards, sh.check 19 14 capN3_19 (some 616) (6139 / 10) 614 pddCtx_n3_19 = true :=
  checkDecodedN3Shards_sound (blob := blob_N34d) (by native_decide)

end LonelyRunner.StagedCellsN3Delta20_n3_611
