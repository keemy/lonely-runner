import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N32b=d3993e9965bd5f4c

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N32b : String := include_str "CertDataN3_19_n3_532_d512/N32b.cert"
def bounds_N32b : List (ℚ × ℚ) := [((29 / 40), (4 / 5)), ((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40))]

theorem chunk_N32b_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N32b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 558) (5519 / 10) 552 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N32b) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
