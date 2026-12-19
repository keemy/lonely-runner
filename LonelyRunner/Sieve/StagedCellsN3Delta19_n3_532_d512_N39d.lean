import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N39d=cb5a0660cdc058b9

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N39d : String := include_str "CertDataN3_19_n3_532_d512/N39d.cert"
def bounds_N39d : List (ℚ × ℚ) := [((19 / 20), (39 / 40)), ((39 / 40), 1)]

theorem chunk_N39d_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N39d ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 534) (5329 / 10) 533 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N39d) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
