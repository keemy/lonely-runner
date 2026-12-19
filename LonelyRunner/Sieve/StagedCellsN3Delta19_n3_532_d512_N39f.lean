import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N39f=76d9030d8e03c78f

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N39f : String := include_str "CertDataN3_19_n3_532_d512/N39f.cert"
def bounds_N39f : List (ℚ × ℚ) := [((11 / 10), (23 / 20)), ((23 / 20), (32 / 25)), ((32 / 25), (29 / 20))]

theorem chunk_N39f_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N39f ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 534) (5329 / 10) 533 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N39f) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
