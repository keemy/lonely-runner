import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N38c=bf7de85dfc8641f2

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N38c : String := include_str "CertDataN3_19_n3_532_d512/N38c.cert"
def bounds_N38c : List (ℚ × ℚ) := [((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N38c_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N38c ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 535) (5339 / 10) 534 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N38c) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
