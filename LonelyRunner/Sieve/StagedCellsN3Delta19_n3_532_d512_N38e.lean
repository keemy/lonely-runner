import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: N38e=6baf611146a0c900

namespace LonelyRunner.StagedCellsN3Delta19_n3_532_d512

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N38e : String := include_str "CertDataN3_19_n3_532_d512/N38e.cert"
def bounds_N38e : List (ℚ × ℚ) := [((39 / 40), 1), (1, (41 / 40)), ((41 / 40), (21 / 20))]

theorem chunk_N38e_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N38e ∧
      ∀ sh ∈ shards, sh.check 18 13 capN3_18 (some 535) (5339 / 10) 534 pddCtx_n3_18 = true :=
  checkDecodedN3Shards_sound (blob := blob_N38e) (by native_decide)

end LonelyRunner.StagedCellsN3Delta19_n3_532_d512
