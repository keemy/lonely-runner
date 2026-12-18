import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N30b=b7ea93ef6b66ba6c

namespace LonelyRunner.StagedCellsN2Delta19_532_d512

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N30b : String := include_str "CertData19_532_d512/N30b.cert"
def bounds_N30b : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200)), ((183 / 200), (19 / 20)), ((19 / 20), (39 / 40)), ((39 / 40), 1), (1, (41 / 40))]

theorem chunk_N30b_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N30b ∧
      ∀ sh ∈ shards, sh.check 18 13 capN2_18 (some 561) (5579 / 10) 558 pddCtx_n2_18 = true :=
  checkDecodedN2Shards_sound (blob := blob_N30b) (by native_decide)

end LonelyRunner.StagedCellsN2Delta19_532_d512
