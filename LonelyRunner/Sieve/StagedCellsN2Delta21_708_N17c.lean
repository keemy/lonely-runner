import LonelyRunner.Sieve.StagedCellsN2Delta21_708_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N17c=652dc244c5f1b89a

namespace LonelyRunner.StagedCellsN2Delta21_708

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N17c : String := include_str "CertData21_708/N17c.cert"
def bounds_N17c : List (ℚ × ℚ) := [((4 / 5), (21 / 25)), ((21 / 25), (22 / 25)), ((22 / 25), (183 / 200))]

theorem chunk_N17c_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N17c ∧
      ∀ sh ∈ shards, sh.check 20 14 capN2_20 (some 720) (7149 / 10) 715 pddCtx_n2_20 = true :=
  checkDecodedN2Shards_sound (blob := blob_N17c) (by native_decide)

end LonelyRunner.StagedCellsN2Delta21_708
