import LonelyRunner.Sieve.StagedCellsN2Delta20_614_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: N26h=18627e53e9b5adb7

namespace LonelyRunner.StagedCellsN2Delta20_614

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_N26h : String := include_str "CertData20_614/N26h.cert"
def bounds_N26h : List (ℚ × ℚ) := [((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), (19 / 2))]

theorem chunk_N26h_valid :
    ∃ shards : List N2Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_N26h ∧
      ∀ sh ∈ shards, sh.check 19 14 capN2_19 (some 625) (6209 / 10) 621 pddCtx_n2_19 = true :=
  checkDecodedN2Shards_sound (blob := blob_N26h) (by native_decide)

end LonelyRunner.StagedCellsN2Delta20_614
