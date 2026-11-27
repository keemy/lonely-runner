module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib emptiness shard for `k = 11` (`n = 10`): `p = 103`,
`[2,2,2,2,11]` (`ell = 176`).
-/

namespace LonelyRunner

theorem fastCover_ten_103 :
    fastCoverChainSearch 10 103
      [(2, true), (2, true), (2, true), (2, true), (11, false)] = true := by
  native_decide

end LonelyRunner
