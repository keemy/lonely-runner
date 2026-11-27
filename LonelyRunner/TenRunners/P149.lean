module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 10` (`n = 9`): `p = 149`, `stepsNine = [(5, true), (2, false)]`.
-/

namespace LonelyRunner

theorem fastCover_nine_149 : fastCoverChainSearch 9 149 stepsNine = true := by
  native_decide

end LonelyRunner
