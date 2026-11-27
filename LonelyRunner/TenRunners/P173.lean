module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 10` (`n = 9`): `p = 173`, `stepsNine = [(5, true), (2, false)]`.
-/

namespace LonelyRunner

theorem fastCover_nine_173 : fastCoverChainSearch 9 173 stepsNine = true := by
  native_decide

end LonelyRunner
