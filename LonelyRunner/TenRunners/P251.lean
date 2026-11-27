module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 10` (`n = 9`): `p = 251`, `stepsNine = [(5, true), (2, false)]`.
-/

namespace LonelyRunner

theorem fastCover_nine_251 : fastCoverChainSearch 9 251 stepsNine = true := by
  native_decide

end LonelyRunner
