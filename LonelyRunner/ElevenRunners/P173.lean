module

public meta import FastSieve

@[expose] public section

/-!
Zero-Mathlib `native_decide` shard for `k = 11` (`n = 10`): `p = 173`,
`stepsTen = [(2, true)×4]`.
-/

namespace LonelyRunner

theorem fastOrbit_ten_173 : fastTightOrbitChainSearch 10 173 stepsTen = true := by
  native_decide

end LonelyRunner
