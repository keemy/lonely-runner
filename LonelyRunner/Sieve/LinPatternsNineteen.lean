module

public import LonelyRunner.Sieve.LinPatternsBound
public import LonelyRunner.Sieve.LinPatterns.P331
public import LonelyRunner.Sieve.LinPatterns.P337

@[expose] public section

/-!
# `linPatterns` at `K = 19` (idea B for `k = 19`)

Inclusion `p > 18·19 = 342` is `linPatterns_nineteen_of_gt`. The two extras
below the cutoff (331, 337) are `native_decide` shards. Every prime `≤ 317` fails.
-/

namespace LonelyRunner

/-- `linPatterns p 19` for the k=19 range: extras 331, 337 and all `p > 342`. -/
theorem linPatterns_nineteen {p : Nat}
    (h : p = 331 ∨ p = 337 ∨ 18 * 19 < p) :
    linPatterns p 19 = true := by
  rcases h with rfl | rfl | hp
  · exact linPatterns_19_331
  · exact linPatterns_19_337
  · exact linPatterns_nineteen_of_gt hp

end LonelyRunner
