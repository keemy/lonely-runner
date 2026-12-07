module

public import LonelyRunner.Sieve.SchurShapeW

@[expose] public section

namespace LonelyRunner.SchurShapeWCertsLow

inductive SchurWKind
  | directW
  | schurWJensen
  deriving DecidableEq, Repr

structure SchurWEntry where
  n : ℕ
  r : ℕ
  W_lo : ℚ
  H_val : ℚ
  kind : SchurWKind
  deriving DecidableEq, Repr

end LonelyRunner.SchurShapeWCertsLow
