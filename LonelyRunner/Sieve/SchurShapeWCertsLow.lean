module

public import LonelyRunner.Sieve.SchurShapeWCertsLowBase
public import LonelyRunner.Sieve.SchurShapeWCertsLow1
public import LonelyRunner.Sieve.SchurShapeWCertsLow11
public import LonelyRunner.Sieve.SchurShapeWCertsLow12
public import LonelyRunner.Sieve.SchurShapeWCertsLow13
public import LonelyRunner.Sieve.SchurShapeWCertsLow14
public import LonelyRunner.Sieve.SchurShapeWCertsLow15
public import LonelyRunner.Sieve.SchurShapeWCertsLow16

@[expose] public section

namespace LonelyRunner.SchurShapeWCertsLow

def schurWTable : List SchurWEntry :=
  schurWTable_low1 ++ schurWTable_low11 ++ schurWTable_low12 ++
  schurWTable_low13 ++ schurWTable_low14 ++ schurWTable_low15 ++ schurWTable_low16

def bestSchurWEntry (n r : ℕ) (W_lo : ℚ) : Option SchurWEntry :=
  (schurWTable.filter (fun e => decide (e.n = n ∧ e.r = r ∧ e.W_lo ≤ W_lo))).foldl
    (fun acc e => match acc with | none => some e | some b => if b.H_val ≤ e.H_val then some e else some b)
    none

def bestSchurWH (n r : ℕ) (W_lo : ℚ) : ℚ :=
  match bestSchurWEntry n r W_lo with
  | none => 0
  | some e => e.H_val

end LonelyRunner.SchurShapeWCertsLow
