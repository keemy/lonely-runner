module

public import LonelyRunner.Sieve.SchurShapeWCertsBase
public import LonelyRunner.Sieve.SchurShapeWCerts17
public import LonelyRunner.Sieve.SchurShapeWCerts18
public import LonelyRunner.Sieve.SchurShapeWCerts19
public import LonelyRunner.Sieve.SchurShapeWCerts20

@[expose] public section

namespace LonelyRunner.SchurShapeWCerts

def schurWTable : List SchurWEntry :=
  schurWTable_17 ++ schurWTable_18 ++ schurWTable_19 ++ schurWTable_20

def bestSchurWEntry (n r : ℕ) (W_lo : ℚ) : Option SchurWEntry :=
  (schurWTable.filter (fun e => decide (e.n = n ∧ e.r = r ∧ e.W_lo ≤ W_lo))).foldl
    (fun acc e => match acc with | none => some e | some b => if b.H_val ≤ e.H_val then some e else some b)
    none

def bestSchurWH (n r : ℕ) (W_lo : ℚ) : ℚ :=
  match bestSchurWEntry n r W_lo with
  | none => 0
  | some e => e.H_val

end LonelyRunner.SchurShapeWCerts
