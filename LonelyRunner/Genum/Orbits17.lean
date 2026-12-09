module

public import FastGenum
public meta import FastGenum
public import LonelyRunner.Genum.Orbits17A
public meta import LonelyRunner.Genum.Orbits17A
public import LonelyRunner.Genum.Orbits17B
public meta import LonelyRunner.Genum.Orbits17B

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

private theorem checkEncodedSOSCerts_append {n r a : Nat} {e1 e2 : Array (OrbitMatchKey × String)}
    (h1 : checkEncodedSOSCerts n r a e1 = true) (h2 : checkEncodedSOSCerts n r a e2 = true) :
    checkEncodedSOSCerts n r a (e1 ++ e2) = true := by
  simp only [checkEncodedSOSCerts, Array.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

def entries_17_5_6 : Array (OrbitMatchKey × String) := entries_17_5_6_p0 ++ entries_17_5_6_p1
theorem entries_17_5_6_ok : checkEncodedSOSCerts 17 5 6 entries_17_5_6 = true :=
  checkEncodedSOSCerts_append (entries_17_5_6_p0_ok) entries_17_5_6_p1_ok

end LonelyRunner.Genum
