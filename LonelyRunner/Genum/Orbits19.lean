module

public import FastGenum
public meta import FastGenum
public import LonelyRunner.Genum.Orbits19A
public meta import LonelyRunner.Genum.Orbits19A
public import LonelyRunner.Genum.Orbits19B
public meta import LonelyRunner.Genum.Orbits19B

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

private theorem checkEncodedSOSCerts_append {n r a : Nat} {e1 e2 : Array (OrbitMatchKey × String)}
    (h1 : checkEncodedSOSCerts n r a e1 = true) (h2 : checkEncodedSOSCerts n r a e2 = true) :
    checkEncodedSOSCerts n r a (e1 ++ e2) = true := by
  simp only [checkEncodedSOSCerts, Array.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

def entries_19_5_7 : Array (OrbitMatchKey × String) := entries_19_5_7_p0 ++ entries_19_5_7_p1
theorem entries_19_5_7_ok : checkEncodedSOSCerts 19 5 7 entries_19_5_7 = true :=
  checkEncodedSOSCerts_append (entries_19_5_7_p0_ok) entries_19_5_7_p1_ok

end LonelyRunner.Genum
