module

public import FastGenum
public meta import FastGenum
public import LonelyRunner.Genum.Orbits18SetI
public meta import LonelyRunner.Genum.Orbits18SetI
public import LonelyRunner.Genum.Orbits18B0
public meta import LonelyRunner.Genum.Orbits18B0
public import LonelyRunner.Genum.Orbits18B1
public meta import LonelyRunner.Genum.Orbits18B1
public import LonelyRunner.Genum.Orbits18B2
public meta import LonelyRunner.Genum.Orbits18B2
public import LonelyRunner.Genum.Orbits18B3
public meta import LonelyRunner.Genum.Orbits18B3
public import LonelyRunner.Genum.Orbits18B4
public meta import LonelyRunner.Genum.Orbits18B4
public import LonelyRunner.Genum.Orbits18B5
public meta import LonelyRunner.Genum.Orbits18B5

@[expose] public section

namespace LonelyRunner.Genum

open LonelyRunner.FastGenum

private theorem checkEncodedSOSCerts_append {n r a : Nat} {e1 e2 : Array (OrbitMatchKey × String)}
    (h1 : checkEncodedSOSCerts n r a e1 = true) (h2 : checkEncodedSOSCerts n r a e2 = true) :
    checkEncodedSOSCerts n r a (e1 ++ e2) = true := by
  simp only [checkEncodedSOSCerts, Array.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

def entries_18_5_7_SetII : Array (OrbitMatchKey × String) := entries_18_5_7_SetI ++ entries_18_5_7_b0 ++ entries_18_5_7_b1 ++ entries_18_5_7_b2 ++ entries_18_5_7_b3 ++ entries_18_5_7_b4 ++ entries_18_5_7_b5
theorem entries_18_5_7_SetII_ok : checkEncodedSOSCerts 18 5 7 entries_18_5_7_SetII = true :=
  checkEncodedSOSCerts_append (checkEncodedSOSCerts_append (checkEncodedSOSCerts_append (checkEncodedSOSCerts_append (checkEncodedSOSCerts_append (checkEncodedSOSCerts_append (entries_18_5_7_SetI_ok) entries_18_5_7_b0_ok) entries_18_5_7_b1_ok) entries_18_5_7_b2_ok) entries_18_5_7_b3_ok) entries_18_5_7_b4_ok) entries_18_5_7_b5_ok

end LonelyRunner.Genum
