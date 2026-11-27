module

public import LonelyRunner.Sieve.CoverChecker

@[expose] public section

/-!
# Soundness of the lift-subtree prune (idea L)

The Rust `lift_step_search` skip: if a grid time `t` is good for every already-chosen
coordinate and for every residue lift of every remaining coordinate, then every
completion of the fiber has `hasTimeWitness`, so the subtree has no improper leaf.
-/

namespace LonelyRunner

/-- Gap test depends only on `v` modulo `q`. -/
theorem coverGapHoldsNat_mod (n t q v : ℕ) :
    coverGapHoldsNat n t q v = coverGapHoldsNat n t q (v % q) := by
  unfold coverGapHoldsNat coverDistToIntNat
  have hmul : (t * v) % q = (t * (v % q)) % q := by
    rw [Nat.mul_mod, Nat.mul_mod t (v % q), Nat.mod_mod]
  rw [hmul]

/-- `t` is a witness time for every `c`-lift of the parent residue `vj`. -/
def allLiftsGood (n q_new q_old c vj t : ℕ) : Prop :=
  ∀ a < c, coverGapHoldsNat n t q_new (vj + a * q_old) = true

/-- Suffix intersection: `t` is good for every lift of every remaining coordinate `j ≥ coord`. -/
def liftSuffixGood {n : ℕ} (q_new q_old c coord : ℕ) (v : Fin n → ℕ) (t : ℕ) : Prop :=
  ∀ j : Fin n, coord ≤ j.val → allLiftsGood n q_new q_old c (v j) t

/-- Chosen prefix plus suffix-all-lifts-good ⇒ every matching completion has a grid witness. -/
theorem hasTimeWitness_of_lift_suffix {n ell p c coord : ℕ} {v u : Fin n → ℕ} {t : ℕ}
    (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    (ht : t < (c * ell) * p)
    (hchosen : ∀ i : Fin n, i.val < coord →
      coverGapHoldsNat n t ((c * ell) * p) (u i) = true)
    (hsuf : liftSuffixGood ((c * ell) * p) (ell * p) c coord
      (fun i => v i % (ell * p)) t)
    (hparent : ∀ i : Fin n, coord ≤ i.val → u i % (ell * p) = v i % (ell * p)) :
    hasTimeWitness (c * ell) p u := by
  have hq_old : 0 < ell * p := Nat.mul_pos hell hp
  have hq_new : 0 < (c * ell) * p := Nat.mul_pos (Nat.mul_pos hc hell) hp
  have hassoc : (c * ell) * p = c * (ell * p) := by ring
  refine ⟨t, ht, fun i => ?_⟩
  by_cases hlt : i.val < coord
  · exact (coverGapHoldsNat_iff hq_new).mp (hchosen i hlt)
  · have hge : coord ≤ i.val := Nat.not_lt.mp hlt
    set a := u i / (ell * p) % c
    have ha : a < c := Nat.mod_lt _ hc
    have hdecomp := fiber_coord_eq (u i) (ell * p) c hq_old hc
    have hvi : u i % (ell * p) = v i % (ell * p) := hparent i hge
    have hgood : coverGapHoldsNat n t ((c * ell) * p)
        (v i % (ell * p) + a * (ell * p)) = true := by
      simpa [hassoc] using hsuf i hge a ha
    have hmod : u i % ((c * ell) * p) = v i % (ell * p) + a * (ell * p) := by
      rw [hassoc, ← hdecomp, hvi]
    have hred : coverGapHoldsNat n t ((c * ell) * p) (u i) =
        coverGapHoldsNat n t ((c * ell) * p) (u i % ((c * ell) * p)) :=
      coverGapHoldsNat_mod n t ((c * ell) * p) (u i)
    exact (coverGapHoldsNat_iff hq_new).mp (by simpa [hred, hmod] using hgood)

/-- The prune is sound: such a `t` rules out `isImproper` for every completion. -/
theorem not_isImproper_of_lift_suffix {n ell p c coord : ℕ} {v u : Fin n → ℕ} {t : ℕ}
    (hell : 0 < ell) (hp : 0 < p) (hc : 0 < c)
    (ht : t < (c * ell) * p)
    (hchosen : ∀ i : Fin n, i.val < coord →
      coverGapHoldsNat n t ((c * ell) * p) (u i) = true)
    (hsuf : liftSuffixGood ((c * ell) * p) (ell * p) c coord
      (fun i => v i % (ell * p)) t)
    (hparent : ∀ i : Fin n, coord ≤ i.val → u i % (ell * p) = v i % (ell * p)) :
    ¬ isImproper (c * ell) p u := by
  intro himp
  exact (isImproper_iff.mp himp).2.2
    (hasTimeWitness_of_lift_suffix hell hp hc ht hchosen hsuf hparent)

end LonelyRunner
