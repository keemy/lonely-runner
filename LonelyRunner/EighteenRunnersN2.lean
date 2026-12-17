import LonelyRunner.StandardW17
import LonelyRunner.Sieve.StagedCellsN2Delta18
import LonelyRunner.Sieve.ConcreteQCertsK18
import LonelyRunner.Sieve.CompositeTightK18
import LonelyRunner.Sieve.CompositeTightBridge
import LonelyRunner.Sieve.PrimePowerGate
import LonelyRunner.Sieve.ExtAssembly
import LonelyRunner.Sieve.PlannedCerts

/-!
# End-to-End `k = 18` (`n = 17`) Lonely Runner Theorem (`EighteenRunnersN2`)

Complete end-to-end formalization of `LonelyRunnerConjecture 18` and
`∀ k ≤ 18, LonelyRunnerConjecture k` combining:

* **Analytic / Geometry Certificate (`StagedCellsN2Delta18`):**
  14-round `W`-sliced quartic + `N2Delta` certificate (`B_target_n2_17 = 933 / 2 = 466.5`,
  base divisor `baseLcm 17 = 12252240`, `GenumCapsN2.genumCaps17_n2`).
* **Audited 77-Prime External Sieve (`proof_bundles/k18/`):**
  - `65` empty primes `[257..701]` at `(17, 18, p)` (`k18EmptyLog`, `lr-solver` chain `[2,3,3]`),
  - `5` concrete-`Q` tight-lift cherries `(17, 16, 29)`, `(17, 16, 31)`, `(17, 16, 53)`,
    `(17, 4, 67)`, `(17, 4, 71)` (`k18TightLiftLog`, `lr_tree_pure`, closed via
    `CompositeTight.hasLR_tightLift17_of_dvd_mem_concreteModuli` at
    `Q ∈ {464, 496, 848, 268, 284} ⊆ k18ConcreteModuli`),
  - `6` asymptotic-`Q₀` tight-lift primes `(17, 64, p)` for `p ∈ {179, 197, 211, 227, 233, 251}`
    (`k18TightLiftLog`, `lr_hybrid`, closed via `CompositeTight.hasLR_tightLift17_ge1621`
    since `64 * p ≥ 11456 ≥ 1621`),
  - `1` prime-power empty gate `(17, 18, 23, 2)` for `529 = 23²` (`k18PrimePowEmptyLog`,
    `lr-solver --inb-prod` chain `[2,3,3]`, yielding `23 ^ 2 ∣ speedProd v` hence `23 ∣ speedProd v`).
* **Prime-Set Certificate (`PlannedCerts.k18_live_cert`):**
  `77` primes with `D = 12252240`, `B_cert = 933 / 2 = 466.5`, `ln(D · ∏ Q) > 466.5` (`NO GAP`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ## §1  Audited `k = 18` External-Sieve Logs (`proof_bundles/k18/`) -/

/-- Audited `k = 18` (`n = 17`) `(n, ell, p)` triples with `EMPTY` verdict (`65` primes in `[257..701]`,
`lr-solver` chain `[2,3,3]`, `ell = 18`). -/
def k18EmptyLog : List (ℕ × ℕ × ℕ) :=
  [
    (17, 18, 257),
    (17, 18, 263),
    (17, 18, 269),
    (17, 18, 271),
    (17, 18, 277),
    (17, 18, 281),
    (17, 18, 283),
    (17, 18, 293),
    (17, 18, 307),
    (17, 18, 311),
    (17, 18, 313),
    (17, 18, 317),
    (17, 18, 331),
    (17, 18, 337),
    (17, 18, 347),
    (17, 18, 349),
    (17, 18, 353),
    (17, 18, 359),
    (17, 18, 367),
    (17, 18, 373),
    (17, 18, 379),
    (17, 18, 383),
    (17, 18, 389),
    (17, 18, 397),
    (17, 18, 401),
    (17, 18, 409),
    (17, 18, 419),
    (17, 18, 421),
    (17, 18, 431),
    (17, 18, 433),
    (17, 18, 439),
    (17, 18, 443),
    (17, 18, 449),
    (17, 18, 457),
    (17, 18, 461),
    (17, 18, 463),
    (17, 18, 467),
    (17, 18, 479),
    (17, 18, 487),
    (17, 18, 491),
    (17, 18, 499),
    (17, 18, 503),
    (17, 18, 509),
    (17, 18, 521),
    (17, 18, 523),
    (17, 18, 541),
    (17, 18, 547),
    (17, 18, 557),
    (17, 18, 563),
    (17, 18, 569),
    (17, 18, 571),
    (17, 18, 577),
    (17, 18, 587),
    (17, 18, 593),
    (17, 18, 599),
    (17, 18, 601),
    (17, 18, 607),
    (17, 18, 619),
    (17, 18, 641),
    (17, 18, 643),
    (17, 18, 647),
    (17, 18, 661),
    (17, 18, 677),
    (17, 18, 683),
    (17, 18, 701)
  ]

/-- Audited `k = 18` (`n = 17`) `(n, ell, p)` triples with `TIGHT`-lift verdict (`5` `lr_tree_pure`
concrete-`Q` cherries at `Q ∈ {464, 496, 848, 268, 284}` + `6` `lr_hybrid` primes at `ell = 64`). -/
def k18TightLiftLog : List (ℕ × ℕ × ℕ) :=
  [
    (17, 16, 29),
    (17, 16, 31),
    (17, 16, 53),
    (17, 4, 67),
    (17, 4, 71),
    (17, 64, 179),
    (17, 64, 197),
    (17, 64, 211),
    (17, 64, 227),
    (17, 64, 233),
    (17, 64, 251)
  ]

/-- Audited `k = 18` (`n = 17`) prime-power `EMPTY` gate `(17, 18, 23, 2)` for `529 = 23²`
(`lr-solver --inb-prod` chain `[2,3,3]`, `ell = 18`). -/
def k18PrimePowEmptyLog : List (ℕ × ℕ × ℕ × ℕ) :=
  [
    (17, 18, 23, 2)
  ]

/-! ## §2  Uniform Audited External-Sieve Axioms (`k = 18`) -/

/-- **TRUSTED `k = 18` empty search.** Every `(n, ell, p) ∈ k18EmptyLog` has `I_ext(n, ell, p) = ∅`. -/
axiom k18EmptyLog_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ k18EmptyLog) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper ell p u

/-- **TRUSTED `k = 18` tight-lift search.** Every `(n, ell, p) ∈ k18TightLiftLog` has all
`I_ext(n, ell, p)` survivors satisfying `isTightLiftMod (ell * p) u`. -/
axiom k18TightLiftLog_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ k18TightLiftLog) :
    ∀ u : Fin n → ℕ, isExtImproper ell p u → isTightLiftMod (ell * p) u

/-- **TRUSTED `k = 18` prime-power empty search.** Every `(n, ell, q, a) ∈ k18PrimePowEmptyLog`
has no product-nondivisible `(n, ell, q^a)`-extended-improper tuple. -/
axiom k18PrimePowEmptyLog_sound {n ell q a : ℕ}
    (h : (n, ell, q, a) ∈ k18PrimePowEmptyLog) :
    ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q a w

/-! ## §3  Prime & Prime-Power Gate Helpers -/

private theorem dvd_speedProd_of_k18Empty {n ell p : ℕ}
    (hlog : (n, ell, p) ∈ k18EmptyLog)
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev hn hell hp hprev
    (k18EmptyLog_sound hlog) hinj hpos hce

private theorem dvd_speedProd_of_k18TightLift {n ell p : ℕ}
    (hlog : (n, ell, p) ∈ k18TightLiftLog)
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hTL : ∀ v : Fin n → ℕ, speedGcd v = 1 → isTightLiftMod (ell * p) v → HasLR v)
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ¬ p ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = g ^ n * speedProd v' := by
        have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]
      rw [hprod]; exact dvd_mul_of_dvd_right hp' _)
  have hextImp : isExtImproper ell p (fun i => v' i % (ell * p)) :=
    isExtImproper_mod_of_not_hasLR hn hell hp.pos hprev hinj' hpos' hprim hnot' hnd'
  exact hnot' (hTL v' hprim (isTightLiftMod_of_mod (k18TightLiftLog_sound hlog _ hextImp)))

private theorem dvd_speedProd_of_k18PrimePowEmpty {n ell q a : ℕ}
    (hlog : (n, ell, q, a) ∈ k18PrimePowEmptyLog)
    (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    q ^ a ∣ speedProd v :=
  dvd_speedProd_of_no_extPrimePowImproper hn hell hq hprev
    (k18PrimePowEmptyLog_sound hlog) hinj hpos hce

private theorem baseLcm_17_eq : baseLcm 17 = 12252240 := by
  decide

private def checkK18PrimeClass (q : ℕ) : Bool :=
  decide (q = 23) ||
  decide ((17, 18, q) ∈ k18EmptyLog) ||
  (decide ((17, 4, q) ∈ k18TightLiftLog) && decide (4 * q ∈ CompositeTight.k18ConcreteModuli)) ||
  (decide ((17, 16, q) ∈ k18TightLiftLog) && decide (16 * q ∈ CompositeTight.k18ConcreteModuli)) ||
  (decide ((17, 64, q) ∈ k18TightLiftLog) && decide (1621 ≤ 64 * q))

private theorem k18_live_primes_check :
    PlannedCerts.k18_live_primes.all checkK18PrimeClass = true := by
  decide

private theorem k18_live_primes_classified :
    ∀ q ∈ PlannedCerts.k18_live_primes,
      q = 23 ∨
      (17, 18, q) ∈ k18EmptyLog ∨
      ((17, 4, q) ∈ k18TightLiftLog ∧ 4 * q ∈ CompositeTight.k18ConcreteModuli) ∨
      ((17, 16, q) ∈ k18TightLiftLog ∧ 16 * q ∈ CompositeTight.k18ConcreteModuli) ∨
      ((17, 64, q) ∈ k18TightLiftLog ∧ 1621 ≤ 64 * q) := by
  intro q hq
  have h := List.all_eq_true.mp k18_live_primes_check q hq
  unfold checkK18PrimeClass at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-! ## §4  End-to-End `k = 18` (`n = 17`) Lonely Runner Theorems -/

/-- **End-to-End `k = 18` (`n = 17`) Positive-Integer Lonely Runner Theorem (from `hprev`):**
depends only on `hprev`, `GenumCapsN2.genumCaps17_n2`, and the three audited `k = 18`
external-sieve axioms (`k18EmptyLog_sound`, `k18TightLiftLog_sound`, `k18PrimePowEmptyLog_sound`). -/
theorem lonelyRunnerPosInt_17_N2_of_prev
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen17 : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound
    PlannedCerts.k18_live_cert.D PlannedCerts.k18_live_cert.B_cert
    PlannedCerts.k18_live_cert.primes PlannedCerts.k18_live_cert.m_c
    PlannedCerts.k18_live_cert.k_c PlannedCerts.k18_live_cert.c_c
    PlannedCerts.k18_live_cert.d_c PlannedCerts.k18_live_cert.modulus
    PlannedCerts.k18_live_cert_ok
  refine PlannedCerts.k18_live_endpoint hprev hgen17 ?_ ?_
  · intro v hv _
    have hbase : baseLcm 17 ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hv.2
    rwa [baseLcm_17_eq] at hbase
  · intro v hv _ q hq
    have hinj : Function.Injective v := FlagDispatch.injective_of_counterexample_of_prev hprev hv
    have hq_mem : q ∈ PlannedCerts.k18_live_primes := List.mem_toFinset.mp hq
    have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
    rcases k18_live_primes_classified q hq_mem with
      rfl | hlog | ⟨hlog, hconc⟩ | ⟨hlog, hconc⟩ | ⟨hlog, hQ0⟩
    · have h529 : 23 ^ 2 ∣ speedProd v :=
        dvd_speedProd_of_k18PrimePowEmpty (by decide : (17, 18, 23, 2) ∈ k18PrimePowEmptyLog)
          (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
      exact dvd_trans (dvd_pow_self 23 (by decide)) h529
    · exact dvd_speedProd_of_k18Empty hlog (by omega) (by omega) hq_prime.pos hprev hinj hv.1 hv.2
    · exact dvd_speedProd_of_k18TightLift hlog (by omega) (by omega) hq_prime hprev
        (fun _ hgcd htl =>
          CompositeTight.hasLR_tightLift17_of_dvd_mem_concreteModuli hconc dvd_rfl hgcd htl)
        hinj hv.1 hv.2
    · exact dvd_speedProd_of_k18TightLift hlog (by omega) (by omega) hq_prime hprev
        (fun _ hgcd htl =>
          CompositeTight.hasLR_tightLift17_of_dvd_mem_concreteModuli hconc dvd_rfl hgcd htl)
        hinj hv.1 hv.2
    · exact dvd_speedProd_of_k18TightLift hlog (by omega) (by omega) hq_prime hprev
        (fun _ hgcd htl => CompositeTight.hasLR_tightLift17_ge1621 hQ0 hgcd htl)
        hinj hv.1 hv.2

/-- **End-to-End `k = 18` Full Real-Speed Lonely Runner Conjecture (from `hprev`).** -/
theorem lonelyRunnerConjecture_18_N2_of_prev
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen17 : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2) :
    LonelyRunnerConjecture 18 :=
  lonelyRunnerConjecture_of_posInt 17 fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m hlt
    · exact lonelyRunnerPosInt_17_N2_of_prev hprev hgen17

/-- All `m < 17` moving-runner integer theorems chained through `StandardW17` to
`ElevenRunners`. -/
theorem posInt_lt_seventeen_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_sixteen_W17 hgen12 hgen13 hgen14 hgen15 m hlt
  · exact lonelyRunnerPosInt_16_W17 hgen12 hgen13 hgen14 hgen15 hgen16

/-- **Chained `k = 18` (`n = 17`) positive-integer theorem wired through `StandardW17` to
`ElevenRunners`.** -/
theorem lonelyRunnerPosInt_17_N2
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2)
    (hgen17 : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_17_N2_of_prev
    (posInt_lt_seventeen_W17 hgen12 hgen13 hgen14 hgen15 hgen16) hgen17

/-- **Chained `k = 18` Lonely Runner Conjecture wired through `StandardW17` to
`ElevenRunners`.** -/
theorem lonelyRunnerConjecture_18_N2
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2)
    (hgen17 : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2) :
    LonelyRunnerConjecture 18 :=
  lonelyRunnerConjecture_18_N2_of_prev
    (posInt_lt_seventeen_W17 hgen12 hgen13 hgen14 hgen15 hgen16) hgen17

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 18`.** -/
theorem lonelyRunnerConjecture_le_18_N2
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2)
    (hgen17 : GenumCaps.HasRelationCellCaps 17 GenumCapsN2.genumCaps17_n2)
    {k : ℕ} (hk : k ≤ 18) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_17_W17 hgen12 hgen13 hgen14 hgen15 hgen16
      (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_18_N2 hgen12 hgen13 hgen14 hgen15 hgen16 hgen17

end LonelyRunner
