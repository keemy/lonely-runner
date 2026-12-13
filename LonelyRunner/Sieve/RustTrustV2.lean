module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.TightOrbitAssembly
public import LonelyRunner.Sieve.CompositeTightBridge
public import LonelyRunner.Sieve.CompositeTightQ0
public import LonelyRunner.Sieve.ConcreteQCertsK17
public import LonelyRunner.Sieve.PrimePowerGate
public import LonelyRunner.Sieve.PrimePowerGateHigh
public import LonelyRunner.Sieve.QuarticColoopBridge
public import LonelyRunner.Sieve.StagedCellsW17Sound12
public import LonelyRunner.Sieve.StagedCellsW17Sound13
public import LonelyRunner.Sieve.StagedCellsW17Sound14
public import LonelyRunner.Sieve.StagedCellsW17Sound15
public import LonelyRunner.Sieve.StagedCellsW17Sound16
public import LonelyRunner.Sieve.StagedCellsW17Sound17

@[expose] public section

/-!
# Standardized `lr-proof-bundle-v2` External-Sieve Trust Layer (`RustTrustV2`)

**Generated deterministically by `scripts/emit_rust_trust_v2.py`. Do not hand-edit.**

Replaces ad-hoc per-`k` Rust solver logs with 4 uniform audited `lr-proof-bundle-v2` logs
and 4 uniform trust axioms, leaving legacy `RustTrust.lean` / `RustTrustLog.lean` untouched:

1. `rustEmptyLogV2` (`158` entries) / `rustEmptyLogV2_sound` -> `ExtAssembly`
2. `rustTightLogV2` (`107` entries) / `rustTightLogV2_sound` -> `TightOrbitAssembly`
3. `rustTightLiftLogV2` (`137` entries) / `rustTightLiftLogV2_sound` -> `CompositeTightBridge` / `ConcreteQCertsK17`
4. `rustPrimePowEmptyLogV2` (`17` entries) / `rustPrimePowEmptyLogV2_sound` -> `PrimePowerGate` / `PrimePowerGateHigh`

Also provides `decide +kernel` `W17QuarticPrimeCert` certificates (`bundleCert_W17_k{12..17}`)
and pure-kernel `decide` membership / `Q0` / coprimality lemmas connecting the audited
`proof_bundles/k{12..17}` (+ `proof_bundles/pp_gates/`) runs directly to
`StagedCellsW17Quartic{12..17}`, ready as a drop-in layer for `k = 18..21`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ## §1  Audited `lr-proof-bundle-v2` Logs -/

/-- Audited `(n, ell, p)` triples with `EMPTY` verdict (`schema_version = lr-proof-bundle-v2`). -/
def rustEmptyLogV2 : List (Nat × Nat × Nat) :=
  [
    (11, 12, 131),
    (11, 12, 137),
    (11, 12, 139),
    (11, 12, 149),
    (11, 12, 151),
    (11, 12, 157),
    (11, 12, 163),
    (11, 12, 167),
    (11, 12, 173),
    (11, 12, 179),
    (11, 12, 181),
    (11, 12, 191),
    (11, 12, 193),
    (11, 12, 197),
    (11, 12, 199),
    (11, 12, 211),
    (11, 12, 223),
    (11, 12, 227),
    (11, 12, 233),
    (11, 12, 239),
    (11, 12, 241),
    (13, 112, 139),
    (13, 112, 149),
    (13, 112, 151),
    (13, 112, 163),
    (13, 112, 167),
    (13, 112, 179),
    (13, 112, 181),
    (13, 112, 191),
    (13, 112, 193),
    (13, 112, 197),
    (13, 112, 199),
    (13, 112, 211),
    (13, 112, 223),
    (13, 112, 227),
    (13, 112, 229),
    (13, 112, 233),
    (13, 112, 239),
    (13, 112, 241),
    (13, 112, 251),
    (13, 112, 257),
    (13, 112, 263),
    (13, 112, 269),
    (13, 112, 271),
    (13, 112, 277),
    (13, 112, 281),
    (13, 112, 283),
    (13, 112, 293),
    (13, 112, 307),
    (13, 112, 311),
    (13, 112, 313),
    (13, 112, 317),
    (13, 112, 331),
    (13, 112, 337),
    (13, 112, 347),
    (13, 112, 349),
    (13, 112, 353),
    (13, 112, 359),
    (13, 112, 367),
    (13, 112, 373),
    (13, 112, 383),
    (13, 112, 389),
    (14, 30, 193),
    (14, 30, 223),
    (14, 30, 227),
    (14, 30, 229),
    (14, 30, 233),
    (14, 30, 239),
    (14, 30, 241),
    (14, 30, 251),
    (14, 30, 257),
    (14, 30, 263),
    (14, 30, 269),
    (14, 30, 271),
    (14, 30, 277),
    (14, 30, 281),
    (14, 30, 283),
    (14, 30, 293),
    (14, 30, 307),
    (14, 30, 311),
    (14, 30, 313),
    (14, 30, 317),
    (14, 30, 331),
    (14, 30, 337),
    (14, 30, 347),
    (14, 30, 349),
    (14, 30, 353),
    (14, 30, 359),
    (14, 30, 367),
    (14, 30, 373),
    (14, 30, 379),
    (14, 30, 383),
    (14, 30, 389),
    (14, 30, 397),
    (14, 30, 401),
    (14, 30, 409),
    (14, 30, 419),
    (14, 30, 431),
    (14, 30, 433),
    (14, 30, 439),
    (14, 30, 443),
    (14, 30, 449),
    (14, 30, 463),
    (15, 16, 197),
    (15, 16, 199),
    (15, 16, 211),
    (15, 16, 223),
    (15, 16, 227),
    (15, 16, 229),
    (15, 16, 233),
    (15, 16, 239),
    (15, 16, 241),
    (15, 16, 251),
    (15, 16, 257),
    (15, 16, 263),
    (15, 16, 269),
    (15, 16, 271),
    (15, 16, 277),
    (15, 16, 281),
    (15, 16, 283),
    (15, 16, 293),
    (15, 16, 307),
    (15, 16, 311),
    (15, 16, 313),
    (15, 16, 317),
    (15, 16, 331),
    (15, 16, 337),
    (15, 16, 347),
    (15, 16, 349),
    (15, 16, 353),
    (15, 16, 359),
    (15, 16, 367),
    (15, 16, 373),
    (15, 16, 379),
    (15, 16, 383),
    (15, 16, 389),
    (15, 16, 397),
    (15, 16, 401),
    (15, 16, 409),
    (15, 16, 419),
    (15, 16, 421),
    (15, 16, 431),
    (15, 16, 433),
    (15, 16, 439),
    (15, 16, 443),
    (15, 16, 449),
    (15, 16, 457),
    (15, 16, 461),
    (15, 16, 463),
    (15, 16, 467),
    (15, 16, 479),
    (15, 16, 487),
    (15, 16, 491),
    (15, 16, 503),
    (15, 16, 509),
    (15, 128, 23),
    (15, 128, 29),
    (15, 128, 31)
  ]

/-- Audited `(n, ell, p)` triples with `TIGHT` verdict (prime-`k` mod-`p` tight orbit). -/
def rustTightLogV2 : List (Nat × Nat × Nat) :=
  [
    (12, 16, 103),
    (12, 16, 113),
    (12, 16, 127),
    (12, 16, 137),
    (12, 16, 139),
    (12, 16, 149),
    (12, 16, 167),
    (12, 16, 179),
    (12, 16, 181),
    (12, 16, 191),
    (12, 16, 193),
    (12, 16, 223),
    (12, 16, 227),
    (12, 16, 229),
    (12, 16, 233),
    (12, 16, 239),
    (12, 16, 241),
    (12, 16, 251),
    (12, 16, 257),
    (12, 16, 263),
    (12, 16, 269),
    (12, 16, 271),
    (12, 16, 277),
    (12, 16, 281),
    (12, 16, 283),
    (12, 16, 293),
    (12, 16, 307),
    (12, 16, 311),
    (12, 16, 317),
    (12, 16, 331),
    (12, 16, 337),
    (12, 16, 347),
    (12, 16, 349),
    (12, 16, 353),
    (12, 128, 19),
    (12, 128, 23),
    (16, 16, 31),
    (16, 16, 211),
    (16, 16, 223),
    (16, 16, 227),
    (16, 16, 229),
    (16, 16, 233),
    (16, 16, 239),
    (16, 16, 241),
    (16, 16, 251),
    (16, 16, 257),
    (16, 16, 263),
    (16, 16, 269),
    (16, 16, 271),
    (16, 16, 277),
    (16, 16, 281),
    (16, 16, 283),
    (16, 16, 293),
    (16, 16, 307),
    (16, 16, 311),
    (16, 16, 313),
    (16, 16, 317),
    (16, 16, 331),
    (16, 16, 337),
    (16, 16, 347),
    (16, 16, 349),
    (16, 16, 353),
    (16, 16, 359),
    (16, 16, 367),
    (16, 16, 373),
    (16, 16, 379),
    (16, 16, 383),
    (16, 16, 389),
    (16, 16, 397),
    (16, 16, 401),
    (16, 16, 409),
    (16, 16, 419),
    (16, 16, 421),
    (16, 16, 431),
    (16, 16, 433),
    (16, 16, 439),
    (16, 16, 443),
    (16, 16, 449),
    (16, 16, 457),
    (16, 16, 461),
    (16, 16, 463),
    (16, 16, 467),
    (16, 16, 479),
    (16, 16, 487),
    (16, 16, 491),
    (16, 16, 499),
    (16, 16, 503),
    (16, 16, 509),
    (16, 16, 521),
    (16, 16, 523),
    (16, 16, 541),
    (16, 16, 547),
    (16, 16, 557),
    (16, 16, 563),
    (16, 16, 569),
    (16, 16, 571),
    (16, 16, 577),
    (16, 16, 587),
    (16, 16, 593),
    (16, 16, 599),
    (16, 16, 601),
    (16, 16, 607),
    (16, 16, 619),
    (16, 16, 641),
    (16, 16, 643),
    (16, 16, 659),
    (16, 16, 661)
  ]

/-- Audited `(n, ell, p)` triples with `TIGHT` verdict for composite/prime `Q0 ≤ ell * p`. -/
def rustTightLiftLogV2 : List (Nat × Nat × Nat) :=
  [
    (11, 32, 47),
    (11, 32, 67),
    (11, 32, 71),
    (11, 32, 83),
    (11, 32, 101),
    (11, 32, 103),
    (11, 32, 107),
    (11, 32, 109),
    (11, 32, 113),
    (11, 32, 127),
    (12, 16, 103),
    (12, 16, 113),
    (12, 16, 127),
    (12, 16, 137),
    (12, 16, 139),
    (12, 16, 149),
    (12, 16, 167),
    (12, 16, 179),
    (12, 16, 181),
    (12, 16, 191),
    (12, 16, 193),
    (12, 16, 223),
    (12, 16, 227),
    (12, 16, 229),
    (12, 16, 233),
    (12, 16, 239),
    (12, 16, 241),
    (12, 16, 251),
    (12, 16, 257),
    (12, 16, 263),
    (12, 16, 269),
    (12, 16, 271),
    (12, 16, 277),
    (12, 16, 281),
    (12, 16, 283),
    (12, 16, 293),
    (12, 16, 307),
    (12, 16, 311),
    (12, 16, 317),
    (12, 16, 331),
    (12, 16, 337),
    (12, 16, 347),
    (12, 16, 349),
    (12, 16, 353),
    (12, 128, 19),
    (12, 128, 23),
    (13, 128, 19),
    (13, 128, 23),
    (13, 128, 53),
    (14, 16, 149),
    (14, 16, 157),
    (14, 16, 163),
    (14, 16, 167),
    (14, 16, 173),
    (14, 16, 179),
    (14, 128, 23),
    (14, 128, 29),
    (14, 128, 43),
    (14, 128, 59),
    (14, 128, 89),
    (15, 16, 157),
    (15, 16, 167),
    (15, 16, 173),
    (15, 16, 179),
    (15, 16, 181),
    (15, 16, 191),
    (16, 16, 31),
    (16, 16, 211),
    (16, 16, 223),
    (16, 16, 227),
    (16, 16, 229),
    (16, 16, 233),
    (16, 16, 239),
    (16, 16, 241),
    (16, 16, 251),
    (16, 16, 257),
    (16, 16, 263),
    (16, 16, 269),
    (16, 16, 271),
    (16, 16, 277),
    (16, 16, 281),
    (16, 16, 283),
    (16, 16, 293),
    (16, 16, 307),
    (16, 16, 311),
    (16, 16, 313),
    (16, 16, 317),
    (16, 16, 331),
    (16, 16, 337),
    (16, 16, 347),
    (16, 16, 349),
    (16, 16, 353),
    (16, 16, 359),
    (16, 16, 367),
    (16, 16, 373),
    (16, 16, 379),
    (16, 16, 383),
    (16, 16, 389),
    (16, 16, 397),
    (16, 16, 401),
    (16, 16, 409),
    (16, 16, 419),
    (16, 16, 421),
    (16, 16, 431),
    (16, 16, 433),
    (16, 16, 439),
    (16, 16, 443),
    (16, 16, 449),
    (16, 16, 457),
    (16, 16, 461),
    (16, 16, 463),
    (16, 16, 467),
    (16, 16, 479),
    (16, 16, 487),
    (16, 16, 491),
    (16, 16, 499),
    (16, 16, 503),
    (16, 16, 509),
    (16, 16, 521),
    (16, 16, 523),
    (16, 16, 541),
    (16, 16, 547),
    (16, 16, 557),
    (16, 16, 563),
    (16, 16, 569),
    (16, 16, 571),
    (16, 16, 577),
    (16, 16, 587),
    (16, 16, 593),
    (16, 16, 599),
    (16, 16, 601),
    (16, 16, 607),
    (16, 16, 619),
    (16, 16, 641),
    (16, 16, 643),
    (16, 16, 659),
    (16, 16, 661)
  ]

/-- Audited `(n, ell, q, a)` prime-power gates `q ^ a` with `EMPTY` verdict in `proof_bundles/pp_gates/`. -/
def rustPrimePowEmptyLogV2 : List (Nat × Nat × Nat × Nat) :=
  [
    (11, 4, 2, 8),
    (11, 12, 3, 5),
    (11, 12, 11, 2),
    (11, 36, 3, 4),
    (11, 60, 5, 3),
    (12, 4, 2, 8),
    (12, 4, 13, 2),
    (12, 6, 3, 5),
    (13, 4, 2, 8),
    (13, 9, 3, 5),
    (13, 112, 13, 2),
    (14, 4, 2, 8),
    (14, 9, 3, 5),
    (14, 15, 7, 3),
    (15, 4, 2, 8),
    (15, 80, 5, 3),
    (16, 4, 17, 2)
  ]

/-! ## §2  Uniform `lr-proof-bundle-v2` Trust Axioms -/

/-- **TRUSTED v2 empty search.** Every `(n, ell, p) ∈ rustEmptyLogV2` has `I_ext(n, ell, p) = ∅`. -/
public axiom rustEmptyLogV2_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ rustEmptyLogV2) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper ell p u

/-- **TRUSTED v2 tight-orbit search.** Every `(n, ell, p) ∈ rustTightLogV2` has all
`I_ext(n, ell, p)` survivors in the signed unit-orbit of `(1, …, n)` modulo `p`. -/
public axiom rustTightLogV2_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ rustTightLogV2) :
    ∀ u : Fin n → ℕ, isExtImproper ell p u → inTightOrbitOf p u

/-- **TRUSTED v2 tight-lift search.** Every `(n, ell, p) ∈ rustTightLiftLogV2` has all
`I_ext(n, ell, p)` survivors satisfying `isTightLiftMod (ell * p) u`. -/
public axiom rustTightLiftLogV2_sound {n ell p : ℕ}
    (h : (n, ell, p) ∈ rustTightLiftLogV2) :
    ∀ u : Fin n → ℕ, isExtImproper ell p u → isTightLiftMod (ell * p) u

/-- **TRUSTED v2 prime-power empty search.** Every `(n, ell, q, a) ∈ rustPrimePowEmptyLogV2`
has no product-nondivisible `(n, ell, q^a)`-extended-improper tuple. -/
public axiom rustPrimePowEmptyLogV2_sound {n ell q a : ℕ}
    (h : (n, ell, q, a) ∈ rustPrimePowEmptyLogV2) :
    ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q a w

/-! ## §3  Uniform Prime & Prime-Power Gate Helpers -/

/-- Prime gate from a `rustEmptyLogV2` entry, wired to `ExtAssembly`. -/
theorem dvd_speedProd_of_rustEmptyV2 {n ell p : ℕ}
    (hlog : (n, ell, p) ∈ rustEmptyLogV2)
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev hn hell hp hprev
    (rustEmptyLogV2_sound hlog) hinj hpos hce

/-- Prime-`K` prime gate from a `rustTightLogV2` entry, wired to `TightOrbitAssembly`. -/
theorem dvd_speedProd_of_rustTightV2 {K ell p : ℕ}
    [Fact K.Prime] [Fintype (ZMod K)ˣ]
    (hlog : (K - 1, ell, p) ∈ rustTightLogV2)
    (hK : 4 ≤ K) (hp : Nat.Prime p) (hKp : K < p)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell K)
    (hlin : linPatterns p K = true)
    (hprev : ∀ m < K - 1, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin (K - 1) → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage hK hp hKp hell hcopEll hlin hprev
    (rustTightLogV2_sound hlog) hinj hpos hce

/-- Composite- or prime-`K` prime gate from a `rustTightLiftLogV2` entry and a tight-lift
`HasLR` theorem at modulus `ell * p`, wired to `CompositeTightBridge`. -/
theorem dvd_speedProd_of_rustTightLiftV2 {n ell p : ℕ}
    (hlog : (n, ell, p) ∈ rustTightLiftLogV2)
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
  exact hnot' (hTL v' hprim (isTightLiftMod_of_mod (rustTightLiftLogV2_sound hlog _ hextImp)))

/-- Prime-power gate `q ^ a ∣ speedProd v` from a `rustPrimePowEmptyLogV2` entry,
wired to `PrimePowerGate`. -/
theorem dvd_speedProd_of_rustPrimePowEmptyV2 {n ell q a : ℕ}
    (hlog : (n, ell, q, a) ∈ rustPrimePowEmptyLogV2)
    (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    q ^ a ∣ speedProd v :=
  dvd_speedProd_of_no_extPrimePowImproper hn hell hq hprev
    (rustPrimePowEmptyLogV2_sound hlog) hinj hpos hce

/-- Composable `PrimePowerGateHigh` multiplier + log boost from a `rustPrimePowEmptyLogV2` entry. -/
theorem log_speedProd_add_rustPrimePowEmptyV2 {n ell q a e0 D : ℕ}
    (hlog : (n, ell, q, a) ∈ rustPrimePowEmptyLogV2)
    (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q) (hD : 0 < D)
    (he : e0 ≤ a) (hg : Nat.gcd (q ^ a) D = q ^ e0)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :
    q ^ (a - e0) * D ∣ speedProd v ∧
      Real.log (D : ℝ) + ((a - e0 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) :=
  log_speedProd_add_primePow_mul hn hell hq hD he hg hprev
    (rustPrimePowEmptyLogV2_sound hlog) hinj hpos hce hD_dvd

/-! ### Per-`k` Tight-Lift & Tight-Orbit Specializations (`k = 12..21` Drop-In) -/

private instance fact_prime_thirteen_v2 : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance fact_prime_seventeen_v2 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- `k = 12` (`n = 11`) prime gate from `rustTightLiftLogV2` when `505 ≤ ell * p`. -/
theorem dvd_speedProd_twelve_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (11, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 505 ≤ ell * p)
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 11 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift11_ge505 hQ hgcd htl)
    hinj hpos hce

/-- `k = 13` (`n = 12`) prime gate from `rustTightLiftLogV2` when `144 ≤ ell * p`. -/
theorem dvd_speedProd_thirteen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (12, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 144 ≤ ell * p)
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 12 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => ConcreteQCertsK17.hasLR_tightLift12_ge144 hQ hgcd htl)
    hinj hpos hce

/-- `k = 14` (`n = 13`) prime gate from `rustTightLiftLogV2` when `771 ≤ ell * p`. -/
theorem dvd_speedProd_fourteen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (13, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 771 ≤ ell * p)
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift13_ge771 hQ hgcd htl)
    hinj hpos hce

/-- `k = 15` (`n = 14`) prime gate from `rustTightLiftLogV2` when `901 ≤ ell * p`. -/
theorem dvd_speedProd_fifteen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (14, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 901 ≤ ell * p)
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift14_ge901 hQ hgcd htl)
    hinj hpos hce

/-- `k = 16` (`n = 15`) prime gate from `rustTightLiftLogV2` when `881 ≤ ell * p`. -/
theorem dvd_speedProd_sixteen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (15, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 881 ≤ ell * p)
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift15_ge881 hQ hgcd htl)
    hinj hpos hce

/-- `k = 17` (`n = 16`) prime gate from `rustTightLiftLogV2` when `256 ≤ ell * p`. -/
theorem dvd_speedProd_seventeen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (16, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 256 ≤ ell * p)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => ConcreteQCertsK17.hasLR_tightLift16_ge256 hQ hgcd htl)
    hinj hpos hce

/-- `k = 18` (`n = 17`) prime gate from `rustTightLiftLogV2` when `1621 ≤ ell * p`. -/
theorem dvd_speedProd_eighteen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (17, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 1621 ≤ ell * p)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift17_ge1621 hQ hgcd htl)
    hinj hpos hce

/-- `k = 20` (`n = 19`) prime gate from `rustTightLiftLogV2` when `1901 ≤ ell * p`. -/
theorem dvd_speedProd_twenty_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (19, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 1901 ≤ ell * p)
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 19 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift19_ge1901 hQ hgcd htl)
    hinj hpos hce

/-- `k = 21` (`n = 20`) prime gate from `rustTightLiftLogV2` when `7141 ≤ ell * p`. -/
theorem dvd_speedProd_twentyOne_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (20, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 7141 ≤ ell * p)
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 20 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift20_ge7141 hQ hgcd htl)
    hinj hpos hce

/-- `k = 13` (`n = 12`, prime) prime gate from `rustTightLogV2` when `145 ≤ p` and `Nat.Coprime ell 13`. -/
theorem dvd_speedProd_thirteen_of_rustTightV2 {ell p : ℕ}
    (hlog : (12, ell, p) ∈ rustTightLogV2)
    (hell : 0 < ell) (hcop : Nat.Coprime ell 13)
    (hp : Nat.Prime p) (hge : 145 ≤ p)
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 12 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightV2 (K := 13) hlog (by omega) hp (by omega) hell hcop
    (ConcreteQCertsK17.linPatterns_thirteen_ge145 hge) hprev hinj hpos hce

/-- `k = 17` (`n = 16`, prime) prime gate from `rustTightLogV2` when `257 ≤ p` and `Nat.Coprime ell 17`. -/
theorem dvd_speedProd_seventeen_of_rustTightV2 {ell p : ℕ}
    (hlog : (16, ell, p) ∈ rustTightLogV2)
    (hell : 0 < ell) (hcop : Nat.Coprime ell 17)
    (hp : Nat.Prime p) (hge : 257 ≤ p)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightV2 (K := 17) hlog (by omega) hp (by omega) hell hcop
    (ConcreteQCertsK17.linPatterns_seventeen_ge257 hge) hprev hinj hpos hce

/-- `k = 19` (`n = 18`, prime) prime gate from `rustTightLogV2` when `331 ≤ p` and `Nat.Coprime ell 19`. -/
theorem dvd_speedProd_nineteen_of_rustTightV2 {ell p : ℕ}
    (hlog : (18, ell, p) ∈ rustTightLogV2)
    (hell : 0 < ell) (hcop : Nat.Coprime ell 19)
    (hp : Nat.Prime p) (hge : 331 ≤ p)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightV2 (K := 19) hlog (by omega) hp (by omega) hell hcop
    (linPatterns_nineteen_of_prime_ge hp hge) hprev hinj hpos hce

/-! ## §4  Audited `W17QuarticPrimeCert` Certificates & Log-Membership Lemmas -/

/-! ### `k = 12` (`n = 11`, `ell = 0`, `TIGHT` + pp_gates k12_pp121 (11^2=121), k12_pp243 (3^5=243), k12_pp256 (2^8=256)) -/

/-- Audited `W17QuarticPrimeCert` for `k = 12`: `31/31` primes from `proof_bundles/k12`
(dropping unneeded top primes `[none]`, `D = 263450880`, `B_cert = 848 / 5`). -/
def bundleCert_W17_k12 : QuarticColoopBridge.W17QuarticPrimeCert where
  D := 263450880
  B_cert := (848 : ℚ) / 5
  primes := [47, 67, 71, 83, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241]
  m_c := 170
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 2370855736288079405787063674112572671439231067944728315984132629460538914560

theorem bundleCert_W17_k12_check : bundleCert_W17_k12.check = true := by
  decide +kernel

theorem bundleCert_W17_k12_B_le : StagedCellsW17Sound12.B_target_W17Sound_11 ≤ bundleCert_W17_k12.B_cert := by
  decide +kernel

theorem bundleCert_W17_k12_mem_mixed : ∀ p ∈ bundleCert_W17_k12.primes, (∃ ell ∈ ([12, 32] : List ℕ), (11, ell, p) ∈ rustEmptyLogV2) ∨ (∃ ell ∈ ([12, 32] : List ℕ), (11, ell, p) ∈ rustTightLiftLogV2 ∧ 505 ≤ ell * p) := by
  decide

theorem bundleCert_W17_k12_pp121_mem : (11, 12, 11, 2) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k12_pp243_mem : (11, 12, 3, 5) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k12_pp256_mem : (11, 4, 2, 8) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k12_D_lcm : Nat.lcm (11 ^ 2) (Nat.lcm (3 ^ 5) (Nat.lcm (2 ^ 8) (baseLcm 11))) = bundleCert_W17_k12.D := by
  rw [highBaseLcm_11]; decide

/-! ### `k = 13` (`n = 12`, `ell = 0`, `TIGHT` + pp_gates k13_pp169 (13^2=169), k13_pp243 (3^5=243), k13_pp256 (2^8=256)) -/

/-- Audited `W17QuarticPrimeCert` for `k = 13`: `36/36` primes from `proof_bundles/k13`
(dropping unneeded top primes `[none]`, `D = 4047563520`, `B_cert = 2077 / 10`). -/
def bundleCert_W17_k13 : QuarticColoopBridge.W17QuarticPrimeCert where
  D := 4047563520
  B_cert := (2077 : ℚ) / 10
  primes := [19, 23, 103, 113, 127, 137, 139, 149, 167, 179, 181, 191, 193, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 353]
  m_c := 208
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 265192839149698696067243858326531812706314768014468268683787355830303200298502927827426750720

theorem bundleCert_W17_k13_check : bundleCert_W17_k13.check = true := by
  decide +kernel

theorem bundleCert_W17_k13_B_le : StagedCellsW17Sound13.B_target_W17Sound_12 ≤ bundleCert_W17_k13.B_cert := by
  decide +kernel

theorem bundleCert_W17_k13_mem_mixed : ∀ p ∈ bundleCert_W17_k13.primes, (∃ ell ∈ ([16, 128] : List ℕ), (12, ell, p) ∈ rustEmptyLogV2) ∨ (∃ ell ∈ ([16, 128] : List ℕ), (12, ell, p) ∈ rustTightLiftLogV2 ∧ 144 ≤ ell * p) := by
  decide

theorem bundleCert_W17_k13_pp169_mem : (12, 4, 13, 2) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k13_pp243_mem : (12, 6, 3, 5) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k13_pp256_mem : (12, 4, 2, 8) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k13_D_lcm : Nat.lcm (13 ^ 2) (Nat.lcm (3 ^ 5) (Nat.lcm (2 ^ 8) (baseLcm 12))) = bundleCert_W17_k13.D := by
  rw [highBaseLcm_12]; decide

/-! ### `k = 14` (`n = 13`, `ell = 0`, `TIGHT` + pp_gates k14_pp256 (2^8=256)) -/

/-- Audited `W17QuarticPrimeCert` for `k = 14`: `44/44` primes from `proof_bundles/k14`
(dropping unneeded top primes `[none]`, `D = 11531520`, `B_cert = 12581 / 50`). -/
def bundleCert_W17_k14 : QuarticColoopBridge.W17QuarticPrimeCert where
  D := 11531520
  B_cert := (12581 : ℚ) / 50
  primes := [19, 23, 53, 139, 149, 151, 163, 167, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389]
  m_c := 252
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 92261169787676806054780017071700255445068655395726908028286053184148294613594585811990055299372846718139951360

theorem bundleCert_W17_k14_check : bundleCert_W17_k14.check = true := by
  decide +kernel

theorem bundleCert_W17_k14_B_le : StagedCellsW17Sound14.B_target_W17Sound_13 ≤ bundleCert_W17_k14.B_cert := by
  decide +kernel

theorem bundleCert_W17_k14_mem_mixed : ∀ p ∈ bundleCert_W17_k14.primes, (∃ ell ∈ ([112, 128] : List ℕ), (13, ell, p) ∈ rustEmptyLogV2) ∨ (∃ ell ∈ ([112, 128] : List ℕ), (13, ell, p) ∈ rustTightLiftLogV2 ∧ 771 ≤ ell * p) := by
  decide

theorem bundleCert_W17_k14_pp256_mem : (13, 4, 2, 8) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k14_D_lcm : Nat.lcm (2 ^ 8) (baseLcm 13) = bundleCert_W17_k14.D := by
  rw [highBaseLcm_13]; decide

/-! ### `k = 15` (`n = 14`, `ell = 0`, `TIGHT` + pp_gates k15_pp256 (2^8=256), k15_pp343 (7^3=343)) -/

/-- Audited `W17QuarticPrimeCert` for `k = 15`: `52/52` primes from `proof_bundles/k15`
(dropping unneeded top primes `[none]`, `D = 565044480`, `B_cert = 7542 / 25`). -/
def bundleCert_W17_k15 : QuarticColoopBridge.W17QuarticPrimeCert where
  D := 565044480
  B_cert := (7542 : ℚ) / 25
  primes := [23, 29, 43, 59, 89, 149, 157, 163, 167, 173, 179, 193, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 431, 433, 439, 443, 449, 463]
  m_c := 302
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 10377829023370805171959092734973710772536678956628573370592752314520464037393741735517269861922902833597384578293338418288212518360320

theorem bundleCert_W17_k15_check : bundleCert_W17_k15.check = true := by
  decide +kernel

theorem bundleCert_W17_k15_B_le : StagedCellsW17Sound15.B_target_W17Sound_14 ≤ bundleCert_W17_k15.B_cert := by
  decide +kernel

theorem bundleCert_W17_k15_mem_mixed : ∀ p ∈ bundleCert_W17_k15.primes, (∃ ell ∈ ([16, 30, 128] : List ℕ), (14, ell, p) ∈ rustEmptyLogV2) ∨ (∃ ell ∈ ([16, 30, 128] : List ℕ), (14, ell, p) ∈ rustTightLiftLogV2 ∧ 901 ≤ ell * p) := by
  decide

theorem bundleCert_W17_k15_pp256_mem : (14, 4, 2, 8) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k15_pp343_mem : (14, 15, 7, 3) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k15_D_lcm : Nat.lcm (2 ^ 8) (Nat.lcm (7 ^ 3) (baseLcm 14)) = bundleCert_W17_k15.D := by
  rw [highBaseLcm_14]; decide

/-! ### `k = 16` (`n = 15`, `ell = 0`, `TIGHT` + pp_gates k16_pp256 (2^8=256)) -/

/-- Audited `W17QuarticPrimeCert` for `k = 16`: `61/61` primes from `proof_bundles/k16`
(dropping unneeded top primes `[none]`, `D = 11531520`, `B_cert = 3568299 / 10000`). -/
def bundleCert_W17_k16 : QuarticColoopBridge.W17QuarticPrimeCert where
  D := 11531520
  B_cert := (3568299 : ℚ) / 10000
  primes := [23, 29, 31, 157, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 503, 509]
  m_c := 357
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 2154725768493279696072212453696621462760456424921720596313566154484688251521086835918307185740467082867129344093751254022309673137181130644978922751786251520

theorem bundleCert_W17_k16_check : bundleCert_W17_k16.check = true := by
  decide +kernel

theorem bundleCert_W17_k16_B_le : StagedCellsW17Sound16.B_target_15 ≤ bundleCert_W17_k16.B_cert := by
  decide +kernel

theorem bundleCert_W17_k16_mem_mixed : ∀ p ∈ bundleCert_W17_k16.primes, (∃ ell ∈ ([16, 128] : List ℕ), (15, ell, p) ∈ rustEmptyLogV2) ∨ (∃ ell ∈ ([16, 128] : List ℕ), (15, ell, p) ∈ rustTightLiftLogV2 ∧ 881 ≤ ell * p) := by
  decide

theorem bundleCert_W17_k16_pp256_mem : (15, 4, 2, 8) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k16_D_lcm : Nat.lcm (2 ^ 8) (baseLcm 15) = bundleCert_W17_k16.D := by
  rw [highBaseLcm_15]; decide

/-! ### `k = 17` (`n = 16`, `ell = 16`, `TIGHT` + pp_gates k17_289 (17^2=289)) -/

/-- Audited `W17QuarticPrimeCert` for `k = 17`: `68/71` primes from `proof_bundles/k17`
(dropping unneeded top primes `[643, 659, 661]`, `D = 208288080`, `B_cert = 2105109 / 5000`). -/
def bundleCert_W17_k17 : QuarticColoopBridge.W17QuarticPrimeCert where
  D := 208288080
  B_cert := (2105109 : ℚ) / 5000
  primes := [31, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 619, 641]
  m_c := 422
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 3785657460669692427134510268043867438982377070783787638537309176111882369028571891776244520081471314532047857589655148686403311393661849757826297120270787025521248793851831636141428240

theorem bundleCert_W17_k17_check : bundleCert_W17_k17.check = true := by
  decide +kernel

theorem bundleCert_W17_k17_B_le : StagedCellsW17Sound17.B_target_16 ≤ bundleCert_W17_k17.B_cert := by
  decide +kernel

theorem bundleCert_W17_k17_mem_tightLiftLog : ∀ p ∈ bundleCert_W17_k17.primes, (16, 16, p) ∈ rustTightLiftLogV2 := by
  decide

theorem bundleCert_W17_k17_Q0_ok : ∀ p ∈ bundleCert_W17_k17.primes, 256 ≤ 16 * p := by
  decide

theorem bundleCert_W17_k17_mem_tightLog : ∀ p ∈ bundleCert_W17_k17.primes, (16, 16, p) ∈ rustTightLogV2 := by
  decide

theorem bundleCert_W17_k17_coprime_ell : Nat.Coprime 16 17 := by
  decide

theorem bundleCert_W17_k17_pp289_mem : (16, 4, 17, 2) ∈ rustPrimePowEmptyLogV2 := by
  decide

theorem bundleCert_W17_k17_D_lcm : Nat.lcm (17 ^ 2) (baseLcm 16) = bundleCert_W17_k17.D := by
  rw [highBaseLcm_16]; decide

end LonelyRunner
