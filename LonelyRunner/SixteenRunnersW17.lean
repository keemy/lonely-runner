module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.StagedCellsW17Sound16
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `k = 16` (`n = 15`) Runners Theorem (`SixteenRunnersW17`)

Top-level pure-kernel + audited `RustTrustV2` theorem for `k = 16` (`n = 15`, Track `G`),
with **ZERO `hcell`** and **ZERO `hcone`**:

* **Analytic / Geometry Certificate (`StagedCellsW17Sound16`):**
  100%-sound `QuarticIgnitionBridge` certificate (4-round global descending-`B` ladder,
  `r_hi = 10` odd-Hadamard overflow, per-cell hybrid `.hkz3`/`.vor2D`, 30-tangent support-capped
  `R++` `.tang` always checking `s = 0`, `L5b` Coloop-Complement, `L5a` `W`-Complement,
  Stage-0 `(20/27) * flagFdelta`, Tier-B `r = 4` dropped, `rhoT3w + PddLadder`,
  `SpecConeSound.scCapConeV3_15Full_sound` ∧ `GenumCapsDeg2Low.genumCaps15_deg2`),
  strictly `[propext, Classical.choice, Quot.sound]`.
* **Audited Prime Certificate (`bundleCert_W17Sound_k16`):**
  `59/62` audited `EMPTY` primes `[191..547]` from `proof_bundles/k16` (`D = baseLcm 15 = 720720`,
  `ell = 16`, dropping unneeded top primes `[557, 569, 571]`), certified in pure kernel
  (`decide +kernel`) to `B_cert = 358 < ln(D · ∏ Q) ≈ 358.1367`, giving `B_target_15 ≤ 358` (`NO GAP`).
* **Trust Boundary:**
  - `lonelyRunnerPosInt_15_W17_of_prev` and `lonelyRunnerConjecture_16_W17_of_prev` take ONLY
    `hprev : ∀ m < 15, LonelyRunnerPosInt m (1 / (m + 1))` and
    `hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2`.
  - `#print axioms` is strictly `[propext, Classical.choice, Quot.sound, LonelyRunner.rustEmptyLogV2_sound]`.
-/

namespace LonelyRunner

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.FlagDispatch
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.StagedCellsW17Sound16

/-! ## §1  Audited `W17QuarticPrimeCert` for `k = 16` (`59/62` Primes, `D = 720720`) -/

/-- Audited `W17QuarticPrimeCert` for `k = 16` (`n = 15`): `59/62` primes `[191..547]` from
`proof_bundles/k16` (dropping unneeded top primes `[557, 569, 571]`), `D = 720720`,
`B_cert = 358 < 358.1367 = ln(D · ∏ Q)`. -/
def bundleCert_W17Sound_k16 : W17QuarticPrimeCert where
  D := 720720
  B_cert := 358
  primes := [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]
  m_c := 358
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 344169610821043308854950092160840259135150907631489100852171508164176440204030566379148083222451844859209432689874466945650373040214273984405280884869286640

theorem bundleCert_W17Sound_k16_check : bundleCert_W17Sound_k16.check = true := by
  decide +kernel

theorem bundleCert_W17Sound_k16_B_le : B_target_15 ≤ bundleCert_W17Sound_k16.B_cert := by
  decide +kernel

theorem bundleCert_W17Sound_k16_prod : bundleCert_W17Sound_k16.primes.prod = NQ_15 := by
  decide +kernel

theorem bundleCert_W17Sound_k16_D_eq : bundleCert_W17Sound_k16.D = D_15 := rfl

theorem bundleCert_W17Sound_k16_mem_log :
    ∀ p ∈ bundleCert_W17Sound_k16.primes, (15, 16, p) ∈ rustEmptyLogV2 :=
  bundleCert_W17_k16_mem_log

/-! ## §2  Standardized Top-Level `k = 16` Runner Theorems (ZERO `hcell`, ZERO `hcone`) -/

/-- **Standardized `k = 16` (`n = 15`) Positive-Integer Lonely Runner Theorem:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps15_deg2`,
and `RustTrustV2.rustEmptyLogV2_sound`. -/
theorem lonelyRunnerPosInt_15_W17_of_prev
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound bundleCert_W17Sound_k16.D bundleCert_W17Sound_k16.B_cert
    bundleCert_W17Sound_k16.primes bundleCert_W17Sound_k16.m_c bundleCert_W17Sound_k16.k_c
    bundleCert_W17Sound_k16.c_c bundleCert_W17Sound_k16.d_c bundleCert_W17Sound_k16.modulus
    bundleCert_W17Sound_k16_check
  refine lonelyRunnerPosInt_W17Sound_15 hprev hgen bundleCert_W17Sound_k16
    bundleCert_W17Sound_k16_check facs_15_ok bundleCert_W17Sound_k16_prod
    bundleCert_W17Sound_k16_B_le ?_ ?_
  · intro v hv _
    change (720720 : ℕ) ∣ speedProd v
    rw [← highBaseLcm_15]
    exact baseLcm_dvd_speedProd_of_not_hasLR hv.2
  · intro v hv _ q hq
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hq_mem : q ∈ bundleCert_W17Sound_k16.primes := List.mem_toFinset.mp hq
    have hq_pos : 0 < q := (hpc.2.1 q hq).1.pos
    exact dvd_speedProd_of_rustEmptyV2 (bundleCert_W17Sound_k16_mem_log q hq_mem)
      (by omega) (by omega) hq_pos hprev hinj hv.1 hv.2

/-- **Standardized `k = 16` Full Real-Speed Lonely Runner Conjecture:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps15_deg2`,
and `RustTrustV2.rustEmptyLogV2_sound`. -/
theorem lonelyRunnerConjecture_16_W17_of_prev
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    LonelyRunnerConjecture 16 :=
  lonelyRunnerConjecture_of_posInt 15 fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m hlt
    · exact lonelyRunnerPosInt_15_W17_of_prev hprev hgen

end LonelyRunner
