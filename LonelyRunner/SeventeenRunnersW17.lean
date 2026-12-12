module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.StagedCellsW17Sound17
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `k = 17` (`n = 16`) Runners Theorem (`SeventeenRunnersW17`)

Top-level pure-kernel + audited `RustTrustV2` theorem for `k = 17` (`n = 16`, Track `G`),
with **ZERO `hcell`** and **ZERO `hcone`**:

* **Analytic / Geometry Certificate (`StagedCellsW17Sound17`):**
  100%-sound `QuarticIgnitionBridge` certificate (4-round global descending-`B` ladder,
  `r_hi = 11` odd-Hadamard overflow, per-cell hybrid `.hkz3`/`.vor2D`, 30-tangent support-capped
  `R++` `.tang` always checking `s = 0`, `L5b` Coloop-Complement, `L5a` `W`-Complement,
  Stage-0 `(20/27) * flagFdelta`, Tier-B `r = 4` dropped, `rhoT3w + PddLadder`,
  `SpecConeSound.scCapConeV3_16Full_sound` ∧ `GenumCapsDeg2Low.genumCaps16_deg2`),
  strictly `[propext, Classical.choice, Quot.sound]`.
* **Audited Prime + Prime-Power Certificate (`bundleCert_W17Sound_k17`):**
  `68/71` audited `TIGHT` primes `[31, 211..641]` from `proof_bundles/k17` (`ell = 16`,
  dropping unneeded top primes `[643, 659, 661]`, wired via `rustTightLiftLogV2` +
  `ConcreteQCertsK17.hasLR_tightLift16_ge256`) plus prime-power gate `k17_pp_289`
  (`(16, 4, 17, 2) ∈ rustPrimePowEmptyLogV2`, boosting `baseLcm 16 = 12252240` to
  `D = Nat.lcm (17 ^ 2) (baseLcm 16) = 208288080`), certified in pure kernel (`decide +kernel`)
  to `B_cert = 422 < ln(D · ∏ Q) ≈ 422.7043`, giving `B_target_16 ≤ 422` (`NO GAP`).
* **Trust Boundary:**
  - `lonelyRunnerPosInt_16_W17_of_prev` and `lonelyRunnerConjecture_17_W17_of_prev` take ONLY
    `hprev : ∀ m < 16, LonelyRunnerPosInt m (1 / (m + 1))` and
    `hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2`.
  - `#print axioms` is strictly
    `[propext, Classical.choice, Quot.sound, LonelyRunner.rustTightLiftLogV2_sound, LonelyRunner.rustPrimePowEmptyLogV2_sound]`.
-/

namespace LonelyRunner

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.FlagDispatch
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.StagedCellsW17Sound17

/-! ## §1  Audited `W17QuarticPrimeCert` for `k = 17` (`68/71` Primes, `D = 208288080`) -/

/-- Audited `W17QuarticPrimeCert` for `k = 17` (`n = 16`): `68/71` primes `[31, 211..641]` from
`proof_bundles/k17` (dropping unneeded top primes `[643, 659, 661]`), `D = 208288080`,
`B_cert = 422 < 422.7043 = ln(D · ∏ Q)`. -/
def bundleCert_W17Sound_k17 : W17QuarticPrimeCert where
  D := 208288080
  B_cert := 422
  primes := [31, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 619, 641]
  m_c := 422
  k_c := 1
  c_c := 0
  d_c := 1
  modulus := 3785657460669692427134510268043867438982377070783787638537309176111882369028571891776244520081471314532047857589655148686403311393661849757826297120270787025521248793851831636141428240

theorem bundleCert_W17Sound_k17_check : bundleCert_W17Sound_k17.check = true := by
  decide +kernel

theorem bundleCert_W17Sound_k17_B_le : B_target_16 ≤ bundleCert_W17Sound_k17.B_cert := by
  decide +kernel

theorem bundleCert_W17Sound_k17_prod : bundleCert_W17Sound_k17.primes.prod = NQ_16 := by
  decide +kernel

theorem bundleCert_W17Sound_k17_D_eq : bundleCert_W17Sound_k17.D = D_16 := rfl

theorem bundleCert_W17Sound_k17_mem_tightLiftLog :
    ∀ p ∈ bundleCert_W17Sound_k17.primes, (16, 16, p) ∈ rustTightLiftLogV2 :=
  bundleCert_W17_k17_mem_tightLiftLog

theorem bundleCert_W17Sound_k17_Q0_ok :
    ∀ p ∈ bundleCert_W17Sound_k17.primes, 256 ≤ 16 * p :=
  bundleCert_W17_k17_Q0_ok

theorem bundleCert_W17Sound_k17_pp289_mem :
    (16, 4, 17, 2) ∈ rustPrimePowEmptyLogV2 :=
  bundleCert_W17_k17_pp289_mem

theorem bundleCert_W17Sound_k17_D_lcm :
    Nat.lcm (17 ^ 2) (baseLcm 16) = bundleCert_W17Sound_k17.D :=
  bundleCert_W17_k17_D_lcm

/-! ## §2  Standardized Top-Level `k = 17` Runner Theorems (ZERO `hcell`, ZERO `hcone`) -/

/-- **Standardized `k = 17` (`n = 16`) Positive-Integer Lonely Runner Theorem:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps16_deg2`,
`RustTrustV2.rustTightLiftLogV2_sound`, and `RustTrustV2.rustPrimePowEmptyLogV2_sound`. -/
theorem lonelyRunnerPosInt_16_W17_of_prev
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound bundleCert_W17Sound_k17.D bundleCert_W17Sound_k17.B_cert
    bundleCert_W17Sound_k17.primes bundleCert_W17Sound_k17.m_c bundleCert_W17Sound_k17.k_c
    bundleCert_W17Sound_k17.c_c bundleCert_W17Sound_k17.d_c bundleCert_W17Sound_k17.modulus
    bundleCert_W17Sound_k17_check
  refine lonelyRunnerPosInt_W17Sound_16 hprev hgen bundleCert_W17Sound_k17
    bundleCert_W17Sound_k17_check facs_16_ok bundleCert_W17Sound_k17_prod
    bundleCert_W17Sound_k17_B_le ?_ ?_
  · intro v hv _
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hbase : baseLcm 16 ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hv.2
    have h289 : 17 ^ 2 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17Sound_k17_pp289_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    rw [← bundleCert_W17Sound_k17_D_lcm]
    exact Nat.lcm_dvd h289 hbase
  · intro v hv _ q hq
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hq_mem : q ∈ bundleCert_W17Sound_k17.primes := List.mem_toFinset.mp hq
    have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
    exact dvd_speedProd_seventeen_of_rustTightLiftV2
      (bundleCert_W17Sound_k17_mem_tightLiftLog q hq_mem)
      (by omega) hq_prime (bundleCert_W17Sound_k17_Q0_ok q hq_mem)
      hprev hinj hv.1 hv.2

/-- **Standardized `k = 17` Full Real-Speed Lonely Runner Conjecture:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps16_deg2`,
`RustTrustV2.rustTightLiftLogV2_sound`, and `RustTrustV2.rustPrimePowEmptyLogV2_sound`. -/
theorem lonelyRunnerConjecture_17_W17_of_prev
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    LonelyRunnerConjecture 17 :=
  lonelyRunnerConjecture_of_posInt 16 fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m hlt
    · exact lonelyRunnerPosInt_16_W17_of_prev hprev hgen

end LonelyRunner
