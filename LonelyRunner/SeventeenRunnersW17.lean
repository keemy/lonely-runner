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
* **Audited Prime + Prime-Power Certificate (`RustTrustV2.bundleCert_W17_k17`):**
  `69/70` audited mixed `TIGHT`/`EMPTY` primes `[29..601]` from `proof_bundles/k17`
  (`tree-pure` + `lr_hybrid` + `lr-solver`, dropping unneeded top prime `[607]`) plus
  prime-power gates `289 = 17^2` and `512 = 2^9` (`(16, 4, 17, 2), (16, 4, 2, 9) ∈ rustPrimePowEmptyLogV2`,
  boosting `baseLcm 16 = 12252240` to `D = Nat.lcm (17 ^ 2) (Nat.lcm (2 ^ 9) (baseLcm 16)) = 6665218560`),
  certified in pure kernel (`decide +kernel`) to `B_cert = 422 < ln(D · ∏ Q)`, giving
  `B_target_16 ≤ 422` (`NO GAP`).
* **Trust Boundary:**
  - `lonelyRunnerPosInt_16_W17_of_prev` and `lonelyRunnerConjecture_17_W17_of_prev` take ONLY
    `hprev : ∀ m < 16, LonelyRunnerPosInt m (1 / (m + 1))` and
    `hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2`.
  - `#print axioms` is strictly
    `[propext, Classical.choice, Quot.sound, LonelyRunner.rustEmptyLogV2_sound, LonelyRunner.rustTightLiftLogV2_sound, LonelyRunner.rustPrimePowEmptyLogV2_sound]`.
-/

namespace LonelyRunner

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.FlagDispatch
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.StagedCellsW17Sound17

/-! ## §1  Exact `N_Q` Match for `RustTrustV2.bundleCert_W17_k17` -/

theorem bundleCert_W17_k17_prod : bundleCert_W17_k17.primes.prod = NQ_16 := by
  decide +kernel

/-! ## §2  Standardized Top-Level `k = 17` Runner Theorems (ZERO `hcell`, ZERO `hcone`) -/

/-- **Standardized `k = 17` (`n = 16`) Positive-Integer Lonely Runner Theorem:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps16_deg2`,
`RustTrustV2.rustEmptyLogV2_sound`, `RustTrustV2.rustTightLiftLogV2_sound`, and
`RustTrustV2.rustPrimePowEmptyLogV2_sound`. -/
theorem lonelyRunnerPosInt_16_W17_of_prev
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound bundleCert_W17_k17.D bundleCert_W17_k17.B_cert
    bundleCert_W17_k17.primes bundleCert_W17_k17.m_c bundleCert_W17_k17.k_c
    bundleCert_W17_k17.c_c bundleCert_W17_k17.d_c bundleCert_W17_k17.modulus
    bundleCert_W17_k17_check
  refine lonelyRunnerPosInt_W17Sound_16 hprev hgen bundleCert_W17_k17
    bundleCert_W17_k17_check facs_16_ok bundleCert_W17_k17_prod
    bundleCert_W17_k17_B_le ?_ ?_
  · intro v hv _
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hbase : baseLcm 16 ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hv.2
    have h289 : 17 ^ 2 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k17_pp289_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    have h512 : 2 ^ 9 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k17_pp512_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    rw [← bundleCert_W17_k17_D_lcm]
    exact Nat.lcm_dvd h289 (Nat.lcm_dvd h512 hbase)
  · intro v hv _ q hq
    have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
    have hq_mem : q ∈ bundleCert_W17_k17.primes := List.mem_toFinset.mp hq
    have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
    rcases bundleCert_W17_k17_mem_mixed q hq_mem with ⟨ell, hell_mem, hlog⟩ | ⟨ell, hell_mem, hlog, hQ0⟩
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_of_rustEmptyV2 hlog (by omega) hell hq_prime.pos hprev hinj hv.1 hv.2
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_seventeen_of_rustTightLiftV2 hlog hell hq_prime hQ0 hprev hinj hv.1 hv.2

/-- **Standardized `k = 17` Full Real-Speed Lonely Runner Conjecture:**
ZERO `hcell`, ZERO `hcone`; depends only on `hprev`, `GenumCapsDeg2Low.genumCaps16_deg2`,
`RustTrustV2.rustEmptyLogV2_sound`, `RustTrustV2.rustTightLiftLogV2_sound`, and
`RustTrustV2.rustPrimePowEmptyLogV2_sound`. -/
theorem lonelyRunnerConjecture_17_W17_of_prev
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    LonelyRunnerConjecture 17 :=
  lonelyRunnerConjecture_of_posInt 16 fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m hlt
    · exact lonelyRunnerPosInt_16_W17_of_prev hprev hgen

end LonelyRunner
