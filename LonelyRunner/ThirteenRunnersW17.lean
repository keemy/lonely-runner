module

public import LonelyRunner.TwelveRunnersW17
public import LonelyRunner.Sieve.StagedCellsW17Sound13
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `W17Quartic` Proof for `k = 13` (`n = 12`, Gap `1/13`)

Zero `hcell`, zero `hcone`: wires
- `StagedCellsW17Sound13.lonelyRunnerPosInt_W17Sound_12` (pure-kernel `HKZ-3`, sound coloop-bounded
  `R++` with `s = 0` always checked, `r_hi = 9`, `B_target = 205.42 ≤ 205.45`, Track `G` via
  `SpecConeSound.scCapCone12Full_sound` + `GenumCapsDeg2Low.genumCaps12_deg2`),
- `RustTrustV2.bundleCert_W17_k13` (`36` audited mixed `TIGHT` primes `[19..353]` +
  `pp_gates [169, 243, 256]` from `proof_bundles/k13`, `D = 4047563520`, `B_cert = 207.70`), and
- `TwelveRunnersW17` (`k ≤ 12`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_twelve_W17 : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_eleven_W17 m hlt
  · exact lonelyRunnerPosInt_11_W17

theorem bundleCert_W17_k13_B_pdd_le :
    StagedCellsW17Sound13.B_pdd_W17Sound_12 ≤ bundleCert_W17_k13.B_cert := by
  decide +kernel

/-- **Modular `k = 13` (`n = 12`) integer theorem parameterized only on `hprev` and `hgen12`:**
ZERO `hcell`, ZERO `hcone`. -/
theorem lonelyRunnerPosInt_12_W17_of_prev
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound
    bundleCert_W17_k13.D bundleCert_W17_k13.B_cert bundleCert_W17_k13.primes
    bundleCert_W17_k13.m_c bundleCert_W17_k13.k_c bundleCert_W17_k13.c_c
    bundleCert_W17_k13.d_c bundleCert_W17_k13.modulus bundleCert_W17_k13_check
  refine StagedCellsW17Sound13.lonelyRunnerPosInt_W17Sound_12 hprev hgen12
    bundleCert_W17_k13 bundleCert_W17_k13_check rfl bundleCert_W17_k13_B_pdd_le ?_ ?_
  · intro v hv _
    have hinj := injective_of_counterexample_of_prev_W17 hprev hv
    have hbase : baseLcm 12 ∣ speedProd v :=
      WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv
    have h169 : 13 ^ 2 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k13_pp169_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    have h243 : 3 ^ 5 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k13_pp243_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    have h256 : 2 ^ 8 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k13_pp256_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    rw [← bundleCert_W17_k13_D_lcm]
    exact Nat.lcm_dvd h169 (Nat.lcm_dvd h243 (Nat.lcm_dvd h256 hbase))
  · intro v hv _ q hq
    have hmem : q ∈ bundleCert_W17_k13.primes := List.mem_toFinset.mp hq
    have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
    rcases bundleCert_W17_k13_mem_mixed q hmem with ⟨ell, hell_mem, hlog⟩ | ⟨ell, hell_mem, hlog, hQ0⟩
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_of_rustEmptyV2 hlog (by omega) hell hq_prime.pos hprev
        (injective_of_counterexample_of_prev_W17 hprev hv) hv.1 hv.2
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_thirteen_of_rustTightLiftV2 hlog hell hq_prime hQ0 hprev
        (injective_of_counterexample_of_prev_W17 hprev hv) hv.1 hv.2

/-- **Modular `k = 13` Lonely Runner Conjecture parameterized only on `hprev` and `hgen12`.** -/
theorem lonelyRunnerConjecture_13_W17_of_prev
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2) :
    LonelyRunnerConjecture 13 := by
  apply lonelyRunnerConjecture_of_posInt 12
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact lonelyRunnerPosInt_12_W17_of_prev hprev hgen12

/-- **Chained `k = 13` (`n = 12`) integer theorem wired through `TwelveRunnersW17` to `ElevenRunners`.** -/
theorem lonelyRunnerPosInt_12_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  lonelyRunnerPosInt_12_W17_of_prev posInt_lt_twelve_W17 hgen12

/-- **Chained `k = 13` Lonely Runner Conjecture wired through `TwelveRunnersW17` to `ElevenRunners`.** -/
theorem lonelyRunnerConjecture_13_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2) :
    LonelyRunnerConjecture 13 :=
  lonelyRunnerConjecture_13_W17_of_prev posInt_lt_twelve_W17 hgen12

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 13`.** -/
theorem lonelyRunnerConjecture_le_13_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    {k : ℕ} (hk : k ≤ 13) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_12_W17 (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_13_W17 hgen12

end LonelyRunner
