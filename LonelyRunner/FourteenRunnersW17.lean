module

public import LonelyRunner.ThirteenRunnersW17
public import LonelyRunner.Sieve.StagedCellsW17Sound14
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `W17Quartic` Proof for `k = 14` (`n = 13`, Gap `1/14`)

Zero `hcell`, zero `hcone`: wires
- `StagedCellsW17Sound14.lonelyRunnerPosInt_W17Sound_13` (pure-kernel `HKZ-3`, sound coloop-bounded
  `R++` with `s = 0` always checked, `r_hi = 9`, `B_target = 251.62 ≤ 251.65`, Track `G` via
  `SpecConeSound.scCapCone13Full_sound` + `GenumCapsDeg2Low.genumCaps13_deg2`),
- `RustTrustV2.bundleCert_W17_k14` (`44` audited mixed `TIGHT`/`EMPTY` primes `[19..389]` +
  `pp_gate 256` from `proof_bundles/k14`, `D = 11531520`, `B_cert = 251.62`), and
- `ThirteenRunnersW17` (`k ≤ 13`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_thirteen_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2) :
    ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_twelve_W17 m hlt
  · exact lonelyRunnerPosInt_12_W17 hgen12

theorem bundleCert_W17_k14_B_pdd_le :
    StagedCellsW17Sound14.B_pdd_W17Sound_13 ≤ bundleCert_W17_k14.B_cert := by
  decide +kernel

/-- **Modular `k = 14` (`n = 13`) integer theorem parameterized only on `hprev` and `hgen13`:**
ZERO `hcell`, ZERO `hcone`. -/
theorem lonelyRunnerPosInt_13_W17_of_prev
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) := by
  have hpc := LinearMetricW.checkPrimeCert_sound
    bundleCert_W17_k14.D bundleCert_W17_k14.B_cert bundleCert_W17_k14.primes
    bundleCert_W17_k14.m_c bundleCert_W17_k14.k_c bundleCert_W17_k14.c_c
    bundleCert_W17_k14.d_c bundleCert_W17_k14.modulus bundleCert_W17_k14_check
  refine StagedCellsW17Sound14.lonelyRunnerPosInt_W17Sound_13 hprev hgen13
    bundleCert_W17_k14 bundleCert_W17_k14_check rfl bundleCert_W17_k14_B_pdd_le ?_ ?_
  · intro v hv _
    have hinj := injective_of_counterexample_of_prev_W17 hprev hv
    have hbase : baseLcm 13 ∣ speedProd v :=
      WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv
    have h256 : 2 ^ 8 ∣ speedProd v :=
      dvd_speedProd_of_rustPrimePowEmptyV2 bundleCert_W17_k14_pp256_mem
        (by omega) (by omega) (by omega) hprev hinj hv.1 hv.2
    rw [← bundleCert_W17_k14_D_lcm]
    exact Nat.lcm_dvd h256 hbase
  · intro v hv _ q hq
    have hmem : q ∈ bundleCert_W17_k14.primes := List.mem_toFinset.mp hq
    have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
    rcases bundleCert_W17_k14_mem_mixed q hmem with ⟨ell, hell_mem, hlog⟩ | ⟨ell, hell_mem, hlog, hQ0⟩
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_of_rustEmptyV2 hlog (by omega) hell hq_prime.pos hprev
        (injective_of_counterexample_of_prev_W17 hprev hv) hv.1 hv.2
    · have hell : 0 < ell := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hell_mem; omega
      exact dvd_speedProd_fourteen_of_rustTightLiftV2 hlog hell hq_prime hQ0 hprev
        (injective_of_counterexample_of_prev_W17 hprev hv) hv.1 hv.2

/-- **Modular `k = 14` Lonely Runner Conjecture parameterized only on `hprev` and `hgen13`.** -/
theorem lonelyRunnerConjecture_14_W17_of_prev
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2) :
    LonelyRunnerConjecture 14 := by
  apply lonelyRunnerConjecture_of_posInt 13
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact lonelyRunnerPosInt_13_W17_of_prev hprev hgen13

/-- **Chained `k = 14` (`n = 13`) integer theorem wired through `ThirteenRunnersW17` to `ElevenRunners`.** -/
theorem lonelyRunnerPosInt_13_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
  lonelyRunnerPosInt_13_W17_of_prev (posInt_lt_thirteen_W17 hgen12) hgen13

/-- **Chained `k = 14` Lonely Runner Conjecture wired through `ThirteenRunnersW17` to `ElevenRunners`.** -/
theorem lonelyRunnerConjecture_14_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2) :
    LonelyRunnerConjecture 14 :=
  lonelyRunnerConjecture_14_W17_of_prev (posInt_lt_thirteen_W17 hgen12) hgen13

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 14`.** -/
theorem lonelyRunnerConjecture_le_14_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    {k : ℕ} (hk : k ≤ 14) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_13_W17 hgen12 (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_14_W17 hgen12 hgen13

end LonelyRunner
