module

public import LonelyRunner.ElevenRunners
public import LonelyRunner.Sieve.StagedCellsW17Sound12
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `W17Quartic` Proof for `k = 12` (`n = 11`, Gap `1/12`)

Zero `hcell`, zero `hcone`, zero `HasRelationCellCaps`: wires
- `StagedCellsW17Sound12.lonelyRunnerPosInt_W17Sound_11` (pure-kernel `HKZ-3`, sound coloop-bounded
  `R++` with `s = 0` always checked, `r_hi = 8`, `B_target = 166.28 ≤ 166.30`, Track `P` via
  pure-kernel `SpecConeSound.hadamardCap11_sound` + `RelationCapsSpecCone`),
- `RustTrustV2.bundleCert_W17_k12` (`33` audited `EMPTY` primes at `ell = 12`, `D = 27720`,
  `B_cert = 168.9807`), and
- `ElevenRunners` (`k ≤ 11`).
-/

namespace LonelyRunner

open scoped BigOperators

/-- Any counterexample `v : Fin n → ℕ` under `hprev` (`∀ m < n, LonelyRunnerPosInt m`) has
pairwise distinct speeds. -/
theorem injective_of_counterexample_of_prev_W17 {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : WeightedRounding.IsCounterexample v) :
    Function.Injective v := by
  classical
  by_contra hnot
  rcases Function.not_injective_iff.mp hnot with ⟨i, j, hij_eq, hij_ne⟩
  let s : Finset ℕ := Finset.univ.image v
  have hs_eq : s = (Finset.univ.erase j).image v := by
    ext a
    simp only [s, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, _, rfl⟩
      by_cases hxj : x = j
      · exact ⟨i, ⟨hij_ne, Finset.mem_univ i⟩, hxj ▸ hij_eq⟩
      · exact ⟨x, ⟨hxj, Finset.mem_univ x⟩, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, Finset.mem_univ x, rfl⟩
  have hs_lt : s.card < n := by
    rw [hs_eq]
    calc ((Finset.univ.erase j).image v).card
        ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin n)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      _ = n := Finset.card_fin n
  have hs_pos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact hv.1 x
  rcases (TorusRpp.lrc_of_lonelyRunnerPosInt (hprev s.card hs_lt)) s rfl hs_pos with ⟨t, ht⟩
  apply hv.2
  refine WeightedRounding.hasLR_of_exists_dist1 ⟨t, fun x => ?_⟩
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((s.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hs_lt.le 1)
  exact h1.trans (ht (v x) (Finset.mem_image_of_mem v (Finset.mem_univ x)))

/-- All `m < 11` moving-runner integer theorems from `ElevenRunners` (zero legacy `RustTrust`). -/
theorem posInt_lt_eleven_W17 : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_ten m hlt
  · exact lonelyRunnerPosInt_ten

theorem bundleCert_W17_k12_B_pdd_le :
    StagedCellsW17Sound12.B_pdd_W17Sound_11 ≤ bundleCert_W17_k12.B_cert := by
  decide +kernel

/-- **Modular `k = 12` (`n = 11`) integer theorem parameterized only on `hprev`:**
ZERO `hcell`, ZERO `hcone`, ZERO `HasRelationCellCaps`. -/
theorem lonelyRunnerPosInt_11_W17_of_prev
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) := by
  refine StagedCellsW17Sound12.lonelyRunnerPosInt_W17Sound_11 hprev
    bundleCert_W17_k12 bundleCert_W17_k12_check rfl bundleCert_W17_k12_B_pdd_le ?_ ?_
  · intro v hv _
    rw [show bundleCert_W17_k12.D = baseLcm 11 from highBaseLcm_11.symm]
    exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv
  · intro v hv _ q hq
    have hmem : q ∈ bundleCert_W17_k12.primes := List.mem_toFinset.mp hq
    have hqpos : 0 < q := by
      have hall : ∀ p ∈ bundleCert_W17_k12.primes, 0 < p := by decide
      exact hall q hmem
    exact dvd_speedProd_of_rustEmptyV2 (bundleCert_W17_k12_mem_log q hmem)
      (by omega) (by omega) hqpos hprev
      (injective_of_counterexample_of_prev_W17 hprev hv) hv.1 hv.2

/-- **Modular `k = 12` Lonely Runner Conjecture parameterized only on `hprev`.** -/
theorem lonelyRunnerConjecture_12_W17_of_prev
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) :
    LonelyRunnerConjecture 12 := by
  apply lonelyRunnerConjecture_of_posInt 11
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact lonelyRunnerPosInt_11_W17_of_prev hprev

/-- **Chained `k = 12` (`n = 11`) integer theorem (ZERO `HasRelationCellCaps`, wired to `ElevenRunners`).** -/
theorem lonelyRunnerPosInt_11_W17 :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  lonelyRunnerPosInt_11_W17_of_prev posInt_lt_eleven_W17

/-- **Chained `k = 12` Lonely Runner Conjecture (ZERO `HasRelationCellCaps`, wired to `ElevenRunners`).** -/
theorem lonelyRunnerConjecture_12_W17 :
    LonelyRunnerConjecture 12 :=
  lonelyRunnerConjecture_12_W17_of_prev posInt_lt_eleven_W17

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 12`.** -/
theorem lonelyRunnerConjecture_le_12_W17 {k : ℕ} (hk : k ≤ 12) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_eleven (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_12_W17

end LonelyRunner
