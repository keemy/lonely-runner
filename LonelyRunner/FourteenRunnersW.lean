module

public import LonelyRunner.ThirteenRunners
public import LonelyRunner.Sieve.StagedCellsWLow
public import LonelyRunner.Sieve.RustTrust
public meta import LonelyRunner.Sieve.RustTrustLog

@[expose] public section

/-!
# `W`-Sliced `k = 14` Proof (`primesThirteenW_B`: `45` primes `[109, 131, 137, 139..379]`)

Wires the `W`-sliced Stage-2 Track `B/baseLcm` bound (`StagedCellsWLow.tables_13_B_baseLcm` with
`D = 360360`, `B_scen = 253.7517`, `B_target = 254.1521`) to `45` primes `[109, 131, 137, 139..379]`
emptied at `[2, 2, 2, 2, 7]` (`ell = 112`) via `lr-solver`'s exact `dom_dfs_prime_lift` engine
and recorded in `rustEmptyLog` (`rustEmptyLog_sound`).

- **`ln(360360 · ∏ q) = 258.4098 > 254.1521` (margin `+4.2577`).**
- Zero new axioms beyond `rustEmptyLog_sound` (plus `rustTightLog_sound` via `ThirteenRunners`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_thirteen : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_twelve m hlt
  · exact lonelyRunnerPosInt_twelve

private theorem injective_of_counterexample_of_prev {n : ℕ}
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

private theorem dvd_360360_of_ce (v : Fin 13 → ℕ)
    (hv : WeightedRounding.IsCounterexample v) (_hprim : WeightedRounding.IsPrimitive v) :
    360360 ∣ speedProd v := by
  rw [← StagedCellsLow.baseLcm_13_eq]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

/-! ### Track `B/baseLcm`: `45` primes `[109, 131, 137, 139..379]` (`B_target = 254.1521`) -/

/-- Rust-emptied `[2, 2, 2, 2, 7]` (`ell = 112`) prime list for `k = 14` Track `B/baseLcm` (`45` primes). -/
def primesThirteenW_B : List ℕ := [
  109, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379
]

def modulusThirteenW_B : ℕ :=
  16825447462241001408752317220244193069545132841064996495264451266718266764347802365775994270607326413837775434680

theorem primesThirteenW_B_primeCert_ok :
    StagedCells.checkPrimeCert 360360 StagedCellsWLow.B_target_13_B_baseLcm primesThirteenW_B
      255 1 1 10 modulusThirteenW_B = true := by
  decide +kernel

private theorem dvd_speedProd_of_mem_primesThirteenW_B {p : ℕ} (hp : p ∈ primesThirteenW_B)
    {v : Fin 13 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
    p ∣ speedProd v := by
  have hp_prime : Nat.Prime p :=
    ((StagedCells.checkPrimeCert_sound 360360 StagedCellsWLow.B_target_13_B_baseLcm primesThirteenW_B
      255 1 1 10 modulusThirteenW_B primesThirteenW_B_primeCert_ok).2.1 p
      (List.mem_toFinset.mpr hp)).1
  have hmem : (13, 112, p) ∈ rustEmptyLog := by
    have h : ∀ q ∈ primesThirteenW_B, (13, 112, q) ∈ rustEmptyLog := by decide
    exact h p hp
  exact dvd_speedProd_of_rustEmpty hmem (by omega) (by omega) hp_prime.pos posInt_lt_thirteen
    (injective_of_counterexample_of_prev posInt_lt_thirteen hv) hv.1 hv.2

/-- **`W`-sliced Track `B/baseLcm` `k = 14` integer theorem (`45` primes `[109, 131, 137, 139..379]`).** -/
theorem lonelyRunnerPosInt_thirteen_W_B {S₁ : ℕ}
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 },
      Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_13 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsWLow.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsWLow.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsWLow.tables_13_B_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_13 : ℝ) →
      (∀ q ∈ primesThirteenW_B.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsWLow.B_target_13_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) :=
  StagedCellsWLow.lonelyRunnerPosInt_of_w_sliced_tables (by omega)
    StagedCellsLow.allokCells_13 StagedCellsWLow.tables_13_B_baseLcm
    StagedCellsLow.B_allok_13 StagedCellsWLow.B_target_13_B_baseLcm
    StagedCellsWLow.B_scen_13_B_baseLcm 360360 StagedCellsWLow.B_target_13_B_baseLcm
    primesThirteenW_B 255 1 1 10 modulusThirteenW_B primesThirteenW_B_primeCert_ok
    le_rfl StagedCellsWLow.B_scen_le_target_13_B_baseLcm
    StagedCellsLow.allokCells_ok_13 StagedCellsWLow.tables_13_B_baseLcm_cover
    StagedCellsWLow.tables_13_B_baseLcm_all_ok
    dvd_360360_of_ce
    (fun _ hv _ q hq => dvd_speedProd_of_mem_primesThirteenW_B (List.mem_toFinset.mp hq) hv)
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- **`W`-sliced Track `B/baseLcm` `LonelyRunnerConjecture 14` (`45` primes `[109, 131, 137, 139..379]`).** -/
theorem lonelyRunnerConjecture_fourteen_W_B {S₁ : ℕ}
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 },
      Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 13 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_13 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_13 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsWLow.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsWLow.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsWLow.tables_13_B_baseLcm, ∀ v : Fin 13 → ℕ, ∀ k₀ : Fin 13,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_13 : ℝ) →
      (∀ q ∈ primesThirteenW_B.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsWLow.B_target_13_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerConjecture 14 := by
  apply lonelyRunnerConjecture_of_posInt 13
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_thirteen m hlt
  · exact lonelyRunnerPosInt_thirteen_W_B F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end LonelyRunner
