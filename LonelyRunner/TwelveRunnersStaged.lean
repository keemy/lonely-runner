module

public import LonelyRunner.ElevenRunners
public import LonelyRunner.Sieve.RustTrust
public import LonelyRunner.Sieve.StagedCellsLow

@[expose] public section

/-!
# Staged Track A `k = 12` Proof (`primesElevenStrictPD_B47`: 35 primes `[47..227]`)

Wires the `35`-prime staged Track A (`Strict → PD`, `log B = 175.81`, zero `hcoloop`)
emptiness log directly into `StagedCellsLow.lonelyRunnerPosInt_strict_11_B47`.

For the `31` primes shared with `RustTrustLog.lean` (`[47..227] \ {53, 59, 61, 73}`),
divisibility is discharged via `rustEmptyLog_sound`; the remaining `4` small primes
`[53, 59, 61, 73]` are parameterized via `hsmall` so `RustTrustLog.lean` stays strictly
scoped to the fast `41`-prime `[2,2,3]` list.
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_eleven_staged : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_ten m hlt
  · exact lonelyRunnerPosInt_ten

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

theorem dvd_speedProd_of_mem_primesElevenStrictPD_B47
    (hsmall : ∀ q ∈ ([53, 59, 61, 73] : List ℕ), ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → q ∣ speedProd v)
    {p : ℕ} (hp : p ∈ StagedCellsLow.primesElevenStrictPD_B47)
    {v : Fin 11 → ℕ} (hv : WeightedRounding.IsCounterexample v) (hprim : WeightedRounding.IsPrimitive v) :
    p ∣ speedProd v := by
  by_cases hdrop : p ∈ ([53, 59, 61, 73] : List ℕ)
  · exact hsmall p hdrop v hv hprim
  · have hmem : (11, 12, p) ∈ rustEmptyLog := by
      have hall : ∀ q ∈ StagedCellsLow.primesElevenStrictPD_B47,
          q ∈ ([53, 59, 61, 73] : List ℕ) ∨ (11, 12, q) ∈ rustEmptyLog := by decide
      exact (hall p hp).resolve_left hdrop
    have hppos : 0 < p := by
      have hall : ∀ q ∈ StagedCellsLow.primesElevenStrictPD_B47, 0 < q := by decide
      exact hall p hp
    have hinj : Function.Injective v :=
      injective_of_counterexample_of_prev posInt_lt_eleven_staged hv
    exact dvd_speedProd_of_rustEmpty hmem (by omega) (by omega) hppos
      posInt_lt_eleven_staged hinj hv.1 hv.2

/-- **Staged Track A `k = 12` integer theorem (`35` primes `[47..227]`, `log B = 175.81`).** -/
theorem lonelyRunnerPosInt_eleven_staged {S₁ S₂ : ℕ}
    (hsmall : ∀ q ∈ ([53, 59, 61, 73] : List ℕ), ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 },
      Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxB0_11 : ℝ) →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBTarget_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (F₂_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictPdCells_11 },
      Fin c.1.m → ℚ)
    (hF₂_end : ∀ c, F₂_stage S₂ c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictPdB0_11 : ℝ) →
      (∀ q ∈ StagedCellsLow.primesElevenStrictPD_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictPdCells_11 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (StagedCellsLow.strictPdBTarget_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / (11 + 1)) :=
  StagedCellsLow.lonelyRunnerPosInt_strict_11_B47 posInt_lt_eleven_staged
    (fun _ hv hprim _ hq =>
      dvd_speedProd_of_mem_primesElevenStrictPD_B47 hsmall (List.mem_toFinset.mp hq) hv hprim)
    F₁_stage hF₁_end hcell₁ F₂_stage hF₂_end hcell₂

/-- **Staged Track A `LonelyRunnerConjecture 12` (`35` primes `[47..227]`).** -/
theorem lonelyRunnerConjecture_twelve_staged {S₁ S₂ : ℕ}
    (hsmall : ∀ q ∈ ([53, 59, 61, 73] : List ℕ), ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 },
      Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₁ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictDmaxB0_11 : ℝ) →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictDmaxCells_11 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.strictDmaxBTarget_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (F₂_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictPdCells_11 },
      Fin c.1.m → ℚ)
    (hF₂_end : ∀ c, F₂_stage S₂ c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.strictPdB0_11 : ℝ) →
      (∀ q ∈ StagedCellsLow.primesElevenStrictPD_B47.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.strictPdCells_11 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (StagedCellsLow.strictPdBTarget_11 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerConjecture 12 := by
  apply lonelyRunnerConjecture_of_posInt 11
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_eleven_staged m hlt
  · exact lonelyRunnerPosInt_eleven_staged hsmall F₁_stage hF₁_end hcell₁ F₂_stage hF₂_end hcell₂

end LonelyRunner
