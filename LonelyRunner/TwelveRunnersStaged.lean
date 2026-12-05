module

public import LonelyRunner.ElevenRunners
public import LonelyRunner.Sieve.RustTrust
public import LonelyRunner.Sieve.StagedCellsLow
public import LonelyRunner.Sieve.TwelveWCerts

@[expose] public section

/-!
# Unconditional `W`-Sliced and Legacy Staged `k = 12` Proofs

1. **Unconditional `W`-sliced `k = 12` (`TwelveWCerts.primesElevenW`: `35` primes `[47..241] \ {53, 59, 61, 73}`):**
   `lonelyRunnerPosInt_eleven_W` and `lonelyRunnerConjecture_twelve_W` eliminate ALL external
   `hsmall`/`F₁_stage`/`hcell₁`/`F₂_stage`/`hcell₂`/`hcoloop` parameters by wiring `LemmaWPlus` +
   `FlagDispatch` (rational-radius `RppAllOKWRat 2` across all `0 ≤ s < j`) + `TwelveWCerts`
   (three pure `r = 0` `W`-intervals covering `[1/2, 11/2]`) directly to the `35` primes already
   present in `rustEmptyLog` at `(11, 12, p)` (dropping ALL `6` slowest primes `251, 257, 263,
   269, 271, 277` from `TwelveRunners`).
2. **Legacy parameterized staged Track A (`primesElevenStrictPD_B47`: `35` primes `[47..227]`):**
   Retained for backwards compatibility against `StagedCellsLow.lonelyRunnerPosInt_strict_11_B47`.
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

/-! ### Unconditional `W`-Sliced `k = 12`: `35` primes `[47..241] \ {53, 59, 61, 73}` (`B_tgt = 183`) -/

/-- Pure-kernel prime-product and log lower-bound certificate for `TwelveWCerts.primesElevenW`. -/
theorem primesElevenW_primeCert_ok :
    StagedCells.checkPrimeCert 27720 TwelveWCerts.B_tgt_eleven_W TwelveWCerts.primesElevenW
      183 0 1 1 TwelveWCerts.modulusElevenW = true := by
  decide +kernel

private theorem dvd_27720_of_ce (v : Fin 11 → ℕ)
    (hv : WeightedRounding.IsCounterexample v) (_hprim : WeightedRounding.IsPrimitive v) :
    27720 ∣ speedProd v := by
  rw [← StagedCellsLow.baseLcm_11_eq]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem dvd_speedProd_of_mem_primesElevenW {p : ℕ} (hp : p ∈ TwelveWCerts.primesElevenW)
    {v : Fin 11 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
    p ∣ speedProd v := by
  have hmem : (11, 12, p) ∈ rustEmptyLog := by
    have hall : ∀ q ∈ TwelveWCerts.primesElevenW, (11, 12, q) ∈ rustEmptyLog := by decide
    exact hall p hp
  have hppos : 0 < p := by
    have hall : ∀ q ∈ TwelveWCerts.primesElevenW, 0 < q := by decide
    exact hall p hp
  exact dvd_speedProd_of_rustEmpty hmem (by omega) (by omega) hppos
    posInt_lt_eleven_staged (injective_of_counterexample_of_prev posInt_lt_eleven_staged hv)
    hv.1 hv.2

/-- **Unconditional `W`-sliced `k = 12` integer theorem (`35` primes `[47..241] \ {53, 59, 61, 73}`).**
Uses ZERO external `hsmall`/`hcell₁`/`hcell₂`/`hcoloop` parameters; drops ALL `6` slowest primes
`251, 257, 263, 269, 271, 277` from `TwelveRunners`. -/
theorem lonelyRunnerPosInt_eleven_W :
    LonelyRunnerPosInt 11 ((1 : ℝ) / ((11 : ℕ) + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 27720 TwelveWCerts.B_tgt_eleven_W
    TwelveWCerts.primesElevenW 183 0 1 1 TwelveWCerts.modulusElevenW
    primesElevenW_primeCert_ok
  have hmod_eq : 27720 * TwelveWCerts.NQ_eleven_W = TwelveWCerts.modulusElevenW := by
    decide +kernel
  have hNQ : (∏ q ∈ TwelveWCerts.primesElevenW.toFinset, q) = TwelveWCerts.NQ_eleven_W :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 27720) (hpc.2.2.1.trans hmod_eq.symm)
  have hlog_ge : (TwelveWCerts.B_tgt_eleven_W : ℝ) ≤
      Real.log ((27720 * TwelveWCerts.NQ_eleven_W : ℕ) : ℝ) := by
    rw [← hNQ]
    exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 11 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        27720 * TwelveWCerts.NQ_eleven_W ∣ speedProd v := by
    intro v hv hprim
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1
      (dvd_27720_of_ce v hv hprim)
      (fun q hq => dvd_speedProd_of_mem_primesElevenW (List.mem_toFinset.mp hq) hv)
  simpa using FlagDispatch.lonelyRunnerPosInt_of_w_sliced_r0_chains_rat (n := 11) (M := 64)
    (by omega) posInt_lt_eleven_staged
    (D := 27720) (N_Q := TwelveWCerts.NQ_eleven_W)
    (Q := TwelveWCerts.primesElevenW.toFinset)
    (facs := TwelveWCerts.facsBase11) (tab := GcdShiftGen.dmaxTable 11)
    (Mn := TwelveWCerts.Mn11) (B_tgt := TwelveWCerts.B_tgt_eleven_W)
    (B_prior := none)
    (by omega) hpc.2.1 hNQ TwelveWCerts.checkDvdFacs_27720 hdvd_ce hlog_ge
    (fun _ _ _ _ h => by cases h)
    GcdShiftGen.checkDmaxTable_11_ok TwelveWCerts.hMn11_bound
    TwelveWCerts.allWIdx11 TwelveWCerts.H0Of11 TwelveWCerts.chainOf11 TwelveWCerts.capsOf11
    TwelveWCerts.H0Of11_pos TwelveWCerts.r0Of11_ok
    TwelveWCerts.cover_11_ok TwelveWCerts.shape_11_ok
    TwelveWCerts.caps_11_all_ok TwelveWCerts.chains_11_all_ok

/-- **Unconditional `W`-sliced `LonelyRunnerConjecture 12` (`35` primes `[47..241] \ {53, 59, 61, 73}`).** -/
theorem lonelyRunnerConjecture_twelve_W : LonelyRunnerConjecture 12 := by
  apply lonelyRunnerConjecture_of_posInt 11
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_eleven_staged m hlt
  · exact lonelyRunnerPosInt_eleven_W

end LonelyRunner
