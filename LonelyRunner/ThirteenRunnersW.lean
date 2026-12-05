module

public import LonelyRunner.ThirteenRunners
public import LonelyRunner.Sieve.StagedCellsWLow
public import LonelyRunner.Sieve.ThirteenWCerts
public meta import LonelyRunner.Sieve.RustTightLog

@[expose] public section

/-!
# `W`-Sliced `k = 13` Proofs

1. **Unconditional `W`-sliced Track `P` `k = 13` (`primesTwelveW_P`, `38` primes `[167..389] \ {173}`):**
   `lonelyRunnerPosInt_twelve_W`, `lonelyRunnerConjecture_thirteen_W`, and
   `lonelyRunnerConjecture_le_thirteen_W` eliminate ALL external
   `F₁_stage`/`hcell₁`/`S₂`/`F₂_stage`/`hcell₂`/`hcoloop` parameters by wiring
   `LemmaWPlus` + `FlagDispatch` (rational-radius `RppAllOKWRat 2` across all `0 ≤ s < j` +
   two-stage `B_prior` bootstrap `None → 246 → 236 → 225.5`) + `ThirteenWCerts` (seven pure `r = 0`
   `W`-intervals covering `[1/2, 6]`) directly to the `38`-prime Track P list in `rustTightLog`
   (`47.49s` Metal GPU, dropping ALL `8` slowest primes `397, 401, 409, 419, 421, 431, 433, 439`
   from `ThirteenRunners`). Axioms are a strict subset of `ThirteenRunners` (`rustTightLog_sound`
   + `rustEmptyLog_sound` + standard Lean axioms + inherited `k ≤ 12`).
2. **Legacy parameterized `s = 0`-only Track `B` (`primesTwelveW_B`, `35` primes `[167..373] \ {173}`):**
   Retained for backwards compatibility against `StagedCellsWLow.tables_12_B_baseLcm`, which uses
   `s = 0`-only (`s0_only_le14`) R++ tables and multi-rank cells. Note the exact obstruction to
   discharging Track `B` unconditionally under sound `∀ s < j` `RppAllOKW 2` caps: at `n = 12,
   j = 2, s = 1` (coloop `S = {0}`, `F = Sᶜ`, `k = 11, ρ = 2`), the orthogonal splitting
   `∑_{i ∈ Sᶜ} h_i = 1 + w_0 / W` genuinely bounds `R ≤ 0.03163` (vs `s = 0`'s `0.0473`), flooring
   even multi-rank sound `W`-sliced bounds near `~224.5` (`~17` nats above Track `B`'s `207.73`).
-/

namespace LonelyRunner

open scoped BigOperators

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

private theorem dvd_360360_of_ce (v : Fin 12 → ℕ)
    (hv : WeightedRounding.IsCounterexample v) (_hprim : WeightedRounding.IsPrimitive v) :
    360360 ∣ speedProd v := by
  rw [← StagedCellsLow.baseLcm_12_eq]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

/-! ### Unconditional `W`-Sliced Track `P` `k = 13`: `38` primes `[167..389] \ {173}` (`B_tgt = 225.5`) -/

/-- Pure-kernel prime-product and log lower-bound certificate for the `38` Track P primes `[167..389] \ {173}`. -/
theorem primesTwelveW_primeCert_ok :
    StagedCells.checkPrimeCert 360360 ThirteenWCerts.B_tgt_twelve_W ThirteenWCerts.primesTwelveW_P
      226 2 1 4 ThirteenWCerts.modulusTwelveW_P = true := by
  decide +kernel

private theorem dvd_speedProd_of_mem_primesTwelveW {p : ℕ} (hp : p ∈ ThirteenWCerts.primesTwelveW_P)
    {v : Fin 12 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
    p ∣ speedProd v := by
  have hp_prime : Nat.Prime p :=
    ((StagedCells.checkPrimeCert_sound 360360 ThirteenWCerts.B_tgt_twelve_W
      ThirteenWCerts.primesTwelveW_P 226 2 1 4 ThirteenWCerts.modulusTwelveW_P
      primesTwelveW_primeCert_ok).2.1 p (List.mem_toFinset.mpr hp)).1
  have hgt : 12 * 13 < p := by
    have h : ∀ q ∈ ThirteenWCerts.primesTwelveW_P, 12 * 13 < q := by decide
    exact h p hp
  have hmem : (12, 16, p) ∈ rustTightLog := by
    have h : ∀ q ∈ ThirteenWCerts.primesTwelveW_P, (12, 16, q) ∈ rustTightLog := by decide
    exact h p hp
  exact dvd_speedProd_thirteen_of_rustTight hp_prime hgt hmem posInt_lt_twelve
    (injective_of_counterexample_of_prev posInt_lt_twelve hv) hv.1 hv.2

/-- **Unconditional `W`-sliced Track `P` `k = 13` integer theorem (`38` primes `[167..389] \ {173}`).**
Uses ZERO external `hcell₁`/`hcell₂`/`hcoloop` parameters; drops ALL `8` slowest primes
`397, 401, 409, 419, 421, 431, 433, 439` from `ThirteenRunners` (`47.49s` Metal GPU). -/
theorem lonelyRunnerPosInt_twelve_W :
    LonelyRunnerPosInt 12 ((1 : ℝ) / ((12 : ℕ) + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 ThirteenWCerts.B_tgt_twelve_W
    ThirteenWCerts.primesTwelveW_P 226 2 1 4 ThirteenWCerts.modulusTwelveW_P
    primesTwelveW_primeCert_ok
  have hmod_eq : 360360 * ThirteenWCerts.NQ_twelve_W_P = ThirteenWCerts.modulusTwelveW_P := by
    decide +kernel
  have hNQ : (∏ q ∈ ThirteenWCerts.primesTwelveW_P.toFinset, q) = ThirteenWCerts.NQ_twelve_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans hmod_eq.symm)
  have hlog_ge : (ThirteenWCerts.B_tgt_twelve_W : ℝ) ≤
      Real.log ((360360 * ThirteenWCerts.NQ_twelve_W_P : ℕ) : ℝ) := by
    rw [← hNQ]
    exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        360360 * ThirteenWCerts.NQ_twelve_W_P ∣ speedProd v := by
    intro v hv hprim
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1
      (dvd_360360_of_ce v hv hprim)
      (fun q hq => dvd_speedProd_of_mem_primesTwelveW (List.mem_toFinset.mp hq) hv)
  -- Phase 1a: `None → Real.log (speedProd v) < 246`
  have hlt_mid1 : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < (ThirteenWCerts.B_mid1_twelve_W : ℝ) := by
    intro v hv hprim
    exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 12) (M := 64)
      (by omega) posInt_lt_twelve v hv hprim
      (D := 360360) (N_Q := ThirteenWCerts.NQ_twelve_W_P)
      (Q := ThirteenWCerts.primesTwelveW_P.toFinset) (facs := ThirteenWCerts.facsBase12)
      (tab := GcdShiftGen.dmaxTable 12) (Mn := ThirteenWCerts.Mn12)
      (B_mid := ThirteenWCerts.B_mid1_twelve_W) (H0 := 659) (B_prior := none)
      (by omega) hpc.2.1 hNQ ThirteenWCerts.checkDvdFacs_360360 (hdvd_ce v hv hprim)
      GcdShiftGen.checkDmaxTable_12_ok ThirteenWCerts.hMn12_bound
      (fun _ h => by cases h) (by norm_num)
      ThirteenWCerts.caps_12_p1a ThirteenWCerts.chain_12_p1a
      rfl (by norm_num [ThirteenWCerts.chain_12_p1a]) rfl
      (by norm_num [ThirteenWCerts.chain_12_p1a])
      (fun k₀ hmax => ThirteenWCerts.h0_shape_twelve_659 v hv k₀ hmax)
      (by simpa [ThirteenWCerts.chain_12_p1a] using ThirteenWCerts.caps_12_p1_rpp)
      ThirteenWCerts.chain_12_p1a_ok
  -- Phase 1b: `246 → Real.log (speedProd v) < 236`
  have hlt_mid2 : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < (ThirteenWCerts.B_mid2_twelve_W : ℝ) := by
    intro v hv hprim
    exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 12) (M := 64)
      (by omega) posInt_lt_twelve v hv hprim
      (D := 360360) (N_Q := ThirteenWCerts.NQ_twelve_W_P)
      (Q := ThirteenWCerts.primesTwelveW_P.toFinset) (facs := ThirteenWCerts.facsBase12)
      (tab := GcdShiftGen.dmaxTable 12) (Mn := ThirteenWCerts.Mn12)
      (B_mid := ThirteenWCerts.B_mid2_twelve_W) (H0 := 659)
      (B_prior := some ThirteenWCerts.B_mid1_twelve_W)
      (by omega) hpc.2.1 hNQ ThirteenWCerts.checkDvdFacs_360360 (hdvd_ce v hv hprim)
      GcdShiftGen.checkDmaxTable_12_ok ThirteenWCerts.hMn12_bound
      (fun Bp h => by cases h; exact hlt_mid1 v hv hprim) (by norm_num)
      ThirteenWCerts.caps_12_p1a ThirteenWCerts.chain_12_p1b
      rfl (by norm_num [ThirteenWCerts.chain_12_p1b]) rfl
      (by norm_num [ThirteenWCerts.chain_12_p1b])
      (fun k₀ hmax => ThirteenWCerts.h0_shape_twelve_659 v hv k₀ hmax)
      (by simpa [ThirteenWCerts.chain_12_p1b] using ThirteenWCerts.caps_12_p1_rpp)
      ThirteenWCerts.chain_12_p1b_ok
  -- Phase 2: Seven `W`-intervals covering `[1/2, 6]` close `236 → 225.5`!
  simpa using FlagDispatch.lonelyRunnerPosInt_of_w_sliced_r0_chains_rat (n := 12) (M := 64)
    (by omega) posInt_lt_twelve
    (D := 360360) (N_Q := ThirteenWCerts.NQ_twelve_W_P)
    (Q := ThirteenWCerts.primesTwelveW_P.toFinset)
    (facs := ThirteenWCerts.facsBase12) (tab := GcdShiftGen.dmaxTable 12)
    (Mn := ThirteenWCerts.Mn12) (B_tgt := ThirteenWCerts.B_tgt_twelve_W)
    (B_prior := some ThirteenWCerts.B_mid2_twelve_W)
    (by omega) hpc.2.1 hNQ ThirteenWCerts.checkDvdFacs_360360 hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact hlt_mid2 v hv hprim)
    GcdShiftGen.checkDmaxTable_12_ok ThirteenWCerts.hMn12_bound
    ThirteenWCerts.allWIdx12 ThirteenWCerts.H0Of12 ThirteenWCerts.chainOf12 ThirteenWCerts.capsOf12
    ThirteenWCerts.H0Of12_pos ThirteenWCerts.r0Of12_ok
    ThirteenWCerts.cover_12_ok ThirteenWCerts.shape_12_ok
    ThirteenWCerts.caps_12_all_ok ThirteenWCerts.chains_12_all_ok

/-- **Unconditional `W`-sliced Track `P` `LonelyRunnerConjecture 13` (`38` primes `[167..389] \ {173}`).** -/
theorem lonelyRunnerConjecture_thirteen_W : LonelyRunnerConjecture 13 := by
  apply lonelyRunnerConjecture_of_posInt 12
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_twelve m hlt
  · exact lonelyRunnerPosInt_twelve_W

/-- **Unconditional `W`-sliced Track `P` `LonelyRunnerConjecture k` for all `k ≤ 13` (`38` primes).** -/
theorem lonelyRunnerConjecture_le_thirteen_W {k : ℕ} (hk : k ≤ 13) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_twelve (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_thirteen_W

/-! ### Unconditional Track `P` Aliases (`38` primes `[167..389] \ {173}`) -/

/-- Tight-only `k = 13` prime list for Track `P` (`38` primes in `[167..389] \ {173}`). -/
abbrev primesTwelveW_P : List ℕ := ThirteenWCerts.primesTwelveW_P

abbrev modulusTwelveW_P : ℕ := ThirteenWCerts.modulusTwelveW_P

/-- **Unconditional `W`-sliced Track `P` `k = 13` integer theorem (`38` primes `[167..389] \ {173}`).**
Alias for `lonelyRunnerPosInt_twelve_W` (all `F₁_stage`/`hcell₁`/`S₂`/`F₂_stage`/`hcell₂` parameters eliminated). -/
theorem lonelyRunnerPosInt_twelve_W_P :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  lonelyRunnerPosInt_twelve_W

/-- **Unconditional `W`-sliced Track `P` `LonelyRunnerConjecture 13` (`38` primes `[167..389] \ {173}`).**
Alias for `lonelyRunnerConjecture_thirteen_W` (all `F₁_stage`/`hcell₁`/`S₂`/`F₂_stage`/`hcell₂` parameters eliminated). -/
theorem lonelyRunnerConjecture_thirteen_W_P : LonelyRunnerConjecture 13 :=
  lonelyRunnerConjecture_thirteen_W

/-! ### Track `B/baseLcm`: `35` primes `[167..373] \ {173}` (`B_target = 206.0696`) -/

/-- Tight-only `k = 13` prime list for Track `B/baseLcm` (`35` primes in `[167..373] \ {173}`). -/
def primesTwelveW_B : List ℕ := [
  167, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373
]

def modulusTwelveW_B : ℕ :=
  1639070659610993539207702361528709244260820012380634294481885378944685998730520713391945480

theorem primesTwelveW_B_primeCert_ok :
    StagedCells.checkPrimeCert 360360 StagedCellsWLow.B_target_12_B_baseLcm primesTwelveW_B
      207 1 93 100 modulusTwelveW_B = true := by
  decide +kernel

private theorem dvd_speedProd_of_mem_primesTwelveW_B {p : ℕ} (hp : p ∈ primesTwelveW_B)
    {v : Fin 12 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
    p ∣ speedProd v := by
  have hp_prime : Nat.Prime p :=
    ((StagedCells.checkPrimeCert_sound 360360 StagedCellsWLow.B_target_12_B_baseLcm primesTwelveW_B
      207 1 93 100 modulusTwelveW_B primesTwelveW_B_primeCert_ok).2.1 p
      (List.mem_toFinset.mpr hp)).1
  have hgt : 12 * 13 < p := by
    have h : ∀ q ∈ primesTwelveW_B, 12 * 13 < q := by decide
    exact h p hp
  have hmem : (12, 16, p) ∈ rustTightLog := by
    have h : ∀ q ∈ primesTwelveW_B, (12, 16, q) ∈ rustTightLog := by decide
    exact h p hp
  exact dvd_speedProd_thirteen_of_rustTight hp_prime hgt hmem posInt_lt_twelve
    (injective_of_counterexample_of_prev posInt_lt_twelve hv) hv.1 hv.2

/-- **`W`-sliced Track `B/baseLcm` `k = 13` integer theorem (`35` primes `[167..373] \ {173}`).** -/
theorem lonelyRunnerPosInt_twelve_W_B {S₁ : ℕ}
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 },
      Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsWLow.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsWLow.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsWLow.tables_12_B_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
      (∀ q ∈ primesTwelveW_B.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsWLow.B_target_12_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / (12 + 1)) :=
  StagedCellsWLow.lonelyRunnerPosInt_of_w_sliced_tables (by omega)
    StagedCellsLow.allokCells_12 StagedCellsWLow.tables_12_B_baseLcm
    StagedCellsLow.B_allok_12 StagedCellsWLow.B_target_12_B_baseLcm
    StagedCellsWLow.B_scen_12_B_baseLcm 360360 StagedCellsWLow.B_target_12_B_baseLcm
    primesTwelveW_B 207 1 93 100 modulusTwelveW_B primesTwelveW_B_primeCert_ok
    le_rfl StagedCellsWLow.B_scen_le_target_12_B_baseLcm
    StagedCellsLow.allokCells_ok_12 StagedCellsWLow.tables_12_B_baseLcm_cover
    StagedCellsWLow.tables_12_B_baseLcm_all_ok
    dvd_360360_of_ce
    (fun _ hv _ q hq => dvd_speedProd_of_mem_primesTwelveW_B (List.mem_toFinset.mp hq) hv)
    F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- **`W`-sliced Track `B/baseLcm` `LonelyRunnerConjecture 13` (`35` primes `[167..373] \ {173}`).** -/
theorem lonelyRunnerConjecture_thirteen_W_B {S₁ : ℕ}
    (F₁_stage : ℕ → ∀ c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 },
      Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 12 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCellsLow.CellRow // c ∈ StagedCellsLow.allokCells_12 })
        (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCellsLow.B_allok_12 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsWLow.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsWLow.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsWLow.tables_12_B_baseLcm, ∀ v : Fin 12 → ℕ, ∀ k₀ : Fin 12,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCellsLow.B_allok_12 : ℝ) →
      (∀ q ∈ primesTwelveW_B.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsWLow.B_target_12_B_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerConjecture 13 := by
  apply lonelyRunnerConjecture_of_posInt 12
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_twelve m hlt
  · exact lonelyRunnerPosInt_twelve_W_B F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

end LonelyRunner
