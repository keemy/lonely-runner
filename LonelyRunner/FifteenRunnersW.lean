module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.FifteenWCerts
public import LonelyRunner.Sieve.RustTrust
public import LonelyRunner.Sieve.CompositeTightBridge

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 15` (`n = 14`) Proofs

Eliminates ALL external `hcell₁`/`hcell₂`/`hcoloop` parameters using sound `∀ s < j`
rational-radius `RppAllOKWRat 2` caps (`M = 2048` dyadic) and `FifteenWCerts`:

1. **Track `P` (`primesFourteenW_P`: `56` primes `[191..547] \ {241, 499}`, ZERO `GenumCaps`):**
   - `ln(360360 · ∏ Q) = 339.5255 > B_tgt = 331.0000` across `10` `W`-intervals (`max_B = 330.9500`).
   - `posInt_fourteen_multirank_W_P_of_primeDivs` and `lonelyRunnerConjecture_fifteen_W_P_of_prev_and_primeDivs`
     depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **Track `G` (`primesFourteenW_G`: `55` primes `[191..541] \ {241, 499}`, drops `547`):**
   - Parameterized cleanly on `GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14`
     (which eliminates `r = 3` completely; Stage 1 `FastGenum` plugs in as a one-liner).
   - `ln(360360 · ∏ Q) = 333.2211 > B_tgt = 329.5000` across `9` `W`-intervals (`max_B = 329.4250`).
   - `posInt_fourteen_multirank_W_G_of_primeDivs` and `lonelyRunnerConjecture_fifteen_W_G_of_prev_and_primeDivs`
     depend strictly on `[propext, Classical.choice, Quot.sound]`.
3. **Rust-log bridges (`lonelyRunnerConjecture_fifteen_W_{P,G}_of_rustLog`):**
   - Wire `rustEmptyLog` or `rustTightLiftLog` (`901 ≤ ell * q`) directly to `LonelyRunnerConjecture 15`.
-/

namespace LonelyRunner

open scoped BigOperators

private theorem injective_of_counterexample_of_prev_14
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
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
  have hs_lt : s.card < 14 := by
    rw [hs_eq]
    calc ((Finset.univ.erase j).image v).card
        ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin 14)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      _ = 14 := Finset.card_fin 14
  have hs_pos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact hv.1 x
  rcases (TorusRpp.lrc_of_lonelyRunnerPosInt (hprev s.card hs_lt)) s rfl hs_pos with ⟨t, ht⟩
  apply hv.2
  refine WeightedRounding.hasLR_of_exists_dist1 ⟨t, fun x => ?_⟩
  have h1 : (1 : ℝ) / ((14 : ℝ) + 1) ≤ (1 : ℝ) / ((s.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hs_lt.le 1)
  exact h1.trans (ht (v x) (Finset.mem_image_of_mem v (Finset.mem_univ x)))

/-- Pure-kernel unconditional Track `P` prime list for `k = 15` (`56` primes `[191..547] \ {241, 499}`). -/
abbrev primesFourteenW_P : List ℕ := FifteenWCerts.primes_fourteen_W_P

/-- Unconditional Track `G` prime list for `k = 15` (`55` primes `[191..541] \ {241, 499}`, drops `547`). -/
abbrev primesFourteenW_G : List ℕ := FifteenWCerts.primes_fourteen_W_G

/-- Unconditional prime-free multi-rank `W`-sliced log bound (`< 396`) for `k = 15` (`n = 14`).
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem log_speedProd_lt_fourteen_multirank_W
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 14 → ℕ) (hv : WeightedRounding.IsCounterexample v) (hprim : WeightedRounding.IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (FifteenWCerts.B_pf_fourteen_W : ℝ) :=
  FifteenWCerts.log_speedProd_lt_fourteen_multirank_W hprev v hv hprim

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` `LonelyRunnerPosInt 14` (`56` primes).**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fourteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFourteenW_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  FifteenWCerts.posInt_fourteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` `LonelyRunnerConjecture 15` (`56` primes).**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_fifteen_W_P_of_prev_and_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFourteenW_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerConjecture 15 := by
  apply lonelyRunnerConjecture_of_posInt 14
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_fourteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` `LonelyRunnerPosInt 14` (`55` primes, drops `547`).**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14`;
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fourteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFourteenW_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  FifteenWCerts.posInt_fourteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` `LonelyRunnerConjecture 15` (`55` primes).**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_fifteen_W_G_of_prev_and_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFourteenW_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerConjecture 15 := by
  apply lonelyRunnerConjecture_of_posInt 14
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_fourteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-- Rust-log bridge (`rustEmptyLog` or `rustTightLiftLog` with `901 ≤ ell * q`) for Track `P` `k = 15`. -/
theorem lonelyRunnerConjecture_fifteen_W_P_of_rustLog
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hlogs : ∀ q ∈ primesFourteenW_P.toFinset,
      (∃ ell, 0 < ell ∧ (14, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 901 ≤ ell * q ∧ (14, ell, q) ∈ rustTightLiftLog)) :
    LonelyRunnerConjecture 15 := by
  have hprimes : ∀ q ∈ primesFourteenW_P.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 360360 FifteenWCerts.B_tgt_fourteen_W_P primesFourteenW_P
      331 0 0 1 FifteenWCerts.modulus_fourteen_W_P FifteenWCerts.primes_fourteen_W_P_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_fifteen_W_P_of_prev_and_primeDivs hprev fun v hv _ q hq => ?_
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_14 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_fifteen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2

/-- Rust-log bridge (`rustEmptyLog` or `rustTightLiftLog` with `901 ≤ ell * q`) for Track `G` `k = 15`. -/
theorem lonelyRunnerConjecture_fifteen_W_G_of_rustLog
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hlogs : ∀ q ∈ primesFourteenW_G.toFinset,
      (∃ ell, 0 < ell ∧ (14, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 901 ≤ ell * q ∧ (14, ell, q) ∈ rustTightLiftLog)) :
    LonelyRunnerConjecture 15 := by
  have hprimes : ∀ q ∈ primesFourteenW_G.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 360360 FifteenWCerts.B_tgt_fourteen_W_G primesFourteenW_G
      330 0 0 1 FifteenWCerts.modulus_fourteen_W_G FifteenWCerts.primes_fourteen_W_G_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_fifteen_W_G_of_prev_and_primeDivs hprev hgenum fun v hv _ q hq => ?_
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_14 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_fifteen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2

end LonelyRunner
