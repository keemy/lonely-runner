module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.SixteenWCerts
public import LonelyRunner.Sieve.RustTrust
public import LonelyRunner.Sieve.CompositeTightBridge

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 16` (`n = 15`) Proofs

Eliminates ALL external `hcell₁`/`hcell₂`/`hcoloop` parameters using sound `∀ s < j`
rational-radius `RppAllOKWRat 2` caps (`M = 128`) and `SixteenWCerts`:

1. **Track `P` (`primesFifteenW_P`: `65` primes `[191..593] \ {563}`, ZERO `GenumCaps`):**
   - `ln(720720 · ∏ Q) = 396.2686 > B_tgt = 396.2400` across `3` `W`-intervals (`max_B = 395.7200`).
   - `posInt_fifteen_multirank_W_P_of_primeDivs` and `lonelyRunnerConjecture_sixteen_W_P_of_prev_and_primeDivs`
     depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **Track `G` (`primesFifteenW_G`: `65` primes `[181..587] \ {563}`, drops `593`):**
   - Parameterized cleanly on `GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15`
     (Stage 1 `FastGenum` plugs in as a one-liner).
   - `ln(720720 · ∏ Q) = 395.0819 > B_tgt = 395.0600` across `2` `W`-intervals (`max_B = 394.2250`).
   - `posInt_fifteen_multirank_W_G_of_primeDivs` and `lonelyRunnerConjecture_sixteen_W_G_of_prev_and_primeDivs`
     depend strictly on `[propext, Classical.choice, Quot.sound]`.
3. **Rust-log bridges (`lonelyRunnerConjecture_sixteen_W_{P,G}_of_rustLog`):**
   - Wire `rustEmptyLog` or `rustTightLiftLog` (`881 ≤ ell * q`) directly to `LonelyRunnerConjecture 16`.
-/

namespace LonelyRunner

open scoped BigOperators

private theorem injective_of_counterexample_of_prev_15
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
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
  have hs_lt : s.card < 15 := by
    rw [hs_eq]
    calc ((Finset.univ.erase j).image v).card
        ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin 15)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      _ = 15 := Finset.card_fin 15
  have hs_pos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact hv.1 x
  rcases (TorusRpp.lrc_of_lonelyRunnerPosInt (hprev s.card hs_lt)) s rfl hs_pos with ⟨t, ht⟩
  apply hv.2
  refine WeightedRounding.hasLR_of_exists_dist1 ⟨t, fun x => ?_⟩
  have h1 : (1 : ℝ) / ((15 : ℝ) + 1) ≤ (1 : ℝ) / ((s.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hs_lt.le 1)
  exact h1.trans (ht (v x) (Finset.mem_image_of_mem v (Finset.mem_univ x)))

/-- Pure-kernel unconditional Track `P` prime list for `k = 16` (`65` primes `[191..593] \ {563}`). -/
abbrev primesFifteenW_P : List ℕ := SixteenWCerts.primes_fifteen_W_P

/-- Unconditional Track `G` prime list for `k = 16` (`65` primes `[181..587] \ {563}`, drops `593`). -/
abbrev primesFifteenW_G : List ℕ := SixteenWCerts.primes_fifteen_W_G

/-- Unconditional prime-free multi-rank `W`-sliced log bound (`< 470`) for `k = 16` (`n = 15`).
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem log_speedProd_lt_fifteen_multirank_W
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 15 → ℕ) (hv : WeightedRounding.IsCounterexample v) (hprim : WeightedRounding.IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (SixteenWCerts.B_pf_fifteen_W : ℝ) :=
  SixteenWCerts.log_speedProd_lt_fifteen_multirank_W hprev v hv hprim

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` `LonelyRunnerPosInt 15` (`65` primes).**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fifteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFifteenW_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
  SixteenWCerts.posInt_fifteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` `LonelyRunnerConjecture 16` (`65` primes).**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_sixteen_W_P_of_prev_and_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFifteenW_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerConjecture 16 := by
  apply lonelyRunnerConjecture_of_posInt 15
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_fifteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` `LonelyRunnerPosInt 15` (`65` primes, drops `593`).**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15`;
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fifteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFifteenW_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
  SixteenWCerts.posInt_fifteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` `LonelyRunnerConjecture 16` (`65` primes).**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_sixteen_W_G_of_prev_and_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesFifteenW_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerConjecture 16 := by
  apply lonelyRunnerConjecture_of_posInt 15
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_fifteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-- Rust-log bridge (`rustEmptyLog` or `rustTightLiftLog` with `881 ≤ ell * q`) for Track `P` `k = 16`. -/
theorem lonelyRunnerConjecture_sixteen_W_P_of_rustLog
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hlogs : ∀ q ∈ primesFifteenW_P.toFinset,
      (∃ ell, 0 < ell ∧ (15, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 881 ≤ ell * q ∧ (15, ell, q) ∈ rustTightLiftLog)) :
    LonelyRunnerConjecture 16 := by
  have hprimes : ∀ q ∈ primesFifteenW_P.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 720720 SixteenWCerts.B_tgt_fifteen_W_P primesFifteenW_P
      397 16 47 1000 SixteenWCerts.modulus_fifteen_W_P SixteenWCerts.primes_fifteen_W_P_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_sixteen_W_P_of_prev_and_primeDivs hprev fun v hv _ q hq => ?_
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_15 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_sixteen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2

/-- Rust-log bridge (`rustEmptyLog` or `rustTightLiftLog` with `881 ≤ ell * q`) for Track `G` `k = 16`. -/
theorem lonelyRunnerConjecture_sixteen_W_G_of_rustLog
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hlogs : ∀ q ∈ primesFifteenW_G.toFinset,
      (∃ ell, 0 < ell ∧ (15, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 881 ≤ ell * q ∧ (15, ell, q) ∈ rustTightLiftLog)) :
    LonelyRunnerConjecture 16 := by
  have hprimes : ∀ q ∈ primesFifteenW_G.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 720720 SixteenWCerts.B_tgt_fifteen_W_G primesFifteenW_G
      396 32 293 10000 SixteenWCerts.modulus_fifteen_W_G SixteenWCerts.primes_fifteen_W_G_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_sixteen_W_G_of_prev_and_primeDivs hprev hgenum fun v hv _ q hq => ?_
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_15 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_sixteen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2

end LonelyRunner
