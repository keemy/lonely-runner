module

public import LonelyRunner.Sieve.DyadicHorn
public import LonelyRunner.Sieve.WeightedShiftC2
public import LonelyRunner.Sieve.WeightedGain

@[expose] public section

/-!
# Silver's Theorem H (`s₀` Hybrid Partition) + `DyadicHorn` / `PrimeLiftTree` Soundness Bridge

Pure-kernel Lean 4 (`v4.37.0-rc1`) soundness glue connecting our `lr_hybrid` and `lr_tree_pure`
sieve engines to `LonelyRunner.dvd_speedProd`:

1. **Minimal Folded Level-1 Cover Extraction (`exists_minCover_subset`, `foldedSupport_isCover`):**
   Every residue tuple `w : Fin n → ℕ` with `∀ i, ¬ p ∣ w i` and no level-1 time witness
   (`¬ hasTimeWitness 1 p w`) has its folded support `foldedSupport p w ⊆ foldedUniv p` covering
   every folded time `t ∈ foldedUniv p`, and therefore contains an inclusion-minimal cover
   `C ⊆ foldedSupport p w` with `C.card ≤ n`.

2. **Silver's Theorem H (`theoremH_s0_partition` & `dvd_speedProd_of_hybrid_partition`):**
   For any partition threshold `s₀ : ℕ` (in particular `s₀ = n - 1`), every witness-free residue
   tuple `w` falls into one of two disjoint regimes:
   * **Census half (`s₀ < C.card`):** when `s₀ = n - 1`, `C.card = n` and `C = foldedSupport p w`
     (zero free coordinates, `F = ∅`), so the folded classes of `w` are pairwise distinct and `w`
     streams directly through dyadic lifting without multiset completion.
   * **Tree half (`C.card ≤ s₀`):** `C` is a minimal cover of size `≤ s₀`, whose multiset
     completions are closed by a canonical-parent dyadic lift tree (`PrimeLiftTree`).

3. **`PrimeLiftTree` Inductive Closure Certificate (`PrimeLiftTree`, `primeLiftTree_sound`):**
   Formalizes the four leaf closures used by both `lr_hybrid` and `lr_tree_pure`:
   * `divLeaf`: all coordinates divisible by a common factor `d ≥ 2` (e.g., `d = 2`, all-even),
     contradicting primitivity (`speedGcd v = 1`);
   * `timeWitnessLeaf`: existence of a grid time witness at level `2^e * p` (UNSAT dyadic lift);
   * `wshiftLeaf`: Toner Lemma C.3 weighted-shift closure (`hasWeightedShift n (2^e) p`);
   * `extProperLeaf`: general `isWExtProper (2^e) p` / `TightOrbit` closure;
   plus `branchNode` for dyadic lifting `2^e * p → 2^(e+1) * p` (and finite orbit/case splits).

4. **Band-1 `DyadicHorn` Bridge (`dvd_speedProd_of_band1_horn_tree`):**
   Connects `DyadicHorn.dyadic_horn_iff` and `DyadicHorn.dyadic_horn_not_all_pure_even` (Prop 2.5)
   with `PrimeLiftTree` directly to `LonelyRunner.dvd_speedProd`.
-/

namespace LonelyRunner

open scoped BigOperators

namespace HybridRoute

/-! ### §1  Folded Level-1 Coverage & Minimal Cover Extraction -/

/-- The folded times `t ∈ {1, …, (p - 1)/2}` covered (blocked) by folded class `x` at modulus `p`. -/
def coverSet (n p x : ℕ) : Finset ℕ :=
  (foldedUniv p).filter fun t => (n + 1) * foldedMod p (t * x) < p

/-- The set of folded nonzero classes modulo `p` appearing in a tuple `w : Fin n → ℕ`. -/
def foldedSupport {n : ℕ} (p : ℕ) (w : Fin n → ℕ) : Finset ℕ :=
  Finset.univ.image fun i => foldedMod p (w i)

/-- A finite cover `S` of `U` (represented via `IsCover A S` on `U := Finset.univ` or on `foldedUniv p`).
Here we work directly on the subtype `T := { t // t ∈ foldedUniv p }`. -/
def coverSetSub (n p x : ℕ) : Finset { t // t ∈ foldedUniv p } :=
  Finset.univ.filter fun t => (n + 1) * foldedMod p (t.1 * x) < p

theorem foldedMod_eq_distToIntNat (p x : ℕ) :
    foldedMod p x = distToIntNat x p := rfl

theorem foldedMod_eq_classOf (p x : ℕ) :
    foldedMod p x = classOf p (x : ℤ) := by
  unfold foldedMod classOf
  have hx : ((x : ℤ) % (p : ℤ)).toNat = x % p := by
    rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [hx]

theorem foldedMod_mul_foldedMod_right (p t x : ℕ) (hp : 0 < p) :
    foldedMod p (t * foldedMod p x) = foldedMod p (t * x) := by
  rw [foldedMod_eq_classOf, foldedMod_eq_classOf, foldedMod_eq_classOf]
  push_cast
  exact classOf_mul_classOf_right hp (t : ℤ) (x : ℤ)

theorem foldedMod_mem_foldedUniv {p x : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hnd : ¬ p ∣ x) :
    foldedMod p x ∈ foldedUniv p := by
  obtain ⟨hp3, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp hp2
  have hmod_ne : x % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : x % p < p := Nat.mod_lt x hp.pos
  unfold foldedMod foldedUniv
  rw [Finset.mem_Icc]
  omega

theorem foldedSupport_subset_foldedUniv {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {w : Fin n → ℕ} (hnd : ∀ i, ¬ p ∣ w i) :
    foldedSupport p w ⊆ foldedUniv p := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact foldedMod_mem_foldedUniv hp hp2 (hnd i)

theorem foldedSupport_card_le {n p : ℕ} (w : Fin n → ℕ) :
    (foldedSupport p w).card ≤ n := by
  calc (foldedSupport p w).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Fintype.card_fin n

/-- Level descent for `hasTimeWitness`: a witness at level `1 * p` lifts to any `ell * p` (`ell ≥ 1`). -/
theorem hasTimeWitness_of_dvd {n ell₁ ell₂ p : ℕ} {w : Fin n → ℕ}
    (hell₁ : 0 < ell₁) (hdvd : ell₁ ∣ ell₂) (hell₂ : 0 < ell₂) (hp : 0 < p)
    (hw : hasTimeWitness ell₁ p w) :
    hasTimeWitness ell₂ p w := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hell₂
  obtain ⟨t, ht, hdist⟩ := hw
  refine ⟨m * t, ?_, fun i => ?_⟩
  · calc m * t < m * (ell₁ * p) := Nat.mul_lt_mul_of_pos_left ht hm
      _ = ell₁ * m * p := by ring
  · have hcast : ((m * t : ℕ) : ℝ) * (w i : ℝ) / ((ell₁ * m * p : ℕ) : ℝ) =
        (t : ℝ) * (w i : ℝ) / ((ell₁ * p : ℕ) : ℝ) := by
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hellR : (ell₁ : ℝ) ≠ 0 := by exact_mod_cast hell₁.ne'
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      push_cast
      field_simp [hmR, hellR, hpR]
    rw [hcast]
    exact hdist i

/-- If `w` has no time witness at level `ell * p` (`ell ≥ 1`), then its folded support mod `p`
covers every folded time `t ∈ foldedUniv p`. -/
theorem foldedSupport_isCover_of_not_hasTimeWitness {n ell p : ℕ}
    (hell : 0 < ell) (hp : p.Prime) (hp2 : 2 < p)
    {w : Fin n → ℕ} (hno : ¬ hasTimeWitness ell p w) :
    WeightedGain.IsCover (coverSetSub n p) (foldedSupport p w) := by
  have hno1 : ¬ hasTimeWitness 1 p w := fun h1 =>
    hno (hasTimeWitness_of_dvd Nat.one_pos (one_dvd ell) hell hp.pos h1)
  intro ⟨t, ht⟩
  have ht_bounds := Finset.mem_Icc.mp ht
  have ht_lt : t < 1 * p := by omega
  by_contra hnone
  push Not at hnone
  apply hno1
  refine ⟨t, ht_lt, fun i => ?_⟩
  have hmem : foldedMod p (w i) ∈ foldedSupport p w :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hnot_cov := hnone (foldedMod p (w i)) hmem
  simp only [coverSetSub, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_cov
  rw [foldedMod_mul_foldedMod_right p t (w i) hp.pos, foldedMod_eq_distToIntNat] at hnot_cov
  have hcast : (t : ℝ) * (w i : ℝ) / ((1 * p : ℕ) : ℝ) = (((t * w i : ℕ) : ℝ) / (p : ℝ)) := by
    simp [Nat.cast_mul]
  rw [hcast, le_distToInt_nat_div_iff n t (w i) p hp.pos]
  exact hnot_cov

/-- Every finite cover `S` contains an inclusion-minimal cover `C ⊆ S`. -/
theorem exists_minCover_subset {X T : Type*} [DecidableEq X]
    {A : X → Finset T} {S : Finset X} (hS : WeightedGain.IsCover A S) :
    ∃ C : Finset X, C ⊆ S ∧ WeightedGain.IsMinCover A C := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hmin : ∀ C' : Finset X, C' ⊂ S → ¬ WeightedGain.IsCover A C'
    · exact ⟨S, Finset.Subset.refl S, hS, hmin⟩
    · push Not at hmin
      obtain ⟨C', hC'_ssub, hC'_cov⟩ := hmin
      have hlt : C'.card < m := hcard ▸ Finset.card_lt_card hC'_ssub
      obtain ⟨C, hC_sub, hC_min⟩ := ih C'.card hlt hC'_cov rfl
      exact ⟨C, hC_sub.trans hC'_ssub.subset, hC_min⟩

/-! ### §2  Silver's Theorem H (`s₀` Census / Tree Partition) -/

/-- **Silver's Theorem H (Partition at `s₀`):**
Every tuple `w : Fin n → ℕ` with `∀ i, ¬ p ∣ w i` and no time witness at level `ell * p`
admits an inclusion-minimal level-1 cover `C ⊆ foldedSupport p w ⊆ foldedUniv p` (`C.card ≤ n`),
splitting cleanly into:
* **Census half (`s₀ < C.card`)** — when `s₀ = n - 1`, `C.card = n`, `C = foldedSupport p w`
  (zero free coordinates, `F = ∅`), and `i ↦ foldedMod p (w i)` is injective;
* **Tree half (`C.card ≤ s₀`)** — `C` is a minimal cover of size `≤ s₀` with `n - C.card` free
  coordinates. -/
theorem theoremH_s0_partition {n ell p : ℕ} (s₀ : ℕ)
    (hell : 0 < ell) (hp : p.Prime) (hp2 : 2 < p)
    {w : Fin n → ℕ} (hnd : ∀ i, ¬ p ∣ w i) (hno : ¬ hasTimeWitness ell p w) :
    ∃ C : Finset ℕ,
      C ⊆ foldedSupport p w ∧
      C ⊆ foldedUniv p ∧
      WeightedGain.IsMinCover (coverSetSub n p) C ∧
      C.card ≤ n ∧
      ((s₀ < C.card ∧ (s₀ + 1 = n → C = foldedSupport p w ∧
          Function.Injective (fun i : Fin n => foldedMod p (w i)))) ∨
       C.card ≤ s₀) := by
  have hcov := foldedSupport_isCover_of_not_hasTimeWitness hell hp hp2 hno
  obtain ⟨C, hC_sub, hC_min⟩ := exists_minCover_subset hcov
  have hC_univ : C ⊆ foldedUniv p :=
    hC_sub.trans (foldedSupport_subset_foldedUniv hp hp2 hnd)
  have hC_card : C.card ≤ n :=
    (Finset.card_le_card hC_sub).trans (foldedSupport_card_le w)
  refine ⟨C, hC_sub, hC_univ, hC_min, hC_card, ?_⟩
  by_cases hgt : s₀ < C.card
  · left
    refine ⟨hgt, fun hs0 => ?_⟩
    have hC_eq_n : C.card = n := by omega
    have hcard_le_C : n ≤ (foldedSupport p w).card := by
      have h1 := Finset.card_le_card hC_sub
      omega
    have hsupp_card : (foldedSupport p w).card = n :=
      le_antisymm (foldedSupport_card_le w) hcard_le_C
    have hC_eq_supp : C = foldedSupport p w :=
      Finset.eq_of_subset_of_card_le hC_sub (by omega)
    have hinj : Function.Injective (fun i : Fin n => foldedMod p (w i)) := by
      have hcard_img : (Finset.univ.image (fun i : Fin n => foldedMod p (w i))).card =
          (Finset.univ : Finset (Fin n)).card := by
        simpa [foldedSupport] using hsupp_card
      exact fun i j hij =>
        Finset.injOn_of_card_image_eq hcard_img (Finset.mem_univ i) (Finset.mem_univ j) hij
    exact ⟨hC_eq_supp, hinj⟩
  · right
    omega

/-! ### §3  `PrimeLiftTree` Inductive Dyadic Closure Certificate -/

/-- A dyadic lift tree closing a set of residue tuples (described by a predicate `R` on
`Fin n → ℕ` at dyadic level `e`, modulus `2^e * p`).

Every leaf corresponds to one of the four sound closures used by `lr_hybrid` and `lr_tree_pure`:
* `divLeaf`: all coordinates share a common divisor `d ≥ 2` (e.g. `d = 2`, all-even),
  contradicting primitivity (`speedGcd v = 1`);
* `timeWitnessLeaf`: every tuple in `R` has a grid time witness at level `2^e * p`;
* `wshiftLeaf`: every tuple in `R` is closed by Toner Lemma C.3 weighted shift at level `2^e * p`;
* `extProperLeaf`: every tuple in `R` is `isWExtProper (2^e) p` (covering `TightOrbit` and
  `CompositeElim` closures);
* `branchNode`: `R` is covered by a finite family of child predicates at level `e' ≥ e`, each
  recursively closed by a `PrimeLiftTree`. -/
inductive PrimeLiftTree (n p : ℕ) : ℕ → ((Fin n → ℕ) → Prop) → Prop where
  | divLeaf {e : ℕ} {R : (Fin n → ℕ) → Prop} (d : ℕ) (hd : 2 ≤ d)
      (hdiv : ∀ v : Fin n → ℕ, R v → ∀ i, d ∣ v i) :
      PrimeLiftTree n p e R
  | timeWitnessLeaf {e : ℕ} {R : (Fin n → ℕ) → Prop}
      (hwit : ∀ v : Fin n → ℕ, R v → hasTimeWitness (2 ^ e) p (fun i => v i % (2 ^ e * p))) :
      PrimeLiftTree n p e R
  | wshiftLeaf {e : ℕ} {R : (Fin n → ℕ) → Prop}
      (hws : ∀ v : Fin n → ℕ, R v → hasWeightedShift n (2 ^ e) p (fun i => v i % (2 ^ e * p))) :
      PrimeLiftTree n p e R
  | extProperLeaf {e : ℕ} {R : (Fin n → ℕ) → Prop}
      (hext : ∀ v : Fin n → ℕ, R v → isWExtProper (2 ^ e) p (fun i => v i % (2 ^ e * p))) :
      PrimeLiftTree n p e R
  | branchNode {e e' : ℕ} {R : (Fin n → ℕ) → Prop} {ι : Type*} [Fintype ι]
      (children : ι → (Fin n → ℕ) → Prop)
      (hcov : ∀ v : Fin n → ℕ, R v → ∃ c : ι, children c v)
      (hsub : ∀ c : ι, PrimeLiftTree n p e' (children c)) :
      PrimeLiftTree n p e R

/-- Helper: a primitive injective positive counterexample `v` with `∀ i, ¬ p ∣ v i` cannot be
`isWExtProper ell p` modulo `ell * p`. -/
theorem not_isWExtProper_mod_of_counterexample
    {n ell p : ℕ} (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hprim : speedGcd v = 1) (_hnd : ∀ i, ¬ p ∣ v i) (hnot : ¬ HasLR v) :
    ¬ isWExtProper ell p (fun i => v i % (ell * p)) := by
  intro hext
  let r : Fin n → ℕ := fun i => v i % (ell * p)
  rcases hext with ((hgcd | hwit) | ⟨d, hd_prime, hd_dvd, h1, h2, h3⟩) |
      ⟨d, hd2, hd_dvd, ⟨i0, hi0⟩, hsum⟩
  · obtain ⟨i, hi⟩ := hgcd
    have hne := gcd_gcdExcept_mod_ne_one hi
    have hg2 := two_le_gcdExcept_of_gcd_ne_one hell hp hpos (by omega) hne
    have Hn1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
      have h := Hprev (n - 1) (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [← Nat.cast_add_one, Nat.cast_inj, Nat.sub_add_cancel (by omega)]
      simpa [hcast] using h
    exact hnot (hasLR_of_gcdExcept_moving hn Hn1 hinj hpos hprim hg2)
  · have hwit' : hasTimeWitness ell p v := by
      obtain ⟨t, ht, hd⟩ := hwit
      refine ⟨t, ht, fun i => ?_⟩
      have := hd i
      rwa [← distToInt_mod_level t (v i) ell p] at this
    exact hnot (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos hell hp) hwit')
  · have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    rw [← hfilt_eq] at h1 h2 h3
    exact hnot (hasLR_of_few_exceptions hd_prime hinj hpos h1 h2 h3 (Hprev _ (by omega)))
  · have hfilt_eq : (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i) =
        (Finset.univ.filter fun i : Fin n => ¬ d ∣ r i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact (dvd_mod_iff_of_dvd hd_dvd).not.symm
    have hD_ne : ∃ i : Fin n, d ∣ v i :=
      ⟨i0, (dvd_mod_iff_of_dvd hd_dvd).mp hi0⟩
    have hE_ne : ∃ i : Fin n, ¬ d ∣ v i := by
      by_contra hall
      push Not at hall
      have hd_g : d ∣ speedGcd v := Finset.dvd_gcd fun i _ => hall i
      rw [hprim] at hd_g
      have := Nat.le_of_dvd (by omega) hd_g
      omega
    have hsum' : ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
        Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) < d := by
      rw [hfilt_eq]
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hsum
      have hgcd_eq : Nat.gcd (v i) d = Nat.gcd (r i) d :=
        (gcd_mod_eq_of_dvd hd_dvd).symm
      rw [hgcd_eq]
    have hE_pos : 1 ≤ (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card := by
      obtain ⟨j0, hj0⟩ := hE_ne
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩)
    exact hnot (hasLR_of_weightedShift hd2 hinj hpos hD_ne hE_ne hsum' (Hprev _ (by omega)))

/-- **Soundness of `PrimeLiftTree`:**
If `PrimeLiftTree n p e R` holds, then no primitive injective positive counterexample `v`
with `∀ i, ¬ p ∣ v i` can satisfy `R v`. -/
theorem primeLiftTree_sound
    {n p e : ℕ} {R : (Fin n → ℕ) → Prop}
    (htree : PrimeLiftTree n p e R)
    (hn : 3 ≤ n) (hp : 0 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hprim : speedGcd v = 1) (hnd : ∀ i, ¬ p ∣ v i) (hnot : ¬ HasLR v) :
    ¬ R v := by
  induction htree with
  | divLeaf d hd hdiv =>
    intro hRv
    have hd_dvd_g : d ∣ speedGcd v := Finset.dvd_gcd fun i _ => hdiv v hRv i
    rw [hprim] at hd_dvd_g
    have := Nat.dvd_one.mp hd_dvd_g
    omega
  | timeWitnessLeaf hwit =>
    intro hRv
    have hext : isWExtProper (2 ^ _) p (fun i => v i % (2 ^ _ * p)) :=
      Or.inl (Or.inl (Or.inr (hwit v hRv)))
    exact not_isWExtProper_mod_of_counterexample hn (by positivity) hp Hprev
      hinj hpos hprim hnd hnot hext
  | wshiftLeaf hws =>
    intro hRv
    have hext : isWExtProper (2 ^ _) p (fun i => v i % (2 ^ _ * p)) :=
      Or.inr (hws v hRv)
    exact not_isWExtProper_mod_of_counterexample hn (by positivity) hp Hprev
      hinj hpos hprim hnd hnot hext
  | extProperLeaf hext =>
    intro hRv
    exact not_isWExtProper_mod_of_counterexample hn (by positivity) hp Hprev
      hinj hpos hprim hnd hnot (hext v hRv)
  | branchNode children hcov _ ih =>
    intro hRv
    obtain ⟨c, hc⟩ := hcov v hRv
    exact ih c hc

/-! ### §4  Theorem H Hybrid Bridge to `LonelyRunner.dvd_speedProd` -/

/-- **Hybrid Route Prime Gate (`lr_hybrid` soundness):**
If `n ≥ 3`, `p` is an odd prime, all smaller cases `< n` hold, and for a partition threshold `s₀`:
* every minimal level-1 cover `C ⊆ foldedUniv p` in the **census half** (`s₀ < C.card ≤ n`) is
  closed by a `PrimeLiftTree` (e.g., streaming dyadic SAT-lifting of `n`-covers), AND
* every minimal level-1 cover `C ⊆ foldedUniv p` in the **tree half** (`C.card ≤ s₀`) is closed
  by a `PrimeLiftTree` (canonical-parent dyadic lift tree),
then every injective positive counterexample `v : Fin n → ℕ` satisfies `p ∣ speedProd v`. -/
theorem dvd_speedProd_of_hybrid_partition
    {n p : ℕ} (s₀ : ℕ) (hn : 3 ≤ n) (hp : p.Prime) (hp2 : 2 < p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcensus : ∀ C : Finset ℕ, C ⊆ foldedUniv p →
      WeightedGain.IsMinCover (coverSetSub n p) C → s₀ < C.card → C.card ≤ n →
      ∃ e : ℕ, PrimeLiftTree n p e (fun v => C ⊆ foldedSupport p v))
    (htree : ∀ C : Finset ℕ, C ⊆ foldedUniv p →
      WeightedGain.IsMinCover (coverSetSub n p) C → C.card ≤ s₀ →
      ∃ e : ℕ, PrimeLiftTree n p e (fun v => C ⊆ foldedSupport p v))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hnot (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ∀ i, ¬ p ∣ v' i := fun i hpi => by
    apply hnd
    have hprod : speedProd v = g ^ n * speedProd v' := by
      have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]
    rw [hprod]
    exact dvd_mul_of_dvd_right (dvd_speedProd hpi) _
  have hno1 : ¬ hasTimeWitness 1 p v' := fun hwit =>
    hnot' (hasLR_of_hasTimeWitness (by omega) (by simpa using hp.pos) hwit)
  obtain ⟨C, hC_sub, hC_univ, hC_min, hC_card, hpart⟩ :=
    theoremH_s0_partition s₀ Nat.one_pos hp hp2 hnd' hno1
  rcases hpart with ⟨hgt, _⟩ | hle
  · obtain ⟨e, ht⟩ := hcensus C hC_univ hC_min hgt hC_card
    exact primeLiftTree_sound ht hn hp.pos Hprev hinj' hpos' hprim hnd' hnot' hC_sub
  · obtain ⟨e, ht⟩ := htree C hC_univ hC_min hle
    exact primeLiftTree_sound ht hn hp.pos Hprev hinj' hpos' hprim hnd' hnot' hC_sub

/-! ### §5  Band-1 `DyadicHorn` + `PrimeLiftTree` Bridge to `LonelyRunner.dvd_speedProd` -/

/-- The negation-closed mod-`2q` image `{±(v_i : ZMod (2q))}` of a speed tuple `v : Fin n → ℕ`. -/
def negClosedMod2q {n : ℕ} (q : ℕ) (v : Fin n → ℕ) : Finset (ZMod (2 * q)) :=
  Finset.univ.image (fun i => (v i : ZMod (2 * q))) ∪
  Finset.univ.image (fun i => -(v i : ZMod (2 * q)))

theorem negClosedMod2q_neg {n q : ℕ} (v : Fin n → ℕ) :
    ∀ w ∈ negClosedMod2q q v, -w ∈ negClosedMod2q q v := by
  intro w hw
  rcases Finset.mem_union.mp hw with h1 | h2
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
    rw [neg_neg]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem negClosedMod2q_unit {n q : ℕ} (hq : 0 < q) {v : Fin n → ℕ}
    (hnd : ∀ i, ¬ q ∣ v i) :
    ∀ w ∈ negClosedMod2q q v, w.val % q ≠ 0 := by
  have : NeZero (2 * q) := ⟨by omega⟩
  intro w hw h0
  rcases Finset.mem_union.mp hw with h1 | h2
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    have hm : ((v i : ZMod (2 * q)).val) % q = v i % q := by
      rw [ZMod.val_natCast]
      exact Nat.mod_mod_of_dvd (v i) ⟨2, mul_comm 2 q⟩
    rw [hm] at h0
    exact hnd i (Nat.dvd_of_mod_eq_zero h0)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
    have hq_dvd_neg : (q : ZMod (2 * q)) ∣ -(v i : ZMod (2 * q)) := by
      have hdiv : q ∣ (-(v i : ZMod (2 * q))).val := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨m, hm⟩ := hdiv
      refine ⟨(m : ZMod (2 * q)), ?_⟩
      have hcast := congrArg (fun k : ℕ => (k : ZMod (2 * q))) hm
      simpa [ZMod.natCast_zmod_val, Nat.cast_mul] using hcast
    have hq_dvd_pos : (q : ZMod (2 * q)) ∣ (v i : ZMod (2 * q)) := by
      obtain ⟨m, hm⟩ := hq_dvd_neg
      refine ⟨-m, ?_⟩
      have hneg := congrArg Neg.neg hm
      simpa [neg_neg, mul_neg] using hneg
    obtain ⟨m, hm⟩ := hq_dvd_pos
    have hmod_eq : v i % q = 0 := by
      have hval := congrArg ZMod.val hm
      rw [ZMod.val_natCast] at hval
      have h1 : (v i % (2 * q)) % q = ((q : ZMod (2 * q)) * m).val % q := by rw [hval]
      rw [Nat.mod_mod_of_dvd (v i) ⟨2, mul_comm 2 q⟩] at h1
      have h2 : ((q : ZMod (2 * q)) * m).val % q = 0 := by
        rw [ZMod.val_mul, ZMod.val_natCast]
        have hq_lt : q < 2 * q := by omega
        rw [Nat.mod_eq_of_lt hq_lt, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 q⟩]
        exact Nat.mul_mod_right q m.val
      exact h1.trans h2
    exact hnd i (Nat.dvd_of_mod_eq_zero hmod_eq)

/-- If `v : Fin n → ℕ` has no time witness at level `2 * q`, then `negClosedMod2q q v` blocks
every grid point `j / (2q)` (`blocksModTwoMul n q (negClosedMod2q q v)`). -/
theorem blocksModTwoMul_of_not_hasTimeWitness {n q : ℕ} (hq : 0 < q)
    {v : Fin n → ℕ} (hno : ¬ hasTimeWitness 2 q v) :
    blocksModTwoMul n q (negClosedMod2q q v) := by
  have : NeZero (2 * q) := ⟨by omega⟩
  intro j
  by_contra hnone
  push Not at hnone
  apply hno
  refine ⟨j.val, ZMod.val_lt j, fun i => ?_⟩
  have hmem : (v i : ZMod (2 * q)) ∈ negClosedMod2q q v :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hge := hnone (v i : ZMod (2 * q)) hmem
  rw [dist1_eq_distToInt, ZMod.val_natCast] at hge
  have hcast : ((v i % (2 * q) : ℕ) : ℝ) * (j.val : ℝ) / ((2 * q : ℕ) : ℝ) =
      (j.val : ℝ) * (v i % (2 * q) : ℕ) / ((2 * q : ℕ) : ℝ) := by ring
  rw [hcast, ← distToInt_mod_level j.val (v i) 2 q] at hge
  exact hge

/-- Equivalence between `speedGcd v = 1` and `DyadicHorn.IsPrimitive v`. -/
theorem isPrimitive_of_speedGcd_eq_one {n : ℕ} {v : Fin n → ℕ} (hprim : speedGcd v = 1) :
    IsPrimitive v := by
  intro d hd
  have hd_dvd : d ∣ speedGcd v := Finset.dvd_gcd fun i _ => hd i
  rw [hprim] at hd_dvd
  exact Nat.dvd_one.mp hd_dvd

/-- **Band-1 `DyadicHorn` + `PrimeLiftTree` Prime Gate (`lr_tree_pure` Band-1 soundness):**
For `n ≥ 3` and a Band-1 odd prime `q` (`n + 1 < q < 2 * (n + 1)`), if every primitive
Horn-closed mod-`2q` image `W` satisfying Proposition 2.5 (`dyadic_horn_iff`) and
`dyadic_horn_not_all_pure_even` is closed by a `PrimeLiftTree`, then every injective positive
counterexample `v : Fin n → ℕ` satisfies `q ∣ speedProd v`. -/
theorem dvd_speedProd_of_band1_horn_tree
    {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime)
    (hq_lo : n + 1 < q) (hq_hi : q < 2 * (n + 1))
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hclose : ∀ W : Finset (ZMod (2 * q)),
      (∀ w ∈ W, w.val % q ≠ 0) →
      (∀ w ∈ W, -w ∈ W) →
      (∀ x ∈ foldedUniv q, evenLift q x ∈ W ∨ oddLift q x ∈ W) →
      (hornMixedClasses q W ∪ hornPureEvenClasses q W).Nonempty →
      ((hornMixedClasses q W).Nonempty ∨ hornPureEvenClasses q W ≠ foldedUniv q) →
      (∀ x ∈ foldedUniv q,
        foldedMul q 2 x ∉ hornMixedClasses q W →
        (∀ r ∈ hornOddSteps n q, foldedMul q r x ∉ hornMixedClasses q W) →
        (∀ r ∈ hornOddSteps n q, foldedMul q r x ∈ hornPureEvenClasses q W) →
        foldedMul q 2 x ∈ hornPureEvenClasses q W) →
      ∃ e : ℕ, PrimeLiftTree n q e (fun v => negClosedMod2q q v = W))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : q ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hnot (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ∀ i, ¬ q ∣ v' i := fun i hqi => by
    apply hnd
    have hprod : speedProd v = g ^ n * speedProd v' := by
      have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]
    rw [hprod]
    exact dvd_mul_of_dvd_right (dvd_speedProd hqi) _
  have hno2 : ¬ hasTimeWitness 2 q v' := fun hwit =>
    hnot' (hasLR_of_hasTimeWitness (by omega) (Nat.mul_pos (by omega) hq.pos) hwit)
  set W := negClosedMod2q q v'
  have hW_unit := negClosedMod2q_unit hq.pos hnd'
  have hW_neg := negClosedMod2q_neg (q := q) v'
  have hblocks := blocksModTwoMul_of_not_hasTimeWitness hq.pos hno2
  obtain ⟨hcov_all, hnonempty, hhorn⟩ :=
    (dyadic_horn_iff (by omega) hq hq_lo hq_hi hW_unit hW_neg).mp hblocks
  have hnot_all_even :=
    dyadic_horn_not_all_pure_even (by omega) hq (by omega)
      (isPrimitive_of_speedGcd_eq_one hprim) hnd'
  obtain ⟨e, htree⟩ := hclose W hW_unit hW_neg hcov_all hnonempty hnot_all_even hhorn
  exact primeLiftTree_sound htree hn hq.pos Hprev hinj' hpos' hprim hnd' hnot' rfl

end HybridRoute

end LonelyRunner
