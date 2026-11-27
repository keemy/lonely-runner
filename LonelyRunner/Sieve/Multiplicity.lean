module

public import LonelyRunner.Sieve.Lifting
public import LonelyRunner.Sieve.Symmetry
public import LonelyRunner.Sieve.CompositeElim
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Level-1 Multiplicity, Private-Time Bounds, and Two-Branch Cover Decomposition

Formalizes Allikvere (`arXiv:2609.02604`) §4.1 for arbitrary `n ≥ 2` moving runners
and odd prime `p`:

* `foldedBad n p t v`: speed class `v` covers folded time class `t` mod `p`.
* `card_foldedBad_eq`: every nonzero speed class `v` covers the exact same number
  `m = (p - 1) / (n + 1)` of folded times in `{1, …, (p - 1) / 2}`.
* `exists_private_time_class` (Allikvere Lemma 4.1, Part 1): in any cover `S` of
  size `≤ s`, some `v ∈ S` privately covers at least `⌈max(0, 2h - sm) / s⌉` times.
* `exists_low_mult_private_class` (Allikvere Lemma 4.1, Part 2): for any `n`-tuple
  whose folded residues cover all `h` times using `≤ n - 1` distinct classes, when
  `(n - 1) * m < 2 * h` some class of multiplicity `≤ 2` meets the `q_{n-1}` private-time
  bound.
* `two_branch_orbit_decomp` (Allikvere Proposition 4.2): every improper tuple at level `ℓ`
  (with `Nat.Coprime ℓ p`) normalizes into either an irredundant `n`-class cover (Branch 1)
  or a one-coordinate extension of an `(n - 1)`-tuple cover (Branch 2), preserving the
  private-time lower bound on class `1`.
* `strict_level1_distinct_mod`: when `τ_n(p) ≥ n` (no cover of size `≤ n - 1`), Branch 2 is
  empty and every improper tuple normalizes to pairwise distinct residues mod `p`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Folded covering relation and exact uniform degree -/

/-- Speed class `v` covers folded time class `t` modulo `p` for `n` moving runners. -/
def foldedBad (n p t v : ℕ) : Prop :=
  (n + 1) * distToIntNat (t * v) p < p

instance (n p t v : ℕ) : Decidable (foldedBad n p t v) :=
  inferInstanceAs (Decidable ((n + 1) * distToIntNat (t * v) p < p))

/-- Folded time domain `{1, …, (p - 1) / 2}`. -/
def foldedDomain (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 ((p - 1) / 2)

/-- A set `S` of speed classes covers every folded time class in `{1, …, (p - 1) / 2}`. -/
def coversAll (n p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ t ∈ foldedDomain p, ∃ v ∈ S, foldedBad n p t v

/-- Number of folded times in `{1, …, (p - 1) / 2}` covered privately (exclusively) by `v ∈ S`. -/
def privateCount (n p : ℕ) (S : Finset ℕ) (v : ℕ) : ℕ :=
  ((foldedDomain p).filter fun t =>
    foldedBad n p t v ∧ ∀ w ∈ S, foldedBad n p t w → w = v).card

theorem foldedBad_iff_not_gap {n p t v : ℕ} (hp : 0 < p) :
    foldedBad n p t v ↔ ¬ ((1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * v / (1 * p : ℕ))) := by
  have h1p : (1 * p : ℕ) = p := one_mul p
  have hcast : ((t : ℝ) * v / (1 * p : ℕ)) = (((t * v : ℕ) : ℝ) / p) := by
    rw [h1p]; push_cast; rfl
  rw [hcast, le_distToInt_nat_div_iff n t v p hp]
  unfold foldedBad
  omega

/-- For an odd prime `p`, `distToIntNat x p ∈ {1, …, (p - 1) / 2}` whenever `¬ p ∣ x`. -/
theorem distToIntNat_mem_foldedDomain {p x : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hndvd : ¬ p ∣ x) : distToIntNat x p ∈ foldedDomain p := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hrpos : 0 < x % p := by
    by_contra h0
    have : x % p = 0 := by omega
    exact hndvd (Nat.dvd_of_mod_eq_zero this)
  have hrlt : x % p < p := Nat.mod_lt x hp.pos
  unfold distToIntNat foldedDomain
  rw [Finset.mem_Icc]
  omega

/-- Folding multiplication by a non-multiple `v` is a bijection on `{1, …, (p - 1) / 2}`. -/
theorem foldMul_bijOn {p v : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hndvd : ¬ p ∣ v) :
    Set.BijOn (fun t => distToIntNat (t * v) p) (foldedDomain p : Set ℕ) (foldedDomain p : Set ℕ) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hmaps : Set.MapsTo (fun t => distToIntNat (t * v) p)
      (foldedDomain p : Set ℕ) (foldedDomain p : Set ℕ) := by
    intro t ht
    rw [Finset.mem_coe] at ht ⊢
    have ht' := Finset.mem_Icc.mp ht
    have hndvd_t : ¬ p ∣ t := fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
    have hndvd_tv : ¬ p ∣ t * v := fun h =>
      (hp.dvd_mul.mp h).elim hndvd_t hndvd
    exact distToIntNat_mem_foldedDomain hp hp2 hndvd_tv
  have hinj : Set.InjOn (fun t => distToIntNat (t * v) p) (foldedDomain p : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, foldedDomain, Finset.mem_Icc] at ht₁ ht₂
    set r₁ := (t₁ * v) % p
    set r₂ := (t₂ * v) % p
    have hr₁_lt : r₁ < p := Nat.mod_lt _ hp.pos
    have hr₂_lt : r₂ < p := Nat.mod_lt _ hp.pos
    have hmin : min r₁ (p - r₁) = min r₂ (p - r₂) := heq
    have hcases : r₁ = r₂ ∨ r₁ + r₂ = p := by omega
    rcases hcases with hr | hsum
    · -- `t₁ * v ≡ t₂ * v [MOD p]` implies `t₁ = t₂`
      have hdiff_eq : ∀ a b : ℕ, a ∈ Finset.Icc 1 ((p - 1) / 2) → b ∈ Finset.Icc 1 ((p - 1) / 2) →
          b ≤ a → (a * v) % p = (b * v) % p → a = b := by
        intro a b ha hb hle hmod
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have hdvd_diff : p ∣ (a - b) * v := by
          rw [Nat.sub_mul]
          have hle_mul : b * v ≤ a * v := Nat.mul_le_mul_right v hle
          have hsub : a * v - b * v = p * (a * v / p - b * v / p) := by
            have hd1 := Nat.div_add_mod (a * v) p
            have hd2 := Nat.div_add_mod (b * v) p
            have hqle : b * v / p ≤ a * v / p := Nat.div_le_div_right hle_mul
            have hmul : p * (a * v / p - b * v / p) = p * (a * v / p) - p * (b * v / p) :=
              Nat.mul_sub_left_distrib p _ _
            omega
          rw [hsub]
          exact dvd_mul_right p _
        have hdvd_t : p ∣ a - b := (hp.dvd_mul.mp hdvd_diff).resolve_right hndvd
        rcases Nat.eq_zero_or_pos (a - b) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd_t; omega
      rcases le_total t₂ t₁ with hle | hle
      · exact hdiff_eq t₁ t₂ (Finset.mem_Icc.mpr ht₁) (Finset.mem_Icc.mpr ht₂) hle hr
      · exact (hdiff_eq t₂ t₁ (Finset.mem_Icc.mpr ht₂) (Finset.mem_Icc.mpr ht₁) hle hr.symm).symm
    · -- `t₁ * v + t₂ * v ≡ 0 [MOD p]` is impossible since `2 ≤ t₁ + t₂ < p`
      have hdvd_sum : p ∣ (t₁ + t₂) * v := by
        rw [Nat.add_mul]
        have hd1 := Nat.div_add_mod (t₁ * v) p
        have hd2 := Nat.div_add_mod (t₂ * v) p
        have htot : t₁ * v + t₂ * v = p * (t₁ * v / p + t₂ * v / p + 1) := by
          have : p * (t₁ * v / p + t₂ * v / p + 1) = p * (t₁ * v / p) + p * (t₂ * v / p) + p := by
            ring
          omega
        rw [htot]
        exact dvd_mul_right p _
      have hdvd_t : p ∣ t₁ + t₂ := (hp.dvd_mul.mp hdvd_sum).resolve_right hndvd
      have := Nat.le_of_dvd (by omega) hdvd_t
      omega
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ (fun a ha => hmaps ha) hinj le_rfl⟩

/-- **Exact uniform coverage size:** for `1 ≤ n`, odd prime `p`, and any speed `v` with `¬ p ∣ v`,
`v` covers exactly `(p - 1) / (n + 1)` folded times in `{1, …, (p - 1) / 2}`. -/
theorem card_foldedBad_eq {n p v : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hndvd : ¬ p ∣ v) :
    ((foldedDomain p).filter fun t => foldedBad n p t v).card = (p - 1) / (n + 1) := by
  have hbij := foldMul_bijOn hp hp2 hndvd
  have hcard_eq : ((foldedDomain p).filter fun t => foldedBad n p t v).card =
      ((foldedDomain p).filter fun r => (n + 1) * r < p).card := by
    refine Finset.card_bij (fun t _ => distToIntNat (t * v) p) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨hbij.mapsTo ht.1, ht.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      exact hbij.injOn (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 heq
    · intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨t, ht, htr⟩ := hbij.surjOn hr.1
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa [foldedBad, htr] using hr.2⟩, htr⟩
  rw [hcard_eq]
  have hset : ((foldedDomain p).filter fun r => (n + 1) * r < p) =
      Finset.Icc 1 ((p - 1) / (n + 1)) := by
    ext r
    simp only [foldedDomain, Finset.mem_filter, Finset.mem_Icc]
    have hdiv_le : (p - 1) / (n + 1) ≤ (p - 1) / 2 := Nat.div_le_div_left (by omega) (by omega)
    constructor
    · rintro ⟨⟨h1, _⟩, hlt⟩
      refine ⟨h1, ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hcomm : r * (n + 1) = (n + 1) * r := mul_comm r (n + 1)
      omega
    · rintro ⟨h1, hle⟩
      refine ⟨⟨h1, le_trans hle hdiv_le⟩, ?_⟩
      have h1' : r * (n + 1) ≤ p - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hle
      have hcomm : r * (n + 1) = (n + 1) * r := mul_comm r (n + 1)
      omega
  rw [hset, Nat.card_Icc]
  exact Nat.add_sub_cancel _ 1

/-! ### Allikvere Lemma 4.1: Private-time bounds -/

/-- Fundamental double-counting inequality for a cover `S ⊆ {1, …, h}`:
`2 * h ≤ S.card * m + ∑ v ∈ S, privateCount n p S v`, where `h = (p - 1) / 2` and
`m = (p - 1) / (n + 1)`. -/
theorem two_mul_half_le_card_mul_add_sum_private {n p : ℕ} (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hp2 : 2 < p) {S : Finset ℕ}
    (hS : S ⊆ foldedDomain p) (hcov : coversAll n p S) :
    2 * ((p - 1) / 2) ≤ S.card * ((p - 1) / (n + 1)) + ∑ v ∈ S, privateCount n p S v := by
  let h := (p - 1) / 2
  let m := (p - 1) / (n + 1)
  let deg : ℕ → ℕ := fun t => (S.filter fun v => foldedBad n p t v).card
  let privTimes : Finset ℕ := (foldedDomain p).filter fun t => deg t = 1
  -- Step 1: Double-count `∑ t, deg t = S.card * m`.
  have hdouble : ∑ t ∈ foldedDomain p, deg t = S.card * m := by
    calc ∑ t ∈ foldedDomain p, deg t
        = ∑ t ∈ foldedDomain p, ∑ v ∈ S, if foldedBad n p t v then 1 else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [deg, Finset.card_filter]
      _ = ∑ v ∈ S, ∑ t ∈ foldedDomain p, if foldedBad n p t v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ S, ((foldedDomain p).filter fun t => foldedBad n p t v).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Finset.card_filter]
      _ = ∑ _v ∈ S, m := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := Finset.mem_Icc.mp (hS hv)
          have hndvd : ¬ p ∣ v := fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega
          exact card_foldedBad_eq hn hp hp2 hndvd
      _ = S.card * m := by simp
  -- Step 2: Every `t ∈ foldedDomain p` satisfies `2 ≤ deg t + (if deg t = 1 then 1 else 0)`.
  have hpt : ∀ t ∈ foldedDomain p, 2 ≤ deg t + (if deg t = 1 then 1 else 0) := by
    intro t ht
    obtain ⟨v, hvS, hbad⟩ := hcov t ht
    have hdeg_pos : 1 ≤ deg t :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hbad⟩⟩
    by_cases h1 : deg t = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]; omega
  have hsum_ge : 2 * h ≤ S.card * m + privTimes.card := by
    have hcard_dom : (foldedDomain p).card = h := by
      unfold foldedDomain; rw [Nat.card_Icc]; omega
    calc 2 * h
        = ∑ _t ∈ foldedDomain p, 2 := by rw [Finset.sum_const, hcard_dom, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ foldedDomain p, (deg t + if deg t = 1 then 1 else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ t ∈ foldedDomain p, deg t) + ∑ t ∈ foldedDomain p, if deg t = 1 then 1 else 0 :=
          Finset.sum_add_distrib
      _ = S.card * m + privTimes.card := by
          rw [hdouble]; simp only [privTimes, Finset.card_filter]
  -- Step 3: `privTimes.card = ∑ v ∈ S, privateCount n p S v`.
  have hpriv_eq : privTimes.card = ∑ v ∈ S, privateCount n p S v := by
    have hiff : ∀ t ∈ foldedDomain p, ∀ v ∈ S,
        (foldedBad n p t v ∧ ∀ w ∈ S, foldedBad n p t w → w = v) ↔
        (deg t = 1 ∧ foldedBad n p t v) := by
      intro t _ v hvS
      constructor
      · rintro ⟨hbad, huniq⟩
        refine ⟨?_, hbad⟩
        have hset : S.filter (fun w => foldedBad n p t w) = {v} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hwS, hwb⟩ => huniq w hwS hwb, fun h => h ▸ ⟨hvS, hbad⟩⟩
        simp [deg, hset]
      · rintro ⟨hdeg1, hbad⟩
        refine ⟨hbad, fun w hwS hwb => ?_⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdeg1
        have hvx : v = x := by
          have : v ∈ S.filter (fun z => foldedBad n p t z) := Finset.mem_filter.mpr ⟨hvS, hbad⟩
          rw [hx, Finset.mem_singleton] at this; exact this
        have hwx : w = x := by
          have : w ∈ S.filter (fun z => foldedBad n p t z) := Finset.mem_filter.mpr ⟨hwS, hwb⟩
          rw [hx, Finset.mem_singleton] at this; exact this
        rw [hwx, hvx]
    calc privTimes.card
        = ∑ t ∈ foldedDomain p, if deg t = 1 then 1 else 0 := by
          simp only [privTimes, Finset.card_filter]
      _ = ∑ t ∈ foldedDomain p, ∑ v ∈ S,
            if foldedBad n p t v ∧ ∀ w ∈ S, foldedBad n p t w → w = v then 1 else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          by_cases h1 : deg t = 1
          · simp only [h1, ↓reduceIte]
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
            have hx_mem : x ∈ S.filter (fun z => foldedBad n p t z) := by rw [hx]; simp
            obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx_mem
            rw [Finset.sum_eq_single x]
            · have hx_cond : foldedBad n p t x ∧ ∀ w ∈ S, foldedBad n p t w → w = x :=
                (hiff t ht x hxS).mpr ⟨h1, hxb⟩
              split_ifs
              rfl
            · intro y hyS hyx
              have hy_not : ¬ (foldedBad n p t y ∧ ∀ w ∈ S, foldedBad n p t w → w = y) := by
                intro hy_cond
                have hyb := ((hiff t ht y hyS).mp hy_cond).2
                have : y ∈ S.filter (fun z => foldedBad n p t z) := Finset.mem_filter.mpr ⟨hyS, hyb⟩
                rw [hx, Finset.mem_singleton] at this
                exact hyx this
              simp only [hy_not, ↓reduceIte]
            · intro hx_nmem; exact absurd hxS hx_nmem
          · simp only [h1, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun v hvS => ?_
            have hv_not : ¬ (foldedBad n p t v ∧ ∀ w ∈ S, foldedBad n p t w → w = v) :=
              fun hcond => h1 ((hiff t ht v hvS).mp hcond).1
            simp only [hv_not, ↓reduceIte]
      _ = ∑ v ∈ S, ∑ t ∈ foldedDomain p,
            if foldedBad n p t v ∧ ∀ w ∈ S, foldedBad n p t w → w = v then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ v ∈ S, privateCount n p S v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [privateCount, Finset.card_filter]
  dsimp only [h, m] at hsum_ge
  omega

/-- **Allikvere Lemma 4.1 (Part 1 — Private-time bound):**
In any cover `S ⊆ {1, …, (p - 1) / 2}` of size `≤ s`, some speed class `v ∈ S` covers
at least `q_s = ⌈max(0, 2h - sm) / s⌉` folded times privately
(stated division-free as `2 * h ≤ s * m + s * privateCount n p S v`). -/
theorem exists_private_time_class {n p s : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    {S : Finset ℕ} (hS : S ⊆ foldedDomain p) (hcard : S.card ≤ s) (hcov : coversAll n p S) :
    ∃ v ∈ S, 2 * ((p - 1) / 2) ≤ s * ((p - 1) / (n + 1)) + s * privateCount n p S v := by
  have hS_ne : S.Nonempty := by
    have h1mem : 1 ∈ foldedDomain p := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    obtain ⟨v, hvS, _⟩ := hcov 1 h1mem
    exact ⟨v, hvS⟩
  have hbase := two_mul_half_le_card_mul_add_sum_private hn hp hp2 hS hcov
  by_contra hnone
  have hlt : ∀ v ∈ S, s * ((p - 1) / (n + 1)) + s * privateCount n p S v < 2 * ((p - 1) / 2) := by
    intro v hv
    by_contra hge
    exact hnone ⟨v, hv, by omega⟩
  have hsum_lt : ∑ v ∈ S, (s * ((p - 1) / (n + 1)) + s * privateCount n p S v) <
      ∑ _v ∈ S, (2 * ((p - 1) / 2)) := Finset.sum_lt_sum_of_nonempty hS_ne hlt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul] at hsum_lt
  have hmul_base : S.card * (2 * ((p - 1) / 2)) ≤
      S.card * (S.card * ((p - 1) / (n + 1)) + ∑ v ∈ S, privateCount n p S v) :=
    Nat.mul_le_mul_left S.card hbase
  have hle_s : S.card * (S.card * ((p - 1) / (n + 1)) + ∑ v ∈ S, privateCount n p S v) ≤
      S.card * (s * ((p - 1) / (n + 1))) + s * ∑ v ∈ S, privateCount n p S v := by
    have h1 : S.card * (S.card * ((p - 1) / (n + 1))) ≤ S.card * (s * ((p - 1) / (n + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)
    have h2 : S.card * ∑ v ∈ S, privateCount n p S v ≤ s * ∑ v ∈ S, privateCount n p S v :=
      Nat.mul_le_mul_right _ hcard
    rw [Nat.mul_add]
    omega
  omega

/-- **Allikvere Lemma 4.1 (Part 2 — Multiplicity-≤-2 refinement):**
If `f : Fin n → ℕ` maps into `{1, …, (p - 1) / 2}`, its image `S` covers all folded times
using at most `n - 1` distinct classes, and `(n - 1) * m < 2 * h`, then there exists a class
`v ∈ S` with multiplicity `≤ 2` and `2 * h ≤ (n - 1) * m + (n - 1) * privateCount n p S v`. -/
theorem exists_low_mult_private_class {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p) (hp2 : 2 < p)
    {f : Fin n → ℕ} (hf : ∀ i, f i ∈ foldedDomain p)
    (hcard : (Finset.univ.image f).card ≤ n - 1)
    (hcov : coversAll n p (Finset.univ.image f))
    (hmargin : (n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2)) :
    ∃ v ∈ Finset.univ.image f,
      (Finset.univ.filter fun i => f i = v).card ≤ 2 ∧
      2 * ((p - 1) / 2) ≤ (n - 1) * ((p - 1) / (n + 1)) +
        (n - 1) * privateCount n p (Finset.univ.image f) v := by
  set S := Finset.univ.image f
  have hS_sub : S ⊆ foldedDomain p := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hf i
  let mult : ℕ → ℕ := fun v => (Finset.univ.filter fun i => f i = v).card
  let H := S.filter fun v => 3 ≤ mult v
  let L := S.filter fun v => mult v ≤ 2
  have hS_part : ∀ g : ℕ → ℕ, ∑ v ∈ S, g v = (∑ v ∈ L, g v) + ∑ v ∈ H, g v := by
    intro g
    have hdisj : Disjoint L H := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2; omega
    have hunion : L ∪ H = S := by
      ext v
      simp only [L, H, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        by_cases h3 : 3 ≤ mult v
        · exact Or.inr ⟨hv, h3⟩
        · exact Or.inl ⟨hv, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hcard_part : S.card = L.card + H.card := by
    simpa using hS_part (fun _ => 1)
  have hsum_mult : ∑ v ∈ S, mult v = n := by
    calc ∑ v ∈ S, mult v
        = ∑ v ∈ S, (Finset.univ.filter fun i => f i = v).card := rfl
      _ = (Finset.univ : Finset (Fin n)).card := by
          rw [← Finset.card_eq_sum_card_image f Finset.univ]
      _ = n := by simp
  have hL_ge : L.card ≤ ∑ v ∈ L, mult v := by
    calc L.card = ∑ _v ∈ L, 1 := by simp
      _ ≤ ∑ v ∈ L, mult v := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hH_ge : 3 * H.card ≤ ∑ v ∈ H, mult v := by
    calc 3 * H.card = ∑ _v ∈ H, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ H, mult v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  have hSH_le : S.card + H.card ≤ n - 1 := by
    have h1 : S.card + 2 * H.card ≤ n := by
      have := hS_part mult
      omega
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · omega
    · omega
  -- Upper bound private times of `H` by `H.card * m`.
  have hpriv_le_m : ∀ v ∈ S, privateCount n p S v ≤ (p - 1) / (n + 1) := by
    intro v hv
    have hv' := Finset.mem_Icc.mp (hS_sub hv)
    have hndvd : ¬ p ∣ v := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    calc privateCount n p S v
        ≤ ((foldedDomain p).filter fun t => foldedBad n p t v).card :=
          Finset.card_le_card fun t ht =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.1⟩
      _ = (p - 1) / (n + 1) := card_foldedBad_eq (by omega) hp hp2 hndvd
  have hH_priv : ∑ v ∈ H, privateCount n p S v ≤ H.card * ((p - 1) / (n + 1)) := by
    calc ∑ v ∈ H, privateCount n p S v
        ≤ ∑ _v ∈ H, ((p - 1) / (n + 1)) :=
          Finset.sum_le_sum fun v hv => hpriv_le_m v (Finset.mem_filter.mp hv).1
      _ = H.card * ((p - 1) / (n + 1)) := by simp
  have hbase := two_mul_half_le_card_mul_add_sum_private (by omega) hp hp2 hS_sub hcov
  rw [hS_part (privateCount n p S)] at hbase
  have hL_priv_lb : 2 * ((p - 1) / 2) ≤
      (n - 1) * ((p - 1) / (n + 1)) + ∑ v ∈ L, privateCount n p S v := by
    have h1 : (S.card + H.card) * ((p - 1) / (n + 1)) ≤ (n - 1) * ((p - 1) / (n + 1)) :=
      Nat.mul_le_mul_right _ hSH_le
    rw [Nat.add_mul] at h1
    omega
  have hL_ne : L.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, Nat.add_zero] at hL_priv_lb
    omega
  have hL_le : L.card ≤ n - 1 := by omega
  by_contra hnone
  have hlt : ∀ v ∈ L,
      (n - 1) * ((p - 1) / (n + 1)) + (n - 1) * privateCount n p S v < 2 * ((p - 1) / 2) := by
    intro v hv
    have ⟨hvS, hmv⟩ := Finset.mem_filter.mp hv
    by_contra hge
    exact hnone ⟨v, hvS, hmv, by omega⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hL_ne hlt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul] at hsum_lt
  have hmul_lb : L.card * (2 * ((p - 1) / 2)) ≤
      L.card * ((n - 1) * ((p - 1) / (n + 1)) + ∑ v ∈ L, privateCount n p S v) :=
    Nat.mul_le_mul_left L.card hL_priv_lb
  have hle_n1 : L.card * ((n - 1) * ((p - 1) / (n + 1)) + ∑ v ∈ L, privateCount n p S v) ≤
      L.card * ((n - 1) * ((p - 1) / (n + 1))) + (n - 1) * ∑ v ∈ L, privateCount n p S v := by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hL_le) _
  omega

/-! ### Invariance of `foldedBad` and `privateCount` under unit scaling + sign folding -/

/-- Fold a residue `x` modulo `p` into `{1, …, (p - 1) / 2}` via `x ↦ distToIntNat x p`. -/
theorem foldedBad_distToIntNat {n p t x : ℕ} (hp : 0 < p) :
    foldedBad n p t (distToIntNat x p) ↔ foldedBad n p t x := by
  unfold foldedBad distToIntNat
  set r := x % p
  have hrlt : r < p := Nat.mod_lt x hp
  have hmod : distToIntNat (t * x) p = distToIntNat (t * r) p := by
    rw [← distToIntNat_mod (t * x) p, ← distToIntNat_mod (t * r) p]
    congr 1; simp [r, Nat.mul_mod]
  change (n + 1) * distToIntNat (t * min r (p - r)) p < p ↔ (n + 1) * distToIntNat (t * x) p < p
  rw [hmod]
  by_cases hle : r ≤ p - r
  · rw [min_eq_left hle]
  · rw [min_eq_right (by omega)]
    rw [distToIntNat_neg_mod t r p hp hrlt]

/-- Scaling a set of speed classes by a unit `a` (and folding back into `{1, …, h}`)
preserves `privateCount`. -/
theorem privateCount_unitFold {n p a : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (ha : ¬ p ∣ a) {S : Finset ℕ} (hS : S ⊆ foldedDomain p) {v : ℕ} (hv : v ∈ S) :
    privateCount n p (S.image fun x => distToIntNat (a * x) p) (distToIntNat (a * v) p) =
      privateCount n p S v := by
  have hbij_t := foldMul_bijOn hp hp2 ha
  have hfold_bad_eq : ∀ t x : ℕ,
      foldedBad n p t (distToIntNat (a * x) p) ↔ foldedBad n p (distToIntNat (t * a) p) x := by
    intro t x
    rw [foldedBad_distToIntNat hp.pos]
    unfold foldedBad
    have h1 : distToIntNat (t * (a * x)) p = distToIntNat (distToIntNat (t * a) p * x) p := by
      have hcomm : t * (a * x) = (t * a) * x := (mul_assoc t a x).symm
      rw [hcomm]
      have h2 := (foldedBad_distToIntNat (n := n) (p := p) (t := x) (x := t * a) hp.pos)
      -- Direct equality of `distToIntNat`:
      set r := (t * a) % p
      have hrlt : r < p := Nat.mod_lt _ hp.pos
      have hm1 : distToIntNat ((t * a) * x) p = distToIntNat (r * x) p := by
        rw [← distToIntNat_mod ((t * a) * x) p, ← distToIntNat_mod (r * x) p]
        congr 1; simp [r, Nat.mul_mod]
      rw [hm1]
      have hfold_r : distToIntNat (t * a) p = min r (p - r) := rfl
      rw [hfold_r]
      by_cases hle : r ≤ p - r
      · rw [min_eq_left hle]
      · rw [min_eq_right (by omega)]
        exact (distToIntNat_symm_time r x p hp.pos hrlt).symm
    rw [h1]
  have hbij_s := foldMul_bijOn hp hp2 ha
  have hinj_a : Set.InjOn (fun x => distToIntNat (a * x) p) (foldedDomain p : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    rw [Nat.mul_comm a x₁, Nat.mul_comm a x₂] at heq
    exact hbij_s.injOn hx₁ hx₂ heq
  unfold privateCount
  refine Finset.card_bij (fun t _ => distToIntNat (t * a) p) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨hbij_t.mapsTo ht.1, (hfold_bad_eq t v).mp ht.2.1, fun w hwS hwb => ?_⟩
    have hwb' : foldedBad n p t (distToIntNat (a * w) p) := (hfold_bad_eq t w).mpr hwb
    have heq := ht.2.2 (distToIntNat (a * w) p) (Finset.mem_image_of_mem _ hwS) hwb'
    exact hinj_a (hS hwS) (hS hv) heq
  · intro t₁ ht₁ t₂ ht₂ heq
    exact hbij_t.injOn (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 heq
  · intro t' ht'
    rw [Finset.mem_filter] at ht'
    obtain ⟨t, ht_dom, hteq⟩ := hbij_t.surjOn ht'.1
    dsimp only at hteq
    refine ⟨t, Finset.mem_filter.mpr ⟨ht_dom, ?_, ?_⟩, hteq⟩
    · rw [hfold_bad_eq, hteq]; exact ht'.2.1
    · intro w' hw'_im hwb'
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hw'_im
      rw [hfold_bad_eq, hteq] at hwb'
      rw [ht'.2.2 w hwS hwb']

/-! ### Allikvere Proposition 4.2: Two-branch level-1 orbit decomposition -/

/-- Helper: if `u ∈ I(n, ell, p)` and `∀ i, u i % p ∈ foldedDomain p`, then the folded
residue set `S = image (· % p) univ` covers every folded time in `foldedDomain p`. -/
theorem coversAll_of_isImproper {n ell p : ℕ} (hell : 0 < ell) (hp : Nat.Prime p) (hp2 : 2 < p)
    {u : Fin n → ℕ} (hu : isImproper ell p u) :
    coversAll n p (Finset.univ.image fun i => u i % p) := by
  have hu1 : isImproper 1 p (fun i => u i % (1 * p)) := by
    have hmul : isImproper (ell * 1) p u := by simpa [mul_one] using hu
    exact isImproper_of_mod Nat.one_pos hp.pos hell hmul
  intro t ht
  by_contra hnone
  have hgood : ∀ i : Fin n, (1 : ℝ) / (n + 1) ≤ distToInt ((t : ℝ) * (u i % (1 * p) : ℕ) / (1 * p : ℕ)) := by
    intro i
    by_contra hng
    have hbad : foldedBad n p t (u i % p) := by
      have h1 := (foldedBad_iff_not_gap (n := n) (p := p) (t := t) (v := u i % p) hp.pos).mpr
      simpa [one_mul] using h1 (by simpa [one_mul] using hng)
    exact hnone ⟨u i % p, Finset.mem_image_of_mem _ (Finset.mem_univ i), hbad⟩
  have ht_lt : t < 1 * p := by
    have := Finset.mem_Icc.mp ht; rw [one_mul]; omega
  exact (isImproper_iff.mp hu1).2.2 ⟨t, ht_lt, hgood⟩

/-- Helper: given `u ∈ I(n, ell, p)` with `∀ i, u i % p ∈ foldedDomain p`, unit-scale `u`
so that `u i₀ % p` moves to `1` and sign-flip back into `foldedDomain p`, preserving
`isImproper ell p` and computing the exact new mod-`p` residue `distToIntNat (a * (u i % p)) p`. -/
theorem normalize_at_index {n ell p : ℕ} (hell : 0 < ell) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop : Nat.Coprime ell p) {u : Fin n → ℕ} (hu : isImproper ell p u) (i₀ : Fin n) :
    ∃ (a : ℕ) (u' : Fin n → ℕ),
      ¬ p ∣ a ∧ isImproper ell p u' ∧
      u' i₀ % p = 1 ∧
      (∀ i : Fin n, u' i % p = distToIntNat (a * (u i % p)) p) ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hcop_u0 : Nat.Coprime (u i₀) p :=
    (hp.coprime_iff_not_dvd.mpr (hu.1 i₀).2).symm
  obtain ⟨a, ha_cop, ha_one⟩ := exists_unit_mul_mod_eq_one (by omega) hcop hcop_u0
  have ha_ndvd : ¬ p ∣ a := by
    have hcop_ap : Nat.Coprime a p := ha_cop.coprime_dvd_right (dvd_mul_left p ell)
    exact fun h => hp.not_dvd_one (hcop_ap.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)
  let u1 := unitScale ell p a u
  have hu1 : isImproper ell p u1 := isImproper_unitScale hell hp.pos ha_cop hu
  have hu1_mod : ∀ i : Fin n, u1 i % p = (a * (u i % p)) % p := by
    intro i
    change ((a * u i) % (ell * p)) % p = (a * (u i % p)) % p
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell), Nat.mul_mod_mod]
  let flip : Fin n → Bool := fun i => decide ((p - 1) / 2 < u1 i % p)
  let u2 := signFlip ell p flip u1
  have hu2 : isImproper ell p u2 := isImproper_signFlip flip hu1
  have hu2_mod : ∀ i : Fin n, u2 i % p = distToIntNat (a * (u i % p)) p := by
    intro i
    have hBi := hu1.1 i
    have hrlt : u1 i % p < p := Nat.mod_lt _ hp.pos
    have hfold : (if flip i then ell * p - u1 i else u1 i) % p =
        min (u1 i % p) (p - u1 i % p) := by
      by_cases hgt : (p - 1) / 2 < u1 i % p
      · have hfi : flip i = true := by simp [flip, hgt]
        simp only [hfi, ↓reduceIte]
        rw [sub_mod_prime hBi]
        omega
      · have hfi : flip i = false := by simp [flip, hgt]
        simp only [hfi, Bool.false_eq_true, ↓reduceIte]
        omega
    change (if flip i then ell * p - u1 i else u1 i) % p = _
    rw [hfold, hu1_mod i]
    rfl
  refine ⟨a, u2, ha_ndvd, hu2, ?_, hu2_mod, ?_⟩
  · rw [hu2_mod i₀]
    have h1 : (a * (u i₀ % p)) % p = 1 := by
      rw [← hu1_mod i₀]
      change ((a * u i₀) % (ell * p)) % p = 1
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell)]
      exact ha_one
    unfold distToIntNat
    rw [h1]
    omega
  · intro i
    rw [hu2_mod i]
    have hndvd_ui : ¬ p ∣ u i % p := fun h => by
      have hm := Nat.mod_eq_zero_of_dvd h
      rw [Nat.mod_mod] at hm
      exact (hu.1 i).2 (Nat.dvd_of_mod_eq_zero hm)
    have hndvd_mul : ¬ p ∣ a * (u i % p) := fun h =>
      (hp.dvd_mul.mp h).elim ha_ndvd hndvd_ui
    exact distToIntNat_mem_foldedDomain hp hp2 hndvd_mul

/-- **Allikvere Proposition 4.2 (Two-branch level-1 orbit decomposition):**
For `n ≥ 2`, `0 < ell`, odd prime `p` with `Nat.Coprime ell p`, and any `u ∈ I(n, ell, p)`,
`I(n, ell, p)` contains a normalized representative `u'` with `u' 0 % p = 1` and
`∀ i, u' i % p ∈ foldedDomain p` falling into one of two branches:
* **Branch 1 (Irredundant `n`-class cover):** all `n` mod-`p` residues are pairwise distinct,
  and class `1` meets the `q_n` private-time bound `2h ≤ n*m + n*privateCount S' 1`.
* **Branch 2 (Smaller-cover extension):** the first `n - 1` coordinates already cover all `h`
  folded times, class `1` meets the `q_{n-1}` private-time bound
  `2h ≤ (n - 1)*m + (n - 1)*privateCount S' 1`, and when `(n - 1)*m < 2*h` class `1` occurs
  uniquely among the first `n - 1` coordinates. -/
theorem two_branch_orbit_decomp {n ell p : ℕ} (hn : 2 ≤ n) (hell : 0 < ell)
    (hp : Nat.Prime p) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    {u : Fin n → ℕ} (hu : isImproper ell p u) :
    (∃ u' : Fin n → ℕ, isImproper ell p u' ∧
      u' ⟨0, by omega⟩ % p = 1 ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) ∧
      Function.Injective (fun i : Fin n => u' i % p) ∧
      2 * ((p - 1) / 2) ≤ n * ((p - 1) / (n + 1)) +
        n * privateCount n p (Finset.univ.image fun i => u' i % p) 1) ∨
    (∃ u' : Fin n → ℕ, isImproper ell p u' ∧
      u' ⟨0, by omega⟩ % p = 1 ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) ∧
      coversAll n p ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) ∧
      2 * ((p - 1) / 2) ≤ (n - 1) * ((p - 1) / (n + 1)) +
        (n - 1) * privateCount n p (Finset.univ.image fun i => u' i % p) 1 ∧
      ((n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2) →
        ∀ i : Fin n, i.val < n - 1 → u' i % p = 1 → i = ⟨0, by omega⟩)) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  -- Step 1: Sign-flip `u` so all mod-`p` residues lie in `foldedDomain p`.
  let flip0 : Fin n → Bool := fun i => decide ((p - 1) / 2 < u i % p)
  let u1 := signFlip ell p flip0 u
  have hu1 : isImproper ell p u1 := isImproper_signFlip flip0 hu
  have hu1_dom : ∀ i : Fin n, u1 i % p ∈ foldedDomain p := by
    intro i
    have hBi := hu.1 i
    have hrpos : 0 < u i % p := by
      by_contra h0
      have : u i % p = 0 := by omega
      exact hBi.2 (Nat.dvd_of_mod_eq_zero this)
    have hrlt : u i % p < p := Nat.mod_lt _ hp.pos
    unfold foldedDomain; rw [Finset.mem_Icc]
    change 1 ≤ (if flip0 i then ell * p - u i else u i) % p ∧
      (if flip0 i then ell * p - u i else u i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u i % p
    · have hfi : flip0 i = true := by simp [flip0, hgt]
      simp only [hfi, ↓reduceIte]
      rw [sub_mod_prime hBi]; omega
    · have hfi : flip0 i = false := by simp [flip0, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]; omega
  let f : Fin n → ℕ := fun i => u1 i % p
  set S := Finset.univ.image f
  have hS_sub : S ⊆ foldedDomain p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hu1_dom i
  have hcov : coversAll n p S := coversAll_of_isImproper hell hp hp2 hu1
  have hS_le_n : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  rcases Nat.eq_or_lt_of_le hS_le_n with hS_eq | hS_lt
  · -- Branch 1: `S.card = n` (all `n` folded residues are distinct)
    left
    obtain ⟨v, hvS, hpriv_v⟩ := exists_private_time_class (by omega) hp hp2 hS_sub hS_le_n hcov
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hvS
    obtain ⟨a, u2, ha_ndvd, hu2, hu2_i₀, hu2_mod, hu2_dom⟩ :=
      normalize_at_index hell hp hp2 hcop hu1 i₀
    let σ := Equiv.swap (⟨0, by omega⟩ : Fin n) i₀
    let u3 := u2 ∘ σ
    have hu3 : isImproper ell p u3 := isImproper_comp_perm σ hu2
    have hbij_a := foldMul_bijOn hp hp2 ha_ndvd
    have hinj_a : Set.InjOn (fun x => distToIntNat (a * x) p) (foldedDomain p : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      rw [Nat.mul_comm a x₁, Nat.mul_comm a x₂] at heq
      exact hbij_a.injOn hx₁ hx₂ heq
    have hinj_f : Function.Injective f := by
      have hcard_eq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
        simpa using hS_eq
      intro i j hij
      exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ i) (Finset.mem_univ j) hij
    have himg_u3 : (Finset.univ.image fun i => u3 i % p) =
        S.image (fun x => distToIntNat (a * x) p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨f (σ i), ⟨σ i, rfl⟩, (hu2_mod (σ i)).symm⟩
      · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
        exact ⟨σ.symm j, by simpa [u3, f] using hu2_mod j⟩
    have hv_to_one : distToIntNat (a * v) p = 1 := by
      rw [← hi₀, ← hu2_mod i₀, hu2_i₀]
    refine ⟨u3, hu3, ?_, fun i => hu2_dom (σ i), ?_, ?_⟩
    · show u2 (σ ⟨0, by omega⟩) % p = 1
      rw [Equiv.swap_apply_left]; exact hu2_i₀
    · intro i j hij
      have h1 : distToIntNat (a * f (σ i)) p = distToIntNat (a * f (σ j)) p := by
        simpa [u3, f, hu2_mod] using hij
      exact σ.injective (hinj_f (hinj_a (hu1_dom (σ i)) (hu1_dom (σ j)) h1))
    · have hpc : privateCount n p (Finset.univ.image fun i => u3 i % p) 1 =
          privateCount n p S v := by
        rw [himg_u3, ← hv_to_one, privateCount_unitFold hp hp2 ha_ndvd hS_sub hvS]
      rw [hpc]
      exact hpriv_v
  · -- Branch 2: `S.card ≤ n - 1`
    right
    have hS_le : S.card ≤ n - 1 := by omega
    -- Choose an anchor index `i₀` and a removable duplicate index `i_rem ≠ i₀`
    -- such that removing `i_rem` preserves the image `S`.
    have hex_pair : ∃ (v : ℕ) (i₀ i_rem : Fin n),
        v ∈ S ∧ f i₀ = v ∧ i_rem ≠ i₀ ∧
        (∃ j : Fin n, j ≠ i_rem ∧ f j = f i_rem) ∧
        2 * ((p - 1) / 2) ≤ (n - 1) * ((p - 1) / (n + 1)) + (n - 1) * privateCount n p S v ∧
        ((n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2) →
          ∀ j : Fin n, j ≠ i_rem → f j = v → j = i₀) := by
      by_cases hmargin : (n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2)
      · obtain ⟨v, hvS, hmult_v, hpriv_v⟩ :=
          exists_low_mult_private_class (f := f) hn hp hp2 hu1_dom hS_le hcov hmargin
        obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hvS
        by_cases hm2 : 2 ≤ (Finset.univ.filter fun i => f i = v).card
        · have hgt1 : 1 < (Finset.univ.filter fun i => f i = v).card := by omega
          obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
          have h1 : f j₁ = v := (Finset.mem_filter.mp hj₁).2
          have h2 : f j₂ = v := (Finset.mem_filter.mp hj₂).2
          refine ⟨v, j₁, j₂, hvS, h1, hne.symm, ⟨j₁, hne, by rw [h1, h2]⟩, hpriv_v, ?_⟩
          intro _ j hj_ne hjv
          have hsub : {j₁, j₂} ⊆ Finset.univ.filter (fun i => f i = v) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hcard2 : ({j₁, j₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
          have heq_set : Finset.univ.filter (fun i => f i = v) = {j₁, j₂} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hj_mem : j ∈ ({j₁, j₂} : Finset (Fin n)) := by
            rw [← heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          exact hj_mem.resolve_right hj_ne
        · -- `mult v = 1`, so find another repeated coordinate pair `(j₁, j₂)`
          have hnot_inj : ¬ Function.Injective f := fun hinj => by
            have hc := Finset.card_image_of_injective Finset.univ hinj
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            change S.card = n at hc
            omega
          unfold Function.Injective at hnot_inj
          push Not at hnot_inj
          obtain ⟨j₁, j₂, hfeq, hjne⟩ := hnot_inj
          have hv_uniq : ∀ j : Fin n, f j = v → j = i₀ := by
            intro j hjv
            have hle1 : (Finset.univ.filter fun i => f i = v).card ≤ 1 := by omega
            have hi₀m : i₀ ∈ Finset.univ.filter (fun i => f i = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
            have hjm : j ∈ Finset.univ.filter (fun i => f i = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩
            exact Finset.card_le_one.mp hle1 j hjm i₀ hi₀m
          have hj₂_ne_i₀ : j₂ ≠ i₀ := by
            intro heq
            subst heq
            exact hjne (hv_uniq j₁ (hfeq.trans hi₀))
          refine ⟨v, i₀, j₂, hvS, hi₀, hj₂_ne_i₀, ⟨j₁, hjne, hfeq⟩, hpriv_v, ?_⟩
          intro _ j _ hjv
          exact hv_uniq j hjv
      · -- Margin already holds trivially (`2h ≤ (n-1)m`), just pick any duplicate pair
        have hnot_inj : ¬ Function.Injective f := fun hinj => by
          have hc := Finset.card_image_of_injective Finset.univ hinj
          simp only [Finset.card_univ, Fintype.card_fin] at hc
          change S.card = n at hc
          omega
        unfold Function.Injective at hnot_inj
        push Not at hnot_inj
        obtain ⟨j₁, j₂, hfeq, hjne⟩ := hnot_inj
        refine ⟨f j₁, j₁, j₂, Finset.mem_image_of_mem f (Finset.mem_univ j₁), rfl, hjne.symm,
          ⟨j₁, hjne, hfeq⟩, by omega, fun hm => absurd hm hmargin⟩
    obtain ⟨v, i₀, i_rem, hvS, hi₀, hirem_ne, ⟨j_dup, hjdup_ne, hjdup_eq⟩, hpriv_v, huniq_v⟩ :=
      hex_pair
    -- Normalize `u1` at `i₀`, then permute `i₀ ↦ 0` and `i_rem ↦ n - 1`.
    obtain ⟨a, u2, ha_ndvd, hu2, hu2_i₀, hu2_mod, hu2_dom⟩ :=
      normalize_at_index hell hp hp2 hcop hu1 i₀
    -- Build permutation `σ : Fin n ≃ Fin n` sending `0 ↦ i₀` and `n - 1 ↦ i_rem`.
    let idx0 : Fin n := ⟨0, by omega⟩
    let idxLast : Fin n := ⟨n - 1, by omega⟩
    have h0_ne_last : idx0 ≠ idxLast := fun h => by
      have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
    let σ1 := Equiv.swap idx0 i₀
    let i_rem1 := σ1.symm i_rem
    have hi_rem1_ne_0 : i_rem1 ≠ idx0 := by
      intro h
      have : σ1 i_rem1 = σ1 idx0 := congrArg σ1 h
      rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
      exact hirem_ne this
    let σ2 := Equiv.swap idxLast i_rem1
    let σ := σ2.trans σ1
    have hσ0 : σ idx0 = i₀ := by
      change σ1 (σ2 idx0) = i₀
      rw [Equiv.swap_apply_of_ne_of_ne h0_ne_last hi_rem1_ne_0.symm]
      exact Equiv.swap_apply_left _ _
    have hσLast : σ idxLast = i_rem := by
      change σ1 (σ2 idxLast) = i_rem
      rw [Equiv.swap_apply_left]
      exact Equiv.apply_symm_apply σ1 i_rem
    let u3 := u2 ∘ σ
    have hu3 : isImproper ell p u3 := isImproper_comp_perm σ hu2
    have hbij_a := foldMul_bijOn hp hp2 ha_ndvd
    have hinj_a : Set.InjOn (fun x => distToIntNat (a * x) p) (foldedDomain p : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      rw [Nat.mul_comm a x₁, Nat.mul_comm a x₂] at heq
      exact hbij_a.injOn hx₁ hx₂ heq
    have himg_u3 : (Finset.univ.image fun i => u3 i % p) =
        S.image (fun x => distToIntNat (a * x) p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨f (σ i), ⟨σ i, rfl⟩, (hu2_mod (σ i)).symm⟩
      · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
        exact ⟨σ.symm j, by simpa [u3, f] using hu2_mod j⟩
    have himg_pref_eq : ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image
        fun i => u3 i % p) = (Finset.univ.image fun i => u3 i % p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases hlt : i.val < n - 1
        · exact ⟨i, hlt, rfl⟩
        · have hi_last : i = idxLast := Fin.ext (by dsimp [idxLast]; omega)
          subst hi_last
          refine ⟨σ.symm j_dup, ?_, ?_⟩
          · by_contra hge
            have hlast : σ.symm j_dup = idxLast := Fin.ext (by dsimp [idxLast]; omega)
            have : j_dup = i_rem := by
              calc j_dup = σ (σ.symm j_dup) := (Equiv.apply_symm_apply σ j_dup).symm
                _ = σ idxLast := by rw [hlast]
                _ = i_rem := hσLast
            exact hjdup_ne this
          · show u2 (σ (σ.symm j_dup)) % p = u2 (σ idxLast) % p
            rw [Equiv.apply_symm_apply, hσLast, hu2_mod j_dup, hu2_mod i_rem]
            change distToIntNat (a * f j_dup) p = distToIntNat (a * f i_rem) p
            rw [hjdup_eq]
    have hv_to_one : distToIntNat (a * v) p = 1 := by
      rw [← hi₀, ← hu2_mod i₀, hu2_i₀]
    refine ⟨u3, hu3, ?_, fun i => hu2_dom (σ i), ?_, ?_, ?_⟩
    · show u2 (σ idx0) % p = 1
      rw [hσ0]; exact hu2_i₀
    · rw [himg_pref_eq]
      exact coversAll_of_isImproper hell hp hp2 hu3
    · have hpc : privateCount n p (Finset.univ.image fun i => u3 i % p) 1 =
          privateCount n p S v := by
        rw [himg_u3, ← hv_to_one, privateCount_unitFold hp hp2 ha_ndvd hS_sub hvS]
      rw [hpc]
      exact hpriv_v
    · intro hmargin i hi_lt hi_one
      have hσi_ne : σ i ≠ i_rem := by
        intro heq
        have : i = idxLast := σ.injective (heq.trans hσLast.symm)
        have : i.val = n - 1 := congrArg Fin.val this
        omega
      have hfi_eq : f (σ i) = v := by
        have h1 : distToIntNat (a * f (σ i)) p = distToIntNat (a * v) p := by
          rw [hv_to_one]
          simpa [u3, f, hu2_mod] using hi_one
        exact hinj_a (hu1_dom (σ i)) (hS_sub hvS) h1
      have hσi_eq : σ i = i₀ := huniq_v hmargin (σ i) hσi_ne hfi_eq
      exact σ.injective (hσi_eq.trans hσ0.symm)

/-- **Strict level-1 corollary (`τ_n(p) ≥ n`):** if no set of at most `n - 1` speed classes
covers `foldedDomain p`, then every `(n, ell, p)`-improper tuple normalizes into Branch 1
(pairwise distinct folded mod-`p` residues with `u' 0 % p = 1` and the `q_n` private-time bound). -/
theorem strict_level1_distinct_mod {n ell p : ℕ} (hn : 2 ≤ n) (hell : 0 < ell)
    (hp : Nat.Prime p) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    (hstrict : ∀ S : Finset ℕ, S ⊆ foldedDomain p → S.card ≤ n - 1 → ¬ coversAll n p S)
    {u : Fin n → ℕ} (hu : isImproper ell p u) :
    ∃ u' : Fin n → ℕ, isImproper ell p u' ∧
      u' ⟨0, by omega⟩ % p = 1 ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) ∧
      Function.Injective (fun i : Fin n => u' i % p) ∧
      2 * ((p - 1) / 2) ≤ n * ((p - 1) / (n + 1)) +
        n * privateCount n p (Finset.univ.image fun i => u' i % p) 1 := by
  rcases two_branch_orbit_decomp hn hell hp hp2 hcop hu with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨u', _, _, hdom, hcov, _, _⟩ := h2
    set S_pref := (Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p
    have hsub : S_pref ⊆ foldedDomain p := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hdom i
    have hcard : S_pref.card ≤ n - 1 := by
      calc S_pref.card
          ≤ (Finset.univ.filter fun i : Fin n => i.val < n - 1).card := Finset.card_image_le
        _ = n - 1 := by
            have hbij : (Finset.univ.filter fun i : Fin n => i.val < n - 1).card =
                (Finset.range (n - 1)).card := by
              refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro k hk
                have hkl := Finset.mem_range.mp hk
                exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩
            rw [hbij, Finset.card_range]
    exact hstrict S_pref hsub hcard hcov

/-! ### Extended-improper two-branch (same orbit, `isExtImproper`) -/

/-- `normalize_at_index` for `isExtImproper` (unit-scale + sign-flip preserve extended properness). -/
theorem normalize_at_index_ext {n ell p : ℕ} (hell : 0 < ell) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop : Nat.Coprime ell p) {u : Fin n → ℕ} (hu : isExtImproper ell p u) (i₀ : Fin n) :
    ∃ (a : ℕ) (u' : Fin n → ℕ),
      ¬ p ∣ a ∧ isExtImproper ell p u' ∧
      u' i₀ % p = 1 ∧
      (∀ i : Fin n, u' i % p = distToIntNat (a * (u i % p)) p) ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hcop_u0 : Nat.Coprime (u i₀) p :=
    (hp.coprime_iff_not_dvd.mpr (hu.1 i₀).2).symm
  obtain ⟨a, ha_cop, ha_one⟩ := exists_unit_mul_mod_eq_one (by omega) hcop hcop_u0
  have ha_ndvd : ¬ p ∣ a := by
    have hcop_ap : Nat.Coprime a p := ha_cop.coprime_dvd_right (dvd_mul_left p ell)
    exact fun h => hp.not_dvd_one (hcop_ap.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)
  let u1 := unitScale ell p a u
  have hu1 : isExtImproper ell p u1 := isExtImproper_unitScale hell hp.pos ha_cop hu
  have hu1_mod : ∀ i : Fin n, u1 i % p = (a * (u i % p)) % p := by
    intro i
    change ((a * u i) % (ell * p)) % p = (a * (u i % p)) % p
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell), Nat.mul_mod_mod]
  let flip : Fin n → Bool := fun i => decide ((p - 1) / 2 < u1 i % p)
  let u2 := signFlip ell p flip u1
  have hu2 : isExtImproper ell p u2 := isExtImproper_signFlip flip hu1
  have hu2_mod : ∀ i : Fin n, u2 i % p = distToIntNat (a * (u i % p)) p := by
    intro i
    have hBi := hu1.1 i
    have hfold : (if flip i then ell * p - u1 i else u1 i) % p =
        min (u1 i % p) (p - u1 i % p) := by
      by_cases hgt : (p - 1) / 2 < u1 i % p
      · have hfi : flip i = true := by simp [flip, hgt]
        simp only [hfi, ↓reduceIte]
        rw [sub_mod_prime hBi]
        omega
      · have hfi : flip i = false := by simp [flip, hgt]
        simp only [hfi, Bool.false_eq_true, ↓reduceIte]
        omega
    change (if flip i then ell * p - u1 i else u1 i) % p = _
    rw [hfold, hu1_mod i]
    rfl
  refine ⟨a, u2, ha_ndvd, hu2, ?_, hu2_mod, ?_⟩
  · rw [hu2_mod i₀]
    have h1 : (a * (u i₀ % p)) % p = 1 := by
      rw [← hu1_mod i₀]
      change ((a * u i₀) % (ell * p)) % p = 1
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p ell)]
      exact ha_one
    unfold distToIntNat
    rw [h1]
    omega
  · intro i
    rw [hu2_mod i]
    have hndvd_ui : ¬ p ∣ u i % p := fun h => by
      have hm := Nat.mod_eq_zero_of_dvd h
      rw [Nat.mod_mod] at hm
      exact (hu.1 i).2 (Nat.dvd_of_mod_eq_zero hm)
    have hndvd_mul : ¬ p ∣ a * (u i % p) := fun h =>
      (hp.dvd_mul.mp h).elim ha_ndvd hndvd_ui
    exact distToIntNat_mem_foldedDomain hp hp2 hndvd_mul

/-- **Proposition 4.2 for `isExtImproper`:** same two branches, extended properness preserved. -/
theorem two_branch_orbit_decomp_ext {n ell p : ℕ} (hn : 2 ≤ n) (hell : 0 < ell)
    (hp : Nat.Prime p) (hp2 : 2 < p) (hcop : Nat.Coprime ell p)
    {u : Fin n → ℕ} (hu : isExtImproper ell p u) :
    (∃ u' : Fin n → ℕ, isExtImproper ell p u' ∧
      u' ⟨0, by omega⟩ % p = 1 ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) ∧
      Function.Injective (fun i : Fin n => u' i % p) ∧
      2 * ((p - 1) / 2) ≤ n * ((p - 1) / (n + 1)) +
        n * privateCount n p (Finset.univ.image fun i => u' i % p) 1) ∨
    (∃ u' : Fin n → ℕ, isExtImproper ell p u' ∧
      u' ⟨0, by omega⟩ % p = 1 ∧
      (∀ i : Fin n, u' i % p ∈ foldedDomain p) ∧
      coversAll n p ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image fun i => u' i % p) ∧
      2 * ((p - 1) / 2) ≤ (n - 1) * ((p - 1) / (n + 1)) +
        (n - 1) * privateCount n p (Finset.univ.image fun i => u' i % p) 1 ∧
      ((n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2) →
        ∀ i : Fin n, i.val < n - 1 → u' i % p = 1 → i = ⟨0, by omega⟩)) := by
  have himp := isImproper_of_isExtImproper hu
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  let flip0 : Fin n → Bool := fun i => decide ((p - 1) / 2 < u i % p)
  let u1 := signFlip ell p flip0 u
  have hu1 : isExtImproper ell p u1 := isExtImproper_signFlip flip0 hu
  have hu1_imp : isImproper ell p u1 := isImproper_of_isExtImproper hu1
  have hu1_dom : ∀ i : Fin n, u1 i % p ∈ foldedDomain p := by
    intro i
    have hBi := himp.1 i
    have hrpos : 0 < u i % p := by
      by_contra h0
      have : u i % p = 0 := by omega
      exact hBi.2 (Nat.dvd_of_mod_eq_zero this)
    have hrlt : u i % p < p := Nat.mod_lt _ hp.pos
    unfold foldedDomain; rw [Finset.mem_Icc]
    change 1 ≤ (if flip0 i then ell * p - u i else u i) % p ∧
      (if flip0 i then ell * p - u i else u i) % p ≤ (p - 1) / 2
    by_cases hgt : (p - 1) / 2 < u i % p
    · have hfi : flip0 i = true := by simp [flip0, hgt]
      simp only [hfi, ↓reduceIte]
      rw [sub_mod_prime hBi]; omega
    · have hfi : flip0 i = false := by simp [flip0, hgt]
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]; omega
  let f : Fin n → ℕ := fun i => u1 i % p
  set S := Finset.univ.image f
  have hS_sub : S ⊆ foldedDomain p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hu1_dom i
  have hcov : coversAll n p S := coversAll_of_isImproper hell hp hp2 hu1_imp
  have hS_le_n : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  rcases Nat.eq_or_lt_of_le hS_le_n with hS_eq | hS_lt
  · left
    obtain ⟨v, hvS, hpriv_v⟩ := exists_private_time_class (by omega) hp hp2 hS_sub hS_le_n hcov
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hvS
    obtain ⟨a, u2, ha_ndvd, hu2, hu2_i₀, hu2_mod, hu2_dom⟩ :=
      normalize_at_index_ext hell hp hp2 hcop hu1 i₀
    let σ := Equiv.swap (⟨0, by omega⟩ : Fin n) i₀
    let u3 := u2 ∘ σ
    have hu3 : isExtImproper ell p u3 := isExtImproper_comp_perm σ hu2
    have hbij_a := foldMul_bijOn hp hp2 ha_ndvd
    have hinj_a : Set.InjOn (fun x => distToIntNat (a * x) p) (foldedDomain p : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      rw [Nat.mul_comm a x₁, Nat.mul_comm a x₂] at heq
      exact hbij_a.injOn hx₁ hx₂ heq
    have hinj_f : Function.Injective f := by
      have hcard_eq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
        simpa using hS_eq
      intro i j hij
      exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ i) (Finset.mem_univ j) hij
    have himg_u3 : (Finset.univ.image fun i => u3 i % p) =
        S.image (fun x => distToIntNat (a * x) p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨f (σ i), ⟨σ i, rfl⟩, (hu2_mod (σ i)).symm⟩
      · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
        exact ⟨σ.symm j, by simpa [u3, f] using hu2_mod j⟩
    have hv_to_one : distToIntNat (a * v) p = 1 := by
      rw [← hi₀, ← hu2_mod i₀, hu2_i₀]
    refine ⟨u3, hu3, ?_, fun i => hu2_dom (σ i), ?_, ?_⟩
    · show u2 (σ ⟨0, by omega⟩) % p = 1
      rw [Equiv.swap_apply_left]; exact hu2_i₀
    · intro i j hij
      have h1 : distToIntNat (a * f (σ i)) p = distToIntNat (a * f (σ j)) p := by
        simpa [u3, f, hu2_mod] using hij
      exact σ.injective (hinj_f (hinj_a (hu1_dom (σ i)) (hu1_dom (σ j)) h1))
    · have hpc : privateCount n p (Finset.univ.image fun i => u3 i % p) 1 =
          privateCount n p S v := by
        rw [himg_u3, ← hv_to_one, privateCount_unitFold hp hp2 ha_ndvd hS_sub hvS]
      rw [hpc]
      exact hpriv_v
  · right
    have hS_le : S.card ≤ n - 1 := by omega
    have hex_pair : ∃ (v : ℕ) (i₀ i_rem : Fin n),
        v ∈ S ∧ f i₀ = v ∧ i_rem ≠ i₀ ∧
        (∃ j : Fin n, j ≠ i_rem ∧ f j = f i_rem) ∧
        2 * ((p - 1) / 2) ≤ (n - 1) * ((p - 1) / (n + 1)) + (n - 1) * privateCount n p S v ∧
        ((n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2) →
          ∀ j : Fin n, j ≠ i_rem → f j = v → j = i₀) := by
      by_cases hmargin : (n - 1) * ((p - 1) / (n + 1)) < 2 * ((p - 1) / 2)
      · obtain ⟨v, hvS, hmult_v, hpriv_v⟩ :=
          exists_low_mult_private_class (f := f) hn hp hp2 hu1_dom hS_le hcov hmargin
        obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hvS
        by_cases hm2 : 2 ≤ (Finset.univ.filter fun i => f i = v).card
        · have hgt1 : 1 < (Finset.univ.filter fun i => f i = v).card := by omega
          obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
          have h1 : f j₁ = v := (Finset.mem_filter.mp hj₁).2
          have h2 : f j₂ = v := (Finset.mem_filter.mp hj₂).2
          refine ⟨v, j₁, j₂, hvS, h1, hne.symm, ⟨j₁, hne, by rw [h1, h2]⟩, hpriv_v, ?_⟩
          intro _ j hj_ne hjv
          have hsub : {j₁, j₂} ⊆ Finset.univ.filter (fun i => f i = v) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hcard2 : ({j₁, j₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
          have heq_set : Finset.univ.filter (fun i => f i = v) = {j₁, j₂} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hj_mem : j ∈ ({j₁, j₂} : Finset (Fin n)) := by
            rw [← heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          exact hj_mem.resolve_right hj_ne
        · have hnot_inj : ¬ Function.Injective f := fun hinj => by
            have hc := Finset.card_image_of_injective Finset.univ hinj
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            change S.card = n at hc
            omega
          unfold Function.Injective at hnot_inj
          push Not at hnot_inj
          obtain ⟨j₁, j₂, hfeq, hjne⟩ := hnot_inj
          have hv_uniq : ∀ j : Fin n, f j = v → j = i₀ := by
            intro j hjv
            have hle1 : (Finset.univ.filter fun i => f i = v).card ≤ 1 := by omega
            have hi₀m : i₀ ∈ Finset.univ.filter (fun i => f i = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
            have hjm : j ∈ Finset.univ.filter (fun i => f i = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩
            exact Finset.card_le_one.mp hle1 j hjm i₀ hi₀m
          have hj₂_ne_i₀ : j₂ ≠ i₀ := by
            intro heq
            subst heq
            exact hjne (hv_uniq j₁ (hfeq.trans hi₀))
          refine ⟨v, i₀, j₂, hvS, hi₀, hj₂_ne_i₀, ⟨j₁, hjne, hfeq⟩, hpriv_v, ?_⟩
          intro _ j _ hjv
          exact hv_uniq j hjv
      · have hnot_inj : ¬ Function.Injective f := fun hinj => by
          have hc := Finset.card_image_of_injective Finset.univ hinj
          simp only [Finset.card_univ, Fintype.card_fin] at hc
          change S.card = n at hc
          omega
        unfold Function.Injective at hnot_inj
        push Not at hnot_inj
        obtain ⟨j₁, j₂, hfeq, hjne⟩ := hnot_inj
        refine ⟨f j₁, j₁, j₂, Finset.mem_image_of_mem f (Finset.mem_univ j₁), rfl, hjne.symm,
          ⟨j₁, hjne, hfeq⟩, by omega, fun hm => absurd hm hmargin⟩
    obtain ⟨v, i₀, i_rem, hvS, hi₀, hirem_ne, ⟨j_dup, hjdup_ne, hjdup_eq⟩, hpriv_v, huniq_v⟩ :=
      hex_pair
    obtain ⟨a, u2, ha_ndvd, hu2, hu2_i₀, hu2_mod, hu2_dom⟩ :=
      normalize_at_index_ext hell hp hp2 hcop hu1 i₀
    let idx0 : Fin n := ⟨0, by omega⟩
    let idxLast : Fin n := ⟨n - 1, by omega⟩
    have h0_ne_last : idx0 ≠ idxLast := fun h => by
      have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
    let σ1 := Equiv.swap idx0 i₀
    let i_rem1 := σ1.symm i_rem
    have hi_rem1_ne_0 : i_rem1 ≠ idx0 := by
      intro h
      have : σ1 i_rem1 = σ1 idx0 := congrArg σ1 h
      rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
      exact hirem_ne this
    let σ2 := Equiv.swap idxLast i_rem1
    let σ := σ2.trans σ1
    have hσ0 : σ idx0 = i₀ := by
      change σ1 (σ2 idx0) = i₀
      rw [Equiv.swap_apply_of_ne_of_ne h0_ne_last hi_rem1_ne_0.symm]
      exact Equiv.swap_apply_left _ _
    have hσLast : σ idxLast = i_rem := by
      change σ1 (σ2 idxLast) = i_rem
      rw [Equiv.swap_apply_left]
      exact Equiv.apply_symm_apply σ1 i_rem
    let u3 := u2 ∘ σ
    have hu3 : isExtImproper ell p u3 := isExtImproper_comp_perm σ hu2
    have hbij_a := foldMul_bijOn hp hp2 ha_ndvd
    have hinj_a : Set.InjOn (fun x => distToIntNat (a * x) p) (foldedDomain p : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      rw [Nat.mul_comm a x₁, Nat.mul_comm a x₂] at heq
      exact hbij_a.injOn hx₁ hx₂ heq
    have himg_u3 : (Finset.univ.image fun i => u3 i % p) =
        S.image (fun x => distToIntNat (a * x) p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨f (σ i), ⟨σ i, rfl⟩, (hu2_mod (σ i)).symm⟩
      · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
        exact ⟨σ.symm j, by simpa [u3, f] using hu2_mod j⟩
    have himg_pref_eq : ((Finset.univ.filter fun i : Fin n => i.val < n - 1).image
        fun i => u3 i % p) = (Finset.univ.image fun i => u3 i % p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases hlt : i.val < n - 1
        · exact ⟨i, hlt, rfl⟩
        · have hi_last : i = idxLast := Fin.ext (by dsimp [idxLast]; omega)
          subst hi_last
          refine ⟨σ.symm j_dup, ?_, ?_⟩
          · by_contra hge
            have hlast : σ.symm j_dup = idxLast := Fin.ext (by dsimp [idxLast]; omega)
            have : j_dup = i_rem := by
              calc j_dup = σ (σ.symm j_dup) := (Equiv.apply_symm_apply σ j_dup).symm
                _ = σ idxLast := by rw [hlast]
                _ = i_rem := hσLast
            exact hjdup_ne this
          · show u2 (σ (σ.symm j_dup)) % p = u2 (σ idxLast) % p
            rw [Equiv.apply_symm_apply, hσLast, hu2_mod j_dup, hu2_mod i_rem]
            change distToIntNat (a * f j_dup) p = distToIntNat (a * f i_rem) p
            rw [hjdup_eq]
    have hv_to_one : distToIntNat (a * v) p = 1 := by
      rw [← hi₀, ← hu2_mod i₀, hu2_i₀]
    refine ⟨u3, hu3, ?_, fun i => hu2_dom (σ i), ?_, ?_, ?_⟩
    · show u2 (σ idx0) % p = 1
      rw [hσ0]; exact hu2_i₀
    · rw [himg_pref_eq]
      exact coversAll_of_isImproper hell hp hp2 (isImproper_of_isExtImproper hu3)
    · have hpc : privateCount n p (Finset.univ.image fun i => u3 i % p) 1 =
          privateCount n p S v := by
        rw [himg_u3, ← hv_to_one, privateCount_unitFold hp hp2 ha_ndvd hS_sub hvS]
      rw [hpc]
      exact hpriv_v
    · intro hmargin i hi_lt hi_one
      have hσi_ne : σ i ≠ i_rem := by
        intro heq
        have : i = idxLast := σ.injective (heq.trans hσLast.symm)
        have : i.val = n - 1 := congrArg Fin.val this
        omega
      have hfi_eq : f (σ i) = v := by
        have h1 : distToIntNat (a * f (σ i)) p = distToIntNat (a * v) p := by
          rw [hv_to_one]
          simpa [u3, f, hu2_mod] using hi_one
        exact hinj_a (hu1_dom (σ i)) (hS_sub hvS) h1
      have hσi_eq : σ i = i₀ := huniq_v hmargin (σ i) hσi_ne hfi_eq
      exact σ.injective (hσi_eq.trans hσ0.symm)

end LonelyRunner
