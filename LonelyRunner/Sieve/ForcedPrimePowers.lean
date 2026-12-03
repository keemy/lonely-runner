module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.PrimeGate
public import LonelyRunner.Sieve.WeightedShiftC2
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Forced Prime-Power Divisors (`ForcedPrimePowers`)

Adapts the `LiftTree` / `checkLiftTree` p-adic lifting certificate framework and
forced-divisor reductions from David H. Silver's MIT-licensed
`github.com/silverdavi/lonely-runner` (`lean/LRC17/LonelyRunner/ForcedDivisors.lean`
and `lean/LRC17/LonelyRunner/CertCheckers.lean` §2) to this repository's exact types:
`HasLR`, `LonelyRunnerPosInt`, `speedProd`, `speedGcd`, `baseLcm`, and
`WeightedShiftC2.hasLR_of_weightedShift`.

## Main Components

1. **First-order `LiftTree n` and kernel-checkable `checkLiftTree`:**
   Each node maintains coordinatewise `p`-adic precisions `e : Fin n → ℕ` and
   residues `w : Fin n → ℕ` (`v i ≡ w i [MOD p ^ (e i)]`):
   * `.dvd`: sum of known `p`-adic valuations is `≥ targetExp` → `p ^ targetExp ∣ speedProd v`.
   * `.witness E T`: explicit grid witness `t = T / p ^ E` refuting all lifts → `HasLR v`.
   * `.nonPrim`: every coordinate satisfies `1 ≤ e i` and `p ∣ w i`, contradicting `speedGcd v = 1`.
   * `.wshift E`: weighted-shift witness at `d = p ^ E` via `WeightedShiftC2.hasLR_of_weightedShift`.
   * `.branch coord children`: single-coordinate `p`-adic branching (`e coord ↦ e coord + 1`),
     avoiding `p ^ n` blowup per step.
2. **Soundness (`prime_pow_dvd_prod_of_checkLiftTree`):**
   Pure-kernel certificate soundness on `[propext, Classical.choice, Quot.sound]` with
   primitive reduction via `speedGcd`.
3. **Forced-divisor reductions (`forcedDivisor_of_two_three`, `D16`..`D20`):**
   Combines `baseLcm n ∣ speedProd v` (`BaseDiv.baseLcm_dvd_speedProd_of_not_hasLR`) with
   certified `2^a`, `3^b`, (`5^c`) divisibility across `k = 17..21` (`n = 16..20`).
4. **Obstruction note for `q^e > n + 1` at `n = 16..20`:**
   As verified computationally in `scripts/find_forced_divisors.py`, pure `p`-adic
   `LiftTree`s cannot close `2^5, 3^3, 5^2` (and hence `2^7, 2^8, 2^9, 3^4, 3^5`) at
   `n = 16..20` with compact trees because `1` coordinate carrying `q^{e-1}` plus
   `n - 1 ≥ 15` unit coordinates coprime to `q` defeat `.nonPrim`/`.wshift` and block
   100% of grid witnesses through `M = 2^8 = 256`, `3^4 = 81`, `5^3 = 125`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### §1 First-order computable helpers -/

/-- Check `p i = true` for all `i : Fin n` by structural recursion. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.succ_pos n⟩ && allFin n (fun i => p i.succ)

/-- Check `p i = true` for some `i : Fin n` by structural recursion. -/
def anyFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨0, Nat.succ_pos n⟩ || anyFin n (fun i => p i.succ)

/-- Compute `∑ i : Fin n, f i` by structural recursion. -/
def sumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.succ_pos n⟩ + sumFin n (fun i => f i.succ)

/-- Compute `max_{i : Fin n} f i` (or `0` when `n = 0`) by structural recursion. -/
def maxFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => max (f ⟨0, Nat.succ_pos n⟩) (maxFin n (fun i => f i.succ))

/-- Update one entry of a finite vector. -/
def updateFin {n : ℕ} {α : Type*} (f : Fin n → α) (c : Fin n) (x : α) : Fin n → α :=
  fun i => if i = c then x else f i

theorem allFin_eq_true (n : ℕ) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [allFin, true_iff]
    intro i; exact i.elim0
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ ⟨_ | j, hj⟩
      · exact h0
      · exact hs ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    · intro h
      exact ⟨h ⟨0, Nat.succ_pos n⟩, fun j => h j.succ⟩

theorem anyFin_eq_true (n : ℕ) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [anyFin, Bool.false_eq_true, false_iff]
    rintro ⟨i, _⟩; exact i.elim0
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨⟨0, Nat.succ_pos n⟩, h0⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨⟨_ | j, hj⟩, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, h⟩

theorem sumFin_eq_sum (n : ℕ) (f : Fin n → ℕ) :
    sumFin n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := by ext; simp
    rw [sumFin, ih, Fin.sum_univ_succ, h0]

theorem le_maxFin (n : ℕ) (f : Fin n → ℕ) (i : Fin n) : f i ≤ maxFin n f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rcases i with ⟨_ | j, hj⟩
    · simp only [maxFin]
      exact le_max_left _ _
    · simp only [maxFin]
      exact le_trans (ih (fun k => f k.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) (le_max_right _ _)

/-- Largest exponent `e ≤ fuel` with `p ^ e ∣ g`. -/
def maxPowDvd (p g : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    let e := maxPowDvd p g fuel
    if p ^ (e + 1) ∣ g then e + 1 else e

theorem pow_maxPowDvd_dvd (p g : ℕ) : ∀ fuel : ℕ, p ^ maxPowDvd p g fuel ∣ g
  | 0 => by simp [maxPowDvd]
  | fuel + 1 => by
    unfold maxPowDvd
    dsimp only
    split_ifs with h
    · exact h
    · exact pow_maxPowDvd_dvd p g fuel

/-- Weighted-shift cost of a single residue `x` at modulus `d`. -/
def wShiftCostSingle (n d x : ℕ) : ℕ :=
  if x % d == 0 then 0
  else
    let g := Nat.gcd x d
    g * ((2 * (d / g) - 1) / (n + 1) + 1)

theorem wShiftCostSingle_congr {n d x y : ℕ} (hmod : x ≡ y [MOD d]) :
    wShiftCostSingle n d x = wShiftCostSingle n d y := by
  have hx : x % d = y % d := hmod
  have hg : Nat.gcd x d = Nat.gcd y d := hmod.gcd_eq
  simp only [wShiftCostSingle, hx, hg]

theorem wShiftCostSingle_eq_ite (n d x : ℕ) :
    wShiftCostSingle n d x =
      if d ∣ x then 0
      else Nat.gcd x d * ((2 * (d / Nat.gcd x d) - 1) / (n + 1) + 1) := by
  unfold wShiftCostSingle
  by_cases hd : d ∣ x
  · have hm : x % d = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [hd, hm]
  · have hm : x % d ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
    simp [hd, hm]

/-! ### §2 `LiftTree` and `checkLiftTree` -/

/-- Single-coordinate `p`-adic lifting certificate tree proving `p ^ targetExp ∣ speedProd v`
for every injective positive counterexample `v : Fin n → ℕ`. -/
inductive LiftTree (n : ℕ) where
  | dvd : LiftTree n
  | witness (E T : ℕ) : LiftTree n
  | nonPrim : LiftTree n
  | wshift (E : ℕ) : LiftTree n
  | branch (coord : Fin n) (children : List (LiftTree n)) : LiftTree n

mutual
/-- Executable kernel checker for `LiftTree n` under coordinatewise `p`-adic precision `e`
and residue vector `w` (`v i ≡ w i [MOD p ^ (e i)]`). -/
def checkLiftTree (n p targetExp : ℕ) (e w : Fin n → ℕ) : LiftTree n → Bool
  | .dvd =>
    decide (targetExp ≤ sumFin n (fun i => maxPowDvd p (Nat.gcd (w i) (p ^ e i)) targetExp))
  | .witness E T =>
    decide (0 < p) && decide (0 < E) && decide (0 < T) &&
    let M := p ^ E
    allFin n fun i =>
      if E ≤ e i then
        let rem := (T * (w i % M)) % M
        decide (M ≤ (n + 1) * min rem (M - rem))
      else
        let pe := p ^ e i
        let base := w i % pe
        allFin (p ^ (E - e i)) fun j =>
          let val := base + j.1 * pe
          let rem := (T * val) % M
          decide (M ≤ (n + 1) * min rem (M - rem))
  | .nonPrim =>
    allFin n (fun i => decide (1 ≤ e i) && decide (p ∣ w i))
  | .wshift E =>
    let d := p ^ E
    decide (0 < p) && decide (2 ≤ d) &&
    anyFin n (fun i => decide (E ≤ e i) && decide (d ∣ w i)) &&
    anyFin n (fun i => decide (1 ≤ e i) && decide (¬ p ^ (min (e i) E) ∣ w i)) &&
    decide (sumFin n (fun i =>
      if E ≤ e i then wShiftCostSingle n d (w i)
      else
        let pe := p ^ e i
        let base := w i % pe
        maxFin (p ^ (E - e i)) fun j => wShiftCostSingle n d (base + j.1 * pe)) < d)
  | .branch coord children =>
    decide (0 < p) &&
    (children.length == p) &&
    checkLiftBranches n p targetExp e w coord 0 children

/-- Check every child subtree `j = idx, idx + 1, …` of a `.branch` node. -/
def checkLiftBranches (n p targetExp : ℕ) (e w : Fin n → ℕ) (coord : Fin n)
    (idx : ℕ) : List (LiftTree n) → Bool
  | [] => true
  | sub :: rest =>
    checkLiftTree n p targetExp (updateFin e coord (e coord + 1))
      (updateFin w coord (w coord % p ^ e coord + idx * p ^ e coord)) sub &&
    checkLiftBranches n p targetExp e w coord (idx + 1) rest
end

/-! ### §3 Modular Arithmetic & Soundness Proof -/

private theorem mod_lift_eq {p x y e E : ℕ} (hp : 0 < p) (hlt : e ≤ E)
    (hmod : x ≡ y [MOD p ^ e]) :
    let q := (x / p ^ e) % p ^ (E - e)
    q < p ^ (E - e) ∧ x ≡ y % p ^ e + q * p ^ e [MOD p ^ E] := by
  intro q
  have hpow_pos : 0 < p ^ (E - e) := Nat.pow_pos hp
  refine ⟨Nat.mod_lt _ hpow_pos, ?_⟩
  set pe := p ^ e
  set pm := p ^ (E - e)
  have hM : p ^ E = pe * pm := by
    rw [← pow_add, Nat.add_sub_of_le hlt]
  have hdiv1 : x = pe * (x / pe) + x % pe := (Nat.div_add_mod x pe).symm
  have hdiv2 : x / pe = pm * ((x / pe) / pm) + q := (Nat.div_add_mod (x / pe) pm).symm
  have hx_mod : x % pe = y % pe := hmod
  have hx_eq : x = p ^ E * ((x / pe) / pm) + (y % pe + q * pe) := by
    calc x = pe * (pm * ((x / pe) / pm) + q) + x % pe := by rw [← hdiv2]; exact hdiv1
      _ = (pe * pm) * ((x / pe) / pm) + (y % pe + q * pe) := by rw [hx_mod]; ring
      _ = p ^ E * ((x / pe) / pm) + (y % pe + q * pe) := by rw [← hM]
  show x % p ^ E = (y % pe + q * pe) % p ^ E
  conv_lhs => rw [hx_eq, Nat.mul_add_mod_self_left]

private theorem checkLiftBranches_get {n p targetExp : ℕ} {e w : Fin n → ℕ} {coord : Fin n} :
    ∀ (idx : ℕ) (branches : List (LiftTree n)),
      checkLiftBranches n p targetExp e w coord idx branches = true →
      ∀ (k : ℕ) (hk : k < branches.length),
        checkLiftTree n p targetExp (updateFin e coord (e coord + 1))
          (updateFin w coord (w coord % p ^ e coord + (idx + k) * p ^ e coord))
          (branches[k]'hk) = true
  | _, [], _, _, hk => by simp at hk
  | idx, sub :: rest, hbr, 0, _ => by
    unfold checkLiftBranches at hbr
    rw [Bool.and_eq_true] at hbr
    simpa [Nat.add_zero] using hbr.1
  | idx, sub :: rest, hbr, k + 1, hk => by
    unfold checkLiftBranches at hbr
    rw [Bool.and_eq_true] at hbr
    have hrec := checkLiftBranches_get (idx + 1) rest hbr.2 k (Nat.lt_of_succ_lt_succ hk)
    simpa [List.getElem_cons_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

private theorem prime_pow_dvd_prod_of_checkLiftTree_aux {n p targetExp : ℕ}
    (hp : Nat.Prime p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hprim : speedGcd v = 1) (hnot : ¬ HasLR v) :
    ∀ (t : LiftTree n) (e w : Fin n → ℕ),
      (∀ i, v i ≡ w i [MOD p ^ e i]) →
      checkLiftTree n p targetExp e w t = true →
      p ^ targetExp ∣ speedProd v
  | .dvd, e, w, hmod, ht => by
    unfold checkLiftTree at ht
    rw [decide_eq_true_eq, sumFin_eq_sum] at ht
    let exps : Fin n → ℕ := fun i => maxPowDvd p (Nat.gcd (w i) (p ^ e i)) targetExp
    have hdvd_i : ∀ i : Fin n, p ^ exps i ∣ v i := by
      intro i
      have h1 : p ^ exps i ∣ Nat.gcd (w i) (p ^ e i) :=
        pow_maxPowDvd_dvd p (Nat.gcd (w i) (p ^ e i)) targetExp
      have h2 : Nat.gcd (w i) (p ^ e i) = Nat.gcd (v i) (p ^ e i) := (hmod i).symm.gcd_eq
      rw [h2] at h1
      exact h1.trans (Nat.gcd_dvd_left (v i) (p ^ e i))
    have hprod_dvd : (∏ i : Fin n, p ^ exps i) ∣ speedProd v :=
      Finset.prod_dvd_prod_of_dvd (fun i => p ^ exps i) v (fun i _ => hdvd_i i)
    rw [Finset.prod_pow_eq_pow_sum] at hprod_dvd
    exact (Nat.pow_dvd_pow p ht).trans hprod_dvd
  | .witness E T, e, w, hmod, ht => by
    exfalso
    unfold checkLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hp0, hE0⟩, hT0⟩, hall⟩ := ht
    set M := p ^ E
    have hM0 : 0 < M := Nat.pow_pos hp0
    apply hnot
    refine ⟨(T : ℝ) / (M : ℝ), div_pos (Nat.cast_pos.mpr hT0) (Nat.cast_pos.mpr hM0), fun i => ?_⟩
    have hmul : (v i : ℝ) * ((T : ℝ) / (M : ℝ)) = (((T * v i : ℕ) : ℝ) / (M : ℝ)) := by
      push_cast; ring
    rw [hmul, le_distToInt_nat_div_iff n T (v i) M hM0]
    unfold distToIntNat
    have hi := hall i
    by_cases hEe : E ≤ e i
    · simp only [hEe, ↓reduceIte, decide_eq_true_eq] at hi
      have hdvdM : M ∣ p ^ e i := Nat.pow_dvd_pow p hEe
      have hmodM : v i ≡ w i [MOD M] := (hmod i).of_dvd hdvdM
      have hrem : (T * v i) % M = (T * (w i % M)) % M :=
        (hmodM.trans (Nat.mod_modEq (w i) M).symm).mul_left T
      rw [hrem]
      exact hi
    · simp only [hEe, ↓reduceIte, allFin_eq_true, decide_eq_true_eq] at hi
      have hle : e i ≤ E := Nat.le_of_not_ge hEe
      obtain ⟨hq_lt, hmod_val⟩ := mod_lift_eq hp0 hle (hmod i)
      set q := (v i / p ^ e i) % p ^ (E - e i)
      have hrem : (T * v i) % M = (T * (w i % p ^ e i + q * p ^ e i)) % M :=
        hmod_val.mul_left T
      rw [hrem]
      exact hi ⟨q, hq_lt⟩
  | .nonPrim, e, w, hmod, ht => by
    exfalso
    unfold checkLiftTree at ht
    simp only [allFin_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hdvd_all : ∀ i : Fin n, p ∣ v i := by
      intro i
      obtain ⟨hei, hwi⟩ := ht i
      have hp_pe : p ∣ p ^ e i := dvd_pow_self p (by omega)
      have hmod_p : v i ≡ w i [MOD p] := (hmod i).of_dvd hp_pe
      exact (hmod_p.dvd_iff (dvd_refl p)).mpr hwi
    have hp_gcd : p ∣ speedGcd v := Finset.dvd_gcd fun i _ => hdvd_all i
    rw [hprim] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  | .wshift E, e, w, hmod, ht => by
    exfalso
    unfold checkLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, anyFin_eq_true] at ht
    obtain ⟨⟨⟨⟨hp0, hd2⟩, ⟨i0, hi0_le, hi0_dvd⟩⟩, ⟨i1, hi1_pos, hi1_nd⟩⟩, hsum_lt⟩ := ht
    set d := p ^ E
    have hD_ne : ∃ i : Fin n, d ∣ v i := by
      refine ⟨i0, ?_⟩
      have hmod_d : v i0 ≡ w i0 [MOD d] := (hmod i0).of_dvd (Nat.pow_dvd_pow p hi0_le)
      exact (hmod_d.dvd_iff (dvd_refl d)).mpr hi0_dvd
    have hE_ne : ∃ i : Fin n, ¬ d ∣ v i := by
      refine ⟨i1, ?_⟩
      set m := p ^ min (e i1) E
      have hm_e : m ∣ p ^ e i1 := Nat.pow_dvd_pow p (min_le_left _ _)
      have hm_d : m ∣ d := Nat.pow_dvd_pow p (min_le_right _ _)
      have hmod_m : v i1 ≡ w i1 [MOD m] := (hmod i1).of_dvd hm_e
      intro hdv
      exact hi1_nd ((hmod_m.dvd_iff (dvd_refl m)).mp (hm_d.trans hdv))
    have hle_sum :
        ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
          Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) ≤
        sumFin n (fun i =>
          if E ≤ e i then wShiftCostSingle n d (w i)
          else
            let pe := p ^ e i
            let base := w i % pe
            maxFin (p ^ (E - e i)) fun j => wShiftCostSingle n d (base + j.1 * pe)) := by
      rw [Finset.sum_filter, sumFin_eq_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq_ite :
          (if ¬ d ∣ v i then Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)
           else 0) = wShiftCostSingle n d (v i) := by
        rw [wShiftCostSingle_eq_ite]
        by_cases hdv : d ∣ v i <;> simp [hdv]
      rw [heq_ite]
      by_cases hEe : E ≤ e i
      · simp only [hEe, ↓reduceIte]
        have hmod_d : v i ≡ w i [MOD d] := (hmod i).of_dvd (Nat.pow_dvd_pow p hEe)
        exact le_of_eq (wShiftCostSingle_congr hmod_d)
      · simp only [hEe, ↓reduceIte]
        have hle : e i ≤ E := Nat.le_of_not_ge hEe
        obtain ⟨hq_lt, hmod_val⟩ := mod_lift_eq hp0 hle (hmod i)
        set q := (v i / p ^ e i) % p ^ (E - e i)
        rw [wShiftCostSingle_congr hmod_val]
        exact le_maxFin (p ^ (E - e i))
          (fun j => wShiftCostSingle n d (w i % p ^ e i + j.1 * p ^ e i)) ⟨q, hq_lt⟩
    have hsum_v :
        ((Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).sum fun i =>
          Nat.gcd (v i) d * ((2 * (d / Nat.gcd (v i) d) - 1) / (n + 1) + 1)) < d :=
      lt_of_le_of_lt hle_sum hsum_lt
    have hE_pos : 1 ≤ (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card := by
      obtain ⟨j0, hj0⟩ := hE_ne
      exact Nat.succ_le_of_lt
        (Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩)
    exact hnot (hasLR_of_weightedShift hd2 hinj hpos hD_ne hE_ne hsum_v
      (Hprev _ (Nat.sub_lt (Fin.pos i0) hE_pos)))
  | .branch coord children, e, w, hmod, ht => by
    unfold checkLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨hp0, hlen⟩, hbr⟩ := ht
    have hk : (v coord / p ^ e coord) % p < children.length := by
      rw [hlen]; exact Nat.mod_lt _ hp0
    have hsub := checkLiftBranches_get 0 children hbr ((v coord / p ^ e coord) % p) hk
    rw [Nat.zero_add] at hsub
    have hmod_child :
        ∀ i : Fin n,
          v i ≡ updateFin w coord (w coord % p ^ e coord +
            ((v coord / p ^ e coord) % p) * p ^ e coord) i
            [MOD p ^ (updateFin e coord (e coord + 1) i)] := by
      intro i
      by_cases hic : i = coord
      · subst hic
        simp only [updateFin, ↓reduceIte]
        have hle : e i ≤ e i + 1 := Nat.le_succ _
        have hres := (mod_lift_eq hp0 hle (hmod i)).2
        simpa [Nat.add_sub_cancel_left] using hres
      · simp only [updateFin, hic, ↓reduceIte]
        exact hmod i
    exact prime_pow_dvd_prod_of_checkLiftTree_aux hp Hprev hinj hpos hprim hnot
      (children[(v coord / p ^ e coord) % p]'hk)
      (updateFin e coord (e coord + 1))
      (updateFin w coord (w coord % p ^ e coord + ((v coord / p ^ e coord) % p) * p ^ e coord))
      hmod_child hsub
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp_wf
  omega

/-- **Soundness of `checkLiftTree`:**
If `checkLiftTree n p targetExp (fun _ => 0) (fun _ => 0) tree = true` with `0 < n`, `p.Prime`,
and `Hprev : ∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))`, then every injective positive
counterexample `v : Fin n → ℕ` (`¬ HasLR v`) satisfies `p ^ targetExp ∣ speedProd v`. -/
theorem prime_pow_dvd_prod_of_checkLiftTree {n p targetExp : ℕ} {tree : LiftTree n}
    (hn : 0 < n) (hp : Nat.Prime p)
    (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (htree : checkLiftTree n p targetExp (fun _ => 0) (fun _ => 0) tree = true)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : p ^ targetExp ∣ speedProd v := by
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos hn
  let v' : Fin n → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hnot (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hdvd' : p ^ targetExp ∣ speedProd v' :=
    prime_pow_dvd_prod_of_checkLiftTree_aux hp Hprev hinj' hpos' hprim hnot'
      tree (fun _ => 0) (fun _ => 0) (fun i => Nat.mod_one (v' i)) htree
  have hprod : speedProd v = g ^ n * speedProd v' := by
    have : v = fun i => g * v' i := funext hv
    rw [this, speedProd_mul]
  rw [hprod]
  exact dvd_mul_of_dvd_right hdvd' _

/-! ### §4 General & `k = 17..21` Forced-Divisor Reductions -/

/-- Combine `2 ^ a ∣ speedProd v`, `3 ^ b ∣ speedProd v`, and `baseLcm n ∣ speedProd v`
into `Nat.lcm (2 ^ a * 3 ^ b) (baseLcm n) ∣ speedProd v`. -/
theorem forcedDivisor_of_two_three {n a b : ℕ} {v : Fin n → ℕ}
    (hnot : ¬ HasLR v) (h2 : 2 ^ a ∣ speedProd v) (h3 : 3 ^ b ∣ speedProd v) :
    Nat.lcm (2 ^ a * 3 ^ b) (baseLcm n) ∣ speedProd v := by
  have hbase : baseLcm n ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hnot
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (by decide : Nat.Coprime 2 3).pow a b
  have h23 : 2 ^ a * 3 ^ b ∣ speedProd v := hcop.mul_dvd_of_dvd_of_dvd h2 h3
  exact Nat.lcm_dvd h23 hbase

/-- Combine `2 ^ a`, `3 ^ b`, `5 ^ c`, and `baseLcm n` divisibility. -/
theorem forcedDivisor_of_two_three_five {n a b c : ℕ} {v : Fin n → ℕ}
    (hnot : ¬ HasLR v)
    (h2 : 2 ^ a ∣ speedProd v) (h3 : 3 ^ b ∣ speedProd v) (h5 : 5 ^ c ∣ speedProd v) :
    Nat.lcm (2 ^ a * 3 ^ b * 5 ^ c) (baseLcm n) ∣ speedProd v := by
  have hbase : baseLcm n ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hnot
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have h23 : 2 ^ a * 3 ^ b ∣ speedProd v := hcop23.mul_dvd_of_dvd_of_dvd h2 h3
  have hcop235 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 2 5).pow a c)
      ((by decide : Nat.Coprime 3 5).pow b c)
  have h235 : 2 ^ a * 3 ^ b * 5 ^ c ∣ speedProd v := hcop235.mul_dvd_of_dvd_of_dvd h23 h5
  exact Nat.lcm_dvd h235 hbase

/-- Combine verified `LiftTree` certificates for `2 ^ a` and `3 ^ b` with `baseLcm n`. -/
theorem forcedDivisor_of_trees {n a b : ℕ} {t2 t3 : LiftTree n}
    (hn : 0 < n) (Hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (ht2 : checkLiftTree n 2 a (fun _ => 0) (fun _ => 0) t2 = true)
    (ht3 : checkLiftTree n 3 b (fun _ => 0) (fun _ => 0) t3 = true)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) :
    Nat.lcm (2 ^ a * 3 ^ b) (baseLcm n) ∣ speedProd v :=
  forcedDivisor_of_two_three hnot
    (prime_pow_dvd_prod_of_checkLiftTree hn Nat.prime_two Hprev ht2 hinj hpos hnot)
    (prime_pow_dvd_prod_of_checkLiftTree hn Nat.prime_three Hprev ht3 hinj hpos hnot)

private theorem baseLcm_sixteen_val : baseLcm 16 = 12252240 := by
  unfold baseLcm
  have hset : Finset.Icc 2 17 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

private theorem baseLcm_seventeen_val : baseLcm 17 = 12252240 := by
  unfold baseLcm
  have hset : Finset.Icc 2 18 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

private theorem baseLcm_eighteen_val : baseLcm 18 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 19 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

private theorem baseLcm_nineteen_val : baseLcm 19 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 20 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

private theorem baseLcm_twenty_val : baseLcm 20 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 21 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

/-- Silver's `D16` forced-divisor reduction (`k = 17`, `n = 16`):
`2^7 ∣ speedProd v` and `3^4 ∣ speedProd v` yield `882161280 ∣ speedProd v`. -/
theorem D16_dvd_of_two_three {v : Fin 16 → ℕ}
    (hnot : ¬ HasLR v) (h2 : 2 ^ 7 ∣ speedProd v) (h3 : 3 ^ 4 ∣ speedProd v) :
    882161280 ∣ speedProd v := by
  have h := forcedDivisor_of_two_three hnot h2 h3
  rw [baseLcm_sixteen_val, show Nat.lcm (2 ^ 7 * 3 ^ 4) 12252240 = 882161280 by decide] at h
  exact h

/-- Silver's `D17` forced-divisor reduction (`k = 18`, `n = 17`):
`2^8 ∣ speedProd v` and `3^4 ∣ speedProd v` yield `1764322560 ∣ speedProd v`. -/
theorem D17_dvd_of_two_three {v : Fin 17 → ℕ}
    (hnot : ¬ HasLR v) (h2 : 2 ^ 8 ∣ speedProd v) (h3 : 3 ^ 4 ∣ speedProd v) :
    1764322560 ∣ speedProd v := by
  have h := forcedDivisor_of_two_three hnot h2 h3
  rw [baseLcm_seventeen_val, show Nat.lcm (2 ^ 8 * 3 ^ 4) 12252240 = 1764322560 by decide] at h
  exact h

/-- `k = 19` (`n = 18`) forced-divisor reduction for `(2^8, 3^4)`:
yields `33522128640 ∣ speedProd v` (`+4.97` nats over `baseLcm 18`). -/
theorem D18_dvd_of_two_three {v : Fin 18 → ℕ}
    (hnot : ¬ HasLR v) (h2 : 2 ^ 8 ∣ speedProd v) (h3 : 3 ^ 4 ∣ speedProd v) :
    33522128640 ∣ speedProd v := by
  have h := forcedDivisor_of_two_three hnot h2 h3
  rw [baseLcm_eighteen_val, show Nat.lcm (2 ^ 8 * 3 ^ 4) 232792560 = 33522128640 by decide] at h
  exact h

/-- `k = 20` (`n = 19`) forced-divisor reduction for `(2^9, 3^5, 5^2)`:
yields `1005663859200 ∣ speedProd v` (`+8.37` nats over `baseLcm 19`). -/
theorem D19_dvd_of_two_three_five {v : Fin 19 → ℕ}
    (hnot : ¬ HasLR v)
    (h2 : 2 ^ 9 ∣ speedProd v) (h3 : 3 ^ 5 ∣ speedProd v) (h5 : 5 ^ 2 ∣ speedProd v) :
    1005663859200 ∣ speedProd v := by
  have h := forcedDivisor_of_two_three_five hnot h2 h3 h5
  rw [baseLcm_nineteen_val,
    show Nat.lcm (2 ^ 9 * 3 ^ 5 * 5 ^ 2) 232792560 = 1005663859200 by decide] at h
  exact h

/-- `k = 21` (`n = 20`) forced-divisor reduction for `(2^9, 3^5, 5^2)`:
yields `1005663859200 ∣ speedProd v` (`+8.37` nats over `baseLcm 20`). -/
theorem D20_dvd_of_two_three_five {v : Fin 20 → ℕ}
    (hnot : ¬ HasLR v)
    (h2 : 2 ^ 9 ∣ speedProd v) (h3 : 3 ^ 5 ∣ speedProd v) (h5 : 5 ^ 2 ∣ speedProd v) :
    1005663859200 ∣ speedProd v := by
  have h := forcedDivisor_of_two_three_five hnot h2 h3 h5
  rw [baseLcm_twenty_val,
    show Nat.lcm (2 ^ 9 * 3 ^ 5 * 5 ^ 2) 232792560 = 1005663859200 by decide] at h
  exact h

/-! ### §5 Kernel-Verified `LiftTree` Certificates (`by decide`) -/

/-- 5-node `LiftTree` proving `2 ∣ speedProd v` for `n = 2` (`k = 3`). -/
def liftTree_n2_2_1 : LiftTree 2 :=
  .branch 0
    [ .dvd,
      .branch 1
        [ .dvd,
          .witness 1 1 ] ]

theorem liftTree_n2_2_1_valid :
    checkLiftTree 2 2 1 (fun _ => 0) (fun _ => 0) liftTree_n2_2_1 = true := by
  decide

/-- 13-node `LiftTree` proving `3 ^ 4 ∣ speedProd v` for `n = 2` (`k = 3`),
exercising `.branch`, `.nonPrim`, `.wshift`, and `.witness`. -/
def liftTree_n2_3_4 : LiftTree 2 :=
  .branch 0
    [ .branch 1
        [ .nonPrim,
          .wshift 1,
          .wshift 1 ],
      .branch 1
        [ .wshift 1,
          .witness 1 1,
          .witness 1 1 ],
      .branch 1
        [ .wshift 1,
          .witness 1 1,
          .witness 1 1 ] ]

theorem liftTree_n2_3_4_valid :
    checkLiftTree 2 3 4 (fun _ => 0) (fun _ => 0) liftTree_n2_3_4 = true := by
  decide

theorem dvd_eightyone_n2_of_liftTree
    (Hprev : ∀ m < 2, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 2 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 3 ^ 4 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_three Hprev
    liftTree_n2_3_4_valid hinj hpos hnot

/-- 29-node `LiftTree` proving `2 ^ 2 ∣ speedProd v` for `n = 4` (`k = 5`). -/
def liftTree_n4_2_2 : LiftTree 4 :=
  .branch 0
    [ .branch 1
        [ .dvd,
          .branch 2
            [ .dvd,
              .branch 3
                [ .dvd,
                  .branch 0
                    [ .dvd,
                      .witness 2 1 ] ] ] ],
      .branch 1
        [ .branch 2
            [ .dvd,
              .branch 3
                [ .dvd,
                  .branch 1
                    [ .dvd,
                      .witness 2 1 ] ] ],
          .branch 2
            [ .branch 3
                [ .dvd,
                  .branch 2
                    [ .dvd,
                      .witness 2 1 ] ],
              .branch 3
                [ .branch 3
                    [ .dvd,
                      .witness 2 1 ],
                  .witness 1 1 ] ] ] ]

theorem liftTree_n4_2_2_valid :
    checkLiftTree 4 2 2 (fun _ => 0) (fun _ => 0) liftTree_n4_2_2 = true := by
  decide

theorem dvd_four_n4_of_liftTree
    (Hprev : ∀ m < 4, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 4 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 2 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n4_2_2_valid hinj hpos hnot

/-- 389-node `LiftTree` proving `2^3 ∣ speedProd v` for `n = 3` (`k = 4`). -/
def liftTree_n3_2_3 : LiftTree 3 :=
.branch 0
  [ .branch 1
      [ .branch 2
          [ .dvd,
            .wshift 1 ],
        .branch 2
          [ .wshift 1,
            .branch 0
              [ .branch 0
                  [ .dvd,
                    .branch 1
                      [ .branch 2
                          [ .branch 1
                              [ .branch 2
                                  [ .witness 3 3,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ] ] ] ],
                                .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ] ] ],
                                    .witness 3 1 ] ],
                            .branch 1
                              [ .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ] ] ],
                                    .witness 3 3 ],
                                .branch 2
                                  [ .witness 3 1,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ] ] ] ] ] ],
                        .branch 2
                          [ .branch 1
                              [ .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ] ] ],
                                    .witness 3 1 ],
                                .branch 2
                                  [ .witness 3 3,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ] ] ] ] ],
                            .branch 1
                              [ .branch 2
                                  [ .witness 3 1,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ] ] ] ],
                                .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ] ] ],
                                    .witness 3 3 ] ] ] ] ],
                .witness 2 1 ] ] ],
    .branch 1
      [ .branch 2
          [ .wshift 1,
            .branch 1
              [ .branch 1
                  [ .dvd,
                    .branch 0
                      [ .branch 2
                          [ .branch 0
                              [ .branch 2
                                  [ .witness 3 3,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ] ] ] ],
                                .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ] ] ],
                                    .witness 3 1 ] ],
                            .branch 0
                              [ .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ] ] ],
                                    .witness 3 3 ],
                                .branch 2
                                  [ .witness 3 1,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ] ] ] ] ] ],
                        .branch 2
                          [ .branch 0
                              [ .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 3 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 1 ] ] ],
                                    .witness 3 1 ],
                                .branch 2
                                  [ .witness 3 3,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 3 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 5,
                                                .witness 4 7 ] ] ] ] ],
                            .branch 0
                              [ .branch 2
                                  [ .witness 3 1,
                                    .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 7 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 1,
                                                .witness 4 5 ] ] ] ],
                                .branch 2
                                  [ .branch 0
                                      [ .branch 1
                                          [ .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ],
                                            .branch 2
                                              [ .witness 4 3,
                                                .witness 4 1 ] ],
                                        .branch 1
                                          [ .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ],
                                            .branch 2
                                              [ .witness 4 7,
                                                .witness 4 5 ] ] ],
                                    .witness 3 3 ] ] ] ] ],
                .witness 2 1 ] ],
        .branch 2
          [ .branch 2
              [ .branch 2
                  [ .dvd,
                    .branch 0
                      [ .branch 1
                          [ .branch 0
                              [ .branch 1
                                  [ .witness 3 3,
                                    .branch 0
                                      [ .branch 1
                                          [ .witness 4 5,
                                            .witness 4 7 ],
                                        .branch 1
                                          [ .witness 4 1,
                                            .witness 4 3 ] ] ],
                                .branch 1
                                  [ .branch 0
                                      [ .branch 1
                                          [ .witness 4 5,
                                            .witness 4 1 ],
                                        .branch 1
                                          [ .witness 4 7,
                                            .witness 4 3 ] ],
                                    .witness 3 1 ] ],
                            .branch 0
                              [ .branch 1
                                  [ .branch 0
                                      [ .branch 1
                                          [ .witness 4 7,
                                            .witness 4 5 ],
                                        .branch 1
                                          [ .witness 4 3,
                                            .witness 4 1 ] ],
                                    .witness 3 3 ],
                                .branch 1
                                  [ .witness 3 1,
                                    .branch 0
                                      [ .branch 1
                                          [ .witness 4 1,
                                            .witness 4 5 ],
                                        .branch 1
                                          [ .witness 4 3,
                                            .witness 4 7 ] ] ] ] ],
                        .branch 1
                          [ .branch 0
                              [ .branch 1
                                  [ .branch 0
                                      [ .branch 1
                                          [ .witness 4 7,
                                            .witness 4 3 ],
                                        .branch 1
                                          [ .witness 4 5,
                                            .witness 4 1 ] ],
                                    .witness 3 1 ],
                                .branch 1
                                  [ .witness 3 3,
                                    .branch 0
                                      [ .branch 1
                                          [ .witness 4 1,
                                            .witness 4 3 ],
                                        .branch 1
                                          [ .witness 4 5,
                                            .witness 4 7 ] ] ] ],
                            .branch 0
                              [ .branch 1
                                  [ .witness 3 1,
                                    .branch 0
                                      [ .branch 1
                                          [ .witness 4 3,
                                            .witness 4 7 ],
                                        .branch 1
                                          [ .witness 4 1,
                                            .witness 4 5 ] ] ],
                                .branch 1
                                  [ .branch 0
                                      [ .branch 1
                                          [ .witness 4 3,
                                            .witness 4 1 ],
                                        .branch 1
                                          [ .witness 4 7,
                                            .witness 4 5 ] ],
                                    .witness 3 3 ] ] ] ] ],
                .witness 2 1 ],
            .witness 1 1 ] ] ]

theorem liftTree_n3_2_3_valid :
    checkLiftTree 3 2 3 (fun _ => 0) (fun _ => 0) liftTree_n3_2_3 = true := by
  decide

theorem dvd_n3_2_3_of_liftTree
    (Hprev : ∀ m < 3, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 3 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 3 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n3_2_3_valid hinj hpos hnot

/-- 305-node `LiftTree` proving `2^2 ∣ speedProd v` for `n = 16` (`k = 17`). -/
def liftTree_n16_2_2 : LiftTree 16 :=
.branch 0
  [ .branch 1
      [ .dvd,
        .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 0
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
    .branch 1
      [ .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 1
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
        .branch 2
          [ .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 2
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ],
            .branch 3
              [ .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 3
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ],
                .branch 4
                  [ .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 4
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ],
                    .branch 5
                      [ .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 5
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ],
                        .branch 6
                          [ .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 6
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ],
                            .branch 7
                              [ .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 7
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ],
                                .branch 8
                                  [ .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 8
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ] ],
                                    .branch 9
                                      [ .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 9
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ] ],
                                        .branch 10
                                          [ .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 10
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ] ],
                                            .branch 11
                                              [ .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 11
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ] ],
                                                .branch 12
                                                  [ .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 12
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ] ],
                                                    .branch 13
                                                      [ .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 13
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ] ],
                                                        .branch 14
                                                          [ .branch 15
                                                              [ .dvd,
                                                                .branch 14
                                                                  [ .dvd,
                                                                    .witness 2 1 ] ],
                                                            .branch 15
                                                              [ .branch 15
                                                                  [ .dvd,
                                                                    .witness 2 1 ],
                                                                .witness 1 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ]

theorem liftTree_n16_2_2_valid :
    checkLiftTree 16 2 2 (fun _ => 0) (fun _ => 0) liftTree_n16_2_2 = true := by
  decide

theorem dvd_n16_2_2_of_liftTree
    (Hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 2 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n16_2_2_valid hinj hpos hnot

/-- 341-node `LiftTree` proving `2^2 ∣ speedProd v` for `n = 17` (`k = 18`). -/
def liftTree_n17_2_2 : LiftTree 17 :=
.branch 0
  [ .branch 1
      [ .dvd,
        .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 0
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
    .branch 1
      [ .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 1
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
        .branch 2
          [ .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 2
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
            .branch 3
              [ .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 3
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                .branch 4
                  [ .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 4
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ],
                    .branch 5
                      [ .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 5
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ],
                        .branch 6
                          [ .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 6
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ] ],
                            .branch 7
                              [ .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 7
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ] ],
                                .branch 8
                                  [ .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 8
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ] ],
                                    .branch 9
                                      [ .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 9
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ] ],
                                        .branch 10
                                          [ .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 10
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ] ],
                                            .branch 11
                                              [ .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 11
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ] ],
                                                .branch 12
                                                  [ .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 12
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ] ],
                                                    .branch 13
                                                      [ .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 13
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ] ],
                                                        .branch 14
                                                          [ .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 14
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ] ],
                                                            .branch 15
                                                              [ .branch 16
                                                                  [ .dvd,
                                                                    .branch 15
                                                                      [ .dvd,
                                                                        .witness 2 1 ] ],
                                                                .branch 16
                                                                  [ .branch 16
                                                                      [ .dvd,
                                                                        .witness 2 1 ],
                                                                    .witness 1 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ]

theorem liftTree_n17_2_2_valid :
    checkLiftTree 17 2 2 (fun _ => 0) (fun _ => 0) liftTree_n17_2_2 = true := by
  decide

theorem dvd_n17_2_2_of_liftTree
    (Hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 2 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n17_2_2_valid hinj hpos hnot

/-- 379-node `LiftTree` proving `2^2 ∣ speedProd v` for `n = 18` (`k = 19`). -/
def liftTree_n18_2_2 : LiftTree 18 :=
.branch 0
  [ .branch 1
      [ .dvd,
        .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 0
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
    .branch 1
      [ .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 1
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
        .branch 2
          [ .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 2
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
            .branch 3
              [ .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 3
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                .branch 4
                  [ .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 4
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                    .branch 5
                      [ .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 5
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ],
                        .branch 6
                          [ .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 6
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ],
                            .branch 7
                              [ .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 7
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ] ],
                                .branch 8
                                  [ .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 8
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ] ],
                                    .branch 9
                                      [ .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 9
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ] ],
                                        .branch 10
                                          [ .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 10
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ] ],
                                            .branch 11
                                              [ .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 11
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ] ],
                                                .branch 12
                                                  [ .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 12
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ] ],
                                                    .branch 13
                                                      [ .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 13
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ] ],
                                                        .branch 14
                                                          [ .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 14
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ] ],
                                                            .branch 15
                                                              [ .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 15
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ] ],
                                                                .branch 16
                                                                  [ .branch 17
                                                                      [ .dvd,
                                                                        .branch 16
                                                                          [ .dvd,
                                                                            .witness 2 1 ] ],
                                                                    .branch 17
                                                                      [ .branch 17
                                                                          [ .dvd,
                                                                            .witness 2 1 ],
                                                                        .witness 1 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ]

theorem liftTree_n18_2_2_valid :
    checkLiftTree 18 2 2 (fun _ => 0) (fun _ => 0) liftTree_n18_2_2 = true := by
  decide

theorem dvd_n18_2_2_of_liftTree
    (Hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 2 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n18_2_2_valid hinj hpos hnot

/-- 419-node `LiftTree` proving `2^2 ∣ speedProd v` for `n = 19` (`k = 20`). -/
def liftTree_n19_2_2 : LiftTree 19 :=
.branch 0
  [ .branch 1
      [ .dvd,
        .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 0
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
    .branch 1
      [ .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 1
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
        .branch 2
          [ .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 2
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
            .branch 3
              [ .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 3
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                .branch 4
                  [ .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 4
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                    .branch 5
                      [ .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 5
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                        .branch 6
                          [ .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 6
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ],
                            .branch 7
                              [ .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 7
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ],
                                .branch 8
                                  [ .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 8
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ] ],
                                    .branch 9
                                      [ .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 9
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ] ],
                                        .branch 10
                                          [ .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 10
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ] ],
                                            .branch 11
                                              [ .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 11
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ] ],
                                                .branch 12
                                                  [ .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 12
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ] ],
                                                    .branch 13
                                                      [ .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 13
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ] ],
                                                        .branch 14
                                                          [ .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 14
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ] ],
                                                            .branch 15
                                                              [ .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 15
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ] ],
                                                                .branch 16
                                                                  [ .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 16
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ] ],
                                                                    .branch 17
                                                                      [ .branch 18
                                                                          [ .dvd,
                                                                            .branch 17
                                                                              [ .dvd,
                                                                                .witness 2 1 ] ],
                                                                        .branch 18
                                                                          [ .branch 18
                                                                              [ .dvd,
                                                                                .witness 2 1 ],
                                                                            .witness 1 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ]

theorem liftTree_n19_2_2_valid :
    checkLiftTree 19 2 2 (fun _ => 0) (fun _ => 0) liftTree_n19_2_2 = true := by
  decide

theorem dvd_n19_2_2_of_liftTree
    (Hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 19 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 2 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n19_2_2_valid hinj hpos hnot

/-- 461-node `LiftTree` proving `2^2 ∣ speedProd v` for `n = 20` (`k = 21`). -/
def liftTree_n20_2_2 : LiftTree 20 :=
.branch 0
  [ .branch 1
      [ .dvd,
        .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 0
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
    .branch 1
      [ .branch 2
          [ .dvd,
            .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 1
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
        .branch 2
          [ .branch 3
              [ .dvd,
                .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 2
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
            .branch 3
              [ .branch 4
                  [ .dvd,
                    .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 3
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                .branch 4
                  [ .branch 5
                      [ .dvd,
                        .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 4
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                    .branch 5
                      [ .branch 6
                          [ .dvd,
                            .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 5
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                        .branch 6
                          [ .branch 7
                              [ .dvd,
                                .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 6
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ],
                            .branch 7
                              [ .branch 8
                                  [ .dvd,
                                    .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 7
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ] ],
                                .branch 8
                                  [ .branch 9
                                      [ .dvd,
                                        .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 8
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ] ],
                                    .branch 9
                                      [ .branch 10
                                          [ .dvd,
                                            .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 9
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ] ],
                                        .branch 10
                                          [ .branch 11
                                              [ .dvd,
                                                .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 10
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ] ],
                                            .branch 11
                                              [ .branch 12
                                                  [ .dvd,
                                                    .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 11
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ] ],
                                                .branch 12
                                                  [ .branch 13
                                                      [ .dvd,
                                                        .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 12
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ] ],
                                                    .branch 13
                                                      [ .branch 14
                                                          [ .dvd,
                                                            .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 13
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ] ],
                                                        .branch 14
                                                          [ .branch 15
                                                              [ .dvd,
                                                                .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 14
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ] ],
                                                            .branch 15
                                                              [ .branch 16
                                                                  [ .dvd,
                                                                    .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 15
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ] ],
                                                                .branch 16
                                                                  [ .branch 17
                                                                      [ .dvd,
                                                                        .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 16
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ] ],
                                                                    .branch 17
                                                                      [ .branch 18
                                                                          [ .dvd,
                                                                            .branch 19
                                                                              [ .dvd,
                                                                                .branch 17
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ] ],
                                                                        .branch 18
                                                                          [ .branch 19
                                                                              [ .dvd,
                                                                                .branch 18
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ] ],
                                                                            .branch 19
                                                                              [ .branch 19
                                                                                  [ .dvd,
                                                                                    .witness 2 1 ],
                                                                                .witness 1 1 ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ] ]

theorem liftTree_n20_2_2_valid :
    checkLiftTree 20 2 2 (fun _ => 0) (fun _ => 0) liftTree_n20_2_2 = true := by
  decide

theorem dvd_n20_2_2_of_liftTree
    (Hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 20 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v) : 2 ^ 2 ∣ speedProd v :=
  prime_pow_dvd_prod_of_checkLiftTree (by decide) Nat.prime_two Hprev
    liftTree_n20_2_2_valid hinj hpos hnot

end LonelyRunner
