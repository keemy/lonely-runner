module

public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.CoverChecker
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Verified Cover/Witness-Tree Certificate Replay (`CertChecker`)

Provides a compact proof-certificate AST (`CoverCert` / `LiftCert`) and a sound executable
checker (`verifyCert`) for proving `I_ext(n, ell_target, p) = ∅` (empty extended-improper
set, supporting Allikvere Lemma 4.6 few-exception prime shifts alongside grid time witnesses
and GCD obstructions).

Two usage modes:
1. **Kernel-only verification (`by decide`, zero `native_decide`):** an offline solver
   outputs `CoverCert` / `LiftCert` trees whose leaves name exact witnesses (`witness t`),
   exact GCD divisors (`gcdFail skip d`), or exact few-exception primes (`fewExcept d`),
   so Lean's kernel checks every leaf in `O(n)` with zero search.
2. **Frontier hybrid replay (`k = 9..13`):** an external C++/Rust solver picks optimal
   level-1 branching times `t` (beating greedy MRV) and delegates large fibers to `liftAuto`
   or splits them via `liftSplit`.

Main soundness theorem: `verifyCert_sound` (depends strictly on standard axioms).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Certificate AST -/

/-- Proof certificate eliminating a single length-`n` residue tuple `v` at running level `ell`
(proving no lift of `v` to `ell_target` is extended-improper). -/
inductive LiftCert where
  /-- Grid time witness `t < ell * p` where every coordinate satisfies the `1 / (n + 1)` gap. -/
  | witness (t : ℕ)
  /-- Divisor `d > 1` dividing `ell * p` and every coordinate of `v` except index `skip`. -/
  | gcdFail (skip d : ℕ)
  /-- Few-exception prime shift (Allikvere Lemma 4.6) via prime `d ∣ ell * p`. -/
  | fewExcept (d : ℕ)
  /-- Explicit lift by `c > 0` (`a 0 = 0` when `fix0 = true`), pairing every fiber child 1-to-1
      with its sub-certificate in `children`. -/
  | liftSplit (c : ℕ) (fix0 : Bool) (children : List LiftCert)
  /-- Hybrid delegation: verify the remaining lift chain `steps` using `CoverChecker.fastLiftChain`. -/
  | liftAuto (steps : List (ℕ × Bool))
  deriving Repr

/-- Proof certificate for the level-1 cover search tree (canonical `v 0 = 1`,
`1 ≤ v i ≤ (p - 1) / 2`). -/
inductive CoverCert where
  /-- Leaf (`rem = 0`): folded time `t < (p - 1) / 2` is not covered by `acc`
      (yielding level-1 grid time witness `t + 1`). -/
  | uncov (t : ℕ)
  /-- Leaf (`rem = 0`): eliminate the completed level-1 tuple via a `LiftCert` from `ell = 1`. -/
  | lift (cert : LiftCert)
  /-- Branch on uncovered folded time `t < (p - 1) / 2`: `children` pairs 1-to-1 with every
      non-forbidden speed in `coverersList n p half t` (with progressive forbidding). -/
  | split (t : ℕ) (children : List CoverCert)
  /-- Non-strict extension (`rem > 0`): `children` pairs 1-to-1 with every non-forbidden speed
      in `1 .. (p - 1) / 2` (with progressive forbidding). -/
  | extend (children : List CoverCert)
  deriving Repr

/-! ### Small executable helpers & soundness lemmas -/

/-- Simple trial-division primality check for small divisors `d` in `fewExcept d`. -/
def noDivisorFrom (d : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, fuel + 1 =>
    if d < k * k then true
    else if d % k == 0 then false
    else noDivisorFrom d (k + 1) fuel

def isPrimeBool (d : ℕ) : Bool :=
  decide (2 ≤ d) && noDivisorFrom d 2 d

theorem noDivisorFrom_sound {d k fuel : ℕ} (hk : 2 ≤ k) (hfuel : d ≤ k + fuel)
    (h : noDivisorFrom d k fuel = true) :
    ∀ m : ℕ, k ≤ m → m * m ≤ d → ¬ m ∣ d := by
  induction fuel generalizing k with
  | zero =>
    intro m hm hmm
    have : d < m * m := by
      have : 2 ≤ m := by omega
      nlinarith
    omega
  | succ fuel' ih =>
    unfold noDivisorFrom at h
    by_cases hlt : d < k * k
    · intro m hm hmm
      have : k * k ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hdvd : d % k = 0
      · have hb : (d % k == 0) = true := beq_iff_eq.mpr hdvd
        simp [hb] at h
      · have hb : (d % k == 0) = false := beq_false_of_ne hdvd
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        intro m hm hmm hm_dvd
        rcases Nat.eq_or_lt_of_le hm with rfl | hgt
        · exact hdvd (Nat.mod_eq_zero_of_dvd hm_dvd)
        · exact ih (by omega) (by omega) h m (by omega) hmm hm_dvd

theorem isPrimeBool_sound {d : ℕ} (h : isPrimeBool d = true) : Nat.Prime d := by
  unfold isPrimeBool at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd2, hnd⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hd2, fun m hm2 hmlt hm_dvd => ?_⟩
  rcases le_or_gt (m * m) d with hle | hgt
  · exact noDivisorFrom_sound (le_rfl) (by omega) hnd m hm2 hle hm_dvd
  · obtain ⟨q, hq⟩ := hm_dvd
    have hq2 : 2 ≤ q := by
      by_contra hqlt
      have hq1 : q ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · simp at hq; omega
      · have : q = 1 := by omega
        subst this; simp at hq; omega
    have hq_sq : q * q ≤ d := by
      have : q < m := by nlinarith
      nlinarith
    exact noDivisorFrom_sound (le_rfl) (by omega) hnd q hq2 hq_sq ⟨m, by rw [hq, mul_comm]⟩

/-- Check whether `d` divides every element of `v` except index `skip`. -/
def allExceptDvd (skip d : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, x :: xs =>
    (idx == skip || x % d == 0) && allExceptDvd skip d (idx + 1) xs

theorem allExceptDvd_sound {skip d idx : ℕ} {l : List ℕ}
    (h : allExceptDvd skip d idx l = true) :
    ∀ (j : ℕ) (_hj : j < l.length), idx + j ≠ skip → d ∣ l[j] := by
  induction l generalizing idx with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    simp only [allExceptDvd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    intro j hj hne
    cases j with
    | zero =>
      rcases h.1 with heq | hmod
      · omega
      · exact Nat.dvd_of_mod_eq_zero hmod
    | succ j' =>
      exact ih h.2 j' (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- Count entries of `v` not divisible by `d`. -/
def countNotDvd (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x % d == 0 then 0 else 1) + countNotDvd d xs

theorem countNotDvd_eq_card {n d : ℕ} {v : List ℕ} (hlen : v.length = n) :
    countNotDvd d v = (Finset.univ.filter fun i : Fin n => ¬ d ∣ coverVecOfList (n := n) v i).card := by
  induction v generalizing n with
  | nil =>
    subst hlen; simp [countNotDvd]
  | cons x xs ih =>
    cases n with
    | zero => simp at hlen
    | succ n' =>
      have hlen' : xs.length = n' := by simpa using hlen
      have hsplit :
          (Finset.univ.filter fun i : Fin (n' + 1) => ¬ d ∣ coverVecOfList (n := n' + 1) (x :: xs) i).card =
          (if x % d == 0 then 0 else 1) +
          (Finset.univ.filter fun i : Fin n' => ¬ d ∣ coverVecOfList (n := n') xs i).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
        congr 1
        · have h0 : coverVecOfList (n := n' + 1) (x :: xs) 0 = x := by
            rw [coverVecOfList_get hlen]; rfl
          rw [h0]
          by_cases hd : d ∣ x
          · have hm : (x % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
            simp [hd, hm]
          · have hm : (x % d == 0) = false := beq_false_of_ne fun h => hd (Nat.dvd_of_mod_eq_zero h)
            simp [hd, hm]
      simp only [countNotDvd, hsplit, ih hlen']

/-- Computational check for `validFixSteps`. -/
def validFixStepsBool (ell_fix : ℕ) : ℕ → List (ℕ × Bool) → Bool
  | _, [] => true
  | ell, (c, fix0) :: rest =>
    decide (0 < c) && (!fix0 || decide (ell_fix % (c * ell) = 0)) &&
      validFixStepsBool ell_fix (c * ell) rest

theorem validFixStepsBool_sound {ell_fix ell : ℕ} {steps : List (ℕ × Bool)}
    (h : validFixStepsBool ell_fix ell steps = true) :
    validFixSteps ell_fix ell steps := by
  induction steps generalizing ell with
  | nil => trivial
  | cons st rest ih =>
    rcases st with ⟨c, fix0⟩
    simp only [validFixStepsBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    refine ⟨h.1.1, fun hfix => ?_, ih h.2⟩
    rcases h.1.2 with hf | hmod
    · rw [hfix] at hf; cases hf
    · exact Nat.dvd_of_mod_eq_zero hmod

/-- Enumerate all `c`-lifts of `v` (with `a 0 = 0` when `fixCur = true`). -/
def fiberLiftsAux (c q_old : ℕ) : Bool → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | fixCur, vi :: rest =>
    let tails := fiberLiftsAux c q_old false rest
    if fixCur then
      tails.map (vi :: ·)
    else
      (List.range c).flatMap fun a => tails.map ((vi + a * q_old) :: ·)

theorem mem_fiberLiftsAux {n c q_old : ℕ} (hq : 0 < q_old) (hc : 0 < c)
    {fixCur : Bool} {v : List ℕ} {u : Fin n → ℕ}
    (hlen : v.length = n)
    (hv : ∀ i : Fin n, v[i.val]'(by omega) = u i % q_old)
    (hfix : fixCur = true → (hn : 0 < n) → u ⟨0, hn⟩ / q_old % c = 0) :
    List.ofFn (fun i : Fin n => u i % (c * q_old)) ∈ fiberLiftsAux c q_old fixCur v := by
  induction v generalizing n fixCur with
  | nil =>
    subst hlen; simp [fiberLiftsAux]
  | cons vi rest ih =>
    cases n with
    | zero => simp at hlen
    | succ n' =>
      have hlen' : rest.length = n' := by simpa using hlen
      have htail : List.ofFn (fun j : Fin n' => u j.succ % (c * q_old)) ∈
          fiberLiftsAux c q_old false rest :=
        ih (u := fun j => u j.succ) hlen'
          (fun j => by simpa using hv j.succ)
          (fun hf => by cases hf)
      have hvi : vi = u 0 % q_old := by simpa using hv 0
      set a0 := u 0 / q_old % c
      have ha0_lt : a0 < c := Nat.mod_lt _ hc
      have hhead : vi + a0 * q_old = u 0 % (c * q_old) := by
        rw [hvi]; exact fiber_coord_eq (u 0) q_old c hq hc
      rw [List.ofFn_succ]
      simp only [fiberLiftsAux]
      cases fixCur with
      | true =>
        simp only [↓reduceIte, List.mem_map]
        have ha0_zero : a0 = 0 := hfix rfl (Nat.zero_lt_succ n')
        have hhead0 : vi = u 0 % (c * q_old) := by simpa [ha0_zero] using hhead
        exact ⟨_, htail, by rw [hhead0]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨a0, ha0_lt, _, htail, by rw [hhead]⟩

/-- Pair elements of `xs` 1-to-1 with certificates `cs`, succeeding iff lengths match and
every pair satisfies `f`. -/
def zipCheck {α : Type} (f : α → LiftCert → Bool) : List α → List LiftCert → Bool
  | [], [] => true
  | x :: xs, c :: cs => f x c && zipCheck f xs cs
  | _, _ => false

theorem zipCheck_sound {α : Type} {f : α → LiftCert → Bool} {xs : List α} {cs : List LiftCert}
    (h : zipCheck f xs cs = true) {x : α} (hx : x ∈ xs) :
    ∃ c ∈ cs, f x c = true := by
  induction xs generalizing cs with
  | nil => simp at hx
  | cons y ys ih =>
    cases cs with
    | nil => simp [zipCheck] at h
    | cons c cs' =>
      simp only [zipCheck, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨c, List.mem_cons_self, h.1⟩
      · obtain ⟨c', hc', hf⟩ := ih h.2 hmem
        exact ⟨c', List.mem_cons_of_mem c hc', hf⟩

/-! ### Lift-certificate verifier & soundness (pure structural recursion on `fuel`) -/

/-- Verify a `LiftCert` against length-`n` tuple `v` at running level `ell`,
targeting `ell_target` with prime-power fixed prefix `ell_fix`.
Pure structural recursion on `fuel : ℕ` so Lean's kernel reduces `by decide` directly. -/
def verifyLiftCert (n p ell_target ell_fix : ℕ) : ℕ → ℕ → List ℕ → LiftCert → Bool
  | 0, _, _, _ => false
  | _, ell, v, .witness t =>
    let q := ell * p
    decide (t < q) && checkWitnessAt n q t v
  | _, ell, v, .gcdFail skip d =>
    let q := ell * p
    decide (1 < d) && decide (q % d = 0) && decide (skip < v.length) && allExceptDvd skip d 0 v
  | _, ell, v, .fewExcept d =>
    let q := ell * p
    let e := countNotDvd d v
    isPrimeBool d && decide (q % d = 0) && decide (1 ≤ e) && decide (e < n) &&
      decide (e * ((2 * d - 1) / (n + 1) + 1) < d)
  | fuel' + 1, ell, v, .liftSplit c fix0 children =>
    decide (0 < c) && decide (ell_target % (c * ell) = 0) &&
      (!fix0 || decide (ell_fix % (c * ell) = 0)) &&
      zipCheck (fun w sub => verifyLiftCert n p ell_target ell_fix fuel' (c * ell) w sub)
        (fiberLiftsAux c (ell * p) fix0 v) children
  | _, ell, v, .liftAuto steps =>
    decide (ell * stepsProd steps = ell_target) &&
      validFixStepsBool ell_fix ell steps &&
      fastLiftChain n p ell steps v

/-- Soundness of `verifyLiftCert`: if `verifyLiftCert` accepts `cert` on `u % (ell * p)`,
then `u` cannot be `(n, ell_target, p)`-extended-improper. -/
theorem verifyLiftCert_sound {n p ell_target ell_fix fuel ell : ℕ} {v : List ℕ} (cert : LiftCert)
    {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (hell : 0 < ell) (htarget : 0 < ell_target)
    (hdvd_ell : ell ∣ ell_target)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hv_len : v.length = n)
    (hv_mod : ∀ i : Fin n, coverVecOfList (n := n) v i = u i % (ell * p))
    (hu : isExtImproper ell_target p u)
    (hcheck : verifyLiftCert n p ell_target ell_fix fuel ell v cert = true) : False := by
  induction fuel generalizing ell v cert with
  | zero => simp [verifyLiftCert] at hcheck
  | succ fuel' ih =>
    cases cert with
    | witness t =>
      simp only [verifyLiftCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨ht_lt, hgap⟩ := hcheck
      have hq : 0 < ell * p := Nat.mul_pos hell (by omega)
      have hu_ell := isExtImproper_of_dvd_level hell htarget (by omega) hdvd_ell hu
      have hwit : hasTimeWitness ell p (fun i => u i % (ell * p)) := by
        refine ⟨t, ht_lt, fun i => ?_⟩
        have hmem : u i % (ell * p) ∈ v := by
          rw [← hv_mod i, coverVecOfList_get hv_len i]
          exact List.getElem_mem _
        exact (coverGapHoldsNat_iff hq).mp ((checkWitnessAt_eq_true.mp hgap) _ hmem)
      exact (isImproper_iff.mp (isImproper_of_isExtImproper hu_ell)).2.2 hwit
    | gcdFail skip d =>
      simp only [verifyLiftCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hd1, hq_mod⟩, hskip_lt⟩, hall⟩ := hcheck
      have hu_ell := isExtImproper_of_dvd_level hell htarget (by omega) hdvd_ell hu
      have hd_q : d ∣ ell * p := Nat.dvd_of_mod_eq_zero hq_mod
      have hskip_n : skip < n := by omega
      have hd_ge : d ∣ gcdExcept (fun i => u i % (ell * p)) ⟨skip, hskip_n⟩ := by
        refine Finset.dvd_gcd fun j hj => ?_
        rw [Finset.mem_erase] at hj
        have hne : 0 + j.val ≠ skip := by
          have := Fin.val_ne_of_ne hj.1; dsimp at this; omega
        have hdiv := allExceptDvd_sound hall j.val (by omega) hne
        have hjv : v[j.val]'(by omega) = u j % (ell * p) := by
          rw [← coverVecOfList_get hv_len j, hv_mod j]
        rwa [hjv] at hdiv
      have hd_gcd : d ∣ Nat.gcd (gcdExcept (fun i => u i % (ell * p)) ⟨skip, hskip_n⟩) (ell * p) :=
        Nat.dvd_gcd hd_ge hd_q
      have hgcd1 := (isImproper_iff.mp (isImproper_of_isExtImproper hu_ell)).2.1 ⟨skip, hskip_n⟩
      rw [hgcd1] at hd_gcd
      have := Nat.le_of_dvd Nat.one_pos hd_gcd
      omega
    | fewExcept d =>
      simp only [verifyLiftCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨⟨hprimeB, hq_mod⟩, he1⟩, hen⟩, hcnt⟩ := hcheck
      have hd_prime : Nat.Prime d := isPrimeBool_sound hprimeB
      have hd_q : d ∣ ell * p := Nat.dvd_of_mod_eq_zero hq_mod
      have hu_ell := isExtImproper_of_dvd_level hell htarget (by omega) hdvd_ell hu
      have hvec_eq : coverVecOfList (n := n) v = fun i => u i % (ell * p) := funext hv_mod
      have he_eq : countNotDvd d v =
          (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i % (ell * p)).card := by
        rw [countNotDvd_eq_card hv_len, hvec_eq]
      rw [he_eq] at he1 hen hcnt
      exact hu_ell.2 (Or.inr ⟨d, hd_prime, hd_q, he1, hen, hcnt⟩)
    | liftSplit c fix0 children =>
      simp only [verifyLiftCert, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hc, hdvd_new_mod⟩, hfix_cond⟩, hzip⟩ := hcheck
      have hdvd_new : c * ell ∣ ell_target := Nat.dvd_of_mod_eq_zero hdvd_new_mod
      have hq_old : 0 < ell * p := Nat.mul_pos hell (by omega)
      have hmem_fib : List.ofFn (fun i : Fin n => u i % (c * (ell * p))) ∈
          fiberLiftsAux c (ell * p) fix0 v := by
        refine mem_fiberLiftsAux hq_old hc hv_len (fun i => ?_) (fun hfix _ => ?_)
        · rw [← coverVecOfList_get hv_len i, hv_mod i]
        · rcases hfix_cond with hf | hmod_fix
          · rw [hfix] at hf; cases hf
          · exact fiber_digit_zero_of_mod_eq_one hell hp1 hc (Nat.dvd_of_mod_eq_zero hmod_fix) hu0
      obtain ⟨sub, _, hsub_ok⟩ := zipCheck_sound hzip hmem_fib
      exact ih sub (Nat.mul_pos hc hell) hdvd_new
        (by simp) (fun i => by
          rw [coverVecOfList_get (by simp), List.getElem_ofFn]
          have hassoc : c * (ell * p) = (c * ell) * p := by ring
          rw [hassoc]) hsub_ok
    | liftAuto steps =>
      simp only [verifyLiftCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨heq_lvl, hvalidB⟩, hfast⟩ := hcheck
      have hvalid := validFixStepsBool_sound hvalidB
      have hu_imp : isImproper (ell * stepsProd steps) p u := by
        rw [heq_lvl]; exact isImproper_of_isExtImproper hu
      exact fastLiftChain_sound hn hell hp1 hvalid hu0 hv_len hv_mod hu_imp hfast

/-! ### Level-1 cover-certificate verifier & soundness (pure structural recursion on `rem`) -/

/-- Pair every non-forbidden `v ∈ cands` 1-to-1 with a `CoverCert` from `cs`,
progressively forbidding tried candidates. -/
def zipCandidates (body : ℕ → ℕ → CoverCert → Bool) :
    List ℕ → ℕ → List CoverCert → Bool
  | [], _, [] => true
  | [], _, _ :: _ => false
  | v :: vs, forb, cs =>
    if forb.testBit v then
      zipCandidates body vs forb cs
    else
      match cs with
      | [] => false
      | c :: cs' => body v forb c && zipCandidates body vs (forb ||| (1 <<< v)) cs'

theorem zipCandidates_sound {n p k : ℕ} {u : Fin n → ℕ}
    {cands : List ℕ} {forb : ℕ} {cs : List CoverCert}
    {body : ℕ → ℕ → CoverCert → Bool}
    (hforb : ∀ i : Fin n, k ≤ i.val → forb.testBit (u i % p) = false)
    (hex : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ cands)
    (ht : zipCandidates body cands forb cs = true) :
    ∃ (v : ℕ) (i0 : Fin n) (forb' : ℕ) (c : CoverCert),
      c ∈ cs ∧ k ≤ i0.val ∧ u i0 % p = v ∧
      (∀ j : Fin n, k ≤ j.val → forb'.testBit (u j % p) = false) ∧
      body v forb' c = true := by
  induction cands generalizing forb cs with
  | nil =>
    obtain ⟨_, _, hmem⟩ := hex; simp at hmem
  | cons v vs ih =>
    by_cases hhit : ∃ i0 : Fin n, k ≤ i0.val ∧ u i0 % p = v
    · obtain ⟨i0, hi0_ge, hi0_eq⟩ := hhit
      have hnotforb : forb.testBit v = false := by
        rw [← hi0_eq]; exact hforb i0 hi0_ge
      simp only [zipCandidates, hnotforb, Bool.false_eq_true, ↓reduceIte] at ht
      cases cs with
      | nil => simp at ht
      | cons c cs' =>
        simp only [Bool.and_eq_true] at ht
        exact ⟨v, i0, forb, c, List.mem_cons_self, hi0_ge, hi0_eq, hforb, ht.1⟩
    · have hne_all : ∀ j : Fin n, k ≤ j.val → u j % p ≠ v := fun j hj heq =>
        hhit ⟨j, hj, heq⟩
      have hex' : ∃ i : Fin n, k ≤ i.val ∧ u i % p ∈ vs := by
        obtain ⟨i, hi_ge, hmem⟩ := hex
        simp only [List.mem_cons] at hmem
        exact hmem.elim (fun heq => absurd heq (hne_all i hi_ge)) (fun hr => ⟨i, hi_ge, hr⟩)
      simp only [zipCandidates] at ht
      cases hf : forb.testBit v
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at ht
        cases cs with
        | nil => simp at ht
        | cons c cs' =>
          simp only [Bool.and_eq_true] at ht
          have hforb_next : ∀ j : Fin n, k ≤ j.val → (forb ||| 1 <<< v).testBit (u j % p) = false := by
            intro j hj
            rw [Nat.testBit_or, testBit_one_shiftLeft, hforb j hj]
            have hne : v ≠ u j % p := (hne_all j hj).symm
            simp [hne]
          obtain ⟨v', i0, forb', c', hc', hi0_ge, hi0_eq, hforb', hbody⟩ :=
            ih hforb_next hex' ht.2
          exact ⟨v', i0, forb', c', List.mem_cons_of_mem c hc', hi0_ge, hi0_eq, hforb', hbody⟩
      · simp only [hf, ↓reduceIte] at ht
        exact ih hforb hex' ht

/-- Verify a `CoverCert` against the level-1 search state `(rem, covered, forb, accRev)`.
Pure structural recursion on `rem : ℕ` so Lean's kernel reduces `by decide` directly. -/
def verifyCoverCert (n p ell_target ell_fix half : ℕ)
    (masks : Array ℕ) (covTable : Array (List ℕ)) :
    ℕ → ℕ → ℕ → List ℕ → CoverCert → Bool
  | 0, covered, _, _, .uncov t =>
    decide (t < half) && !covered.testBit t
  | 0, _, _, accRev, .lift lc =>
    verifyLiftCert n p ell_target ell_fix (ell_target + 1) 1 accRev.reverse lc
  | rem' + 1, covered, forb, accRev, .split t children =>
    decide (t < half) && !covered.testBit t &&
      zipCandidates
        (fun v f' sub =>
          verifyCoverCert n p ell_target ell_fix half masks covTable
            rem' (covered ||| (masks[v]?).getD 0) f' (v :: accRev) sub)
        ((covTable[t]?).getD []) forb children
  | rem' + 1, covered, forb, accRev, .extend children =>
    zipCandidates
      (fun v f' sub =>
        verifyCoverCert n p ell_target ell_fix half masks covTable
          rem' (covered ||| (masks[v]?).getD 0) f' (v :: accRev) sub)
      (List.range' 1 half) forb children
  | _, _, _, _, _ => false

/-- Top-level certificate replay verifier: checks `cert` starting from the canonical
root `acc = [1]`, `covered = mask(1)`, `forb = 0`. -/
def verifyCert (n p ell_target ell_fix : ℕ) (cert : CoverCert) : Bool :=
  if n == 0 then
    false
  else
    let half := (p - 1) / 2
    let masks := maskTable n p half
    let covTable := coverersTable n p half
    verifyCoverCert n p ell_target ell_fix half masks covTable
      (n - 1) (masks[1]?.getD 0) 0 [1] cert

theorem verifyCoverCert_sound {n p ell_target ell_fix half : ℕ}
    {rem covered forb : ℕ} {accRev : List ℕ} (cert : CoverCert) {u : Fin n → ℕ}
    (hn : 0 < n) (hp1 : 1 < p) (htarget : 0 < ell_target) (hhalf : half < p)
    (hacc_pos : 0 < accRev.length)
    (hlen : accRev.length + rem = n)
    (hu : isExtImproper ell_target p u)
    (hu0 : u ⟨0, hn⟩ % (ell_fix * p) = 1)
    (hrange : ∀ i : Fin n, 1 ≤ u i % p ∧ u i % p ≤ half)
    (hpref : ∀ (i : ℕ) (hi : i < accRev.length),
      accRev.reverse[i]'(by simpa using hi) = u ⟨i, by omega⟩ % p)
    (hcov_exact : ∀ t : ℕ, covered.testBit t = true ↔
      t < half ∧ ∃ (i : ℕ) (hi : i < accRev.length),
        isBadTime n p (t + 1) (u ⟨i, by omega⟩ % p) = true)
    (hforb : ∀ i : Fin n, accRev.length ≤ i.val → forb.testBit (u i % p) = false)
    (hcheck : verifyCoverCert n p ell_target ell_fix half (maskTable n p half)
      (coverersTable n p half) rem covered forb accRev cert = true) : False := by
  induction rem generalizing covered forb accRev cert u with
  | zero =>
    cases cert with
    | uncov t =>
      simp only [verifyCoverCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcheck
      obtain ⟨ht_lt, huncov⟩ := hcheck
      have hex := exists_unmatched_coverer htarget (by omega) ht_lt hhalf
        (isImproper_of_isExtImproper hu)
        (fun i hi _ hbad => (hcov_exact t).mpr ⟨ht_lt, i, hi, hbad⟩) huncov
      obtain ⟨i, hi_ge, _⟩ := hex
      omega
    | lift lc =>
      simp only [verifyCoverCert] at hcheck
      have hrev_len : accRev.reverse.length = n := by simp; omega
      refine verifyLiftCert_sound lc hn hp1 Nat.one_pos htarget (one_dvd _) hu0 hrev_len
        (fun i => ?_) hu hcheck
      rw [coverVecOfList_get hrev_len i, one_mul]
      exact hpref i.val (by omega)
    | split _ _ => simp [verifyCoverCert] at hcheck
    | extend _ => simp [verifyCoverCert] at hcheck
  | succ rem' ih =>
    cases cert with
    | uncov _ => simp [verifyCoverCert] at hcheck
    | lift _ => simp [verifyCoverCert] at hcheck
    | split t children =>
      simp only [verifyCoverCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcheck
      obtain ⟨⟨ht_lt, huncov⟩, hzip⟩ := hcheck
      have hk_lt : accRev.length < n := by omega
      have hex_cov := exists_unmatched_coverer htarget (by omega) ht_lt hhalf
        (isImproper_of_isExtImproper hu)
        (fun i hi _ hbad => (hcov_exact t).mpr ⟨ht_lt, i, hi, hbad⟩) huncov
      obtain ⟨i_cov, hi_cov_ge, hbad_cov⟩ := hex_cov
      have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧
          u i % p ∈ (coverersTable n p half)[t]?.getD [] :=
        ⟨i_cov, hi_cov_ge, mem_coverersTable ht_lt (hrange i_cov).1 (hrange i_cov).2 hbad_cov⟩
      obtain ⟨v, i0, forb', sub, _, hi0_ge, hi0_eq, hforb', hbody⟩ :=
        zipCandidates_sound hforb hex_mem hzip
      have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
      let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
      let u' := u ∘ σ
      have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
      have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length),
          u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
      have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
      have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
      have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
      exact ih sub (by simp) (by simp; omega) hu'
        (by rw [hu'_0]; exact hu0) (fun i => hrange (σ i))
        (fun i hi => by
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i hlt, ← hu'_pref i hlt]
          · rw [List.getElem_append_right (by simp)]
            simp [hu'_k, hi0_eq])
        (fun t' => by
          simp only [Nat.testBit_or, maskTable_getD hv_le, testBit_badTimeMask,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (hc | ⟨hlt', hbad'⟩)
            · obtain ⟨hlt', i, hi, hb⟩ := (hcov_exact t').mp hc
              refine ⟨hlt', i, Nat.lt_succ_of_lt hi, ?_⟩
              rw [hu'_pref i hi]; exact hb
            · refine ⟨hlt', accRev.length, Nat.lt_succ_self _, ?_⟩
              rw [hu'_k, hi0_eq]; exact hbad'
          · rintro ⟨hlt', i, hi, hbad'⟩
            simp only [List.length_cons] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · left
              refine (hcov_exact t').mpr ⟨hlt', i, hlt, ?_⟩
              rwa [← hu'_pref i hlt]
            · right
              refine ⟨hlt', ?_⟩
              rw [hu'_k, hi0_eq] at hbad'; exact hbad')
        (fun j hj => by
          simp only [List.length_cons] at hj
          exact hforb' (σ j) (hsw.2.2.2 j hj))
        hbody
    | extend children =>
      simp only [verifyCoverCert] at hcheck
      have hk_lt : accRev.length < n := by omega
      have hex_mem : ∃ i : Fin n, accRev.length ≤ i.val ∧ u i % p ∈ List.range' 1 half := by
        refine ⟨⟨accRev.length, hk_lt⟩, le_refl _, ?_⟩
        have hr := hrange ⟨accRev.length, hk_lt⟩
        rw [List.mem_range']
        exact ⟨u ⟨accRev.length, hk_lt⟩ % p - 1, by omega, by omega⟩
      obtain ⟨v, i0, forb', sub, _, hi0_ge, hi0_eq, hforb', hbody⟩ :=
        zipCandidates_sound hforb hex_mem hcheck
      have hsw := swap_step_state u hn hacc_pos hk_lt hi0_ge
      let σ := Equiv.swap (⟨accRev.length, hk_lt⟩ : Fin n) i0
      let u' := u ∘ σ
      have hu'_0 : u' ⟨0, hn⟩ = u ⟨0, hn⟩ := hsw.1
      have hu'_pref : ∀ (i : ℕ) (hi : i < accRev.length),
          u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := hsw.2.1
      have hu'_k : u' ⟨accRev.length, hk_lt⟩ = u i0 := hsw.2.2.1
      have hu' : isExtImproper ell_target p u' := isExtImproper_comp_perm σ hu
      have hv_le : v ≤ half := by rw [← hi0_eq]; exact (hrange i0).2
      exact ih sub (by simp) (by simp; omega) hu'
        (by rw [hu'_0]; exact hu0) (fun i => hrange (σ i))
        (fun i hi => by
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [List.getElem_append_left (by simpa using hlt)]
            rw [hpref i hlt, ← hu'_pref i hlt]
          · rw [List.getElem_append_right (by simp)]
            simp [hu'_k, hi0_eq])
        (fun t' => by
          simp only [Nat.testBit_or, maskTable_getD hv_le, testBit_badTimeMask,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (hc | ⟨hlt', hbad'⟩)
            · obtain ⟨hlt', i, hi, hb⟩ := (hcov_exact t').mp hc
              refine ⟨hlt', i, Nat.lt_succ_of_lt hi, ?_⟩
              rw [hu'_pref i hi]; exact hb
            · refine ⟨hlt', accRev.length, Nat.lt_succ_self _, ?_⟩
              rw [hu'_k, hi0_eq]; exact hbad'
          · rintro ⟨hlt', i, hi, hbad'⟩
            simp only [List.length_cons] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · left
              refine (hcov_exact t').mpr ⟨hlt', i, hlt, ?_⟩
              rwa [← hu'_pref i hlt]
            · right
              refine ⟨hlt', ?_⟩
              rw [hu'_k, hi0_eq] at hbad'; exact hbad')
        (fun j hj => by
          simp only [List.length_cons] at hj
          exact hforb' (σ j) (hsw.2.2.2 j hj))
        hbody

/-- **Main Soundness Theorem for Certificate Replay (`verifyCert_sound`):**
If `ell_target = q ^ k * ell_rem` with `q` prime, `p` odd prime, `Nat.Coprime (q ^ k) p`,
`Nat.Coprime ell_rem (q ^ k * p)`, and `verifyCert n p (q ^ k * ell_rem) (q ^ k) cert = true`,
then `I_ext(n, q ^ k * ell_rem, p) = ∅` (so `p ∣ speedProd v` by `dvd_speedProd_of_not_hasLR_of_no_extImproper`). -/
theorem verifyCert_sound {n p q k ell_rem : ℕ}
    (hn : 2 ≤ n) (hq : Nat.Prime q) (hrem : 0 < ell_rem)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcop_qp : Nat.Coprime (q ^ k) p)
    (hcop_rem : Nat.Coprime ell_rem (q ^ k * p))
    (cert : CoverCert)
    (hcheck : verifyCert n p (q ^ k * ell_rem) (q ^ k) cert = true) :
    ∀ u : Fin n → ℕ, ¬ isExtImproper (q ^ k * ell_rem) p u := by
  intro u0 hu0
  obtain ⟨u, hu, hu0_mod, hrange⟩ :=
    exists_canonical_extImproper_primePow hn hq hrem hp hp2 hcop_qp hcop_rem ⟨u0, hu0⟩
  have hn0 : 0 < n := by omega
  have htarget : 0 < q ^ k * ell_rem := Nat.mul_pos (pow_pos hq.pos k) hrem
  have hu0_p : u ⟨0, hn0⟩ % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (u ⟨0, hn0⟩) (dvd_mul_left p (q ^ k)), hu0_mod,
        Nat.mod_eq_of_lt (by omega)]
  have hhalf_lt : (p - 1) / 2 < p := by omega
  have h1_le_half : 1 ≤ (p - 1) / 2 := by omega
  have hn_ne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [verifyCert, hn_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  exact verifyCoverCert_sound cert hn0 (by omega) htarget hhalf_lt (by simp) (by simp; omega)
    hu hu0_mod hrange
    (fun i hi => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this; simp [hu0_p])
    (fun t => by
      rw [maskTable_getD h1_le_half, testBit_badTimeMask, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hlt, hb⟩
        exact ⟨hlt, 0, by simp, by simpa [hu0_p] using hb⟩
      · rintro ⟨hlt, i, hi, hb⟩
        simp only [List.length_singleton] at hi
        have : i = 0 := by omega
        subst this; exact ⟨hlt, by simpa [hu0_p] using hb⟩)
    (fun i _ => by simp)
    hcheck

/-! ### Live kernel-only (`by decide`, zero `native_decide`) smoke test: `n = 3, p = 7, ell = 4` -/

/-- Explicit compact certificate proving `I_ext(3, 4, 7) = ∅` purely in Lean's kernel
(no `native_decide`, standard axioms only!).
At `n = 3, p = 7`: `half = 3`, `mask(1)` covers `{t=1}` (bit 0); branching on `t=2` (bit 1,
only coverer `v = 3`) then `t=3` (bit 2, only coverer `v = 2`) leaves the unique canonical
tuple `[1, 3, 2]`, whose `2 × 2` binary lifts (`a 0 = 0` fixed!) all close by witnesses
or GCD obstructions. -/
def cert_three_seven : CoverCert :=
  .split 1 [
    .split 2 [
      .lift (.liftSplit 2 true [
        -- [1, 3, 2] → lift by 2 (`a 0 = 0`)
        .liftSplit 2 true [.witness 7, .witness 13, .witness 7, .witness 11],
        -- [1, 3, 9]
        .witness 7,
        -- [1, 10, 2] (GCD obstruction: `2 ∣ 10` and `2 ∣ 2`)
        .gcdFail 0 2,
        -- [1, 10, 9] → lift by 2 (`a 0 = 0`)
        .liftSplit 2 true [.witness 7, .witness 7, .witness 11, .witness 9]
      ])
    ]
  ]

theorem verifyCert_three_seven : verifyCert 3 7 4 4 cert_three_seven = true := by
  decide

/-- Pure kernel-verified (zero `native_decide`) emptiness of `I_ext(3, 4, 7)`. -/
theorem no_extImproper_three_seven : ∀ u : Fin 3 → ℕ, ¬ isExtImproper 4 7 u :=
  verifyCert_sound (n := 3) (p := 7) (q := 2) (k := 2) (ell_rem := 1)
    (by omega) Nat.prime_two (by omega) (isPrimeBool_sound (by decide)) (by omega)
    (by decide) (by decide) cert_three_seven verifyCert_three_seven

end LonelyRunner
