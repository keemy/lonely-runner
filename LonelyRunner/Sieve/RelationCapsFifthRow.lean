module

public import LonelyRunner.Sieve.RelationCapsCore
public import LonelyRunner.Sieve.GenumCaps

@[expose] public section

/-!
# Charged Fifth-Row SOS Soundness (`RelationCapsFifthRow`)

Pure-kernel soundness theorem for Round 7 `#4` (charged fifth-row SOS certificates):
given a core `(rCore, aCore)` (specifically `(4, 6)`) `ThmKMOutCert` and an additional
rank-1 row `(q, b)` supported on `u = a - aCore ≥ 1` outer coordinates (all `±1`),
any odd ternary relation `z` of a counterexample `v : Fin n → ℕ` in the full `(rCore + 1)`-row
span has tail `β = λ b` with `λ ∈ {-1, 0, 1}` and core projection `K * h = λ (K * q)`.

Consequently:
- For `β = 0`, `λ = 0` and the original core span argument survives unchanged.
- For `β ≠ 0`, every non-exceptional term (`β ∉ {b, -b}` or even total weight) remains `≤ 0`,
  while the at most two exceptional odd-weight tail terms `±b` contribute at most the
  positive-part charge computed by `fgTernFifthRowChargeQ` (matching `Charge.lean`).

This module also provides full signed-permutation and rational-span transport connecting
`IsGreedyOddBasis` and `HasRelationCellCaps` directly to `checkFifthRowCert` and
`checkFifthRowCert46`.

All definitions and theorems in this module use strictly `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.RelationCapsFifthRow

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps LonelyRunner.GenumCaps

/-! ## §1. Decidable Checker Definitions -/

/-- Compute the non-negative fifth-row tail charge over `fgTern`, matching `Charge.lean`:
for each canonical term `(h, fh, gh)` with `(wt(h) + u) % 2 = 1`, let
`cost = mult(h) * (gh + (mOut - tVal - 2*u) * fh) * (-1/2)^u`.
If `cost > 0`, add `cost` for each sign matching `ker * h == proj` and `ker * h == -proj`. -/
def fgTernFifthRowChargeQ (ker : List (List ℤ)) (mOut u : ℕ) (tVal : ℚ)
    (proj : List ℤ) (fgTern : List (List ℤ × ℚ × ℚ)) : ℚ :=
  let mOutSubT : ℚ := (mOut : ℚ) - tVal
  let negProj := vecNegZ proj
  let fac : ℚ := ((-1 : ℚ) / 2) ^ u
  (fgTern.map fun (h, fh, gh) =>
    let wt := (h.map Int.natAbs).sum
    if (wt + u) % 2 == 1 then
      let p := kerMulVecZ ker h
      let mult : ℚ := if h.all (· == 0) then 1 else 2
      let cost : ℚ := mult * (gh + (mOutSubT - 2 * (u : ℚ)) * fh) * fac
      if 0 < cost then
        (if p == proj then cost else 0) + (if p == negProj then cost else 0)
      else 0
    else 0).sum

/-- Total charged objective: original core `fgTernMainObjQ` plus `fgTernFifthRowChargeQ`. -/
def fgTernFifthRowObjQ (ker : List (List ℤ)) (mOut u : ℕ) (tVal : ℚ)
    (proj : List ℤ) (fgTern : List (List ℤ × ℚ × ℚ)) : ℚ :=
  fgTernMainObjQ ker mOut tVal fgTern + fgTernFifthRowChargeQ ker mOut u tVal proj fgTern

/-- Verify the `(rCore + 1) × a` ternary orbit matrix `rows` against the core kernel `ker`:
- `aCore < a`, `rows.length == rCore + 1`, every row has length `a` and entries in `{-1, 0, 1}`;
- the first `rCore` rows vanish on coordinates `[aCore, a)` and are orthogonal to `ker` on `[0, aCore)`;
- the last row `rows[rCore]` has all entries `±1` on `[aCore, a)`. -/
def checkFifthRowRowsQ (rCore aCore a : ℕ) (ker : List (List ℤ)) (rows : List (List ℤ)) : Bool :=
  decide (aCore < a) &&
  (rows.length == rCore + 1) &&
  (rows.all fun z => (z.length == a) && (z.all fun x => x == -1 || x == 0 || x == 1)) &&
  ((List.finRange rCore).all fun i =>
    let row := rows.getD i.1 []
    isZeroVecZ (row.drop aCore) && isZeroVecZ (kerMulVecZ ker (row.take aCore))) &&
  (((rows.getD rCore []).drop aCore).all fun x => x == -1 || x == 1)

/-- Complete pure-kernel verifier for a charged `(rCore + 1)`-row SOS certificate built from a
`(n, rCore, aCore)` `ThmKMOutCert` and an `(rCore + 1) × a` orbit representative matrix `rows`. -/
def checkFifthRowCert (n rCore aCore a : ℕ) (rows : List (List ℤ)) (cert : ThmKMOutCert) : Bool :=
  checkThmKMOutCert n rCore aCore cert &&
  decide (a ≤ n) &&
  checkFifthRowRowsQ rCore aCore a cert.ker rows &&
  let proj := kerMulVecZ cert.ker ((rows.getD rCore []).take aCore)
  decide (fgTernFifthRowObjQ cert.ker (n - aCore) (a - aCore) cert.tVal proj cert.fgTern < 0)

/-- Specialization of `checkFifthRowCert` to the `(4, 6)` core + 5th row (`r = 5`, `a > 6`),
matching `Charge.lean` for `k = 19` (`n = 18`) and `k = 20` (`n = 19`) orbit certificates. -/
def checkFifthRowCert46 (n a : ℕ) (rows : List (List ℤ)) (cert : ThmKMOutCert) : Bool :=
  checkFifthRowCert n 4 6 a rows cert

/-! ## §2. Private Trigonometric, Grid-Sum, and Linear-Algebra Helpers -/

private noncomputable def freqDotZ {dKer : ℕ} (m : List ℤ) (u : Fin dKer → ℝ) : ℝ :=
  ∑ d : Fin dKer, (m.getD d.1 0 : ℝ) * u d

private noncomputable def cExpZ {dKer : ℕ} (m : List ℤ) (u : Fin dKer → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * freqDotZ m u : ℝ) * Complex.I)

private noncomputable def evalTrigQ {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) : ℂ :=
  (ps.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum

private lemma evalTrigQ_append {dKer : ℕ} (p q : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ (p ++ q) u = evalTrigQ p u + evalTrigQ q u := by
  simp [evalTrigQ]

private lemma evalTrigQ_perm {dKer : ℕ} {p q : List (List ℤ × ℚ)} (h : p.Perm q)
    (u : Fin dKer → ℝ) : evalTrigQ p u = evalTrigQ q u :=
  (h.map _).sum_eq

private lemma evalTrigQ_mergeSorted {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ (mergeSortedTrigQ ps) u = evalTrigQ ps u := by
  induction hn : ps.length using Nat.strong_induction_on generalizing ps with
  | _ m ih =>
    match ps with
    | [] => simp [mergeSortedTrigQ]
    | [(fr, c)] =>
      unfold mergeSortedTrigQ evalTrigQ
      by_cases hc : c = 0
      · subst hc; simp
      · have hne : (c == 0) = false := beq_false_of_ne hc
        simp [hne]
    | (fr1, c1) :: (fr2, c2) :: rest =>
      have hlen1 : ((fr1, c1 + c2) :: rest).length < m := by simp [← hn]
      have hlen2 : ((fr2, c2) :: rest).length < m := by simp [← hn]
      unfold mergeSortedTrigQ
      by_cases heq : (fr1 == fr2) = true
      · have hfr : fr1 = fr2 := by simpa using heq
        subst hfr
        simp only [heq, ↓reduceIte]
        rw [ih _ hlen1 _ rfl]
        simp only [evalTrigQ, List.map_cons, List.sum_cons, Rat.cast_add, Complex.ofReal_add]
        ring
      · have heqf : (fr1 == fr2) = false := Bool.eq_false_iff.mpr heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (c1 == 0) = true
        · have hc0 : c1 = 0 := by simpa using hc1
          subst hc0
          simp only [hc1, ↓reduceIte]
          rw [ih _ hlen2 _ rfl]
          simp [evalTrigQ]
        · have hc1f : (c1 == 0) = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
          simp only [evalTrigQ, List.map_cons, List.sum_cons]
          have hsub := ih _ hlen2 _ rfl
          simp only [evalTrigQ, List.map_cons, List.sum_cons] at hsub
          rw [hsub]

private lemma evalTrigQ_normalize {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ (normalizeTrigPolyQ ps) u = evalTrigQ ps u := by
  unfold normalizeTrigPolyQ
  rw [evalTrigQ_mergeSorted]
  exact evalTrigQ_perm (List.mergeSort_perm ps _) u

private lemma evalTrigQ_of_trigPolyEqQ {dKer : ℕ} {p q : List (List ℤ × ℚ)}
    (h : trigPolyEqQ p q = true) (u : Fin dKer → ℝ) :
    evalTrigQ p u = evalTrigQ q u := by
  have heq : normalizeTrigPolyQ p = normalizeTrigPolyQ q := by simpa [trigPolyEqQ] using h
  rw [← evalTrigQ_normalize p u, ← evalTrigQ_normalize q u, heq]

private lemma freqDotZ_add {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ (vecAddZ a b) u = freqDotZ a u + freqDotZ b u := by
  unfold freqDotZ vecAddZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (List.zipWith (· + ·) a b).getD d.1 0 = a.getD d.1 0 + b.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega, show d.1 < b.length by omega]
  rw [h1]; push_cast; ring

private lemma freqDotZ_sub {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ (vecSubZ a b) u = freqDotZ a u - freqDotZ b u := by
  unfold freqDotZ vecSubZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (List.zipWith (· - ·) a b).getD d.1 0 = a.getD d.1 0 - b.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega, show d.1 < b.length by omega]
  rw [h1]; push_cast; ring

private lemma freqDotZ_neg {dKer : ℕ} {a : List ℤ} (ha : a.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ (vecNegZ a) u = -freqDotZ a u := by
  unfold freqDotZ vecNegZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (a.map (- ·)).getD d.1 0 = -a.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega]
  rw [h1]; push_cast; ring

private lemma cExpZ_sub {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : cExpZ (vecSubZ a b) u = cExpZ a u * starRingEnd ℂ (cExpZ b u) := by
  unfold cExpZ
  rw [freqDotZ_sub ha hb, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma evalTrigQ_expandSosTermsQ {dKer : ℕ} (sos : List SosTermQ)
    (hnn : ∀ st ∈ sos, 0 ≤ st.weight) (u : Fin dKer → ℝ) :
    (∀ p ∈ expandSosTermsQ dKer sos, p.1.length = dKer) ∧
    ∃ r : ℝ, 0 ≤ r ∧ evalTrigQ (expandSosTermsQ dKer sos) u = (r : ℂ) := by
  induction sos with
  | nil => exact ⟨fun _ hp => by simp [expandSosTermsQ] at hp, 0, le_rfl, rfl⟩
  | cons st rest ih =>
    obtain ⟨hrest_len, r_rest, hr_rest, hev_rest⟩ := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    have hw_nn : (0 : ℝ) ≤ (st.weight : ℝ) := Rat.cast_nonneg.mpr (hnn st (List.mem_cons_self ..))
    let Z : ℂ := (st.pairs.map fun p => if p.1.length = dKer then (p.2 : ℂ) * cExpZ p.1 u else 0).sum
    let singleList : List (List ℤ × ℚ) :=
      st.pairs.flatMap fun (mi, ci) =>
        st.pairs.flatMap fun (mj, cj) =>
          if mi.length == dKer && mj.length == dKer then
            let c : ℚ := st.weight * ((ci * cj : ℤ) : ℚ)
            if c == 0 then [] else [(vecSubZ mi mj, c)]
          else []
    have hsingle_len : ∀ p ∈ singleList, p.1.length = dKer := by
      intro p hp
      dsimp only [singleList] at hp
      rw [List.mem_flatMap] at hp; obtain ⟨⟨mi, ci⟩, _, hp⟩ := hp
      rw [List.mem_flatMap] at hp; obtain ⟨⟨mj, cj⟩, _, hp⟩ := hp
      split_ifs at hp with hlen hc0
      · simp at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hlen
        simp [vecSubZ, hlen.1, hlen.2]
      · simp at hp
    have hsum_flat_C : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → ℂ),
        ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
      intro α β l f g; induction l with
      | nil => simp
      | cons a as ihl => simp [List.flatMap_cons, List.map_append, List.sum_append, ihl]
    have hsingle_ev : evalTrigQ singleList u = (((st.weight : ℝ) * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * starRingEnd ℂ Z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hnorm]
      have hscal : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l <;> simp [mul_add, *]
      have hmul_list : ∀ (l1 l2 : List ℂ), l1.sum * l2.sum = (l1.map fun a => (l2.map fun b => a * b).sum).sum := by
        intro l1 l2
        induction l1 with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.sum_cons, add_mul, List.map_cons, ihx]
          rw [hscal x l2]
      have hconj_list : ∀ l : List ℂ, starRingEnd ℂ l.sum = (l.map (starRingEnd ℂ)).sum := by
        intro l; induction l <;> simp [*]
      dsimp only [evalTrigQ, singleList, Z]
      rw [hsum_flat_C, hconj_list, hmul_list, List.map_map, List.map_map]
      rw [hscal, List.map_map]
      congr 1; refine List.map_congr_left fun p _ => ?_
      rcases p with ⟨mi, ci⟩
      dsimp only [Function.comp_apply]
      rw [hsum_flat_C, hscal]
      simp only [List.map_map]
      congr 1; refine List.map_congr_left fun q _ => ?_
      rcases q with ⟨mj, cj⟩
      dsimp only [Function.comp_apply]
      by_cases hlen : mi.length = dKer ∧ mj.length = dKer
      · simp only [hlen.1, hlen.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hterm : ((st.weight * ((ci * cj : ℤ) : ℚ) : ℚ) : ℝ) * cExpZ (vecSubZ mi mj) u =
            ((st.weight : ℝ) : ℂ) * (((ci : ℂ) * cExpZ mi u) * starRingEnd ℂ ((cj : ℂ) * cExpZ mj u)) := by
          rw [cExpZ_sub hlen.1 hlen.2, map_mul, map_intCast]
          push_cast; ring
        by_cases hc0 : st.weight * ((ci * cj : ℤ) : ℚ) = 0
        · have hc0b : (st.weight * ((ci * cj : ℤ) : ℚ) == 0) = true := by simpa using hc0
          simp only [hc0b, ↓reduceIte, List.map_nil, List.sum_nil]
          have h0 : ((st.weight * ((ci * cj : ℤ) : ℚ) : ℚ) : ℝ) = 0 := by rw [hc0]; simp
          rw [h0, Complex.ofReal_zero, zero_mul] at hterm
          exact hterm
        · have hne : (st.weight * ((ci * cj : ℤ) : ℚ) == 0) = false := beq_false_of_ne hc0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          exact hterm
      · have hlen_b : (mi.length == dKer && mj.length == dKer) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        simp only [hlen_b, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        by_cases hi : mi.length = dKer
        · have hj : mj.length ≠ dKer := fun h => hlen ⟨hi, h⟩
          simp [hi, hj]
        · simp [hi]
    refine ⟨?_, (st.weight : ℝ) * ‖Z‖ ^ 2 + r_rest, by positivity, ?_⟩
    · intro p hp
      change p ∈ singleList ++ expandSosTermsQ dKer rest at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hsingle_len p h1
      · exact hrest_len p h2
    · change evalTrigQ (singleList ++ expandSosTermsQ dKer rest) u = _
      rw [evalTrigQ_append, hsingle_ev, hev_rest, Complex.ofReal_add]

private lemma evalTrigQ_mulCosSubYCutQ {dKer : ℕ} {ki : List ℤ} (hki : ki.length = dKer)
    (yCut : ℚ) (ps : List (List ℤ × ℚ)) (hps : ∀ p ∈ ps, p.1.length = dKer) (u : Fin dKer → ℝ) :
    evalTrigQ (mulCosSubYCutQ ki yCut ps) u =
      ((Real.cos (2 * Real.pi * freqDotZ ki u) - (yCut : ℝ) : ℝ) : ℂ) * evalTrigQ ps u := by
  induction ps with
  | nil => simp [mulCosSubYCutQ, evalTrigQ]
  | cons p rest ih =>
    rcases p with ⟨fr, c⟩
    have hfr : fr.length = dKer := hps (fr, c) (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hcons : mulCosSubYCutQ ki yCut ((fr, c) :: rest) =
        [(vecAddZ fr ki, c * mkRat 1 2), (vecSubZ fr ki, c * mkRat 1 2), (fr, -(yCut * c))] ++
          mulCosSubYCutQ ki yCut rest := rfl
    rw [hcons, evalTrigQ_append, ih']
    simp only [evalTrigQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcos : ((1 / 2 : ℝ) : ℂ) * cExpZ (vecAddZ fr ki) u +
        ((1 / 2 : ℝ) : ℂ) * cExpZ (vecSubZ fr ki) u =
        (Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) * cExpZ fr u := by
      unfold cExpZ
      rw [freqDotZ_add hfr hki, freqDotZ_sub hfr hki, Complex.ofReal_cos, Complex.cos, neg_mul]
      have he1 : Complex.exp ((2 * Real.pi * (freqDotZ fr u + freqDotZ ki u) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * freqDotZ ki u : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * freqDotZ fr u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((2 * Real.pi * (freqDotZ fr u - freqDotZ ki u) : ℝ) * Complex.I) =
          Complex.exp (-((2 * Real.pi * freqDotZ ki u : ℝ) * Complex.I)) *
          Complex.exp ((2 * Real.pi * freqDotZ fr u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; push_cast; ring
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    simp only [Rat.cast_mul, Rat.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_sub, hm1]
    calc (((c : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * cExpZ (vecAddZ fr ki) u +
            (((c : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * cExpZ (vecSubZ fr ki) u +
              -(((yCut : ℝ) : ℂ) * ((c : ℝ) : ℂ)) * cExpZ fr u)) +
            ((Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
              (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum
        = ((c : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * cExpZ (vecAddZ fr ki) u +
            ((1 / 2 : ℝ) : ℂ) * cExpZ (vecSubZ fr ki) u) -
            ((yCut : ℝ) : ℂ) * (((c : ℝ) : ℂ) * cExpZ fr u) +
            ((Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
              (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum := by ring
      _ = ((Real.cos (2 * Real.pi * freqDotZ ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
            (((c : ℝ) : ℂ) * cExpZ fr u + (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ p.1 u).sum) := by
          rw [hcos]; ring

private lemma checkKerFullRankQ_li {dKer a : ℕ} {ker : List (List ℤ)} {kPivots : List ℕ}
    {kAInv : List (List ℤ)} {kDet : ℤ}
    (h : checkKerFullRankQ dKer a ker kPivots kAInv kDet = true) :
    ker.length = dKer ∧ (∀ row ∈ ker, row.length = a) ∧
    LinearIndependent ℚ (fun d : Fin dKer => fun c : Fin a => (((ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ)) := by
  unfold checkKerFullRankQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hdet_pos, hker_len⟩, hker_row⟩, hpiv_len⟩, hpiv_lt⟩, hainv_len⟩, hainv_row⟩, hmul⟩
  refine ⟨hker_len, hker_row, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hdetQ : (kDet : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hdet_pos)
  let piv : Fin dKer → Fin a := fun j =>
    ⟨kPivots.getD j.1 0, by
      have hm := hpiv_lt (kPivots.getD j.1 0)
      have hget : kPivots.getD j.1 0 = kPivots[j.1]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show j.1 < kPivots.length by omega]
      rw [hget] at hm ⊢; exact hm (List.getElem_mem _)⟩
  have hmat : ∀ i j : Fin dKer,
      ∑ k : Fin dKer, (((kAInv.getD i.1 []).getD k.1 0 : ℤ) : ℚ) *
        (((ker.getD k.1 []).getD (piv j).1 0 : ℤ) : ℚ) =
      if i = j then (kDet : ℚ) else 0 := fun i j => by
    have hij := hmul i j
    have hsum : ((List.finRange dKer).map fun k =>
        (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0).sum =
        ∑ k : Fin dKer, (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0 := by
      have hof : (List.finRange dKer).map (fun k : Fin dKer =>
          (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0) =
          List.ofFn (fun k : Fin dKer => (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0) := by
        apply List.ext_getElem (by simp); intro m _ _; simp
      rw [hof, List.sum_ofFn]
    rw [hsum] at hij
    have hij' : (∑ k : Fin dKer, (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0) =
        if i = j then kDet else 0 := by simpa [beq_iff_eq] using hij
    have hQ : ((∑ k : Fin dKer, (kAInv.getD i.1 []).getD k.1 0 * (ker.getD k.1 []).getD (piv j).1 0 : ℤ) : ℚ) =
        ((if i = j then kDet else 0 : ℤ) : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) hij'
    push_cast at hQ
    simpa [apply_ite] using hQ
  let MA : Matrix (Fin dKer) (Fin dKer) ℚ :=
    Matrix.of fun i k => (((kAInv.getD i.1 []).getD k.1 0 : ℤ) : ℚ) / (kDet : ℚ)
  let MK : Matrix (Fin dKer) (Fin dKer) ℚ :=
    Matrix.of fun k j => (((ker.getD k.1 []).getD (piv j).1 0 : ℤ) : ℚ)
  have h1 : MA * MK = 1 := by
    ext i j
    simp only [MA, MK, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, div_mul_eq_mul_div,
      ← Finset.sum_div, hmat i j]
    split_ifs <;> simp [hdetQ]
  have h2 : MK * MA = 1 := mul_eq_one_comm.mp h1
  intro d
  have hα_piv : ∀ j : Fin dKer, ∑ k : Fin dKer, α k * MK k j = 0 := fun j => by
    have := congrFun hα (piv j)
    simpa [MK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hcalc : α d = ∑ j : Fin dKer, (∑ k : Fin dKer, α k * MK k j) * MA j d := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow : ∀ k : Fin dKer, ∑ j : Fin dKer, MK k j * MA j d = if k = d then 1 else 0 := fun k => by
      have := congrFun (congrFun h2 k) d
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc α d = ∑ k : Fin dKer, α k * (if k = d then 1 else 0) := by simp
      _ = ∑ k : Fin dKer, α k * ∑ j : Fin dKer, MK k j * MA j d := by simp_rw [hrow]
      _ = ∑ k : Fin dKer, ∑ j : Fin dKer, α k * MK k j * MA j d := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcalc]
  exact Finset.sum_eq_zero fun j _ => by rw [hα_piv j, zero_mul]

private lemma orthogonal_span_eq_ker_fr {r dKer a : ℕ} (hdim : r + dKer = a)
    {H : Fin r → Fin a → ℚ} {K : Fin dKer → Fin a → ℚ}
    (hH : LinearIndependent ℚ H) (hK : LinearIndependent ℚ K)
    (horth : ∀ k : Fin r, ∀ d : Fin dKer, ∑ c : Fin a, H k c * K d c = 0) :
    (∀ x : Fin a → ℚ, (∀ k : Fin r, ∑ c : Fin a, H k c * x c = 0) ↔
      ∃ u : Fin dKer → ℚ, ∀ c : Fin a, x c = ∑ d : Fin dKer, u d * K d c) ∧
    (∀ y : Fin a → ℚ, (∀ d : Fin dKer, ∑ c : Fin a, K d c * y c = 0) ↔
      y ∈ Submodule.span ℚ (Set.range H)) := by
  let fH : (Fin a → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun x k => ∑ c : Fin a, H k c * x c
      map_add' := fun x y => by ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by ext k; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring }
  let fK : (Fin a → ℚ) →ₗ[ℚ] (Fin dKer → ℚ) :=
    { toFun := fun y d => ∑ c : Fin a, K d c * y c
      map_add' := fun x y => by ext d; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by ext d; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring }
  have hleK : Submodule.span ℚ (Set.range K) ≤ LinearMap.ker fH := by
    rw [Submodule.span_le]; rintro _ ⟨d, rfl⟩
    change fH (K d) = 0; ext k; exact horth k d
  have hleH : Submodule.span ℚ (Set.range H) ≤ LinearMap.ker fK := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    change fK (H k) = 0; ext d; simpa [fK, mul_comm] using horth k d
  have hfinH : Module.finrank ℚ (Submodule.span ℚ (Set.range H)) = r := by
    rw [finrank_span_eq_card hH, Fintype.card_fin]
  have hfinK : Module.finrank ℚ (Submodule.span ℚ (Set.range K)) = dKer := by
    rw [finrank_span_eq_card hK, Fintype.card_fin]
  have hkerH_fin : Module.finrank ℚ (LinearMap.ker fH) ≤ dKer := by
    have hsurj : Function.Surjective fH := by
      have hker_triv : ∀ α : Fin r → ℚ, (∀ x : Fin a → ℚ, ∑ k : Fin r, α k * fH x k = 0) → α = 0 := by
        intro α hα
        rw [Fintype.linearIndependent_iff] at hH
        funext k
        refine hH α ?_ k
        funext c
        have hc := hα (Pi.single c 1)
        simp only [fH, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
      have htop : LinearMap.range fH = ⊤ := by
        by_contra hne
        obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range fH) (lt_top_iff_ne_top.mpr hne)
        let α : Fin r → ℚ := fun k => φ (Pi.single k 1)
        have hα0 : α = 0 := hker_triv α fun x => by
          have hmem : fH x ∈ LinearMap.ker φ := hφ_ker (LinearMap.mem_range_self fH x)
          have hdecomp : fH x = ∑ k : Fin r, fH x k • Pi.single k (1 : ℚ) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          rw [LinearMap.mem_ker, hdecomp, map_sum] at hmem
          simpa [α, smul_eq_mul, mul_comm] using hmem
        apply hφ_ne; apply LinearMap.ext; intro y
        have hdecomp : y = ∑ k : Fin r, y k • Pi.single k (1 : ℚ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        exact Finset.sum_eq_zero fun k _ => by
          have := congrFun hα0 k
          simp [α] at this; simp [this]
      intro y; rw [← LinearMap.mem_range, htop]; trivial
    have hrk := LinearMap.finrank_range_add_finrank_ker fH
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  have hkerK_fin : Module.finrank ℚ (LinearMap.ker fK) ≤ r := by
    have hsurj : Function.Surjective fK := by
      have hker_triv : ∀ α : Fin dKer → ℚ, (∀ x : Fin a → ℚ, ∑ d : Fin dKer, α d * fK x d = 0) → α = 0 := by
        intro α hα
        rw [Fintype.linearIndependent_iff] at hK
        funext d
        refine hK α ?_ d
        funext c
        have hc := hα (Pi.single c 1)
        simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
      have htop : LinearMap.range fK = ⊤ := by
        by_contra hne
        obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range fK) (lt_top_iff_ne_top.mpr hne)
        let α : Fin dKer → ℚ := fun d => φ (Pi.single d 1)
        have hα0 : α = 0 := hker_triv α fun x => by
          have hmem : fK x ∈ LinearMap.ker φ := hφ_ker (LinearMap.mem_range_self fK x)
          have hdecomp : fK x = ∑ d : Fin dKer, fK x d • Pi.single d (1 : ℚ) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          rw [LinearMap.mem_ker, hdecomp, map_sum] at hmem
          simpa [α, smul_eq_mul, mul_comm] using hmem
        apply hφ_ne; apply LinearMap.ext; intro y
        have hdecomp : y = ∑ d : Fin dKer, y d • Pi.single d (1 : ℚ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        exact Finset.sum_eq_zero fun d _ => by
          have := congrFun hα0 d
          simp [α] at this; simp [this]
      intro y; rw [← LinearMap.mem_range, htop]; trivial
    have hrk := LinearMap.finrank_range_add_finrank_ker fK
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  have heqK : Submodule.span ℚ (Set.range K) = LinearMap.ker fH := by
    have hmono : Module.finrank ℚ (Submodule.span ℚ (Set.range K)) ≤ Module.finrank ℚ (LinearMap.ker fH) :=
      Submodule.finrank_mono hleK
    exact Submodule.eq_of_le_of_finrank_eq hleK (by omega)
  have heqH : Submodule.span ℚ (Set.range H) = LinearMap.ker fK := by
    have hmono : Module.finrank ℚ (Submodule.span ℚ (Set.range H)) ≤ Module.finrank ℚ (LinearMap.ker fK) :=
      Submodule.finrank_mono hleH
    exact Submodule.eq_of_le_of_finrank_eq hleH (by omega)
  constructor
  · intro x
    have : x ∈ LinearMap.ker fH ↔ x ∈ Submodule.span ℚ (Set.range K) := by rw [heqK]
    rw [LinearMap.mem_ker, funext_iff, Submodule.mem_span_range_iff_exists_fun] at this
    simpa [fH, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_comm] using this
  · intro y
    have : y ∈ LinearMap.ker fK ↔ y ∈ Submodule.span ℚ (Set.range H) := by rw [heqH]
    rw [LinearMap.mem_ker, funext_iff] at this
    simpa [fK] using this

private lemma sum_exp_grid_fr {N : ℕ} (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
    (∑ k : Fin N, Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
      if m = 0 then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) = ζ ^ (k : ℕ) := fun k => by
    dsimp only [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hm0 : m = 0
  · subst hm0
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hm0, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
          Complex.I_ne_zero
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (N : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hmulZ : m = q * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_ne).mp hdiv
      have hdvd : N ∣ m.natAbs := ⟨q.natAbs, by rw [hmulZ, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
      exact not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd) hm
    rw [geom_sum_eq hζ_ne]
    have hpow : ζ ^ N = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN_ne]
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hpow, sub_self, zero_div]

private lemma one_sub_cos_eq_sum_exp_fr (θ : ℝ) :
    ((1 - Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((-1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring

private lemma one_add_cos_eq_sum_exp_fr (θ : ℝ) :
    ((1 + Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]; ring

private lemma prod_one_sub_cos_eq_sum_fr {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∏ j : Fin m, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((-1 / 2 : ℂ) ^ l1Weight β) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  rw [Complex.ofReal_prod]
  simp_rw [one_sub_cos_eq_sum_exp_fr]
  rw [Finset.prod_univ_sum]
  change (∑ β ∈ ternaryBox m, _) = _
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
  congr 1; congr 1
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma sum_one_add_cos_prod_eq_sum_fr {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∑ i : Fin m, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        (((m : ℂ) - 2 * (l1Weight β : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  have hsingle : ∀ i : Fin m,
      (((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
        ∑ β ∈ ternaryBox m,
          (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) *
            ((-1 / 2 : ℂ) ^ l1Weight β) *
            Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
    intro i
    have hprod :
        ((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
          (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) =
          ∏ j : Fin m, (if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
            else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1; refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hprod, Complex.ofReal_prod]
    have hfac : ∀ j : Fin m,
        (((if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
            else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
          ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
            ((if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ a.natAbs) *
              Complex.exp ((a : ℂ) * (((2 * Real.pi * (v j : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
      intro j; split_ifs
      · exact one_add_cos_eq_sum_exp_fr _
      · exact one_sub_cos_eq_sum_exp_fr _
    simp_rw [hfac]
    rw [Finset.prod_univ_sum]
    change (∑ β ∈ ternaryBox m, _) = _
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase : (∏ j ∈ Finset.univ.erase i,
          (if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ (β j).natAbs) =
          (-1 / 2 : ℂ) ^ (∑ j ∈ Finset.univ.erase i, (β j).natAbs) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [herase]
      have hw : l1Weight β = (β i).natAbs + ∑ j ∈ Finset.univ.erase i, (β j).natAbs :=
        (Finset.add_sum_erase Finset.univ (fun j => (β j).natAbs) (Finset.mem_univ i)).symm
      rw [hw, pow_add]
      rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
    · congr 1
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [Complex.ofReal_sum]
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  have hterm : ∀ i : Fin m,
      (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) = 1 - 2 * ((β i).natAbs : ℂ) := by
    intro i; rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
  unfold l1Weight; push_cast; rfl

private lemma affine_le_zero_between_fr {c0 c1 : ℝ} {lo mid hi : ℕ}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (h1 : c0 + c1 * (lo : ℝ) ≤ 0) (h2 : c0 + c1 * (hi : ℝ) ≤ 0) :
    c0 + c1 * (mid : ℝ) ≤ 0 := by
  have hloR : (lo : ℝ) ≤ (mid : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (mid : ℝ) ≤ (hi : ℝ) := Nat.cast_le.mpr hhi
  by_cases hEq : lo = hi
  · have hm : mid = lo := by omega
    subst hm; exact h1
  · have hpos : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by
      have : (lo : ℝ) < (hi : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hcomb : ((hi : ℝ) - (mid : ℝ)) * (c0 + c1 * (lo : ℝ)) +
        ((mid : ℝ) - (lo : ℝ)) * (c0 + c1 * (hi : ℝ)) ≤ 0 := by nlinarith
    have hid : ((hi : ℝ) - (mid : ℝ)) * (c0 + c1 * (lo : ℝ)) +
        ((mid : ℝ) - (lo : ℝ)) * (c0 + c1 * (hi : ℝ)) =
        ((hi : ℝ) - (lo : ℝ)) * (c0 + c1 * (mid : ℝ)) := by ring
    nlinarith

private lemma yCut_lt_cos_of_distToInt_fr {n : ℕ} {xHi yCut x : ℝ}
    (hxHi_pos : 0 < xHi)
    (hxHi_le : xHi ≤ 3141592 / 1000000)
    (h2pi_le : 2 * 3141593 / 1000000 ≤ xHi * ((n : ℝ) + 1))
    (hyCut_le : yCut ≤ 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720)
    (hdist : distToInt x < 1 / ((n : ℝ) + 1)) :
    yCut < Real.cos (2 * Real.pi * x) := by
  have hper : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * distToInt x) := by
    rw [distToInt_eq_dist1, dist1]
    have h1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - (round x : ℝ))) := by
      have hmul : 2 * Real.pi * x = 2 * Real.pi * (x - (round x : ℝ)) + ((round x : ℤ) : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.cos_add_int_mul_two_pi]
    rw [h1, ← Real.cos_abs (2 * Real.pi * (x - (round x : ℝ))), abs_mul, abs_of_pos (by positivity)]
  rw [hper]
  have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hxHi_lt_pi : xHi < Real.pi := lt_of_le_of_lt hxHi_le hpi_gt
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pi_lt : 2 * Real.pi / ((n : ℝ) + 1) < xHi := by rw [div_lt_iff₀ hn1_pos]; linarith
  have harg_nn : 0 ≤ 2 * Real.pi * distToInt x := mul_nonneg (by positivity) (distToInt_nonneg x)
  have harg_lt : 2 * Real.pi * distToInt x < xHi := by
    have h1 : 2 * Real.pi * distToInt x < 2 * Real.pi / ((n : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hdist (by positivity : (0 : ℝ) < 2 * Real.pi)
      rwa [mul_one_div] at this
    exact lt_trans h1 h2pi_lt
  have hcos_gt : Real.cos xHi < Real.cos (2 * Real.pi * distToInt x) :=
    Real.strictAntiOn_cos ⟨harg_nn, le_of_lt (lt_trans harg_lt hxHi_lt_pi)⟩
      ⟨le_of_lt hxHi_pos, le_of_lt hxHi_lt_pi⟩ harg_lt
  have htay : 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720 ≤ Real.cos xHi :=
    taylor6_le_cos (le_of_lt hxHi_pos)
  linarith

/-! ## §3. Core Charged Fifth-Row SOS Soundness Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Pure-Kernel Soundness Theorem for Charged Fifth-Row SOS Refutation (`not_isCounterexample_of_fifthRowCert`):**
If `checkFifthRowCert n rCore aCore a rows cert = true`, then NO positive counterexample
`v : Fin n → ℕ` (`¬ HasLR v`) can have its odd-weight ternary relations supported on
`S : Fin a ↪ Fin n` and spanned by `H : Fin (rCore + 1) → Fin a → ℚ` matching `rows`,
with the first `rCore` rows orthogonal to `sg * v ∘ S`. -/
theorem not_isCounterexample_of_fifthRowCert
    {n rCore aCore a : ℕ} {rows : List (List ℤ)} {cert : ThmKMOutCert}
    (hcert : checkFifthRowCert n rCore aCore a rows cert = true)
    {v : Fin n → ℕ} (_hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (H : Fin (rCore + 1) → Fin a → ℚ) (hH_li : LinearIndependent ℚ H)
    (hH_eq : ∀ k : Fin (rCore + 1), ∀ c : Fin a,
      H k c = (((rows.getD k.1 []).getD c.1 0 : ℤ) : ℚ))
    (horth_v : ∀ k : Fin rCore,
      ∑ c : Fin a, H k.castSucc c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H)) :
    False := by
  classical
  set dKer := aCore - rCore
  set mOut := n - aCore
  set u := a - aCore
  set proj := kerMulVecZ cert.ker ((rows.getD rCore []).take aCore)
  -- Unpack `checkFifthRowCert`
  unfold checkFifthRowCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hcore_cert, ha_le_n⟩, hrows_ok⟩, hobj_lt0⟩
  -- Unpack `checkFifthRowRowsQ`
  unfold checkFifthRowRowsQ at hrows_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hrows_ok
  rcases hrows_ok with ⟨⟨⟨⟨haCore_lt_a, hrows_len⟩, hrows_tern⟩, hcore_rows_ok⟩, hrow5_tail⟩
  -- Unpack `checkThmKMOutCert`
  unfold checkThmKMOutCert at hcore_cert
  dsimp only at hcore_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hcore_cert
  rcases hcore_cert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hrCore_lt⟩, haCore_le_n⟩, hker_ok⟩, hxHi_pos⟩, hxHi_le⟩,
    h2pi_le⟩, hyCut_lt1⟩, hyCut_tay⟩, htVal_eq⟩, hfg_ok⟩, _hmain_lt0⟩, hsosF_nn⟩, hsosG_nn⟩,
    hstrips_len⟩, ⟨⟨hpeF, hpeG⟩, hstrips_ok⟩⟩
  have hdim : rCore + dKer = aCore := by omega
  have hu_pos : 1 ≤ u := by omega
  have hu_le_mOut : u ≤ mOut := by omega
  obtain ⟨hker_len, hker_row, hker_li⟩ := checkKerFullRankQ_li hker_ok
  -- Core embedding `S_core : Fin aCore ↪ Fin n`, signs `sg_core`, and core matrix `H_core`
  let S_core : Fin aCore ↪ Fin n :=
    ⟨fun c => S ⟨c.1, by omega⟩, fun c1 c2 h => Fin.ext (congrArg (fun x : Fin a => x.1) (S.injective h))⟩
  let sg_core : Fin aCore → ℤ := fun c => sg ⟨c.1, by omega⟩
  have hsg_core : ∀ c : Fin aCore, sg_core c = 1 ∨ sg_core c = -1 := fun c => hsg ⟨c.1, by omega⟩
  let H_core : Fin rCore → Fin aCore → ℚ := fun k c => H k.castSucc ⟨c.1, by omega⟩
  let K' : Fin dKer → Fin aCore → ℚ := fun d c => (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ)
  -- Helper: length of each row of `rows` is `a`
  have hrow_len : ∀ k : Fin (rCore + 1), (rows.getD k.1 []).length = a := fun k => by
    have hk : k.1 < rows.length := by omega
    have hget : rows.getD k.1 [] = rows[k.1] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    exact (hrows_tern _ (List.getElem_mem hk)).1
  -- First `rCore` rows vanish on coordinates `c ≥ aCore`
  have hH_tail0 : ∀ (k : Fin rCore) (c : Fin a), aCore ≤ c.1 → H k.castSucc c = 0 := by
    intro k c hc
    rw [hH_eq k.castSucc c]
    have hzero := (hcore_rows_ok k).1
    unfold isZeroVecZ at hzero
    rw [List.all_eq_true] at hzero
    set row := rows.getD k.1 []
    have hlen : row.length = a := hrow_len k.castSucc
    have hidx_drop : c.1 - aCore < (row.drop aCore).length := by simp [hlen]; omega
    have hmem : (row.drop aCore)[c.1 - aCore] ∈ row.drop aCore := List.getElem_mem hidx_drop
    have hval0 : (row.drop aCore)[c.1 - aCore] = 0 := by simpa using hzero _ hmem
    have hget : row.getD c.1 0 = (row.drop aCore)[c.1 - aCore] := by
      have hc_lt : c.1 < row.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some,
        List.getElem_drop]
      congr 1; omega
    change ((row.getD c.1 0 : ℤ) : ℚ) = 0
    rw [hget, hval0]; simp
  -- Core rows `H_core` are linearly independent
  have hH_core_li : LinearIndependent ℚ H_core := by
    rw [Fintype.linearIndependent_iff] at hH_li ⊢
    intro α hα
    let α' : Fin (rCore + 1) → ℚ := fun k => if hk : k.1 < rCore then α ⟨k.1, hk⟩ else 0
    have hα'_sum : ∑ k : Fin (rCore + 1), α' k • H k = 0 := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Fin.sum_univ_castSucc]
      have hlast : α' (Fin.last rCore) = 0 := by simp [α']
      rw [hlast, zero_mul, add_zero]
      have hcast : ∀ k : Fin rCore, α' k.castSucc = α k := fun k => by simp [α', k.2]
      simp_rw [hcast]
      by_cases hc : c.1 < aCore
      · have := congrFun hα ⟨c.1, hc⟩
        simpa [H_core, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [hH_tail0 k c (by omega), mul_zero]
    have hα'0 := hH_li α' hα'_sum
    intro k
    have := hα'0 k.castSucc
    simpa [α', k.2] using this
  -- Helper for `kerMulVecZ` entries
  have hkerMul_len : ∀ h : List ℤ, (kerMulVecZ cert.ker h).length = dKer := fun h => by
    simp [kerMulVecZ, hker_len, dKer]
  have hkerMul_get : ∀ (h : List ℤ) (hh_len : h.length = aCore) (d : Fin dKer),
      (kerMulVecZ cert.ker h).getD d.1 0 = ∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * h.getD c.1 0 := by
    intro h hh_len d
    have hd : d.1 < cert.ker.length := by omega
    have hkrow_len : (cert.ker.getD d.1 []).length = aCore := by
      have hget : cert.ker.getD d.1 [] = cert.ker[d.1] := by simp [List.getD_eq_getElem?_getD, hd]
      rw [hget]; exact hker_row _ (List.getElem_mem hd)
    have h1 : (kerMulVecZ cert.ker h).getD d.1 0 = (List.zipWith (· * ·) (cert.ker.getD d.1 []) h).sum := by
      simp [kerMulVecZ, List.getD_eq_getElem?_getD, hd]
    rw [h1]
    set row := cert.ker.getD d.1 []
    have hzip : List.zipWith (· * ·) row h =
        List.ofFn (fun c : Fin aCore => row.getD c.1 0 * h.getD c.1 0) := by
      apply List.ext_getElem (by simp [hh_len, hkrow_len])
      intro i hi1 hi2
      have hi_a : i < aCore := by simpa using hi2
      have hi_row : i < row.length := by omega
      have hi_h : i < h.length := by omega
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi_row, List.getElem?_eq_getElem hi_h, Option.getD_some]
    rw [hzip, List.sum_ofFn]
  -- `H_core` is orthogonal to `K'`
  have horth_ker : ∀ k : Fin rCore, ∀ d : Fin dKer, ∑ c : Fin aCore, H_core k c * K' d c = 0 := by
    intro k d
    have hzero := (hcore_rows_ok k).2
    unfold isZeroVecZ at hzero
    rw [List.all_eq_true] at hzero
    set rtake := (rows.getD k.1 []).take aCore
    have hrowk_len : (rows.getD k.1 []).length = a := by simpa using hrow_len k.castSucc
    have htake_len : rtake.length = aCore := by
      rw [List.length_take, hrowk_len]; omega
    have hd : d.1 < (kerMulVecZ cert.ker rtake).length := by rw [hkerMul_len]; exact d.2
    have hd0 : (kerMulVecZ cert.ker rtake).getD d.1 0 = 0 := by
      have hget : (kerMulVecZ cert.ker rtake).getD d.1 0 = (kerMulVecZ cert.ker rtake)[d.1] := by
        simp [List.getD_eq_getElem?_getD, hd]
      rw [hget]; simpa using hzero _ (List.getElem_mem hd)
    rw [hkerMul_get rtake htake_len d] at hd0
    have htake_get : ∀ c : Fin aCore, rtake.getD c.1 0 = (rows.getD k.1 []).getD c.1 0 := fun c => by
      have hc1 : c.1 < rtake.length := by omega
      have hc2 : c.1 < (rows.getD k.1 []).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2]
      simp [rtake]
    have hZ : (∑ c : Fin aCore, (rows.getD k.1 []).getD c.1 0 * (cert.ker.getD d.1 []).getD c.1 0) = 0 := by
      calc ∑ c : Fin aCore, (rows.getD k.1 []).getD c.1 0 * (cert.ker.getD d.1 []).getD c.1 0
          = ∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * rtake.getD c.1 0 :=
            Finset.sum_congr rfl fun c _ => by rw [htake_get c, mul_comm]
        _ = 0 := hd0
    have hQ : (∑ c : Fin aCore, H_core k c * K' d c) =
        ((∑ c : Fin aCore, (rows.getD k.1 []).getD c.1 0 * (cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [H_core, K']
      rw [hH_eq k.castSucc ⟨c.1, by omega⟩]; rfl
    rw [hQ, hZ]; simp
  -- `H_core` is orthogonal to `sg_core * v ∘ S_core`
  have horth_v_core : ∀ k : Fin rCore,
      ∑ c : Fin aCore, H_core k c * ((sg_core c * (v (S_core c) : ℤ) : ℤ) : ℚ) = 0 := by
    intro k
    have hv := horth_v k
    rw [← hv]
    symm
    have hsplit : (Finset.univ : Finset (Fin a)) =
        (Finset.univ.filter fun c : Fin a => c.1 < aCore) ∪
        (Finset.univ.filter fun c : Fin a => ¬ c.1 < aCore) := by
      ext c; simp; omega
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin a => c.1 < aCore)
        (Finset.univ.filter fun c : Fin a => ¬ c.1 < aCore) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail0 : ∑ c ∈ Finset.univ.filter (fun c : Fin a => ¬ c.1 < aCore),
        H k.castSucc c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        rw [Finset.mem_filter] at hc
        rw [hH_tail0 k c (by omega), zero_mul]
    rw [htail0, add_zero]
    refine Finset.sum_bij (fun c _ => ⟨c.1, by
        have := (Finset.mem_filter.mp ‹_›).2; exact this⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c1 _ c2 _ h => Fin.ext (congrArg (fun x : Fin aCore => x.1) h))
      (fun c _ => ⟨⟨c.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, Fin.ext rfl⟩)
      (fun c _ => rfl)
  -- Orthogonal complement duality on the core `(rCore, aCore)`
  obtain ⟨hspanK, hspanH⟩ := orthogonal_span_eq_ker_fr hdim hH_core_li hker_li horth_ker
  obtain ⟨u0, hu0⟩ := (hspanK (fun c => ((sg_core c * (v (S_core c) : ℤ) : ℤ) : ℚ))).mp horth_v_core
  let uOf (t : ℝ) : Fin dKer → ℝ := fun d => (u0 d : ℝ) * t
  have hu_dot_c : ∀ (t : ℝ) (c : Fin aCore),
      ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d =
        (sg_core c : ℝ) * (v (S_core c) : ℝ) * t := fun t c => by
    have hQ : (∑ d : Fin dKer, u0 d * K' d c) = ((sg_core c * (v (S_core c) : ℤ) : ℤ) : ℚ) := (hu0 c).symm
    have hR : (∑ d : Fin dKer, (u0 d : ℝ) * (K' d c : ℝ)) = (sg_core c : ℝ) * (v (S_core c) : ℝ) := by
      have hc := congrArg (fun q : ℚ => (q : ℝ)) hQ
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hc
    calc ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d
        = (∑ d : Fin dKer, (u0 d : ℝ) * (K' d c : ℝ)) * t := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by dsimp only [K', uOf]; push_cast; ring
      _ = (sg_core c : ℝ) * (v (S_core c) : ℝ) * t := by rw [hR]
  have hcos_active : ∀ (t : ℝ) (c : Fin aCore),
      Real.cos (2 * Real.pi * freqDotZ (cert.ker.map fun row => row.getD c.1 0) (uOf t)) =
        Real.cos (2 * Real.pi * (v (S_core c) : ℝ) * t) := fun t c => by
    have hdot : freqDotZ (cert.ker.map fun row => row.getD c.1 0) (uOf t) =
        ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d := by
      unfold freqDotZ
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd : d.1 < cert.ker.length := by omega
      have h1 : (cert.ker.map fun row => row.getD c.1 0).getD d.1 0 = (cert.ker.getD d.1 []).getD c.1 0 := by
        simp [List.getD_eq_getElem?_getD, hd]
      rw [h1]
    rw [hdot, hu_dot_c t c]
    rcases hsg_core c with h1 | hm1
    · simp [h1]; ring_nf
    · simp only [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [show 2 * Real.pi * (-(v (S_core c) : ℝ) * t) = -(2 * Real.pi * (v (S_core c) : ℝ) * t) by ring,
          Real.cos_neg]
  -- Parameterize the `mOut = n - aCore` runners outside `S_core` via `eOut`
  have hcard_out : Fintype.card {j : Fin n // j ∉ Set.range S_core} = mOut := by
    rw [Fintype.card_subtype]
    have hcomp : ((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Set.range S_core)) =
        Finset.univ \ (Finset.univ.image S_core) := by ext j; simp [Set.mem_range]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ S_core.injective, Finset.card_univ, Fintype.card_fin]
  let eOut : Fin mOut ≃ {j : Fin n // j ∉ Set.range S_core} := (Fintype.equivFinOfCardEq hcard_out).symm
  let vOut : Fin mOut → ℕ := fun k => v (eOut k).1
  -- Fifth-row tail `b` on `Fin u` and canonical outer tail vector `βPos : Fin mOut → ℤ`
  let row5 := rows.getD rCore []
  have hrow5_len : row5.length = a := hrow_len (Fin.last rCore)
  have hrow5_tail_pm1 : ∀ c : Fin a, aCore ≤ c.1 → row5.getD c.1 0 = -1 ∨ row5.getD c.1 0 = 1 := by
    intro c hc
    have hidx : c.1 - aCore < (row5.drop aCore).length := by simp [hrow5_len]; omega
    have hmem : (row5.drop aCore)[c.1 - aCore] ∈ row5.drop aCore := List.getElem_mem hidx
    have hpm : (row5.drop aCore)[c.1 - aCore] = -1 ∨ (row5.drop aCore)[c.1 - aCore] = 1 := by
      have h1 := hrow5_tail _ hmem
      simpa [Bool.or_eq_true, beq_iff_eq] using h1
    have hget : row5.getD c.1 0 = (row5.drop aCore)[c.1 - aCore] := by
      have hc_lt : c.1 < row5.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some,
        List.getElem_drop]
      congr 1; omega
    rwa [hget]
  let βPos : Fin mOut → ℤ := fun k =>
    if hmem : (eOut k).1 ∈ Set.range S then
      let c := Classical.choose hmem
      sg c * row5.getD c.1 0
    else 0
  have hβPos_S_tail : ∀ (c : Fin a) (hc : aCore ≤ c.1),
      ∃ k : Fin mOut, (eOut k).1 = S c ∧ βPos k = sg c * row5.getD c.1 0 := by
    intro c hc
    have hnot : S c ∉ Set.range S_core := by
      rintro ⟨c', hc'⟩
      have hval : c'.1 = c.1 := congrArg Fin.val (S.injective hc')
      omega
    refine ⟨eOut.symm ⟨S c, hnot⟩, by simp, ?_⟩
    dsimp only [βPos]
    have hmem : (eOut (eOut.symm ⟨S c, hnot⟩)).1 ∈ Set.range S := ⟨c, by simp⟩
    rw [dite_eq_left hmem]
    have hchoose : Classical.choose hmem = c := S.injective ((Classical.choose_spec hmem).trans (by simp))
    rw [hchoose]
  have hβPos_box : βPos ∈ ternaryBox mOut := by
    rw [mem_ternaryBox]; intro k; dsimp only [βPos]
    split_ifs with hmem
    · set c := Classical.choose hmem
      have hc_ge : aCore ≤ c.1 := by
        by_contra hlt; push Not at hlt
        exact (eOut k).2 ⟨⟨c.1, hlt⟩, Classical.choose_spec hmem⟩
      rcases hsg c with hs | hs <;> rcases hrow5_tail_pm1 c hc_ge with hb | hb <;>
        (rw [hs, hb]; decide)
    · exact Or.inr (Or.inl rfl)
  have hβNeg_box : (-βPos) ∈ ternaryBox mOut := by
    rw [mem_ternaryBox]; intro k
    rcases (mem_ternaryBox.mp hβPos_box) k with h1 | h1 | h1 <;> simp [h1]
  have hβPos_wt : l1Weight βPos = u := by
    unfold l1Weight
    let tailFin : Finset (Fin mOut) := Finset.univ.filter fun k : Fin mOut => (eOut k).1 ∈ Set.range S
    have hsum_filt : ∑ k : Fin mOut, (βPos k).natAbs = ∑ k ∈ tailFin, (βPos k).natAbs := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hnot : (eOut k).1 ∉ Set.range S := by simpa [tailFin] using hk
      dsimp only [βPos]; rw [dite_eq_right hnot]; rfl
    rw [hsum_filt]
    have hval1 : ∀ k ∈ tailFin, (βPos k).natAbs = 1 := by
      intro k hk
      have hmem : (eOut k).1 ∈ Set.range S := (Finset.mem_filter.mp hk).2
      dsimp only [βPos]; rw [dite_eq_left hmem]
      set c := Classical.choose hmem
      have hc_ge : aCore ≤ c.1 := by
        by_contra hlt; push Not at hlt
        exact (eOut k).2 ⟨⟨c.1, hlt⟩, Classical.choose_spec hmem⟩
      rcases hsg c with hs | hs <;> rcases hrow5_tail_pm1 c hc_ge with hb | hb <;>
        (rw [hs, hb]; decide)
    rw [Finset.sum_congr rfl hval1, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : tailFin.card = u := by
      have hbij : tailFin.card = (Finset.univ : Finset (Fin u)).card := by
        refine Finset.card_bij (fun k hk =>
          ⟨(Classical.choose (Finset.mem_filter.mp hk).2).1 - aCore, by
            have := (Classical.choose (Finset.mem_filter.mp hk).2).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k1 hk1 k2 hk2 heq => by
            have h1 := (Finset.mem_filter.mp hk1).2
            have h2 := (Finset.mem_filter.mp hk2).2
            have hc1 : aCore ≤ (Classical.choose h1).1 := by
              by_contra hlt; push Not at hlt
              exact (eOut k1).2 ⟨⟨(Classical.choose h1).1, hlt⟩, Classical.choose_spec h1⟩
            have hc2 : aCore ≤ (Classical.choose h2).1 := by
              by_contra hlt; push Not at hlt
              exact (eOut k2).2 ⟨⟨(Classical.choose h2).1, hlt⟩, Classical.choose_spec h2⟩
            have hval : (Classical.choose h1).1 = (Classical.choose h2).1 := by
              have := congrArg Fin.val heq; dsimp only at this; omega
            have hce : Classical.choose h1 = Classical.choose h2 := Fin.ext hval
            have he : (eOut k1).1 = (eOut k2).1 := by
              rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, hce]
            exact eOut.injective (Subtype.ext he))
          (fun j _ => by
            let c : Fin a := ⟨aCore + j.1, by omega⟩
            obtain ⟨k, hk_eq, _⟩ := hβPos_S_tail c (by dsimp [c]; omega)
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hk_eq.symm⟩⟩, ?_⟩
            apply Fin.ext; dsimp only
            have hchoose : Classical.choose (⟨c, hk_eq.symm⟩ : (eOut k).1 ∈ Set.range S) = c :=
              S.injective ((Classical.choose_spec (⟨c, hk_eq.symm⟩ : (eOut k).1 ∈ Set.range S)).trans hk_eq)
            rw [hchoose]; dsimp [c]; omega)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    exact hcard
  have hβNeg_wt : l1Weight (-βPos) = u := by
    have : l1Weight (-βPos) = l1Weight βPos := by unfold l1Weight; simp [Int.natAbs_neg]
    rw [this, hβPos_wt]
  have hβPos_ne0 : βPos ≠ 0 := by
    intro h0; have := hβPos_wt; rw [h0] at this; simp [l1Weight] at this; omega
  have hβNeg_ne0 : -βPos ≠ 0 := neg_ne_zero.mpr hβPos_ne0
  have hβPos_ne_neg : βPos ≠ -βPos := by
    intro heq
    apply hβPos_ne0; funext k
    have hk := congrFun heq k
    simp only [Pi.neg_apply] at hk
    change βPos k = 0; omega
  -- Key structural lemma: any odd ternary relation `z` decomposes with `lamZ ∈ {-1, 0, 1}`!
  have hodd_decomp : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      ∃ lamZ : ℤ, (lamZ = -1 ∨ lamZ = 0 ∨ lamZ = 1) ∧
        (∀ k : Fin mOut, z (eOut k).1 = lamZ * βPos k) ∧
        (∀ d : Fin dKer,
          ∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * (sg_core c * z (S_core c)) =
            lamZ * proj.getD d.1 0) := by
    intro z hz hodd_z
    obtain ⟨hz_supp, hz_span⟩ := hodd z hz hodd_z
    rw [Submodule.mem_span_range_iff_exists_fun] at hz_span
    obtain ⟨α, hα⟩ := hz_span
    let lamQ : ℚ := α (Fin.last rCore)
    -- On any tail coordinate `c` (`aCore ≤ c.1`), `sg c * z (S c) = lamQ * row5[c]`
    have htail_eq : ∀ c : Fin a, aCore ≤ c.1 →
        ((sg c * z (S c) : ℤ) : ℚ) = lamQ * ((row5.getD c.1 0 : ℤ) : ℚ) := by
      intro c hc
      have hc_eq := congrFun hα c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc_eq
      rw [Fin.sum_univ_castSucc] at hc_eq
      have hfirst0 : ∑ k : Fin rCore, α k.castSucc * H k.castSucc c = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hH_tail0 k c hc, mul_zero]
      rw [hfirst0, zero_add, hH_eq (Fin.last rCore) c] at hc_eq
      exact hc_eq.symm
    -- Pick the first tail coordinate `c0 = ⟨aCore, _⟩` to pin down `lamQ = (lamZ : ℚ)` with `lamZ ∈ {-1, 0, 1}`
    let c0 : Fin a := ⟨aCore, by omega⟩
    let lamZ : ℤ := sg c0 * z (S c0) * row5.getD c0.1 0
    have hlamZ_tern : lamZ = -1 ∨ lamZ = 0 ∨ lamZ = 1 := by
      have hz0 := (mem_ternaryRels.mp hz).1 (S c0)
      rcases hsg c0 with hs | hs <;> rcases hz0 with hz' | hz' | hz' <;>
        rcases hrow5_tail_pm1 c0 (le_refl aCore) with hb | hb <;>
        (dsimp only [lamZ]; rw [hs, hz', hb]; decide)
    have hlamQ_eq : lamQ = (lamZ : ℚ) := by
      have h0 := htail_eq c0 (le_refl aCore)
      have hb2 : ((row5.getD c0.1 0 : ℤ) : ℚ) * ((row5.getD c0.1 0 : ℤ) : ℚ) = 1 := by
        rcases hrow5_tail_pm1 c0 (le_refl aCore) with hb | hb <;> (rw [hb]; norm_num)
      calc lamQ = lamQ * (((row5.getD c0.1 0 : ℤ) : ℚ) * ((row5.getD c0.1 0 : ℤ) : ℚ)) := by rw [hb2, mul_one]
        _ = (lamQ * ((row5.getD c0.1 0 : ℤ) : ℚ)) * ((row5.getD c0.1 0 : ℤ) : ℚ) := by ring
        _ = ((sg c0 * z (S c0) : ℤ) : ℚ) * ((row5.getD c0.1 0 : ℤ) : ℚ) := by rw [← h0]
        _ = (lamZ : ℚ) := by dsimp [lamZ]; push_cast; ring
    refine ⟨lamZ, hlamZ_tern, ?_, ?_⟩
    · intro k
      dsimp only [βPos]
      split_ifs with hmem
      · set c := Classical.choose hmem
        have hc_eq : S c = (eOut k).1 := Classical.choose_spec hmem
        have hc_ge : aCore ≤ c.1 := by
          by_contra hlt; push Not at hlt
          exact (eOut k).2 ⟨⟨c.1, hlt⟩, hc_eq⟩
        have hq := htail_eq c hc_ge
        rw [hlamQ_eq] at hq
        have hzZ : sg c * z (S c) = lamZ * row5.getD c.1 0 := by exact_mod_cast hq
        have hsg2 : sg c * sg c = 1 := by rcases hsg c with hs | hs <;> simp [hs]
        calc z (eOut k).1 = z (S c) := congrArg z hc_eq.symm
          _ = (sg c * sg c) * z (S c) := by rw [hsg2, one_mul]
          _ = sg c * (sg c * z (S c)) := by ring
          _ = sg c * (lamZ * row5.getD c.1 0) := by rw [hzZ]
          _ = lamZ * (sg c * row5.getD c.1 0) := by ring
      · rw [mul_zero]; exact hz_supp (eOut k).1 hmem
    · intro d
      -- On the core coordinates `c : Fin aCore`, `sg_core c * z (S_core c) - lamZ * row5[c] ∈ span H_core`
      let diff : Fin aCore → ℚ := fun c =>
        ((sg_core c * z (S_core c) : ℤ) : ℚ) - (lamZ : ℚ) * ((row5.getD c.1 0 : ℤ) : ℚ)
      have hdiff_span : diff ∈ Submodule.span ℚ (Set.range H_core) := by
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun k => α k.castSucc, ?_⟩
        funext c
        have hc_eq := congrFun hα ⟨c.1, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc_eq ⊢
        rw [Fin.sum_univ_castSucc, hH_eq (Fin.last rCore) ⟨c.1, by omega⟩] at hc_eq
        dsimp only [diff, H_core, sg_core]
        change ∑ x : Fin rCore, α x.castSucc * H x.castSucc ⟨c.1, by omega⟩ =
          ((sg ⟨c.1, by omega⟩ * z (S ⟨c.1, by omega⟩) : ℤ) : ℚ) - (lamZ : ℚ) * ((row5.getD c.1 0 : ℤ) : ℚ)
        rw [← hc_eq, ← hlamQ_eq]; dsimp only [lamQ, row5, Fin.val_last]; ring
      have hdiff_ker := (hspanH diff).mpr hdiff_span d
      have hproj_d : proj.getD d.1 0 = ∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * row5.getD c.1 0 := by
        have htake_len : (row5.take aCore).length = aCore := by simp [hrow5_len]; omega
        rw [show proj = kerMulVecZ cert.ker (row5.take aCore) from rfl, hkerMul_get _ htake_len d]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc1 : c.1 < (row5.take aCore).length := by omega
        have hc2 : c.1 < row5.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
          List.getElem?_eq_getElem hc2, Option.getD_some, List.getElem_take]
      have hQ : ((∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * (sg_core c * z (S_core c)) : ℤ) : ℚ) =
          ((lamZ * proj.getD d.1 0 : ℤ) : ℚ) := by
        rw [hproj_d]; push_cast
        have hsum_sub : (∑ c : Fin aCore, K' d c * ((sg_core c * z (S_core c) : ℤ) : ℚ)) -
            (lamZ : ℚ) * (∑ c : Fin aCore, K' d c * ((row5.getD c.1 0 : ℤ) : ℚ)) = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          convert hdiff_ker using 2 with c _
          dsimp only [diff]; ring
        have heq := sub_eq_zero.mp hsum_sub
        simpa [K'] using heq
      exact_mod_cast hQ
  -- Now construct `P0, P1, fProj, gProj, dProj, Phi` identically to `not_isCounterexample_of_thmKMOutCert`
  let P0 (t : ℝ) : ℝ := ∏ j : Fin mOut, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let P1 (t : ℝ) : ℝ := ∑ i : Fin mOut, (1 + Real.cos (2 * Real.pi * (vOut i : ℝ) * t)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let fProj := (fgTernProjectQ cert.ker cert.tVal cert.fgTern).1
  let gProj := (fgTernProjectQ cert.ker cert.tVal cert.fgTern).2.1
  let dProj := (fgTernProjectQ cert.ker cert.tVal cert.fgTern).2.2
  have hdProj_eq : ∀ u' : Fin dKer → ℝ,
      evalTrigQ dProj u' = evalTrigQ gProj u' - ((cert.tVal : ℝ) : ℂ) * evalTrigQ fProj u' := by
    intro u'
    suffices h : ∀ xs : List (List ℤ × ℚ × ℚ),
        evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).2.2 u' =
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).2.1 u' -
          ((cert.tVal : ℝ) : ℂ) * evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).1 u' from h cert.fgTern
    intro xs
    induction xs with
    | nil => simp [fgTernProjectQ, evalTrigQ]
    | cons item rest ih =>
      rcases item with ⟨h, fh, gh⟩
      simp only [fgTernProjectQ, List.flatMap_cons, evalTrigQ_append] at ih ⊢
      rw [ih]
      split_ifs <;> simp only [evalTrigQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Rat.cast_sub, Rat.cast_mul, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
  let Phi (t : ℝ) : ℂ :=
    evalTrigQ gProj (uOf t) * (P0 t : ℂ) +
      evalTrigQ fProj (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)
  -- STEP 1: Pointwise nonnegativity `∀ t, ∃ r ≥ 0, Phi t = (r : ℂ)`
  have hxHi_posR : (0 : ℝ) < (cert.xHi : ℝ) := Rat.cast_pos.mpr hxHi_pos
  have hxHi_leR : (cert.xHi : ℝ) ≤ 3141592 / 1000000 := by
    have hq : (cert.xHi : ℝ) ≤ ((mkRat 3141592 1000000 : ℚ) : ℝ) := by exact_mod_cast hxHi_le
    norm_num at hq; linarith
  have h2pi_leR : 2 * 3141593 / 1000000 ≤ (cert.xHi : ℝ) * ((n : ℝ) + 1) := by
    have hq : ((2 * mkRat 3141593 1000000 : ℚ) : ℝ) ≤ ((cert.xHi * ((n : ℚ) + 1) : ℚ) : ℝ) := by
      exact_mod_cast h2pi_le
    push_cast at hq; norm_num at hq; linarith
  have hyCut_lt1R : (cert.yCut : ℝ) < 1 := by exact_mod_cast hyCut_lt1
  have hyCut_tayR : (cert.yCut : ℝ) ≤ 1 - (cert.xHi : ℝ) ^ 2 / 2 + (cert.xHi : ℝ) ^ 4 / 24 - (cert.xHi : ℝ) ^ 6 / 720 := by
    have hq := Rat.cast_le (K := ℝ).mpr hyCut_tay
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    have hm2 : ((mkRat 1 24 : ℚ) : ℝ) = 1 / 24 := by norm_num
    have hm3 : ((mkRat 1 720 : ℚ) : ℝ) = 1 / 720 := by norm_num
    push_cast at hq; rw [hm1, hm2, hm3] at hq; linarith
  have htVal_eqR : (cert.tVal : ℝ) * (1 - (cert.yCut : ℝ)) = 1 + (cert.yCut : ℝ) := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) htVal_eq; push_cast at hq; exact hq
  have hPhi_nonneg : ∀ t : ℝ, ∃ r : ℝ, 0 ≤ r ∧ Phi t = (r : ℂ) := by
    intro t
    obtain ⟨_, rf, hrf_nn, hrf_ev⟩ := evalTrigQ_expandSosTermsQ cert.sosF hsosF_nn (uOf t)
    obtain ⟨_, rg, hrg_nn, hrg_ev⟩ := evalTrigQ_expandSosTermsQ cert.sosG hsosG_nn (uOf t)
    have hf_eq : evalTrigQ fProj (uOf t) = (rf : ℂ) := (evalTrigQ_of_trigPolyEqQ hpeF (uOf t)).trans hrf_ev
    have hg_eq : evalTrigQ gProj (uOf t) = (rg : ℂ) := (evalTrigQ_of_trigPolyEqQ hpeG (uOf t)).trans hrg_ev
    have hc_nn : ∀ j : Fin mOut, 0 ≤ 1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.cos_le_one (2 * Real.pi * (vOut j : ℝ) * t)]
    have hp_nn : ∀ j : Fin mOut, 0 ≤ 1 + Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.neg_one_le_cos (2 * Real.pi * (vOut j : ℝ) * t)]
    have hP0_nn : 0 ≤ P0 t := Finset.prod_nonneg fun j _ => hc_nn j
    have hP1_nn : 0 ≤ P1 t := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j)
    refine ⟨rg * P0 t + rf * (P1 t - (cert.tVal : ℝ) * P0 t), ?_, ?_⟩
    · have hce_t : ∃ j0 : Fin n, distToInt (t * (v j0 : ℝ)) < 1 / ((n : ℝ) + 1) := by
        by_contra hall; push Not at hall
        exact hce (hasLR_of_exists_real_time ⟨t, fun j => hall j⟩)
      obtain ⟨j0, hj0⟩ := hce_t
      have hcos_gt : (cert.yCut : ℝ) < Real.cos (2 * Real.pi * (v j0 : ℝ) * t) := by
        have := yCut_lt_cos_of_distToInt_fr hxHi_posR hxHi_leR h2pi_leR hyCut_tayR hj0
        have hmul : 2 * Real.pi * (t * (v j0 : ℝ)) = 2 * Real.pi * (v j0 : ℝ) * t := by ring
        rwa [hmul] at this
      by_cases hmem : j0 ∈ Set.range S_core
      · obtain ⟨i, rfl⟩ := hmem
        obtain ⟨⟨hs_nn, hp_nn_st⟩, hpe_strip⟩ := hstrips_ok i
        let sTerms := (cert.strips.getD i.1 ([], [])).1
        let pTerms := (cert.strips.getD i.1 ([], [])).2
        let ki := cert.ker.map fun row => row.getD i.1 0
        have hki_len : ki.length = dKer := by simp [ki, hker_len, dKer]
        obtain ⟨_, rs, hrs_nn, hrs_ev⟩ := evalTrigQ_expandSosTermsQ sTerms hs_nn (uOf t)
        obtain ⟨hp_len, rp, hrp_nn, hrp_ev⟩ := evalTrigQ_expandSosTermsQ pTerms hp_nn_st (uOf t)
        have hd_ev := evalTrigQ_of_trigPolyEqQ hpe_strip (uOf t)
        rw [evalTrigQ_append, evalTrigQ_mulCosSubYCutQ hki_len cert.yCut _ hp_len (uOf t),
            hdProj_eq, hf_eq, hg_eq, hrs_ev, hrp_ev, hcos_active t i] at hd_ev
        have hre := congrArg Complex.re hd_ev
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re] at hre
        have hd_nn : 0 ≤ rg - (cert.tVal : ℝ) * rf := by rw [hre]; nlinarith
        have hrearr : rg * P0 t + rf * (P1 t - (cert.tVal : ℝ) * P0 t) =
            (rg - (cert.tVal : ℝ) * rf) * P0 t + rf * P1 t := by ring
        rw [hrearr]; nlinarith
      · let k0 : Fin mOut := eOut.symm ⟨j0, hmem⟩
        have hk0_v : vOut k0 = v j0 := by dsimp only [vOut, k0]; simp
        have hfac_pos : 0 < (1 + Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) -
            (cert.tVal : ℝ) * (1 - Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) := by
          rw [hk0_v]
          have h1my : 0 < 1 - (cert.yCut : ℝ) := by linarith
          have hmul : (1 - (cert.yCut : ℝ)) *
              ((1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                (cert.tVal : ℝ) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t))) =
              2 * (Real.cos (2 * Real.pi * (v j0 : ℝ) * t) - (cert.yCut : ℝ)) := by
            calc (1 - (cert.yCut : ℝ)) *
                  ((1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                    (cert.tVal : ℝ) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)))
                = (1 - (cert.yCut : ℝ)) * (1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                    ((cert.tVal : ℝ) * (1 - (cert.yCut : ℝ))) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) := by ring
              _ = (1 - (cert.yCut : ℝ)) * (1 + Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) -
                    (1 + (cert.yCut : ℝ)) * (1 - Real.cos (2 * Real.pi * (v j0 : ℝ) * t)) := by rw [htVal_eqR]
              _ = 2 * (Real.cos (2 * Real.pi * (v j0 : ℝ) * t) - (cert.yCut : ℝ)) := by ring
          nlinarith
        have hP0_split : P0 t = (1 - Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) *
            ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)).symm
        have hP1_ge : (1 + Real.cos (2 * Real.pi * (vOut k0 : ℝ) * t)) *
            ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) ≤ P1 t :=
          Finset.single_le_sum
            (fun i _ => mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j))
            (Finset.mem_univ k0)
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k0, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)) :=
          Finset.prod_nonneg fun j _ => hc_nn j
        have hPdiff_nn : 0 ≤ P1 t - (cert.tVal : ℝ) * P0 t := by rw [hP0_split]; nlinarith
        nlinarith
    · dsimp only [Phi]; rw [hf_eq, hg_eq]; push_cast; rfl
  -- STEP 2: Average `Phi(k / N)` over exact finite grid `k : Fin N`
  let N : ℕ := (∑ j : Fin n, v j) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hgrid_re_nn : 0 ≤ (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    obtain ⟨r, hr_nn, hr_eq⟩ := hPhi_nonneg (((k : ℕ) : ℝ) / (N : ℝ))
    rw [hr_eq, Complex.ofReal_re]; exact hr_nn
  have hfreq_h : ∀ (h : List ℤ) (hh_len : h.length = aCore) (t : ℝ),
      freqDotZ (kerMulVecZ cert.ker h) (uOf t) =
        (((∑ c : Fin aCore, h.getD c.1 0 * (sg_core c * (v (S_core c) : ℤ)) : ℤ) : ℝ)) * t := by
    intro h hh_len t
    unfold freqDotZ
    calc ∑ d : Fin dKer, ((kerMulVecZ cert.ker h).getD d.1 0 : ℝ) * uOf t d
        = ∑ d : Fin dKer, (∑ c : Fin aCore, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * (h.getD c.1 0 : ℝ)) * uOf t d := by
            refine Finset.sum_congr rfl fun d _ => by rw [hkerMul_get h hh_len d]; push_cast; rfl
      _ = ∑ c : Fin aCore, (h.getD c.1 0 : ℝ) * (∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ c : Fin aCore, (h.getD c.1 0 : ℝ) * ((sg_core c : ℝ) * (v (S_core c) : ℝ) * t) := by
            refine Finset.sum_congr rfl fun c _ => by rw [hu_dot_c t c]
      _ = (((∑ c : Fin aCore, h.getD c.1 0 * (sg_core c * (v (S_core c) : ℤ)) : ℤ) : ℝ)) * t := by
            push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
  -- Altered per-term grid-sum inequality accounting for the fifth row's `λ ∈ {-1, 0, 1}` tail!
  have hterm_grid : ∀ (h : List ℤ) (fh gh : ℚ) (ε : ℤ),
      h.length = aCore → (∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1) → (ε = 1 ∨ ε = -1) →
      let wt := (h.map Int.natAbs).sum
      let p := kerMulVecZ cert.ker h
      let inSpan := isZeroVecZ p
      let cost1 : ℝ := ((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (u : ℝ)) * (fh : ℝ)) * ((-1 / 2 : ℝ) ^ u)
      (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
        (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) ≤ 0) →
      (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
        0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ)) →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * ∑ c : Fin aCore, h.getD c.1 0 * (sg_core c * (v (S_core c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)).re ≤
      (N : ℝ) * ((if inSpan = true then (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) else 0) +
        (if (wt + u) % 2 = 1 ∧ 0 < cost1 then
          (if p = proj then cost1 else 0) + (if p = vecNegZ proj then cost1 else 0)
        else 0)) := by
    intro h fh gh ε hh_len htern hε wt p inSpan cost1 hEven hOdd
    let dotH : ℤ := ∑ c : Fin aCore, h.getD c.1 0 * (sg_core c * (v (S_core c) : ℤ))
    have htern_get : ∀ c : Fin aCore, h.getD c.1 0 = -1 ∨ h.getD c.1 0 = 0 ∨ h.getD c.1 0 = 1 := fun c => by
      have hc : c.1 < h.length := by omega
      have hget : h.getD c.1 0 = h[c.1] := by simp [List.getD_eq_getElem?_getD, hc]
      rw [hget]; exact htern _ (List.getElem_mem hc)
    have hwt_eq : wt = ∑ c : Fin aCore, (h.getD c.1 0).natAbs := by
      dsimp only [wt]
      have hof : h.map Int.natAbs = List.ofFn (fun c : Fin aCore => (h.getD c.1 0).natAbs) := by
        apply List.ext_getElem (by simp [hh_len])
        intro i hi1 hi2
        have hi_lt : i < h.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi_lt, Option.getD_some]
      rw [hof, List.sum_ofFn]
    have hpt : ∀ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) =
        ∑ β ∈ ternaryBox mOut,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
      intro k; dsimp only
      set t := ((k : ℕ) : ℝ) / (N : ℝ)
      have hsub : ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) = (P1 t : ℂ) - ((cert.tVal : ℝ) : ℂ) * (P0 t : ℂ) := by
        push_cast; rfl
      rw [hsub]; dsimp only [P0, P1]
      rw [prod_one_sub_cos_eq_sum_fr vOut t, sum_one_add_cos_prod_eq_sum_fr vOut t]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hexp :
          Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) *
            Complex.exp (((∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) =
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [t]; push_cast; ring
      rw [← hexp]; push_cast; ring
    have hsum_pt :
        (∑ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
          (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
          (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) =
        ∑ k : Fin N, ∑ β ∈ ternaryBox mOut,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) :=
      Finset.sum_congr rfl fun k _ => hpt k
    rw [hsum_pt, Finset.sum_comm]
    -- Build full ternary vector `zOf β : Fin n → ℤ`
    let zOf (β : Fin mOut → ℤ) : Fin n → ℤ := fun j =>
      if hj : j ∈ Set.range S_core then
        let c : Fin aCore := Classical.choose hj
        ε * h.getD c.1 0 * sg_core c
      else β (eOut.symm ⟨j, hj⟩)
    have hz_active : ∀ (β : Fin mOut → ℤ) (c : Fin aCore), zOf β (S_core c) = ε * h.getD c.1 0 * sg_core c := fun β c => by
      have hmem : S_core c ∈ Set.range S_core := ⟨c, rfl⟩
      dsimp only [zOf]; rw [dite_eq_left hmem]
      have hc_eq : Classical.choose hmem = c := S_core.injective (Classical.choose_spec hmem)
      rw [hc_eq]
    have hz_out : ∀ (β : Fin mOut → ℤ) (k : Fin mOut), zOf β (eOut k).1 = β k := fun β k => by
      dsimp only [zOf]; rw [dite_eq_right (eOut k).2]
      have : eOut.symm ⟨(eOut k).1, (eOut k).2⟩ = k := by simp
      rw [this]
    have hz_box : ∀ β ∈ ternaryBox mOut, zOf β ∈ ternaryBox n := fun β hβ => by
      rw [mem_ternaryBox]; intro j; dsimp only [zOf]
      split_ifs with hj
      · let c := Classical.choose hj
        change (ε * h.getD c.1 0 * sg_core c = -1 ∨ ε * h.getD c.1 0 * sg_core c = 0 ∨ ε * h.getD c.1 0 * sg_core c = 1)
        rcases hε with rfl | rfl <;> rcases htern_get c with hc | hc | hc <;>
          rcases hsg_core c with hs | hs <;> rw [hc, hs] <;> decide
      · exact (mem_ternaryBox.mp hβ) _
    have hz_dot : ∀ β : Fin mOut → ℤ,
        ∑ j : Fin n, zOf β j * (v j : ℤ) = ε * dotH + ∑ k : Fin mOut, β k * (vOut k : ℤ) := fun β => by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.image S_core) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S_core) := by
        ext j; simp [Set.mem_range]; tauto
      have hdisj : Disjoint (Finset.univ.image S_core) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S_core) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
        obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S_core.injective h)]
      congr 1
      · dsimp only [dotH]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [hz_active β c]; ring
      · symm
        refine Finset.sum_bij (fun k _ => (eOut k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut k).2⟩)
          (fun k1 _ k2 _ h => eOut.injective (Subtype.ext h))
          (fun j hj => ⟨eOut.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩)
          (fun k _ => by rw [hz_out β k])
    have hz_wt : ∀ β : Fin mOut → ℤ, l1Weight (zOf β) = wt + l1Weight β := fun β => by
      unfold l1Weight; rw [hwt_eq]
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.image S_core) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S_core) := by
        ext j; simp [Set.mem_range]; tauto
      have hdisj : Disjoint (Finset.univ.image S_core) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S_core) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
        obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S_core.injective h)]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => by
          rw [hz_active β c]
          rcases hε with rfl | rfl <;> rcases hsg_core c with hs | hs <;> simp [hs]
      · symm
        refine Finset.sum_bij (fun k _ => (eOut k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut k).2⟩)
          (fun k1 _ k2 _ h => eOut.injective (Subtype.ext h))
          (fun j hj => ⟨eOut.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩)
          (fun k _ => by rw [hz_out β k])
    have hfreq_lt_N : ∀ β ∈ ternaryBox mOut,
        (ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ)).natAbs < N := fun β hβ => by
      rw [← hz_dot β]
      have hsum_le : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
          (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      have h1 := hsum_le Finset.univ (fun j => zOf β j * (v j : ℤ))
      have h2 : ∑ j : Fin n, (zOf β j * (v j : ℤ)).natAbs ≤ ∑ j : Fin n, v j :=
        Finset.sum_le_sum fun j _ => by
          rcases (mem_ternaryBox.mp (hz_box β hβ)) j with h0 | h0 | h0 <;> simp [h0]
      omega
    have hsum_eval :
        (∑ β ∈ ternaryBox mOut, ∑ k : Fin N,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))).re =
        ∑ β ∈ ternaryBox mOut,
          if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
            (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ)) *
              ((-1 / 2 : ℝ) ^ l1Weight β))
          else 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [← Finset.mul_sum, sum_exp_grid_fr hN_pos _ (hfreq_lt_N β hβ)]
      split_ifs
      · have hcast : ((-1 / 2 : ℂ) ^ l1Weight β) = (((-1 / 2 : ℝ) ^ l1Weight β : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      · simp
    rw [hsum_eval]
    let termOf (β : Fin mOut → ℤ) : ℝ :=
      if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
        (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ)) *
          ((-1 / 2 : ℝ) ^ l1Weight β))
      else 0
    change (∑ β ∈ ternaryBox mOut, termOf β) ≤ _
    -- Helper: any `β ≠ 0` with `l1Weight (zOf β)` even has `termOf β ≤ 0`
    have hterm_even_le0 : ∀ β ∈ ternaryBox mOut, β ≠ 0 → l1Weight (zOf β) % 2 = 0 → termOf β ≤ 0 := by
      intro β hβ_mem hβ_ne0 hz_even
      dsimp only [termOf]
      split_ifs with hrel
      · have hwo_le : l1Weight β ≤ mOut := by
          unfold l1Weight
          calc ∑ j : Fin mOut, (β j).natAbs ≤ ∑ _j : Fin mOut, 1 :=
                Finset.sum_le_sum fun j _ => by rcases (mem_ternaryBox.mp hβ_mem) j with h0 | h0 | h0 <;> simp [h0]
            _ = mOut := by simp
        have hwo_pos : 1 ≤ l1Weight β := by
          by_contra h0; push Not at h0
          have hall0 : ∀ j : Fin mOut, β j = 0 := fun j =>
            Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp (by omega : l1Weight β = 0)) j (Finset.mem_univ _))
          exact hβ_ne0 (funext hall0)
        rw [hz_wt β] at hz_even
        by_cases hwt_par : wt % 2 = 0
        · have hwo_even : l1Weight β % 2 = 0 := by omega
          have hwo_ge : (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ l1Weight β := by split_ifs <;> omega
          have hcoeff := hEven hwt_par (l1Weight β) hwo_ge hwo_le hwo_even
          have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ l1Weight β := by
            have hev : Even (l1Weight β) := Nat.even_iff.mpr hwo_even
            rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, hev.neg_one_pow, one_mul]
            positivity
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) (mul_nonpos_of_nonpos_of_nonneg hcoeff hpow_nn)
        · have hwo_odd : l1Weight β % 2 = 1 := by omega
          have hcoeff := hOdd (by omega) (l1Weight β) hwo_pos hwo_le hwo_odd
          have hpow_np : (-1 / 2 : ℝ) ^ l1Weight β ≤ 0 := by
            have hod : Odd (l1Weight β) := Nat.odd_iff.mpr hwo_odd
            rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, hod.neg_one_pow]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l1Weight β := by positivity
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) (mul_nonpos_of_nonneg_of_nonpos hcoeff hpow_np)
      · exact le_rfl
    -- Helper: relate `kerMulVecZ cert.ker h` to `zOf β` when `zOf β` is an odd relation
    have hodd_zOf_proj : ∀ (β : Fin mOut → ℤ) (lamZ : ℤ),
        (∀ d : Fin dKer,
          ∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * (sg_core c * zOf β (S_core c)) =
            lamZ * proj.getD d.1 0) →
        (lamZ = ε → p = proj) ∧ (lamZ = -ε → p = vecNegZ proj) := by
      intro β lamZ hkd
      have hp_len : p.length = dKer := hkerMul_len h
      have hproj_len : proj.length = dKer := hkerMul_len _
      have hkd' : ∀ d : Fin dKer, ε * p.getD d.1 0 = lamZ * proj.getD d.1 0 := fun d => by
        have hd := hkd d
        have hsum : ∑ c : Fin aCore, (cert.ker.getD d.1 []).getD c.1 0 * (sg_core c * zOf β (S_core c)) =
            ε * p.getD d.1 0 := by
          dsimp only [p]
          rw [hkerMul_get h hh_len d, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hz_active β c]
          rcases hsg_core c with hs | hs <;> simp [hs] <;> ring
        rwa [hsum] at hd
      constructor
      · intro hlam
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have hd : i < dKer := by omega
        have he := hkd' ⟨i, hd⟩
        rw [hlam] at he
        have heq : p.getD i 0 = proj.getD i 0 := by rcases hε with rfl | rfl <;> linarith
        simpa [List.getD_eq_getElem?_getD, hi1, hi2] using heq
      · intro hlam
        apply List.ext_getElem (by simp [vecNegZ, hp_len, hproj_len])
        intro i hi1 hi2
        have hd : i < dKer := by omega
        have hi_proj : i < proj.length := by omega
        have he := hkd' ⟨i, hd⟩
        rw [hlam] at he
        have heq : p.getD i 0 = -proj.getD i 0 := by rcases hε with rfl | rfl <;> linarith
        simpa [vecNegZ, List.getD_eq_getElem?_getD, hi1, hi_proj] using heq
    -- Split `ternaryBox mOut` into `0`, `ε • βPos`, `(-ε) • βPos`, and the rest!
    let β1 : Fin mOut → ℤ := if ε = 1 then βPos else -βPos
    let β2 : Fin mOut → ℤ := if ε = 1 then -βPos else βPos
    have hβ1_mem : β1 ∈ ternaryBox mOut := by dsimp [β1]; split_ifs <;> assumption
    have hβ2_mem : β2 ∈ ternaryBox mOut := by dsimp [β2]; split_ifs <;> assumption
    have hβ1_ne0 : β1 ≠ 0 := by dsimp [β1]; split_ifs <;> assumption
    have hβ2_ne0 : β2 ≠ 0 := by dsimp [β2]; split_ifs <;> assumption
    have hβ1_ne_β2 : β1 ≠ β2 := by
      dsimp [β1, β2]; split_ifs
      · exact hβPos_ne_neg
      · exact hβPos_ne_neg.symm
    have hβ1_wt : l1Weight β1 = u := by dsimp [β1]; split_ifs <;> assumption
    have hβ2_wt : l1Weight β2 = u := by dsimp [β2]; split_ifs <;> assumption
    have h0_mem : (0 : Fin mOut → ℤ) ∈ ternaryBox mOut := by
      rw [mem_ternaryBox]; intro _; exact Or.inr (Or.inl rfl)
    have hβ1_er : β1 ∈ (ternaryBox mOut).erase 0 := Finset.mem_erase.mpr ⟨hβ1_ne0, hβ1_mem⟩
    have hβ2_er : β2 ∈ ((ternaryBox mOut).erase 0).erase β1 :=
      Finset.mem_erase.mpr ⟨hβ1_ne_β2.symm, Finset.mem_erase.mpr ⟨hβ2_ne0, hβ2_mem⟩⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hβ1_er,
        ← Finset.add_sum_erase _ _ hβ2_er]
    -- 1. All remaining `β ∉ {0, β1, β2}` contribute `≤ 0`
    have hrest_le0 : ∑ β ∈ (((ternaryBox mOut).erase 0).erase β1).erase β2, termOf β ≤ 0 := by
      refine Finset.sum_nonpos fun β hβ => ?_
      have hne2 : β ≠ β2 := Finset.ne_of_mem_erase hβ
      have h1 := Finset.mem_of_mem_erase hβ
      have hne1 : β ≠ β1 := Finset.ne_of_mem_erase h1
      have h0 := Finset.mem_of_mem_erase h1
      have hne0 : β ≠ 0 := Finset.ne_of_mem_erase h0
      have hmem : β ∈ ternaryBox mOut := Finset.mem_of_mem_erase h0
      by_cases hrel : ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0
      · have hz_even : l1Weight (zOf β) % 2 = 0 := by
          by_contra hodd_par
          have hz_rel : zOf β ∈ ternaryRels v := by
            rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp (hz_box β hmem), by rw [hz_dot β]; exact hrel⟩
          obtain ⟨lamZ, hlam_tern, hlam_out, _⟩ := hodd_decomp (zOf β) hz_rel (Nat.odd_iff.mpr (by omega))
          have hβ_eq : ∀ k : Fin mOut, β k = lamZ * βPos k := fun k => by
            have := hlam_out k; rwa [hz_out β k] at this
          rcases hlam_tern with rfl | rfl | rfl
          · have : β = -βPos := funext fun k => by simpa using hβ_eq k
            dsimp only [β1, β2] at hne1 hne2; split_ifs at hne1 hne2 <;> contradiction
          · exact hne0 (funext fun k => by simpa using hβ_eq k)
          · have : β = βPos := funext fun k => by simpa using hβ_eq k
            dsimp only [β1, β2] at hne1 hne2; split_ifs at hne1 hne2 <;> contradiction
        exact hterm_even_le0 β hmem hne0 hz_even
      · simp [termOf, hrel]
    -- 2. Exceptional term `β1` (corresponds to `lamZ = ε`, i.e. `p = proj`)
    have hβ1_le : termOf β1 ≤
        (N : ℝ) * (if (wt + u) % 2 = 1 ∧ 0 < cost1 then (if p = proj then cost1 else 0) else 0) := by
      by_cases hpar : (wt + u) % 2 = 1
      · by_cases hrel : ε * dotH + ∑ j : Fin mOut, β1 j * (vOut j : ℤ) = 0
        · have hz_rel : zOf β1 ∈ ternaryRels v := by
            rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp (hz_box β1 hβ1_mem), by rw [hz_dot β1]; exact hrel⟩
          have hz_odd : Odd (l1Weight (zOf β1)) := by rw [hz_wt β1, hβ1_wt]; exact Nat.odd_iff.mpr hpar
          obtain ⟨lamZ, hlam_tern, hlam_out, hlam_ker⟩ := hodd_decomp (zOf β1) hz_rel hz_odd
          have hlam_eq : lamZ = ε := by
            have hβ_eq : ∀ k : Fin mOut, β1 k = lamZ * βPos k := fun k => by
              have := hlam_out k; rwa [hz_out β1 k] at this
            rcases hε with rfl | rfl
            · rcases hlam_tern with rfl | rfl | rfl
              · exact absurd (funext fun k => by simpa [β1] using hβ_eq k) hβPos_ne_neg
              · exact absurd (funext fun k => by simpa [β1] using hβ_eq k) hβPos_ne0
              · rfl
            · rcases hlam_tern with rfl | rfl | rfl
              · rfl
              · exact absurd (funext fun k => by simpa [β1] using hβ_eq k) hβNeg_ne0
              · exact absurd (funext fun k => by simpa [β1] using hβ_eq k) hβPos_ne_neg.symm
          have hp_eq : p = proj := (hodd_zOf_proj β1 lamZ hlam_ker).1 hlam_eq
          have hterm1 : termOf β1 = (N : ℝ) * cost1 := by
            dsimp only [termOf, cost1]; rw [ite_eq_left hrel, hβ1_wt]
          rw [hterm1]
          by_cases hc : 0 < cost1
          · simp [hpar, hc, hp_eq]
          · simp only [hpar, hc, and_false, ↓reduceIte, mul_zero]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) (le_of_not_gt hc)
        · have hterm0 : termOf β1 = 0 := by simp [termOf, hrel]
          rw [hterm0]
          split_ifs with h1 h2
          · exact mul_nonneg (le_of_lt hN_posR) (le_of_lt h1.2)
          · simp
          · simp
      · have hev : l1Weight (zOf β1) % 2 = 0 := by rw [hz_wt β1, hβ1_wt]; omega
        have hle0 := hterm_even_le0 β1 hβ1_mem hβ1_ne0 hev
        simp only [hpar, false_and, ↓reduceIte, mul_zero]; exact hle0
    -- 3. Exceptional term `β2` (corresponds to `lamZ = -ε`, i.e. `p = vecNegZ proj`)
    have hβ2_le : termOf β2 ≤
        (N : ℝ) * (if (wt + u) % 2 = 1 ∧ 0 < cost1 then (if p = vecNegZ proj then cost1 else 0) else 0) := by
      by_cases hpar : (wt + u) % 2 = 1
      · by_cases hrel : ε * dotH + ∑ j : Fin mOut, β2 j * (vOut j : ℤ) = 0
        · have hz_rel : zOf β2 ∈ ternaryRels v := by
            rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp (hz_box β2 hβ2_mem), by rw [hz_dot β2]; exact hrel⟩
          have hz_odd : Odd (l1Weight (zOf β2)) := by rw [hz_wt β2, hβ2_wt]; exact Nat.odd_iff.mpr hpar
          obtain ⟨lamZ, hlam_tern, hlam_out, hlam_ker⟩ := hodd_decomp (zOf β2) hz_rel hz_odd
          have hlam_eq : lamZ = -ε := by
            have hβ_eq : ∀ k : Fin mOut, β2 k = lamZ * βPos k := fun k => by
              have := hlam_out k; rwa [hz_out β2 k] at this
            rcases hε with rfl | rfl
            · rcases hlam_tern with rfl | rfl | rfl
              · rfl
              · exact absurd (funext fun k => by simpa [β2] using hβ_eq k) hβNeg_ne0
              · exact absurd (funext fun k => by simpa [β2] using hβ_eq k) hβPos_ne_neg.symm
            · rcases hlam_tern with rfl | rfl | rfl
              · exact absurd (funext fun k => by simpa [β2] using hβ_eq k) hβPos_ne_neg
              · exact absurd (funext fun k => by simpa [β2] using hβ_eq k) hβPos_ne0
              · rfl
          have hp_eq : p = vecNegZ proj := (hodd_zOf_proj β2 lamZ hlam_ker).2 hlam_eq
          have hterm2 : termOf β2 = (N : ℝ) * cost1 := by
            dsimp only [termOf, cost1]; rw [ite_eq_left hrel, hβ2_wt]
          rw [hterm2]
          by_cases hc : 0 < cost1
          · simp [hpar, hc, hp_eq]
          · simp only [hpar, hc, and_false, ↓reduceIte, mul_zero]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) (le_of_not_gt hc)
        · have hterm0 : termOf β2 = 0 := by simp [termOf, hrel]
          rw [hterm0]
          split_ifs with h1 h2
          · exact mul_nonneg (le_of_lt hN_posR) (le_of_lt h1.2)
          · simp
          · simp
      · have hev : l1Weight (zOf β2) % 2 = 0 := by rw [hz_wt β2, hβ2_wt]; omega
        have hle0 := hterm_even_le0 β2 hβ2_mem hβ2_ne0 hev
        simp only [hpar, false_and, ↓reduceIte, mul_zero]; exact hle0
    -- 4. Term `β = 0`: `lamZ = 0` is forced, so the original core span argument survives!
    have h0_term : termOf 0 ≤
        (N : ℝ) * (if inSpan = true then (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) else 0) := by
      dsimp only [termOf]
      have hl1_0 : l1Weight (0 : Fin mOut → ℤ) = 0 := by simp [l1Weight]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hl1_0,
        Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
      by_cases his : inSpan = true
      · have hdot0 : dotH = 0 := by
          have hkh0 : ∀ d : Fin dKer, (kerMulVecZ cert.ker h).getD d.1 0 = 0 := fun d => by
            have hall := List.all_eq_true.mp his
            have hd : d.1 < (kerMulVecZ cert.ker h).length := by rw [hkerMul_len]; exact d.2
            have hget : (kerMulVecZ cert.ker h).getD d.1 0 = (kerMulVecZ cert.ker h)[d.1] := by
              simp [List.getD_eq_getElem?_getD, hd]
            rw [hget]; simpa using hall _ (List.getElem_mem hd)
          have hQ : (dotH : ℚ) = 0 := by
            have h1 : (dotH : ℚ) = ∑ c : Fin aCore, (h.getD c.1 0 : ℚ) * ∑ d : Fin dKer, u0 d * K' d c := by
              dsimp only [dotH]; push_cast
              refine Finset.sum_congr rfl fun c _ => by have hc := hu0 c; push_cast at hc; rw [← hc]
            rw [h1]
            calc ∑ c : Fin aCore, (h.getD c.1 0 : ℚ) * ∑ d : Fin dKer, u0 d * K' d c
                = ∑ d : Fin dKer, u0 d * ∑ c : Fin aCore, K' d c * (h.getD c.1 0 : ℚ) := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
              _ = ∑ d : Fin dKer, u0 d * 0 := by
                    refine Finset.sum_congr rfl fun d _ => by
                      have hd0 := hkh0 d
                      rw [hkerMul_get h hh_len d] at hd0
                      have hdQ : (∑ c : Fin aCore, K' d c * (h.getD c.1 0 : ℚ)) = 0 := by
                        dsimp only [K']; exact_mod_cast hd0
                      rw [hdQ]
              _ = 0 := by simp
          exact_mod_cast hQ
        simp [his, hdot0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false his), mul_zero]
        by_cases hrel0 : ε * dotH = 0
        · simp only [hrel0, ↓reduceIte]
          have hwt_even : wt % 2 = 0 := by
            by_contra hwt_odd
            have hz0_rel : zOf 0 ∈ ternaryRels v := by
              rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp (hz_box 0 h0_mem), by rw [hz_dot 0]; simp [hrel0]⟩
            have hz0_odd : Odd (l1Weight (zOf 0)) := by rw [hz_wt 0, hl1_0, add_zero]; exact Nat.odd_iff.mpr (by omega)
            obtain ⟨lamZ, hlam_tern, hlam_out, hlam_ker⟩ := hodd_decomp (zOf 0) hz0_rel hz0_odd
            have hlam0 : lamZ = 0 := by
              have h0_eq : ∀ k : Fin mOut, (0 : ℤ) = lamZ * βPos k := fun k => by
                have := hlam_out k; simpa [hz_out 0 k] using this
              rcases hlam_tern with rfl | rfl | rfl
              · exact absurd (funext fun k => by have := h0_eq k; simp at this; exact this) hβPos_ne0
              · rfl
              · exact absurd (funext fun k => by have := h0_eq k; simp at this; exact this.symm) hβPos_ne0
            apply his
            dsimp only [inSpan, p]
            rw [isZeroVecZ, List.all_eq_true]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx_d : idx < dKer := by rwa [hkerMul_len] at hidx
            have hget : (kerMulVecZ cert.ker h)[idx] = (kerMulVecZ cert.ker h).getD idx 0 := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget]
            have hkd := hlam_ker ⟨idx, hidx_d⟩
            rw [hlam0, zero_mul] at hkd
            have hsum : ∑ c : Fin aCore, (cert.ker.getD idx []).getD c.1 0 * (sg_core c * zOf 0 (S_core c)) =
                ε * (kerMulVecZ cert.ker h).getD idx 0 := by
              rw [hkerMul_get h hh_len ⟨idx, hidx_d⟩, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hz_active 0 c]
              rcases hsg_core c with hs | hs <;> simp [hs] <;> ring
            rw [hsum] at hkd
            have h0 : (kerMulVecZ cert.ker h).getD idx 0 = 0 := by rcases hε with rfl | rfl <;> omega
            rw [h0]; simp
          have hwt_nz : wt ≠ 0 := by
            intro hw0; apply his
            dsimp only [inSpan, p]
            rw [isZeroVecZ, List.all_eq_true]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx_d : idx < dKer := by rwa [hkerMul_len] at hidx
            have hget : (kerMulVecZ cert.ker h)[idx] = (kerMulVecZ cert.ker h).getD idx 0 := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget, hkerMul_get h hh_len ⟨idx, hidx_d⟩]
            rw [hwt_eq] at hw0
            have hall0 : ∀ c : Fin aCore, h.getD c.1 0 = 0 := fun c =>
              Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hw0) c (Finset.mem_univ _))
            simp_rw [hall0]; simp
          have h0_le0 := hEven hwt_even 0 (by simp [hwt_nz, his]) (Nat.zero_le _) rfl
          simp only [Nat.cast_zero, mul_zero, sub_zero] at h0_le0
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) h0_le0
        · simp [hrel0]
    -- Combine the 4 pieces!
    by_cases hcond : (wt + u) % 2 = 1 ∧ 0 < cost1
    · rw [ite_eq_left hcond] at hβ1_le hβ2_le ⊢
      linarith
    · rw [ite_eq_right hcond] at hβ1_le hβ2_le ⊢
      linarith
  -- STEP 3: Sum `hterm_grid` over `cert.fgTern` and conclude `0 ≤ N * chargedObj < 0`!
  have hsum_phi_le :
      (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re ≤
        (N : ℝ) * (fgTernFifthRowObjQ cert.ker mOut u cert.tVal proj cert.fgTern : ℝ) := by
    suffices hlist : ∀ xs : List (List ℤ × ℚ × ℚ),
        checkFGTernAllQ aCore mOut cert.ker cert.tVal xs = true →
        (∑ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).2.1 (uOf t) * (P0 t : ℂ) +
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal xs).1 (uOf t) *
              ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)).re ≤
        (N : ℝ) * (fgTernFifthRowObjQ cert.ker mOut u cert.tVal proj xs : ℝ) from hlist cert.fgTern hfg_ok
    intro xs
    induction xs with
    | nil => intro _; simp [fgTernProjectQ, fgTernFifthRowObjQ, fgTernMainObjQ, fgTernFifthRowChargeQ, evalTrigQ]
    | cons item rest ih =>
      intro hall
      rcases item with ⟨h, fh, gh⟩
      have hhead : checkFGTernAllQ aCore mOut cert.ker cert.tVal [(h, fh, gh)] = true := by
        unfold checkFGTernAllQ at hall ⊢; dsimp only at hall ⊢
        rw [List.all_cons, Bool.and_eq_true] at hall
        rw [List.all_cons, List.all_nil, Bool.and_true]; exact hall.1
      have htail : checkFGTernAllQ aCore mOut cert.ker cert.tVal rest = true := by
        unfold checkFGTernAllQ at hall ⊢; dsimp only at hall ⊢
        rw [List.all_cons, Bool.and_eq_true] at hall; exact hall.2
      have hih := ih htail
      unfold checkFGTernAllQ at hhead
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, Bool.or_eq_true] at hhead
      obtain ⟨⟨hh_len, htern_b⟩, hwo_ok⟩ := hhead
      have htern : ∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1 := fun x hx => by
        rcases htern_b x hx with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      set wt := (h.map Int.natAbs).sum
      set p := kerMulVecZ cert.ker h
      set inSpan := isZeroVecZ p
      have hEven : wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
          (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) ≤ 0 := by
        intro hpar wo hge hle hwo_ev
        simp only [hpar, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hwo_ok
        set wMin := if wt = 0 ∨ inSpan = true then 2 else 0
        set maxE := if mOut % 2 = 0 then mOut else mOut - 1
        have hwo_le_maxE : wo ≤ maxE := by dsimp only [maxE]; split_ifs <;> omega
        have hw1 : (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wMin : ℝ)) * (fh : ℝ) ≤ 0 := by
          have hq := Rat.cast_le (K := ℝ).mpr (hwo_ok.1 (le_trans hge hle)); push_cast at hq; exact hq
        have hw2 : (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (maxE : ℝ)) * (fh : ℝ) ≤ 0 := by
          have hq := Rat.cast_le (K := ℝ).mpr (hwo_ok.2 (by dsimp only [maxE]; split_ifs <;> omega))
          push_cast at hq; exact hq
        have hb := affine_le_zero_between_fr (c0 := (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ))
          (c1 := -2 * (fh : ℝ)) hge hwo_le_maxE (by linarith) (by linarith)
        linarith
      have hOdd : wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
          0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) := by
        intro hpar wo hge hle hwo_od
        have hpar_ne : wt % 2 ≠ 0 := by omega
        have hm1 : mOut ≥ 1 := by omega
        simp only [hpar_ne, ↓reduceIte, hm1, Bool.and_eq_true, decide_eq_true_eq] at hwo_ok
        set maxO := if mOut % 2 = 1 then mOut else mOut - 1
        have hwo_le_maxO : wo ≤ maxO := by dsimp only [maxO]; split_ifs <;> omega
        have hw1 : 0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (1 : ℝ)) * (fh : ℝ) := by
          have hq := Rat.cast_le (K := ℝ).mpr hwo_ok.1; push_cast at hq; linarith
        have hw2 : 0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (maxO : ℝ)) * (fh : ℝ) := by
          have hq := Rat.cast_le (K := ℝ).mpr (hwo_ok.2 (by dsimp only [maxO]; split_ifs <;> omega))
          push_cast at hq; exact hq
        have hb := affine_le_zero_between_fr (c0 := -((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ)))
          (c1 := 2 * (fh : ℝ)) hge hwo_le_maxO (by push_cast; linarith) (by linarith)
        linarith
      have hpos_le := hterm_grid h fh gh 1 hh_len htern (Or.inl rfl) hEven hOdd
      have hneg_le := hterm_grid h fh gh (-1) hh_len htern (Or.inr rfl) hEven hOdd
      have hcExp_pos : ∀ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          cExpZ (kerMulVecZ cert.ker h) (uOf t) =
            Complex.exp ((((1 : ℤ) * ∑ c : Fin aCore, h.getD c.1 0 * (sg_core c * (v (S_core c) : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * t * Complex.I)) := fun k => by
        dsimp only; unfold cExpZ; rw [hfreq_h h hh_len]; congr 1; push_cast; ring
      have hcExp_neg : ∀ k : Fin N,
          let t := ((k : ℕ) : ℝ) / (N : ℝ)
          cExpZ (vecNegZ (kerMulVecZ cert.ker h)) (uOf t) =
            Complex.exp ((((-1 : ℤ) * ∑ c : Fin aCore, h.getD c.1 0 * (sg_core c * (v (S_core c) : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * t * Complex.I)) := fun k => by
        dsimp only; unfold cExpZ; rw [freqDotZ_neg (hkerMul_len h), hfreq_h h hh_len]; congr 1; push_cast; ring
      have hobj_cons : fgTernFifthRowObjQ cert.ker mOut u cert.tVal proj ((h, fh, gh) :: rest) =
          ((if inSpan = true then
              (if h.all (· == 0) = true then (1 : ℚ) else 2) * (gh + ((mOut : ℚ) - cert.tVal) * fh)
            else 0) +
           (if (wt + u) % 2 == 1 then
              let mult : ℚ := if h.all (· == 0) then 1 else 2
              let cost : ℚ := mult * (gh + (((mOut : ℚ) - cert.tVal) - 2 * (u : ℚ)) * fh) * ((-1 : ℚ) / 2) ^ u
              if 0 < cost then
                (if p == proj then cost else 0) + (if p == vecNegZ proj then cost else 0)
              else 0
            else 0)) +
          fgTernFifthRowObjQ cert.ker mOut u cert.tVal proj rest := by
        simp only [fgTernFifthRowObjQ, fgTernMainObjQ, fgTernFifthRowChargeQ, List.map_cons,
          List.sum_cons]
        ring
      have hproj1_cons : ∀ u' : Fin dKer → ℝ,
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).1 u' =
            (if h.all (· == 0) = true then ((fh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u'
             else ((fh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u' +
                  ((fh : ℝ) : ℂ) * cExpZ (vecNegZ (kerMulVecZ cert.ker h)) u') +
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).1 u' := fun u' => by
        change evalTrigQ ((if h.all (· == 0) then [(kerMulVecZ cert.ker h, fh)]
          else [(kerMulVecZ cert.ker h, fh), (vecNegZ (kerMulVecZ cert.ker h), fh)]) ++
          (fgTernProjectQ cert.ker cert.tVal rest).1) u' = _
        rw [evalTrigQ_append]; split_ifs <;> simp [evalTrigQ]
      have hproj2_cons : ∀ u' : Fin dKer → ℝ,
          evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).2.1 u' =
            (if h.all (· == 0) = true then ((gh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u'
             else ((gh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) u' +
                  ((gh : ℝ) : ℂ) * cExpZ (vecNegZ (kerMulVecZ cert.ker h)) u') +
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).2.1 u' := fun u' => by
        change evalTrigQ ((if h.all (· == 0) then [(kerMulVecZ cert.ker h, gh)]
          else [(kerMulVecZ cert.ker h, gh), (vecNegZ (kerMulVecZ cert.ker h), gh)]) ++
          (fgTernProjectQ cert.ker cert.tVal rest).2.1) u' = _
        rw [evalTrigQ_append]; split_ifs <;> simp [evalTrigQ]
      rw [hobj_cons, Rat.cast_add, mul_add]
      have hsplit_sum : ∀ (f1 f2 : Fin N → ℂ),
          (∑ k : Fin N, (f1 k + f2 k)).re = (∑ k : Fin N, f1 k).re + (∑ k : Fin N, f2 k).re := fun f1 f2 => by
        rw [Finset.sum_add_distrib, Complex.add_re]
      set cost1Q : ℚ := (gh + (((mOut : ℚ) - cert.tVal) - 2 * (u : ℚ)) * fh) * ((-1 : ℚ) / 2) ^ u
      have hcost1_cast : (cost1Q : ℝ) =
          ((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (u : ℝ)) * (fh : ℝ)) * ((-1 / 2 : ℝ) ^ u) := by
        dsimp only [cost1Q]; push_cast; ring
      by_cases hall0 : h.all (· == 0) = true
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) =
            ((((gh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ (kerMulVecZ cert.ker h) (uOf t)) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) +
            (evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) := fun k => by
          dsimp only; rw [hproj1_cons, hproj2_cons, ite_eq_left hall0, ite_eq_left hall0]; ring
        simp_rw [hrearr]
        rw [hsplit_sum]
        simp_rw [hcExp_pos]
        have hhead_eq :
            ((((if inSpan = true then
                  (if h.all (· == 0) = true then (1 : ℚ) else 2) * (gh + ((mOut : ℚ) - cert.tVal) * fh)
                else 0) +
              (if (wt + u) % 2 == 1 then
                  let mult : ℚ := if h.all (· == 0) then 1 else 2
                  let cost : ℚ := mult * (gh + (((mOut : ℚ) - cert.tVal) - 2 * (u : ℚ)) * fh) * ((-1 : ℚ) / 2) ^ u
                  if 0 < cost then
                    (if p == proj then cost else 0) + (if p == vecNegZ proj then cost else 0)
                  else 0
                else 0)) : ℚ) : ℝ) =
            (if inSpan = true then (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) else 0) +
            (if (wt + u) % 2 = 1 ∧ 0 < (cost1Q : ℝ) then
              (if p = proj then (cost1Q : ℝ) else 0) + (if p = vecNegZ proj then (cost1Q : ℝ) else 0)
            else 0) := by
          simp only [hall0, ↓reduceIte, one_mul, Rat.cast_add]
          congr 1
          · by_cases his : inSpan = true <;> simp [his]
          · by_cases hpar : (wt + u) % 2 = 1
            · simp only [hpar, beq_self_eq_true, ↓reduceIte, true_and]
              have hlt_iff : (0 : ℚ) < cost1Q ↔ (0 : ℝ) < (cost1Q : ℝ) := Rat.cast_pos.symm
              by_cases hc : 0 < (cost1Q : ℝ)
              · have hcQ : 0 < cost1Q := hlt_iff.mpr hc
                change ((if 0 < cost1Q then
                    (if p == proj then cost1Q else 0) + (if p == vecNegZ proj then cost1Q else 0)
                  else 0 : ℚ) : ℝ) = _
                simp only [hcQ, hc, ↓reduceIte, Rat.cast_add]
                congr 1
                · by_cases hp : p = proj <;> simp [hp]
                · by_cases hp : p = vecNegZ proj <;> simp [hp]
              · have hcQ : ¬ 0 < cost1Q := fun h => hc (hlt_iff.mp h)
                change ((if 0 < cost1Q then
                    (if p == proj then cost1Q else 0) + (if p == vecNegZ proj then cost1Q else 0)
                  else 0 : ℚ) : ℝ) = _
                simp [hcQ, hc]
            · have hparb : ((wt + u) % 2 == 1) = false := beq_false_of_ne hpar
              simp [hparb, hpar]
        rw [hhead_eq, hcost1_cast]
        linarith
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            let kh := kerMulVecZ cert.ker h
            evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal ((h, fh, gh) :: rest)).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) =
            (((((gh : ℝ) : ℂ) * cExpZ kh (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ kh (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) +
             ((((gh : ℝ) : ℂ) * cExpZ (vecNegZ kh) (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ (vecNegZ kh) (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ))) +
            (evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).2.1 (uOf t) * (P0 t : ℂ) +
              evalTrigQ (fgTernProjectQ cert.ker cert.tVal rest).1 (uOf t) *
                ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ)) := fun k => by
          dsimp only; rw [hproj1_cons, hproj2_cons, ite_eq_right hall0, ite_eq_right hall0]; ring
        simp_rw [hrearr]
        rw [hsplit_sum, hsplit_sum]
        simp_rw [hcExp_pos, hcExp_neg]
        have hhead_eq :
            ((((if inSpan = true then
                  (if h.all (· == 0) = true then (1 : ℚ) else 2) * (gh + ((mOut : ℚ) - cert.tVal) * fh)
                else 0) +
              (if (wt + u) % 2 == 1 then
                  let mult : ℚ := if h.all (· == 0) then 1 else 2
                  let cost : ℚ := mult * (gh + (((mOut : ℚ) - cert.tVal) - 2 * (u : ℚ)) * fh) * ((-1 : ℚ) / 2) ^ u
                  if 0 < cost then
                    (if p == proj then cost else 0) + (if p == vecNegZ proj then cost else 0)
                  else 0
                else 0)) : ℚ) : ℝ) =
            2 * ((if inSpan = true then (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) else 0) +
              (if (wt + u) % 2 = 1 ∧ 0 < (cost1Q : ℝ) then
                (if p = proj then (cost1Q : ℝ) else 0) + (if p = vecNegZ proj then (cost1Q : ℝ) else 0)
              else 0)) := by
          simp only [hall0, Bool.false_eq_true, ↓reduceIte, Rat.cast_add, mul_add]
          congr 1
          · by_cases his : inSpan = true
            · simp only [his, ↓reduceIte, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]; ring
            · simp [his]
          · by_cases hpar : (wt + u) % 2 = 1
            · simp only [hpar, beq_self_eq_true, ↓reduceIte, true_and]
              have h2c : (2 * gh + 2 * (((mOut : ℚ) - cert.tVal - 2 * (u : ℚ)) * fh)) * ((-1 : ℚ) / 2) ^ u =
                  2 * cost1Q := by dsimp [cost1Q]; ring
              have hlt_iff : (0 : ℚ) < 2 * cost1Q ↔ (0 : ℝ) < (cost1Q : ℝ) := by
                rw [← Rat.cast_pos (K := ℝ)]; push_cast; constructor <;> intro h <;> linarith
              rw [h2c]
              by_cases hc : 0 < (cost1Q : ℝ)
              · have hcQ : 0 < 2 * cost1Q := hlt_iff.mpr hc
                simp only [hcQ, hc, ↓reduceIte, Rat.cast_add, mul_add]
                congr 1
                · by_cases hp : p = proj <;> simp [hp]
                · by_cases hp : p = vecNegZ proj <;> simp [hp]
              · have hcQ : ¬ 0 < 2 * cost1Q := fun h => hc (hlt_iff.mp h)
                simp [hcQ, hc]
            · have hparb : ((wt + u) % 2 == 1) = false := beq_false_of_ne hpar
              simp [hparb, hpar]
        rw [hhead_eq, hcost1_cast]
        linarith
  have hobj_lt0R : (fgTernFifthRowObjQ cert.ker mOut u cert.tVal proj cert.fgTern : ℝ) < 0 :=
    Rat.cast_lt_zero.mpr hobj_lt0
  nlinarith

/-! ## §4. Signed-Permutation & Span Transport to `IsGreedyOddBasis` and `HasRelationCellCaps` -/

/-- **Rational-Span Transport from `IsGreedyOddBasis` (`not_isGreedyOddBasis_of_fifthRowCert_span`):**
If `checkFifthRowCert n rCore aCore a rows cert = true`, then no counterexample `v : Fin n → ℕ`
can have a greedy odd-ternary basis `h : Fin (rCore + 1) → Fin n → ℤ` supported on `S : Fin a ↪ Fin n`
whose signed restriction `fun k c => sg c * h k (S c)` has the same `ℚ`-span as `rows`. -/
theorem not_isGreedyOddBasis_of_fifthRowCert_span
    {n rCore aCore a : ℕ} {rows : List (List ℤ)} {cert : ThmKMOutCert}
    (hcert : checkFifthRowCert n rCore aCore a rows cert = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    {h : Fin (rCore + 1) → Fin n → ℤ} (hh : IsGreedyOddBasis v h)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (hsupp : ∀ k : Fin (rCore + 1), ∀ j : Fin n, j ∉ Set.range S → h k j = 0)
    (hspan : Submodule.span ℚ (Set.range fun k : Fin (rCore + 1) =>
        fun c : Fin a => ((sg c * h k (S c) : ℤ) : ℚ)) =
      Submodule.span ℚ (Set.range fun k : Fin (rCore + 1) =>
        fun c : Fin a => (((rows.getD k.1 []).getD c.1 0 : ℤ) : ℚ))) :
    False := by
  let H_trans : Fin (rCore + 1) → Fin a → ℚ := fun k c => ((sg c * h k (S c) : ℤ) : ℚ)
  let H_rows : Fin (rCore + 1) → Fin a → ℚ := fun k c => (((rows.getD k.1 []).getD c.1 0 : ℤ) : ℚ)
  -- `H_trans` is linearly independent because `h` is linearly independent and vanishes outside `S`
  have hH_trans_li : LinearIndependent ℚ H_trans := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hli := hh.2.1
    rw [Fintype.linearIndependent_iff] at hli
    refine hli α ?_
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
    by_cases hj : j ∈ Set.range S
    · obtain ⟨c, rfl⟩ := hj
      have hc := congrFun hα c
      simp only [H_trans, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have hsg_ne : (sg c : ℚ) ≠ 0 := by rcases hsg c with hs | hs <;> simp [hs]
      have hmul : (sg c : ℚ) * ∑ k : Fin (rCore + 1), α k * (h k (S c) : ℚ) = 0 := by
        rw [Finset.mul_sum]
        convert hc using 2 with k _; push_cast; ring
      exact (mul_eq_zero.mp hmul).resolve_left hsg_ne
    · exact Finset.sum_eq_zero fun k _ => by rw [hsupp k j hj]; simp
  -- `H_rows` is linearly independent because it has `rCore + 1` vectors spanning a `(rCore + 1)`-dim space
  have hH_rows_li : LinearIndependent ℚ H_rows := by
    have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range H_rows)) = Fintype.card (Fin (rCore + 1)) := by
      rw [← hspan, finrank_span_eq_card hH_trans_li]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hfin.symm
  have horth_trans : ∀ k : Fin (rCore + 1),
      ∑ c : Fin a, H_trans k c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0 := by
    intro k
    have hrel := (Finset.mem_filter.mp (hh.1 k)).1
    have horth := (mem_ternaryRels.mp hrel).2
    have hpart : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.image S) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
      ext j; simp [Set.mem_range]; tauto
    have hdisj : Disjoint (Finset.univ.image S) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
      obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S.injective h)] at horth
    have hout0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Set.range S), h k j * (v j : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hsupp k j (Finset.mem_filter.mp hj).2, zero_mul]
    rw [hout0, add_zero] at horth
    have hZ : ∑ c : Fin a, (sg c * h k (S c)) * (sg c * (v (S c) : ℤ)) = 0 := by
      calc ∑ c : Fin a, (sg c * h k (S c)) * (sg c * (v (S c) : ℤ))
          = ∑ c : Fin a, h k (S c) * (v (S c) : ℤ) :=
            Finset.sum_congr rfl fun c _ => by rcases hsg c with hs | hs <;> simp [hs]
        _ = 0 := horth
    have hQ : ((∑ c : Fin a, (sg c * h k (S c)) * (sg c * (v (S c) : ℤ)) : ℤ) : ℚ) = 0 := by
      rw [hZ]; simp
    simpa [H_trans] using hQ
  have horth_rows : ∀ k : Fin rCore,
      ∑ c : Fin a, H_rows k.castSucc c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0 := by
    intro k
    have hmem : H_rows k.castSucc ∈ Submodule.span ℚ (Set.range H_trans) := by
      rw [hspan]; exact Submodule.subset_span ⟨k.castSucc, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨α, hα⟩ := hmem
    calc ∑ c : Fin a, H_rows k.castSucc c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ)
        = ∑ c : Fin a, (∑ i : Fin (rCore + 1), α i * H_trans i c) * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) := by
            refine Finset.sum_congr rfl fun c _ => by
              have hc := congrFun hα c
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
              rw [← hc]
      _ = ∑ i : Fin (rCore + 1), α i * ∑ c : Fin a, H_trans i c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [horth_trans i, mul_zero]
  have hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H_rows) := by
    intro z hz hodd_z
    have hz_span := hh.2.2.2.1 z (Finset.mem_filter.mpr ⟨hz, hodd_z⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hz_span
    obtain ⟨α, hα⟩ := hz_span
    constructor
    · intro j hj
      have hj_eq := congrFun hα j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at hj_eq
      have h0 : (z j : ℚ) = 0 := by
        rw [← hj_eq]; exact Finset.sum_eq_zero fun k _ => by rw [hsupp k j hj]; simp
      exact_mod_cast h0
    · rw [← hspan, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨α, ?_⟩
      funext c
      have hc := congrFun hα (S c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at hc ⊢
      push_cast; rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  exact not_isCounterexample_of_fifthRowCert hcert hv_pos hce S sg hsg H_rows hH_rows_li
    (fun _ _ => rfl) horth_rows hodd

/-- **Full Signed-Permutation Transport from `IsGreedyOddBasis` (`not_isGreedyOddBasis_of_fifthRowCert_signedPerm`):**
Specialization of `not_isGreedyOddBasis_of_fifthRowCert_span` when `h` matches `rows` via
coordinate embedding `S : Fin a ↪ Fin n`, column signs `sg`, row permutation `π`, and row signs `rsg`. -/
theorem not_isGreedyOddBasis_of_fifthRowCert_signedPerm
    {n rCore aCore a : ℕ} {rows : List (List ℤ)} {cert : ThmKMOutCert}
    (hcert : checkFifthRowCert n rCore aCore a rows cert = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    {h : Fin (rCore + 1) → Fin n → ℤ} (hh : IsGreedyOddBasis v h)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (π : Equiv.Perm (Fin (rCore + 1))) (rsg : Fin (rCore + 1) → ℤ)
    (hrsg : ∀ k, rsg k = 1 ∨ rsg k = -1)
    (hsupp : ∀ k : Fin (rCore + 1), ∀ j : Fin n, j ∉ Set.range S → h k j = 0)
    (hmatch : ∀ k : Fin (rCore + 1), ∀ c : Fin a,
      rsg k * sg c * h (π k) (S c) = (rows.getD k.1 []).getD c.1 0) :
    False := by
  refine not_isGreedyOddBasis_of_fifthRowCert_span hcert hv_pos hce hh S sg hsg hsupp ?_
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : (rsg (π.symm k) : ℚ) • (fun c : Fin a => (((rows.getD (π.symm k).1 []).getD c.1 0 : ℤ) : ℚ)) ∈
        Submodule.span ℚ (Set.range fun i : Fin (rCore + 1) =>
          fun c : Fin a => (((rows.getD i.1 []).getD c.1 0 : ℤ) : ℚ)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨π.symm k, rfl⟩)
    have heq : (fun c : Fin a => ((sg c * h k (S c) : ℤ) : ℚ)) =
        (rsg (π.symm k) : ℚ) • (fun c : Fin a => (((rows.getD (π.symm k).1 []).getD c.1 0 : ℤ) : ℚ)) := by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hmatch (π.symm k) c, Equiv.apply_symm_apply]
      rcases hrsg (π.symm k) with hr | hr <;> simp [hr]
    change (fun c : Fin a => ((sg c * h k (S c) : ℤ) : ℚ)) ∈ _
    rw [heq]; exact hmem
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : (rsg k : ℚ) • (fun c : Fin a => ((sg c * h (π k) (S c) : ℤ) : ℚ)) ∈
        Submodule.span ℚ (Set.range fun i : Fin (rCore + 1) =>
          fun c : Fin a => ((sg c * h i (S c) : ℤ) : ℚ)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨π k, rfl⟩)
    have heq : (fun c : Fin a => (((rows.getD k.1 []).getD c.1 0 : ℤ) : ℚ)) =
        (rsg k : ℚ) • (fun c : Fin a => ((sg c * h (π k) (S c) : ℤ) : ℚ)) := by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hmatch k c]; push_cast; ring
    change (fun c : Fin a => (((rows.getD k.1 []).getD c.1 0 : ℤ) : ℚ)) ∈ _
    rw [heq]; exact hmem

/-- Specialization of `not_isGreedyOddBasis_of_fifthRowCert_span` to the `(4, 6)` core + 5th row. -/
theorem not_isGreedyOddBasis_of_fifthRowCert46_span
    {n a : ℕ} {rows : List (List ℤ)} {cert : ThmKMOutCert}
    (hcert : checkFifthRowCert46 n a rows cert = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin n → ℤ} (hh : IsGreedyOddBasis v h)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (hsupp : ∀ k : Fin 5, ∀ j : Fin n, j ∉ Set.range S → h k j = 0)
    (hspan : Submodule.span ℚ (Set.range fun k : Fin 5 =>
        fun c : Fin a => ((sg c * h k (S c) : ℤ) : ℚ)) =
      Submodule.span ℚ (Set.range fun k : Fin 5 =>
        fun c : Fin a => (((rows.getD k.1 []).getD c.1 0 : ℤ) : ℚ))) :
    False :=
  not_isGreedyOddBasis_of_fifthRowCert_span hcert hv_pos hce hh S sg hsg hsupp hspan

/-- Specialization of `not_isGreedyOddBasis_of_fifthRowCert_signedPerm` to the `(4, 6)` core + 5th row. -/
theorem not_isGreedyOddBasis_of_fifthRowCert46_signedPerm
    {n a : ℕ} {rows : List (List ℤ)} {cert : ThmKMOutCert}
    (hcert : checkFifthRowCert46 n a rows cert = true)
    {v : Fin n → ℕ} (hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin n → ℤ} (hh : IsGreedyOddBasis v h)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (π : Equiv.Perm (Fin 5)) (rsg : Fin 5 → ℤ) (hrsg : ∀ k, rsg k = 1 ∨ rsg k = -1)
    (hsupp : ∀ k : Fin 5, ∀ j : Fin n, j ∉ Set.range S → h k j = 0)
    (hmatch : ∀ k : Fin 5, ∀ c : Fin a,
      rsg k * sg c * h (π k) (S c) = (rows.getD k.1 []).getD c.1 0) :
    False :=
  not_isGreedyOddBasis_of_fifthRowCert_signedPerm hcert hv_pos hce hh S sg hsg π rsg hrsg hsupp hmatch

/-- **Cell-Level Cap Bridge (`cellCap_of_fifthRow_orbits`):**
Connects a finite list of charged fifth-row orbit certificates directly to the
`HasRelationCellCaps` obligation for cell `(rCore + 1, a)`: if every greedy odd basis `h`
either admits a saturated integral basis of Gram determinant `≤ maxg` or is span-equivalent
to one of the certified orbits, then the cell cap `maxg` holds for all counterexamples. -/
theorem cellCap_of_fifthRow_orbits
    {n rCore aCore a maxg : ℕ} (hmaxg : maxg ≠ 0)
    (orbits : List (List (List ℤ) × ThmKMOutCert))
    (horbits : ∀ oc ∈ orbits, checkFifthRowCert n rCore aCore a oc.1 oc.2 = true)
    (hclassify : ∀ (v : Fin n → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →
      ∀ (h : Fin (rCore + 1) → Fin n → ℤ), IsGreedyOddBasis v h →
        (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a →
        (∃ (b : Fin (rCore + 1) → Fin n → ℤ),
          LinearIndependent ℝ (fun k => vecR (b k)) ∧
          (∀ k : Fin (rCore + 1), ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
          Submodule.span ℝ (Set.range fun k => vecR (b k)) =
            Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
          (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ)) ∨
        (∃ oc ∈ orbits, ∃ (S : Fin a ↪ Fin n) (sg : Fin a → ℤ),
          (∀ c, sg c = 1 ∨ sg c = -1) ∧
          (∀ k : Fin (rCore + 1), ∀ j : Fin n, j ∉ Set.range S → h k j = 0) ∧
          Submodule.span ℚ (Set.range fun k : Fin (rCore + 1) =>
            fun c : Fin a => ((sg c * h k (S c) : ℤ) : ℚ)) =
          Submodule.span ℚ (Set.range fun k : Fin (rCore + 1) =>
            fun c : Fin a => (((oc.1.getD k.1 []).getD c.1 0 : ℤ) : ℚ)))) :
    HasRelationCellCaps n [⟨rCore + 1, a, maxg⟩] := by
  intro v hv_pos hv_inj hce e he h hh hsupp
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨hmaxg, ?_⟩
  rcases hclassify v hv_pos hv_inj hce h hh hsupp with hbound | ⟨oc, hoc, S, sg, hsg, hsuppS, hspan⟩
  · exact hbound
  · exact False.elim (not_isGreedyOddBasis_of_fifthRowCert_span (horbits oc hoc) hv_pos hce hh S sg hsg hsuppS hspan)

end LonelyRunner.RelationCapsFifthRow
