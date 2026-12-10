module

public import Mathlib
public import LonelyRunner.Sieve.RelationCapsCore
public import LonelyRunner.Sieve.GenumCaps

@[expose] public section

/-!
# Degree-2 Krawchouk (`P_0, P_1, P_2`) & Parity-Collision Collapsed `mOut ≥ 0` Ternary-Riesz SOS Verifier

This module formalizes the pure-kernel degree-2 (`P_0, P_1, P_2` outer Krawchouk Riesz polynomials)
and parity-collision free-frequency collapsed (`K h_e = K h_o` with `Even (wt h_e)`, `Odd (wt h_o)`)
`mOut = n - a ≥ 0` Ternary-Riesz SOS refutation checker (`checkThmKMOutDeg2Cert`) and proves its
complete soundness theorem (`not_isCounterexample_of_thmKMOutDeg2Cert`), matching
`tools/genum/src/thmk_deg2.rs::ThmKMOutDeg2Cert` bit-for-bit.

## Mathematical Summary

For `v : Fin n → ℕ` with `¬ HasLR v`, active coordinates `S : Fin a ↪ Fin n`, signs `sg : Fin a → {±1}`,
and rank-`r` relation basis `H : Fin r → Fin a → ℚ` orthogonal to `ker : Fin dKer → Fin a → ℤ`
(`dKer = a - r`), with `mOut = n - a` outside runners `vOut : Fin mOut → ℕ`:

1. **Degree-2 outer Riesz polynomials:**
   - `P_0(t) = ∏_{j} (1 - cos(2π vOut_j t))`
   - `P_1(t) = ∑_{i} (1 + cos(2π vOut_i t)) ∏_{j ≠ i} (1 - cos(2π vOut_j t))`
   - `P_2(t) = ∑_{|I| = 2} (∏_{i ∈ I} (1 + cos(2π vOut_i t))) (∏_{j ∉ I} (1 - cos(2π vOut_j t)))`
   with exact ternary Fourier coefficients `(-1/2)^w · K_s(w; mOut)`, where
   `K_0(w; m) = 1`, `K_1(w; m) = m - 2 w`, and `K_2(w; m) = ((m - 2 w)^2 - m) / 2`.
2. **Test function:**
   `Φ(t) = G(u(t)) P_0(t) + F(u(t)) (P_1(t) - tVal · P_0(t)) + A_2(u(t)) P_2(t)`
   certified pointwise `≥ 0` via `F = SOS`, `G = SOS`, `A_2 = SOS` globally and
   `G - tVal · F = S_i + (cos(2π k_i · u) - yCut) P_i` on every active strip `i ∈ Fin a`.
3. **Parity-collision free frequencies (`freePairs`):**
   Whenever `h_e, h_o ∈ {-1, 0, 1}^a` have `Even (wt h_e)`, `Odd (wt h_o)`, and `ker · h_e = ker · h_o`,
   then `h_e - h_o ∈ ker(ker) = span_ℚ(H)` forces `dot(h_e) = dot(h_o)`. By the odd-ternary
   hypothesis `hodd`, NO outside ternary vector `β ≠ 0` (even OR odd weight!) can satisfy
   `±dot(h_e) + β · vOut = 0`, and when `ker · h_e ≠ 0`, `β = 0` is also impossible.
   Hence `(f, g, a_2)` at any parity-colliding frequency is completely unconstrained by `w_o` bounds.

All proofs use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

namespace LonelyRunner.RelationCapsDeg2

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps

/-! ## §1. Certificate Structure & Computable Pure-Kernel Checker -/

section Checker

/-- Exact rational degree-2 Krawchouk polynomial `K_2(w; m) = ((m - 2 w)^2 - m) / 2`. -/
def krawchouk2Q (w m : ℕ) : ℚ :=
  (((m : ℚ) - 2 * (w : ℚ)) ^ 2 - (m : ℚ)) * mkRat 1 2

/-- Exact rational degree-2 (`P_0, P_1, P_2`) + parity-collision collapsed `mOut ≥ 0`
Ternary-Riesz SOS refutation certificate, matching `tools/genum/src/thmk_deg2.rs::ThmKMOutDeg2Cert`. -/
structure ThmKMOutDeg2Cert where
  ker : List (List ℤ)
  kPivots : List ℕ
  kAInv : List (List ℤ)
  kDet : ℤ
  xHi : ℚ
  yCut : ℚ
  tVal : ℚ
  freePairs : List (List ℤ × List ℤ × ℚ × ℚ × ℚ)
  fgTern : List (List ℤ × ℚ × ℚ × ℚ)
  sosF : List SosTermQ
  sosG : List SosTermQ
  sosA2 : List SosTermQ
  strips : List (List SosTermQ × List SosTermQ)
  deriving Repr, DecidableEq

/-- Check that every entry of `h` is in `{-1, 0, 1}` and `h.length = a`. -/
def checkTernaryVecQ (a : ℕ) (h : List ℤ) : Bool :=
  (h.length == a) && (h.all fun x => x == -1 || x == 0 || x == 1)

/-- Check every `freePairs` entry `(h_e, h_o, fh, gh, a2h)` is a valid opposite-parity
collision (`wt h_e` even, `wt h_o` odd, `ker * h_e = ker * h_o`). -/
def checkFreePairsAllQ (a : ℕ) (ker : List (List ℤ))
    (fps : List (List ℤ × List ℤ × ℚ × ℚ × ℚ)) : Bool :=
  fps.all fun (he, ho, _, _, _) =>
    checkTernaryVecQ a he &&
    checkTernaryVecQ a ho &&
    ((he.map Int.natAbs).sum % 2 == 0) &&
    ((ho.map Int.natAbs).sum % 2 == 1) &&
    (kerMulVecZ ker he == kerMulVecZ ker ho)

/-- Check every single-parity `fgTern` entry `(h, fh, gh, a2h)` against all parity-matching
`wo ∈ [wMin..mOut]` via Krawchouk degree-2 bounds. -/
def checkFGTernDeg2AllQ (a mOut : ℕ) (ker : List (List ℤ)) (tVal : ℚ)
    (fgTern : List (List ℤ × ℚ × ℚ × ℚ)) : Bool :=
  let mOutSubT : ℚ := (mOut : ℚ) - tVal
  fgTern.all fun (h, fh, gh, a2h) =>
    checkTernaryVecQ a h &&
    let wt := (h.map Int.natAbs).sum
    let inSpan := isZeroVecZ (kerMulVecZ ker h)
    if wt % 2 == 0 then
      let wMin := if wt == 0 || inSpan then 2 else 0
      (List.range (mOut + 1)).all fun wo =>
        if decide (wMin ≤ wo) && (wo % 2 == 0) then
          decide (gh + (mOutSubT - 2 * (wo : ℚ)) * fh + krawchouk2Q wo mOut * a2h ≤ 0)
        else true
    else
      (List.range (mOut + 1)).all fun wo =>
        if decide (1 ≤ wo) && (wo % 2 == 1) then
          decide (0 ≤ gh + (mOutSubT - 2 * (wo : ℚ)) * fh + krawchouk2Q wo mOut * a2h)
        else true

/-- Compute projected `(fProj, gProj, a2Proj, dProj)` from `freePairs` and `fgTern`. -/
def deg2ProjectQ (ker : List (List ℤ)) (tVal : ℚ)
    (freePairs : List (List ℤ × List ℤ × ℚ × ℚ × ℚ))
    (fgTern : List (List ℤ × ℚ × ℚ × ℚ)) :
    List (List ℤ × ℚ) × List (List ℤ × ℚ) × List (List ℤ × ℚ) × List (List ℤ × ℚ) :=
  let emit (h : List ℤ) (c : ℚ) : List (List ℤ × ℚ) :=
    let kh := kerMulVecZ ker h
    if h.all (· == 0) then [(kh, c)] else [(kh, c), (vecNegZ kh, c)]
  let fP := (freePairs.flatMap fun (he, _, fh, _, _) => emit he fh) ++
            (fgTern.flatMap fun (h, fh, _, _) => emit h fh)
  let gP := (freePairs.flatMap fun (he, _, _, gh, _) => emit he gh) ++
            (fgTern.flatMap fun (h, _, gh, _) => emit h gh)
  let a2P := (freePairs.flatMap fun (he, _, _, _, a2h) => emit he a2h) ++
             (fgTern.flatMap fun (h, _, _, a2h) => emit h a2h)
  let dP := (freePairs.flatMap fun (he, _, fh, gh, _) => emit he (gh - tVal * fh)) ++
            (fgTern.flatMap fun (h, fh, gh, _) => emit h (gh - tVal * fh))
  (fP, gP, a2P, dP)

/-- Compute `mainObj = ∑_{inSpan} mult * (gh + (mOut - tVal) * fh + K_2(0; mOut) * a2h)`. -/
def deg2MainObjQ (ker : List (List ℤ)) (mOut : ℕ) (tVal : ℚ)
    (freePairs : List (List ℤ × List ℤ × ℚ × ℚ × ℚ))
    (fgTern : List (List ℤ × ℚ × ℚ × ℚ)) : ℚ :=
  let mOutSubT : ℚ := (mOut : ℚ) - tVal
  let k20 : ℚ := krawchouk2Q 0 mOut
  let term (h : List ℤ) (fh gh a2h : ℚ) : ℚ :=
    if isZeroVecZ (kerMulVecZ ker h) then
      let mult : ℚ := if h.all (· == 0) then 1 else 2
      mult * (gh + mOutSubT * fh + k20 * a2h)
    else 0
  (freePairs.map fun (he, _, fh, gh, a2h) => term he fh gh a2h).sum +
  (fgTern.map fun (h, fh, gh, a2h) => term h fh gh a2h).sum

/-- Complete pure-kernel verifier for degree-2 (`P_0, P_1, P_2`) + free-frequency collapsed
`mOut = n - a ≥ 0` Ternary-Riesz SOS certificates. -/
def checkThmKMOutDeg2Cert (n r a : ℕ) (cert : ThmKMOutDeg2Cert) : Bool :=
  let dKer := a - r
  let mOut := n - a
  decide (2 ≤ n) &&
  decide (r < a) &&
  decide (a ≤ n) &&
  checkKerFullRankQ dKer a cert.ker cert.kPivots cert.kAInv cert.kDet &&
  decide (0 < cert.xHi) &&
  decide (cert.xHi ≤ mkRat 3141592 1000000) &&
  decide (2 * mkRat 3141593 1000000 ≤ cert.xHi * ((n : ℚ) + 1)) &&
  decide (cert.yCut < 1) &&
  decide (cert.yCut ≤ 1 - cert.xHi ^ 2 * mkRat 1 2 + cert.xHi ^ 4 * mkRat 1 24 - cert.xHi ^ 6 * mkRat 1 720) &&
  decide (cert.tVal * (1 - cert.yCut) = 1 + cert.yCut) &&
  checkFreePairsAllQ a cert.ker cert.freePairs &&
  checkFGTernDeg2AllQ a mOut cert.ker cert.tVal cert.fgTern &&
  decide (deg2MainObjQ cert.ker mOut cert.tVal cert.freePairs cert.fgTern < 0) &&
  (cert.sosF.all fun st => decide (0 ≤ st.weight)) &&
  (cert.sosG.all fun st => decide (0 ≤ st.weight)) &&
  (cert.sosA2.all fun st => decide (0 ≤ st.weight)) &&
  (cert.strips.length == a) &&
  let (fProj, gProj, a2Proj, dProj) := deg2ProjectQ cert.ker cert.tVal cert.freePairs cert.fgTern
  trigPolyEqQ fProj (expandSosTermsQ dKer cert.sosF) &&
  trigPolyEqQ gProj (expandSosTermsQ dKer cert.sosG) &&
  trigPolyEqQ a2Proj (expandSosTermsQ dKer cert.sosA2) &&
  ((List.finRange a).all fun i =>
    let (sTerms, pTerms) := cert.strips.getD i.1 ([], [])
    let ki := cert.ker.map fun row => row.getD i.1 0
    (sTerms.all fun st => decide (0 ≤ st.weight)) &&
    (pTerms.all fun st => decide (0 ≤ st.weight)) &&
    trigPolyEqQ dProj (expandSosTermsQ dKer sTerms ++ mulCosSubYCutQ ki cert.yCut (expandSosTermsQ dKer pTerms)))

end Checker

/-! ## §2. Pure-Kernel Soundness Proof (`not_isCounterexample_of_thmKMOutDeg2Cert`) -/

section Soundness

private noncomputable def freqDotZ2 {dKer : ℕ} (m : List ℤ) (u : Fin dKer → ℝ) : ℝ :=
  ∑ d : Fin dKer, (m.getD d.1 0 : ℝ) * u d

private noncomputable def cExpZ2 {dKer : ℕ} (m : List ℤ) (u : Fin dKer → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * freqDotZ2 m u : ℝ) * Complex.I)

private noncomputable def evalTrigQ2 {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) : ℂ :=
  (ps.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ2 p.1 u).sum

private lemma evalTrigQ2_append {dKer : ℕ} (p q : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ2 (p ++ q) u = evalTrigQ2 p u + evalTrigQ2 q u := by
  simp [evalTrigQ2]

private lemma evalTrigQ2_perm {dKer : ℕ} {p q : List (List ℤ × ℚ)} (h : p.Perm q)
    (u : Fin dKer → ℝ) : evalTrigQ2 p u = evalTrigQ2 q u :=
  (h.map _).sum_eq

private lemma evalTrigQ2_mergeSorted {dKer : ℕ} (ps : List (List ℤ × ℚ)) (u : Fin dKer → ℝ) :
    evalTrigQ2 (mergeSortedTrigQ ps) u = evalTrigQ2 ps u := by
  induction hn : ps.length using Nat.strong_induction_on generalizing ps with
  | _ m ih =>
    match ps with
    | [] => simp [mergeSortedTrigQ]
    | [(fr, c)] =>
      unfold mergeSortedTrigQ evalTrigQ2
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
        simp only [evalTrigQ2, List.map_cons, List.sum_cons, Rat.cast_add, Complex.ofReal_add]
        ring
      · have heqf : (fr1 == fr2) = false := Bool.eq_false_iff.mpr heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (c1 == 0) = true
        · have hc0 : c1 = 0 := by simpa using hc1
          subst hc0
          simp only [hc1, ↓reduceIte]
          rw [ih _ hlen2 _ rfl]
          simp [evalTrigQ2]
        · have hc1f : (c1 == 0) = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
          simp only [evalTrigQ2, List.map_cons, List.sum_cons]
          have hsub := ih _ hlen2 _ rfl
          simp only [evalTrigQ2, List.map_cons, List.sum_cons] at hsub
          rw [hsub]

private lemma evalTrigQ2_of_trigPolyEqQ {dKer : ℕ} {p q : List (List ℤ × ℚ)}
    (h : trigPolyEqQ p q = true) (u : Fin dKer → ℝ) :
    evalTrigQ2 p u = evalTrigQ2 q u := by
  have heq : normalizeTrigPolyQ p = normalizeTrigPolyQ q := by simpa [trigPolyEqQ] using h
  have hnorm : ∀ l, evalTrigQ2 (normalizeTrigPolyQ l) u = evalTrigQ2 l u := fun l => by
    unfold normalizeTrigPolyQ
    rw [evalTrigQ2_mergeSorted]
    exact evalTrigQ2_perm (List.mergeSort_perm l _) u
  rw [← hnorm p, ← hnorm q, heq]

private lemma freqDotZ2_add {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ2 (vecAddZ a b) u = freqDotZ2 a u + freqDotZ2 b u := by
  unfold freqDotZ2 vecAddZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (List.zipWith (· + ·) a b).getD d.1 0 = a.getD d.1 0 + b.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega, show d.1 < b.length by omega]
  rw [h1]; push_cast; ring

private lemma freqDotZ2_sub {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ2 (vecSubZ a b) u = freqDotZ2 a u - freqDotZ2 b u := by
  unfold freqDotZ2 vecSubZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (List.zipWith (· - ·) a b).getD d.1 0 = a.getD d.1 0 - b.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega, show d.1 < b.length by omega]
  rw [h1]; push_cast; ring

private lemma freqDotZ2_neg {dKer : ℕ} {a : List ℤ} (ha : a.length = dKer)
    (u : Fin dKer → ℝ) : freqDotZ2 (vecNegZ a) u = -freqDotZ2 a u := by
  unfold freqDotZ2 vecNegZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (a.map (- ·)).getD d.1 0 = -a.getD d.1 0 := by
    simp [List.getD_eq_getElem?_getD, show d.1 < a.length by omega]
  rw [h1]; push_cast; ring

private lemma cExpZ2_sub {dKer : ℕ} {a b : List ℤ} (ha : a.length = dKer) (hb : b.length = dKer)
    (u : Fin dKer → ℝ) : cExpZ2 (vecSubZ a b) u = cExpZ2 a u * starRingEnd ℂ (cExpZ2 b u) := by
  unfold cExpZ2
  rw [freqDotZ2_sub ha hb, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma evalTrigQ2_expandSosTermsQ {dKer : ℕ} (sos : List SosTermQ)
    (hnn : ∀ st ∈ sos, 0 ≤ st.weight) (u : Fin dKer → ℝ) :
    (∀ p ∈ expandSosTermsQ dKer sos, p.1.length = dKer) ∧
    ∃ r : ℝ, 0 ≤ r ∧ evalTrigQ2 (expandSosTermsQ dKer sos) u = (r : ℂ) := by
  induction sos with
  | nil => exact ⟨fun _ hp => by simp [expandSosTermsQ] at hp, 0, le_rfl, rfl⟩
  | cons st rest ih =>
    obtain ⟨hrest_len, r_rest, hr_rest, hev_rest⟩ := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    have hw_nn : (0 : ℝ) ≤ (st.weight : ℝ) := Rat.cast_nonneg.mpr (hnn st (List.mem_cons_self ..))
    let Z : ℂ := (st.pairs.map fun p => if p.1.length = dKer then (p.2 : ℂ) * cExpZ2 p.1 u else 0).sum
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
    have hsingle_ev : evalTrigQ2 singleList u = (((st.weight : ℝ) * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * starRingEnd ℂ Z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hnorm]
      have hscal : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l <;> simp [mul_add, *]
      have hmul_list : ∀ (l1 l2 : List ℂ), l1.sum * l2.sum = (l1.map fun a => (l2.map fun b => a * b).sum).sum := by
        intro l1 l2; induction l1 with
        | nil => simp
        | cons x xs ihx => simp only [List.sum_cons, add_mul, List.map_cons, ihx]; rw [hscal x l2]
      have hconj_list : ∀ l : List ℂ, starRingEnd ℂ l.sum = (l.map (starRingEnd ℂ)).sum := by
        intro l; induction l <;> simp [*]
      dsimp only [evalTrigQ2, singleList, Z]
      rw [hsum_flat_C, hconj_list, hmul_list, List.map_map, List.map_map, hscal, List.map_map]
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
        have hterm : ((st.weight * ((ci * cj : ℤ) : ℚ) : ℚ) : ℝ) * cExpZ2 (vecSubZ mi mj) u =
            ((st.weight : ℝ) : ℂ) * (((ci : ℂ) * cExpZ2 mi u) * starRingEnd ℂ ((cj : ℂ) * cExpZ2 mj u)) := by
          rw [cExpZ2_sub hlen.1 hlen.2, map_mul, map_intCast]; push_cast; ring
        by_cases hc0 : st.weight * ((ci * cj : ℤ) : ℚ) = 0
        · have hc0b : (st.weight * ((ci * cj : ℤ) : ℚ) == 0) = true := by simpa using hc0
          simp only [hc0b, ↓reduceIte, List.map_nil, List.sum_nil]
          have h0 : ((st.weight * ((ci * cj : ℤ) : ℚ) : ℚ) : ℝ) = 0 := by rw [hc0]; simp
          rw [h0, Complex.ofReal_zero, zero_mul] at hterm; exact hterm
        · have hne : (st.weight * ((ci * cj : ℤ) : ℚ) == 0) = false := beq_false_of_ne hc0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          exact hterm
      · have hlen_b : (mi.length == dKer && mj.length == dKer) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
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
    · change evalTrigQ2 (singleList ++ expandSosTermsQ dKer rest) u = _
      rw [evalTrigQ2_append, hsingle_ev, hev_rest, Complex.ofReal_add]

private lemma evalTrigQ2_mulCosSubYCutQ {dKer : ℕ} {ki : List ℤ} (hki : ki.length = dKer)
    (yCut : ℚ) (ps : List (List ℤ × ℚ)) (hps : ∀ p ∈ ps, p.1.length = dKer) (u : Fin dKer → ℝ) :
    evalTrigQ2 (mulCosSubYCutQ ki yCut ps) u =
      ((Real.cos (2 * Real.pi * freqDotZ2 ki u) - (yCut : ℝ) : ℝ) : ℂ) * evalTrigQ2 ps u := by
  induction ps with
  | nil => simp [mulCosSubYCutQ, evalTrigQ2]
  | cons p rest ih =>
    rcases p with ⟨fr, c⟩
    have hfr : fr.length = dKer := hps (fr, c) (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hcons : mulCosSubYCutQ ki yCut ((fr, c) :: rest) =
        [(vecAddZ fr ki, c * mkRat 1 2), (vecSubZ fr ki, c * mkRat 1 2), (fr, -(yCut * c))] ++
          mulCosSubYCutQ ki yCut rest := rfl
    rw [hcons, evalTrigQ2_append, ih']
    simp only [evalTrigQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcos : ((1 / 2 : ℝ) : ℂ) * cExpZ2 (vecAddZ fr ki) u +
        ((1 / 2 : ℝ) : ℂ) * cExpZ2 (vecSubZ fr ki) u =
        (Real.cos (2 * Real.pi * freqDotZ2 ki u) : ℂ) * cExpZ2 fr u := by
      unfold cExpZ2
      rw [freqDotZ2_add hfr hki, freqDotZ2_sub hfr hki, Complex.ofReal_cos, Complex.cos, neg_mul]
      have he1 : Complex.exp ((2 * Real.pi * (freqDotZ2 fr u + freqDotZ2 ki u) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * freqDotZ2 ki u : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * freqDotZ2 fr u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((2 * Real.pi * (freqDotZ2 fr u - freqDotZ2 ki u) : ℝ) * Complex.I) =
          Complex.exp (-((2 * Real.pi * freqDotZ2 ki u : ℝ) * Complex.I)) *
          Complex.exp ((2 * Real.pi * freqDotZ2 fr u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; push_cast; ring
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    simp only [Rat.cast_mul, Rat.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_sub, hm1]
    calc (((c : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * cExpZ2 (vecAddZ fr ki) u +
            (((c : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * cExpZ2 (vecSubZ fr ki) u +
              -(((yCut : ℝ) : ℂ) * ((c : ℝ) : ℂ)) * cExpZ2 fr u)) +
            ((Real.cos (2 * Real.pi * freqDotZ2 ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
              (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ2 p.1 u).sum
        = ((c : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * cExpZ2 (vecAddZ fr ki) u +
            ((1 / 2 : ℝ) : ℂ) * cExpZ2 (vecSubZ fr ki) u) -
            ((yCut : ℝ) : ℂ) * (((c : ℝ) : ℂ) * cExpZ2 fr u) +
            ((Real.cos (2 * Real.pi * freqDotZ2 ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
              (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ2 p.1 u).sum := by ring
      _ = ((Real.cos (2 * Real.pi * freqDotZ2 ki u) : ℂ) - ((yCut : ℝ) : ℂ)) *
            (((c : ℝ) : ℂ) * cExpZ2 fr u + (rest.map fun p => ((p.2 : ℝ) : ℂ) * cExpZ2 p.1 u).sum) := by
          rw [hcos]; ring

private lemma checkKerFullRankQ_li2 {dKer a : ℕ} {ker : List (List ℤ)} {kPivots : List ℕ}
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
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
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

private lemma orthogonal_span_eq_ker2 {r dKer a : ℕ} (hdim : r + dKer = a)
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
    rw [Submodule.span_le]; rintro _ ⟨d, rfl⟩; change fH (K d) = 0; ext k; exact horth k d
  have hleH : Submodule.span ℚ (Set.range H) ≤ LinearMap.ker fK := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; change fK (H k) = 0; ext d; simpa [fK, mul_comm] using horth k d
  have hfinH : Module.finrank ℚ (Submodule.span ℚ (Set.range H)) = r := by
    rw [finrank_span_eq_card hH, Fintype.card_fin]
  have hfinK : Module.finrank ℚ (Submodule.span ℚ (Set.range K)) = dKer := by
    rw [finrank_span_eq_card hK, Fintype.card_fin]
  have hsurj_of_li : ∀ {m : ℕ} (M : Fin m → Fin a → ℚ) (hM : LinearIndependent ℚ M)
      (fM : (Fin a → ℚ) →ₗ[ℚ] (Fin m → ℚ)) (_ : ∀ x i, fM x i = ∑ c : Fin a, M i c * x c),
      Function.Surjective fM := fun M hM fM hfM => by
    have hker_triv : ∀ α : Fin _ → ℚ, (∀ x : Fin a → ℚ, ∑ k, α k * fM x k = 0) → α = 0 := by
      intro α hα; rw [Fintype.linearIndependent_iff] at hM; funext k; refine hM α ?_ k; funext c
      have hc := hα (Pi.single c 1)
      simp only [hfM, mul_ite, mul_one, mul_zero, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hc
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
    have htop : LinearMap.range fM = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range fM) (lt_top_iff_ne_top.mpr hne)
      let α := fun k => φ (Pi.single k 1)
      have hα0 : α = 0 := hker_triv α fun x => by
        have hmem : fM x ∈ LinearMap.ker φ := hφ_ker (LinearMap.mem_range_self fM x)
        have hdecomp : fM x = ∑ k, fM x k • Pi.single k (1 : ℚ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [LinearMap.mem_ker, hdecomp, map_sum] at hmem
        simpa [α, smul_eq_mul, mul_comm] using hmem
      apply hφ_ne; apply LinearMap.ext; intro y
      have hdecomp : y = ∑ k, y k • Pi.single k (1 : ℚ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum]
      exact Finset.sum_eq_zero fun k _ => by have := congrFun hα0 k; simp [α] at this; simp [this]
    intro y; rw [← LinearMap.mem_range, htop]; trivial
  have hkerH_fin : Module.finrank ℚ (LinearMap.ker fH) ≤ dKer := by
    have hrk := LinearMap.finrank_range_add_finrank_ker fH
    rw [LinearMap.range_eq_top.mpr (hsurj_of_li H hH fH fun _ _ => rfl), finrank_top,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  have hkerK_fin : Module.finrank ℚ (LinearMap.ker fK) ≤ r := by
    have hrk := LinearMap.finrank_range_add_finrank_ker fK
    rw [LinearMap.range_eq_top.mpr (hsurj_of_li K hK fK fun _ _ => rfl), finrank_top,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  have heqK : Submodule.span ℚ (Set.range K) = LinearMap.ker fH :=
    Submodule.eq_of_le_of_finrank_eq hleK (by have := Submodule.finrank_mono hleK; omega)
  have heqH : Submodule.span ℚ (Set.range H) = LinearMap.ker fK :=
    Submodule.eq_of_le_of_finrank_eq hleH (by have := Submodule.finrank_mono hleH; omega)
  constructor
  · intro x
    have : x ∈ LinearMap.ker fH ↔ x ∈ Submodule.span ℚ (Set.range K) := by rw [heqK]
    rw [LinearMap.mem_ker, funext_iff, Submodule.mem_span_range_iff_exists_fun] at this
    simpa [fH, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_comm] using this
  · intro y
    have : y ∈ LinearMap.ker fK ↔ y ∈ Submodule.span ℚ (Set.range H) := by rw [heqH]
    rw [LinearMap.mem_ker, funext_iff] at this
    simpa [fK] using this

private lemma sum_exp_grid2 {N : ℕ} (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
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

private lemma yCut_lt_cos_of_distToInt2 {n : ℕ} {xHi yCut x : ℝ}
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

private lemma one_sub_cos_eq_sum_exp2 (θ : ℝ) :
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

private lemma one_add_cos_eq_sum_exp2 (θ : ℝ) :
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

/-- Exact ternary Fourier expansion of a subset-flipped outer Riesz product
`∏_{i ∈ S} (1 + cos(2π v_i t)) · ∏_{j ∉ S} (1 - cos(2π v_j t))`. -/
private lemma prod_subset_cos_eq_sum {m : ℕ} (v : Fin m → ℕ) (S : Finset (Fin m)) (t : ℝ) :
    (((∏ i ∈ S, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t))) *
      (∏ j ∈ Finset.univ \ S, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((∏ i ∈ S, (if β i = 0 then (1 : ℂ) else (-1 : ℂ))) *
          ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  have hprod :
      (∏ i ∈ S, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t))) *
        (∏ j ∈ Finset.univ \ S, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) =
        ∏ j : Fin m, (if j ∈ S then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
          else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := by
    have hunion : (Finset.univ : Finset (Fin m)) = S ∪ (Finset.univ \ S) := by
      ext j; simp
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    conv_rhs => rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [hi]
    · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
  rw [hprod, Complex.ofReal_prod]
  have hfac : ∀ j : Fin m,
      (((if j ∈ S then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
          else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
        ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
          ((if j ∈ S then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ a.natAbs) *
            Complex.exp ((a : ℂ) * (((2 * Real.pi * (v j : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    intro j; split_ifs
    · exact one_add_cos_eq_sum_exp2 _
    · exact one_sub_cos_eq_sum_exp2 _
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  change (∑ β ∈ ternaryBox m, _) = _
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · have hstep : ∀ j : Fin m,
        ((if j ∈ S then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ (β j).natAbs) =
        (if j ∈ S then (if β j = 0 then (1 : ℂ) else (-1 : ℂ)) else 1) *
          ((-1 / 2 : ℂ) ^ (β j).natAbs) := fun j => by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        rcases (mem_ternaryBox.mp hβ) j with h0 | h0 | h0 <;> rw [h0] <;> norm_num
      · simp [hj]
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  · congr 1
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma prod_one_sub_cos_eq_sum2 {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∏ j : Fin m, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((-1 / 2 : ℂ) ^ l1Weight β) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  have h := prod_subset_cos_eq_sum v ∅ t
  simpa using h

private lemma sum_one_add_cos_prod_eq_sum2 {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∑ i : Fin m, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        (((m : ℂ) - 2 * (l1Weight β : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  rw [Complex.ofReal_sum]
  have hsingle : ∀ i : Fin m,
      (((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((if β i = 0 then (1 : ℂ) else (-1 : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := fun i => by
    have h := prod_subset_cos_eq_sum v {i} t
    have hsdiff : Finset.univ \ ({i} : Finset (Fin m)) = Finset.univ.erase i := by ext j; simp [and_comm]
    simpa [hsdiff] using h
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  have hterm : ∀ i : Fin m, (if β i = 0 then (1 : ℂ) else (-1 : ℂ)) = 1 - 2 * ((β i).natAbs : ℂ) := by
    intro i; rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
  unfold l1Weight; push_cast; rfl

/-- Exact ternary Fourier expansion of the degree-2 outer Krawchouk Riesz polynomial `P_2(t)`:
`∑_{|S| = 2} (∏_{i ∈ S} (1 + cos(2π v_i t))) (∏_{j ∉ S} (1 - cos(2π v_j t)))`
has coefficient `K_2(l1Weight β; m) * (-1/2)^{l1Weight β}` on `β ∈ {-1, 0, 1}^m`. -/
private lemma sum_powersetCard2_prod_eq_sum {m : ℕ} (v : Fin m → ℕ) (t : ℝ) :
    ((∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
        (∏ i ∈ S, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t))) *
        (∏ j ∈ Finset.univ \ S, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ β ∈ ternaryBox m,
        ((((krawchouk2Q (l1Weight β) m : ℝ) : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((∑ j : Fin m, β j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  rw [Complex.ofReal_sum]
  simp_rw [prod_subset_cos_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  let s : Fin m → ℂ := fun i => if β i = 0 then (1 : ℂ) else (-1 : ℂ)
  have hs_sq : ∀ i : Fin m, s i * s i = 1 := fun i => by
    dsimp only [s]; split_ifs <;> ring
  have hs_sum : ∑ i : Fin m, s i = (m : ℂ) - 2 * (l1Weight β : ℂ) := by
    have hterm : ∀ i : Fin m, s i = 1 - 2 * ((β i).natAbs : ℂ) := fun i => by
      dsimp only [s]; rcases (mem_ternaryBox.mp hβ) i with hi | hi | hi <;> simp [hi] <;> ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
    unfold l1Weight; push_cast; rfl
  -- Prove `2 * ∑_{|S| = 2} ∏_{i ∈ S} s i = (∑_i s i)^2 - ∑_i (s i)^2`
  have h2sum : 2 * ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ S, s i =
      (∑ i : Fin m, s i) ^ 2 - ∑ i : Fin m, s i * s i := by
    have hsq : (∑ i : Fin m, s i) ^ 2 =
        (∑ i : Fin m, s i * s i) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, s i * s j := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.add_sum_erase Finset.univ (fun j => s i * s j) (Finset.mem_univ i)).symm
    have hoff : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, s i * s j =
        2 * ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ k ∈ S, s k := by
      -- Map each ordered distinct pair `(i, j)` to `{i, j}` (2-to-1)
      let pairs := Finset.univ.sigma fun i : Fin m => Finset.univ.erase i
      have h1 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, s i * s j =
          ∑ p ∈ pairs, s p.1 * s p.2 :=
        (Finset.sum_sigma Finset.univ (fun i => Finset.univ.erase i) (fun p => s p.1 * s p.2)).symm
      rw [h1]
      have hfiber : ∑ p ∈ pairs, s p.1 * s p.2 =
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            ∑ p ∈ pairs.filter (fun p => ({p.1, p.2} : Finset (Fin m)) = S), s p.1 * s p.2 := by
        symm
        refine Finset.sum_fiberwise_of_maps_to ?_ _
        intro p hp
        simp only [pairs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hp.1.symm⟩
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS.2
      have hfilt : pairs.filter (fun p => ({p.1, p.2} : Finset (Fin m)) = {x, y}) =
          ({⟨x, y⟩, ⟨y, x⟩} : Finset ((i : Fin m) × Fin m)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, pairs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
          true_and, Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
        constructor
        · rintro ⟨⟨hba, _⟩, heq⟩
          have ha : a ∈ ({x, y} : Finset (Fin m)) := by rw [← heq]; simp
          have hb : b ∈ ({x, y} : Finset (Fin m)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hba
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hba
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hxy.symm, trivial⟩, rfl⟩
          · exact ⟨⟨hxy, trivial⟩, Finset.pair_comm a b⟩
      rw [hfilt, Finset.sum_pair (by intro h; injection h with h1 _; exact hxy h1),
        Finset.prod_pair hxy]
      ring
    rw [hsq, hoff]; ring
  have hsum_sq : ∑ i : Fin m, s i * s i = (m : ℂ) := by
    simp_rw [hs_sq]; simp
  have hk2_cast : ((krawchouk2Q (l1Weight β) m : ℝ) : ℂ) =
      (((m : ℂ) - 2 * (l1Weight β : ℂ)) ^ 2 - (m : ℂ)) / 2 := by
    unfold krawchouk2Q
    have hm1 : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    push_cast [hm1]; ring
  rw [hk2_cast]
  rw [hs_sum, hsum_sq] at h2sum
  calc ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ S, s i
      = (2 * ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ S, s i) / 2 := by ring
    _ = (((m : ℂ) - 2 * (l1Weight β : ℂ)) ^ 2 - (m : ℂ)) / 2 := by rw [h2sum]

set_option maxHeartbeats 1200000 in
/-- **Pure-Kernel Soundness Theorem for Degree-2 (`P_0, P_1, P_2`) + Parity-Collision Collapsed
`mOut = n - a ≥ 0` Ternary-Riesz SOS Refutation (`not_isCounterexample_of_thmKMOutDeg2Cert`):**
If `checkThmKMOutDeg2Cert n r a cert = true`, then NO positive counterexample `v : Fin n → ℕ`
(`¬ HasLR v`) can have its odd-weight ternary relations supported on `S : Fin a ↪ Fin n` and
spanned by `H : Fin r → Fin a → ℚ` orthogonal to `cert.ker`. -/
theorem not_isCounterexample_of_thmKMOutDeg2Cert {n r a : ℕ} {cert : ThmKMOutDeg2Cert}
    (hcert : checkThmKMOutDeg2Cert n r a cert = true)
    {v : Fin n → ℕ} (_hv_pos : ∀ j, 0 < v j) (hce : ¬ HasLR v)
    (S : Fin a ↪ Fin n) (sg : Fin a → ℤ) (hsg : ∀ c, sg c = 1 ∨ sg c = -1)
    (H : Fin r → Fin a → ℚ) (hH_li : LinearIndependent ℚ H)
    (horth_ker : ∀ k : Fin r, ∀ d : Fin (a - r),
      ∑ c : Fin a, H k c * (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ) = 0)
    (horth_v : ∀ k : Fin r, ∑ c : Fin a, H k c * ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) = 0)
    (hodd : ∀ z ∈ ternaryRels v, Odd (l1Weight z) →
      (∀ j : Fin n, j ∉ Set.range S → z j = 0) ∧
      (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) ∈ Submodule.span ℚ (Set.range H)) :
    False := by
  classical
  set dKer := a - r
  set mOut := n - a
  unfold checkThmKMOutDeg2Cert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hra⟩, han⟩, hker_ok⟩, hxHi_pos⟩, hxHi_le⟩, h2pi_le⟩,
    hyCut_lt1⟩, hyCut_tay⟩, htVal_eq⟩, hfp_ok⟩, hfg_ok⟩, hmain_lt0⟩, hsosF_nn⟩, hsosG_nn⟩,
    hsosA2_nn⟩, hstrips_len⟩, ⟨⟨⟨hpeF, hpeG⟩, hpeA2⟩, hstrips_ok⟩⟩
  have hdim : r + dKer = a := by omega
  obtain ⟨hker_len, hker_row, hker_li⟩ := checkKerFullRankQ_li2 hker_ok
  let K' : Fin dKer → Fin a → ℚ := fun d c => (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℚ)
  obtain ⟨hspanK, hspanH⟩ := orthogonal_span_eq_ker2 hdim hH_li hker_li horth_ker
  obtain ⟨u0, hu0⟩ := (hspanK (fun c => ((sg c * (v (S c) : ℤ) : ℤ) : ℚ))).mp horth_v
  let uOf (t : ℝ) : Fin dKer → ℝ := fun d => (u0 d : ℝ) * t
  have hu_dot_c : ∀ (t : ℝ) (c : Fin a),
      ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d =
        (sg c : ℝ) * (v (S c) : ℝ) * t := fun t c => by
    have hQ : (∑ d : Fin dKer, u0 d * K' d c) = ((sg c * (v (S c) : ℤ) : ℤ) : ℚ) := (hu0 c).symm
    have hR : (∑ d : Fin dKer, (u0 d : ℝ) * (K' d c : ℝ)) = (sg c : ℝ) * (v (S c) : ℝ) := by
      have hc := congrArg (fun q : ℚ => (q : ℝ)) hQ
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hc
    calc ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d
        = (∑ d : Fin dKer, (u0 d : ℝ) * (K' d c : ℝ)) * t := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by dsimp only [K', uOf]; push_cast; ring
      _ = (sg c : ℝ) * (v (S c) : ℝ) * t := by rw [hR]
  have hcos_active : ∀ (t : ℝ) (c : Fin a),
      Real.cos (2 * Real.pi * freqDotZ2 (cert.ker.map fun row => row.getD c.1 0) (uOf t)) =
        Real.cos (2 * Real.pi * (v (S c) : ℝ) * t) := fun t c => by
    have hdot : freqDotZ2 (cert.ker.map fun row => row.getD c.1 0) (uOf t) =
        ∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d := by
      unfold freqDotZ2
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd : d.1 < cert.ker.length := by omega
      have h1 : (cert.ker.map fun row => row.getD c.1 0).getD d.1 0 = (cert.ker.getD d.1 []).getD c.1 0 := by
        simp [List.getD_eq_getElem?_getD, hd]
      rw [h1]
    rw [hdot, hu_dot_c t c]
    rcases hsg c with h1 | hm1
    · simp [h1]; ring_nf
    · simp only [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [show 2 * Real.pi * (-(v (S c) : ℝ) * t) = -(2 * Real.pi * (v (S c) : ℝ) * t) by ring, Real.cos_neg]
  -- Parameterize the `mOut = n - a` outer runners via `eOut`
  have hcard_out : Fintype.card {j : Fin n // j ∉ Set.range S} = mOut := by
    rw [Fintype.card_subtype]
    have hcomp : ((Finset.univ : Finset (Fin n)).filter (fun j => j ∉ Set.range S)) =
        Finset.univ \ (Finset.univ.image S) := by ext j; simp [Set.mem_range]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ S.injective, Finset.card_univ, Fintype.card_fin]
  let eOut : Fin mOut ≃ {j : Fin n // j ∉ Set.range S} := (Fintype.equivFinOfCardEq hcard_out).symm
  let vOut : Fin mOut → ℕ := fun k => v (eOut k).1
  let P0 (t : ℝ) : ℝ := ∏ j : Fin mOut, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let P1 (t : ℝ) : ℝ := ∑ i : Fin mOut, (1 + Real.cos (2 * Real.pi * (vOut i : ℝ) * t)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t))
  let P2 (t : ℝ) : ℝ := ∑ I ∈ (Finset.univ : Finset (Fin mOut)).powersetCard 2,
      (∏ i ∈ I, (1 + Real.cos (2 * Real.pi * (vOut i : ℝ) * t))) *
      (∏ j ∈ Finset.univ \ I, (1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t)))
  let proj := deg2ProjectQ cert.ker cert.tVal cert.freePairs cert.fgTern
  let fProj := proj.1
  let gProj := proj.2.1
  let a2Proj := proj.2.2.1
  let dProj := proj.2.2.2
  have hdProj_eq : ∀ u : Fin dKer → ℝ,
      evalTrigQ2 dProj u = evalTrigQ2 gProj u - ((cert.tVal : ℝ) : ℂ) * evalTrigQ2 fProj u := by
    intro u
    have hfp_sub : ∀ fps : List (List ℤ × List ℤ × ℚ × ℚ × ℚ),
        evalTrigQ2 (fps.flatMap fun (he, _, fh, gh, _) =>
          let kh := kerMulVecZ cert.ker he
          if he.all (· == 0) then [(kh, gh - cert.tVal * fh)]
          else [(kh, gh - cert.tVal * fh), (vecNegZ kh, gh - cert.tVal * fh)]) u =
        evalTrigQ2 (fps.flatMap fun (he, _, _, gh, _) =>
          let kh := kerMulVecZ cert.ker he
          if he.all (· == 0) then [(kh, gh)] else [(kh, gh), (vecNegZ kh, gh)]) u -
        ((cert.tVal : ℝ) : ℂ) * evalTrigQ2 (fps.flatMap fun (he, _, fh, _, _) =>
          let kh := kerMulVecZ cert.ker he
          if he.all (· == 0) then [(kh, fh)] else [(kh, fh), (vecNegZ kh, fh)]) u := by
      intro fps; induction fps with
      | nil => simp [evalTrigQ2]
      | cons item rest ih =>
        rcases item with ⟨he, ho, fh, gh, a2h⟩
        simp only [List.flatMap_cons, evalTrigQ2_append] at ih ⊢
        rw [ih]
        split_ifs <;> simp only [evalTrigQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, Rat.cast_sub, Rat.cast_mul, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
    have hfg_sub : ∀ fgs : List (List ℤ × ℚ × ℚ × ℚ),
        evalTrigQ2 (fgs.flatMap fun (h, fh, gh, _) =>
          let kh := kerMulVecZ cert.ker h
          if h.all (· == 0) then [(kh, gh - cert.tVal * fh)]
          else [(kh, gh - cert.tVal * fh), (vecNegZ kh, gh - cert.tVal * fh)]) u =
        evalTrigQ2 (fgs.flatMap fun (h, _, gh, _) =>
          let kh := kerMulVecZ cert.ker h
          if h.all (· == 0) then [(kh, gh)] else [(kh, gh), (vecNegZ kh, gh)]) u -
        ((cert.tVal : ℝ) : ℂ) * evalTrigQ2 (fgs.flatMap fun (h, fh, _, _) =>
          let kh := kerMulVecZ cert.ker h
          if h.all (· == 0) then [(kh, fh)] else [(kh, fh), (vecNegZ kh, fh)]) u := by
      intro fgs; induction fgs with
      | nil => simp [evalTrigQ2]
      | cons item rest ih =>
        rcases item with ⟨h, fh, gh, a2h⟩
        simp only [List.flatMap_cons, evalTrigQ2_append] at ih ⊢
        rw [ih]
        split_ifs <;> simp only [evalTrigQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, Rat.cast_sub, Rat.cast_mul, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
    dsimp only [dProj, gProj, fProj, proj, deg2ProjectQ]
    rw [evalTrigQ2_append, evalTrigQ2_append, evalTrigQ2_append, hfp_sub, hfg_sub]; ring
  let Phi (t : ℝ) : ℂ :=
    evalTrigQ2 gProj (uOf t) * (P0 t : ℂ) +
      evalTrigQ2 fProj (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
      evalTrigQ2 a2Proj (uOf t) * (P2 t : ℂ)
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
    obtain ⟨_, rf, hrf_nn, hrf_ev⟩ := evalTrigQ2_expandSosTermsQ cert.sosF hsosF_nn (uOf t)
    obtain ⟨_, rg, hrg_nn, hrg_ev⟩ := evalTrigQ2_expandSosTermsQ cert.sosG hsosG_nn (uOf t)
    obtain ⟨_, ra2, hra2_nn, hra2_ev⟩ := evalTrigQ2_expandSosTermsQ cert.sosA2 hsosA2_nn (uOf t)
    have hf_eq : evalTrigQ2 fProj (uOf t) = (rf : ℂ) := (evalTrigQ2_of_trigPolyEqQ hpeF (uOf t)).trans hrf_ev
    have hg_eq : evalTrigQ2 gProj (uOf t) = (rg : ℂ) := (evalTrigQ2_of_trigPolyEqQ hpeG (uOf t)).trans hrg_ev
    have ha2_eq : evalTrigQ2 a2Proj (uOf t) = (ra2 : ℂ) := (evalTrigQ2_of_trigPolyEqQ hpeA2 (uOf t)).trans hra2_ev
    have hc_nn : ∀ j : Fin mOut, 0 ≤ 1 - Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.cos_le_one (2 * Real.pi * (vOut j : ℝ) * t)]
    have hp_nn : ∀ j : Fin mOut, 0 ≤ 1 + Real.cos (2 * Real.pi * (vOut j : ℝ) * t) := fun j => by
      linarith [Real.neg_one_le_cos (2 * Real.pi * (vOut j : ℝ) * t)]
    have hP0_nn : 0 ≤ P0 t := Finset.prod_nonneg fun j _ => hc_nn j
    have hP1_nn : 0 ≤ P1 t := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j)
    have hP2_nn : 0 ≤ P2 t := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j)
    refine ⟨rg * P0 t + rf * (P1 t - (cert.tVal : ℝ) * P0 t) + ra2 * P2 t, ?_, ?_⟩
    · have hce_t : ∃ j0 : Fin n, distToInt (t * (v j0 : ℝ)) < 1 / ((n : ℝ) + 1) := by
        by_contra hall; push Not at hall
        exact hce (hasLR_of_exists_real_time ⟨t, fun j => hall j⟩)
      obtain ⟨j0, hj0⟩ := hce_t
      have hcos_gt : (cert.yCut : ℝ) < Real.cos (2 * Real.pi * (v j0 : ℝ) * t) := by
        have := yCut_lt_cos_of_distToInt2 hxHi_posR hxHi_leR h2pi_leR hyCut_tayR hj0
        have hmul : 2 * Real.pi * (t * (v j0 : ℝ)) = 2 * Real.pi * (v j0 : ℝ) * t := by ring
        rwa [hmul] at this
      by_cases hmem : j0 ∈ Set.range S
      · obtain ⟨i, rfl⟩ := hmem
        obtain ⟨⟨hs_nn, hp_nn_st⟩, hpe_strip⟩ := hstrips_ok i
        let sTerms := (cert.strips.getD i.1 ([], [])).1
        let pTerms := (cert.strips.getD i.1 ([], [])).2
        let ki := cert.ker.map fun row => row.getD i.1 0
        have hki_len : ki.length = dKer := by simp [ki, hker_len, dKer]
        obtain ⟨_, rs, hrs_nn, hrs_ev⟩ := evalTrigQ2_expandSosTermsQ sTerms hs_nn (uOf t)
        obtain ⟨hp_len, rp, hrp_nn, hrp_ev⟩ := evalTrigQ2_expandSosTermsQ pTerms hp_nn_st (uOf t)
        have hd_ev := evalTrigQ2_of_trigPolyEqQ hpe_strip (uOf t)
        rw [evalTrigQ2_append, evalTrigQ2_mulCosSubYCutQ hki_len cert.yCut _ hp_len (uOf t),
            hdProj_eq, hf_eq, hg_eq, hrs_ev, hrp_ev, hcos_active t i] at hd_ev
        have hre := congrArg Complex.re hd_ev
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re] at hre
        have hd_nn : 0 ≤ rg - (cert.tVal : ℝ) * rf := by rw [hre]; nlinarith
        have hrearr : rg * P0 t + rf * (P1 t - (cert.tVal : ℝ) * P0 t) + ra2 * P2 t =
            (rg - (cert.tVal : ℝ) * rf) * P0 t + rf * P1 t + ra2 * P2 t := by ring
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
    · dsimp only [Phi]; rw [hf_eq, hg_eq, ha2_eq]; push_cast; rfl
  -- STEP 2: Average `Phi(k / N)` over exact finite grid `k : Fin N` (`N = (∑ j, v j) + 1`)
  let N : ℕ := (∑ j : Fin n, v j) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hgrid_re_nn : 0 ≤ (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    obtain ⟨r, hr_nn, hr_eq⟩ := hPhi_nonneg (((k : ℕ) : ℝ) / (N : ℝ))
    rw [hr_eq, Complex.ofReal_re]; exact hr_nn
  have hkerMul_len : ∀ h : List ℤ, (kerMulVecZ cert.ker h).length = dKer := fun h => by
    simp [kerMulVecZ, hker_len, dKer]
  have hkerMul_get : ∀ (h : List ℤ) (hh_len : h.length = a) (d : Fin dKer),
      (kerMulVecZ cert.ker h).getD d.1 0 = ∑ c : Fin a, (cert.ker.getD d.1 []).getD c.1 0 * h.getD c.1 0 := by
    intro h hh_len d
    have hd : d.1 < cert.ker.length := by omega
    have hrow_len : (cert.ker.getD d.1 []).length = a := by
      have hget : cert.ker.getD d.1 [] = cert.ker[d.1] := by simp [List.getD_eq_getElem?_getD, hd]
      rw [hget]; exact hker_row _ (List.getElem_mem hd)
    have h1 : (kerMulVecZ cert.ker h).getD d.1 0 = (List.zipWith (· * ·) (cert.ker.getD d.1 []) h).sum := by
      simp [kerMulVecZ, List.getD_eq_getElem?_getD, hd]
    rw [h1]
    set row := cert.ker.getD d.1 []
    have hzip : List.zipWith (· * ·) row h =
        List.ofFn (fun c : Fin a => row.getD c.1 0 * h.getD c.1 0) := by
      apply List.ext_getElem (by simp [hh_len, hrow_len])
      intro i hi1 hi2
      have hi_a : i < a := by simpa using hi2
      have hi_row : i < row.length := by omega
      have hi_h : i < h.length := by omega
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi_row, List.getElem?_eq_getElem hi_h, Option.getD_some]
    rw [hzip, List.sum_ofFn]
  have hfreq_h : ∀ (h : List ℤ) (hh_len : h.length = a) (t : ℝ),
      freqDotZ2 (kerMulVecZ cert.ker h) (uOf t) =
        (((∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℝ)) * t := by
    intro h hh_len t
    unfold freqDotZ2
    calc ∑ d : Fin dKer, ((kerMulVecZ cert.ker h).getD d.1 0 : ℝ) * uOf t d
        = ∑ d : Fin dKer, (∑ c : Fin a, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * (h.getD c.1 0 : ℝ)) * uOf t d := by
            refine Finset.sum_congr rfl fun d _ => by rw [hkerMul_get h hh_len d]; push_cast; rfl
      _ = ∑ c : Fin a, (h.getD c.1 0 : ℝ) * (∑ d : Fin dKer, (((cert.ker.getD d.1 []).getD c.1 0 : ℤ) : ℝ) * uOf t d) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ c : Fin a, (h.getD c.1 0 : ℝ) * ((sg c : ℝ) * (v (S c) : ℝ) * t) := by
            refine Finset.sum_congr rfl fun c _ => by rw [hu_dot_c t c]
      _ = (((∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℝ)) * t := by
            push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
  -- Helper: if `ker * h1 = ker * h2` then `dot(h1) = dot(h2)`
  have hdot_eq_of_ker_eq : ∀ (h1 h2 : List ℤ), h1.length = a → h2.length = a →
      kerMulVecZ cert.ker h1 = kerMulVecZ cert.ker h2 →
      (∑ c : Fin a, h1.getD c.1 0 * (sg c * (v (S c) : ℤ))) =
      (∑ c : Fin a, h2.getD c.1 0 * (sg c * (v (S c) : ℤ))) := by
    intro h1 h2 hl1 hl2 hkeq
    have hdiff_ker : ∀ d : Fin dKer,
        ∑ c : Fin a, K' d c * ((h1.getD c.1 0 - h2.getD c.1 0 : ℤ) : ℚ) = 0 := fun d => by
      have hd_eq : (kerMulVecZ cert.ker h1).getD d.1 0 = (kerMulVecZ cert.ker h2).getD d.1 0 := by rw [hkeq]
      rw [hkerMul_get h1 hl1 d, hkerMul_get h2 hl2 d] at hd_eq
      have hZ : ∑ c : Fin a, (cert.ker.getD d.1 []).getD c.1 0 * (h1.getD c.1 0 - h2.getD c.1 0) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hd_eq, sub_self]
      dsimp only [K']; exact_mod_cast hZ
    have hQ : ((∑ c : Fin a, (h1.getD c.1 0 - h2.getD c.1 0) * (sg c * (v (S c) : ℤ)) : ℤ) : ℚ) = 0 := by
      have h1' : ((∑ c : Fin a, (h1.getD c.1 0 - h2.getD c.1 0) * (sg c * (v (S c) : ℤ)) : ℤ) : ℚ) =
          ∑ c : Fin a, ((h1.getD c.1 0 - h2.getD c.1 0 : ℤ) : ℚ) * ∑ d : Fin dKer, u0 d * K' d c := by
        push_cast
        refine Finset.sum_congr rfl fun c _ => by have hc := hu0 c; push_cast at hc; rw [← hc]
      rw [h1']
      calc ∑ c : Fin a, ((h1.getD c.1 0 - h2.getD c.1 0 : ℤ) : ℚ) * ∑ d : Fin dKer, u0 d * K' d c
          = ∑ d : Fin dKer, u0 d * ∑ c : Fin a, K' d c * ((h1.getD c.1 0 - h2.getD c.1 0 : ℤ) : ℚ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := Finset.sum_eq_zero fun d _ => by rw [hdiff_ker d, mul_zero]
    have hZ : ∑ c : Fin a, (h1.getD c.1 0 - h2.getD c.1 0) * (sg c * (v (S c) : ℤ)) = 0 := by exact_mod_cast hQ
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hZ
    exact hZ
  -- Helper: evaluate grid sum of a single `(h, ε, fh, gh, a2h)` into a sum over `β ∈ ternaryBox mOut`
  have hgrid_expand : ∀ (h : List ℤ) (fh gh a2h : ℚ) (ε : ℤ),
      h.length = a → (∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1) → (ε = 1 ∨ ε = -1) →
      let dotH : ℤ := ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        (((a2h : ℝ) : ℂ) * expH) * (P2 t : ℂ)).re =
      ∑ β ∈ ternaryBox mOut,
        if ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
          (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) +
            (krawchouk2Q (l1Weight β) mOut : ℝ) * (a2h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight β))
        else 0 := by
    intro h fh gh a2h ε hh_len htern hε dotH
    have htern_get : ∀ c : Fin a, h.getD c.1 0 = -1 ∨ h.getD c.1 0 = 0 ∨ h.getD c.1 0 = 1 := fun c => by
      have hc : c.1 < h.length := by omega
      have hget : h.getD c.1 0 = h[c.1] := by simp [List.getD_eq_getElem?_getD, hc]
      rw [hget]; exact htern _ (List.getElem_mem hc)
    let zOf (β : Fin mOut → ℤ) : Fin n → ℤ := fun j =>
      if hj : j ∈ Set.range S then
        let c : Fin a := Classical.choose hj
        ε * h.getD c.1 0 * sg c
      else β (eOut.symm ⟨j, hj⟩)
    have hz_active : ∀ (β : Fin mOut → ℤ) (c : Fin a), zOf β (S c) = ε * h.getD c.1 0 * sg c := fun β c => by
      have hmem : S c ∈ Set.range S := ⟨c, rfl⟩
      dsimp only [zOf]; rw [dite_eq_left hmem]
      rw [S.injective (Classical.choose_spec hmem)]
    have hz_out : ∀ (β : Fin mOut → ℤ) (k : Fin mOut), zOf β (eOut k).1 = β k := fun β k => by
      dsimp only [zOf]; rw [dite_eq_right (eOut k).2]; simp
    have hz_box : ∀ β ∈ ternaryBox mOut, zOf β ∈ ternaryBox n := fun β hβ => by
      rw [mem_ternaryBox]; intro j; dsimp only [zOf]
      split_ifs with hj
      · let c := Classical.choose hj
        change (ε * h.getD c.1 0 * sg c = -1 ∨ ε * h.getD c.1 0 * sg c = 0 ∨ ε * h.getD c.1 0 * sg c = 1)
        rcases hε with rfl | rfl <;> rcases htern_get c with hc | hc | hc <;>
          rcases hsg c with hs | hs <;> rw [hc, hs] <;> decide
      · exact (mem_ternaryBox.mp hβ) _
    have hz_dot : ∀ β : Fin mOut → ℤ,
        ∑ j : Fin n, zOf β j * (v j : ℤ) = ε * dotH + ∑ k : Fin mOut, β k * (vOut k : ℤ) := fun β => by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.image S) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
        ext j; simp [Set.mem_range]; tauto
      have hdisj : Disjoint (Finset.univ.image S) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
        obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S.injective h)]
      congr 1
      · dsimp only [dotH]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [hz_active β c]; ring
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
    have hpt : ∀ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * dotH : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        (((a2h : ℝ) : ℂ) * expH) * (P2 t : ℂ) =
        ∑ β ∈ ternaryBox mOut,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) +
              (krawchouk2Q (l1Weight β) mOut : ℝ) * (a2h : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
      intro k; dsimp only
      set t := ((k : ℕ) : ℝ) / (N : ℝ)
      have hsub : ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) = (P1 t : ℂ) - ((cert.tVal : ℝ) : ℂ) * (P0 t : ℂ) := by
        push_cast; rfl
      rw [hsub]; dsimp only [P0, P1, P2]
      rw [prod_one_sub_cos_eq_sum2 vOut t, sum_one_add_cos_prod_eq_sum2 vOut t,
        sum_powersetCard2_prod_eq_sum vOut t]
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
          (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
          (((a2h : ℝ) : ℂ) * expH) * (P2 t : ℂ)) =
        ∑ k : Fin N, ∑ β ∈ ternaryBox mOut,
          ((((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) +
              (krawchouk2Q (l1Weight β) mOut : ℝ) * (a2h : ℝ) : ℝ) : ℂ) *
            ((-1 / 2 : ℂ) ^ l1Weight β)) *
          Complex.exp (((ε * dotH + ∑ j : Fin mOut, β j * (vOut j : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) :=
      Finset.sum_congr rfl fun k _ => hpt k
    rw [hsum_pt, Finset.sum_comm, Complex.re_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [← Finset.mul_sum, sum_exp_grid2 hN_pos _ (hfreq_lt_N β hβ)]
    split_ifs
    · have hcast : ((-1 / 2 : ℂ) ^ l1Weight β) = (((-1 / 2 : ℝ) ^ l1Weight β : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · simp
  -- Helper: from `h`, build `zOf` facts for `hodd`
  have hz_odd_forbid : ∀ (h : List ℤ) (ε : ℤ) (β : Fin mOut → ℤ),
      h.length = a → (∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1) → (ε = 1 ∨ ε = -1) →
      β ∈ ternaryBox mOut →
      ε * (∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))) + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 →
      Odd ((h.map Int.natAbs).sum + l1Weight β) →
      β = 0 ∧ isZeroVecZ (kerMulVecZ cert.ker h) = true := by
    intro h ε β hh_len htern hε hβ hrel hodd_wt
    have htern_get : ∀ c : Fin a, h.getD c.1 0 = -1 ∨ h.getD c.1 0 = 0 ∨ h.getD c.1 0 = 1 := fun c => by
      have hc : c.1 < h.length := by omega
      have hget : h.getD c.1 0 = h[c.1] := by simp [List.getD_eq_getElem?_getD, hc]
      rw [hget]; exact htern _ (List.getElem_mem hc)
    have hwt_eq : (h.map Int.natAbs).sum = ∑ c : Fin a, (h.getD c.1 0).natAbs := by
      have hof : h.map Int.natAbs = List.ofFn (fun c : Fin a => (h.getD c.1 0).natAbs) := by
        apply List.ext_getElem (by simp [hh_len])
        intro i hi1 hi2
        have hi_lt : i < h.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi_lt, Option.getD_some]
      rw [hof, List.sum_ofFn]
    let z : Fin n → ℤ := fun j =>
      if hj : j ∈ Set.range S then
        let c : Fin a := Classical.choose hj
        ε * h.getD c.1 0 * sg c
      else β (eOut.symm ⟨j, hj⟩)
    have hz_active : ∀ c : Fin a, z (S c) = ε * h.getD c.1 0 * sg c := fun c => by
      have hmem : S c ∈ Set.range S := ⟨c, rfl⟩
      dsimp only [z]; rw [dite_eq_left hmem, S.injective (Classical.choose_spec hmem)]
    have hz_out : ∀ k : Fin mOut, z (eOut k).1 = β k := fun k => by
      dsimp only [z]; rw [dite_eq_right (eOut k).2]; simp
    have hz_box : z ∈ ternaryBox n := by
      rw [mem_ternaryBox]; intro j; dsimp only [z]
      split_ifs with hj
      · let c := Classical.choose hj
        change (ε * h.getD c.1 0 * sg c = -1 ∨ ε * h.getD c.1 0 * sg c = 0 ∨ ε * h.getD c.1 0 * sg c = 1)
        rcases hε with rfl | rfl <;> rcases htern_get c with hc | hc | hc <;>
          rcases hsg c with hs | hs <;> rw [hc, hs] <;> decide
      · exact (mem_ternaryBox.mp hβ) _
    have hpart : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.image S) ∪ (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
      ext j; simp [Set.mem_range]; tauto
    have hdisj : Disjoint (Finset.univ.image S) (Finset.univ.filter fun j : Fin n => j ∉ Set.range S) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_image] at hj1; rw [Finset.mem_filter] at hj2
      obtain ⟨c, _, rfl⟩ := hj1; exact hj2.2 ⟨c, rfl⟩
    have hz_dot : ∑ j : Fin n, z j * (v j : ℤ) = 0 := by
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => S.injective h)]
      have h1 : ∑ c : Fin a, z (S c) * (v (S c) : ℤ) =
          ε * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hz_active c]; ring
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Set.range S), z j * (v j : ℤ) =
          ∑ k : Fin mOut, β k * (vOut k : ℤ) := by
        symm
        refine Finset.sum_bij (fun k _ => (eOut k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut k).2⟩)
          (fun k1 _ k2 _ h => eOut.injective (Subtype.ext h))
          (fun j hj => ⟨eOut.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩)
          (fun k _ => by rw [hz_out k])
      rw [h1, h2]; exact hrel
    have hz_wt : l1Weight z = (h.map Int.natAbs).sum + l1Weight β := by
      unfold l1Weight; rw [hwt_eq, hpart, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => S.injective h)]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => by
          rw [hz_active c]; rcases hε with rfl | rfl <;> rcases hsg c with hs | hs <;> simp [hs]
      · symm
        refine Finset.sum_bij (fun k _ => (eOut k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut k).2⟩)
          (fun k1 _ k2 _ h => eOut.injective (Subtype.ext h))
          (fun j hj => ⟨eOut.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩)
          (fun k _ => by rw [hz_out k])
    have hz_rel : z ∈ ternaryRels v := by
      rw [mem_ternaryRels]; exact ⟨mem_ternaryBox.mp hz_box, hz_dot⟩
    obtain ⟨hsupp, hmemH⟩ := hodd z hz_rel (by rw [hz_wt]; exact hodd_wt)
    refine ⟨funext fun k => by have := hsupp (eOut k).1 (eOut k).2; rwa [hz_out k] at this, ?_⟩
    have hvec_eq : (fun c : Fin a => ((sg c * z (S c) : ℤ) : ℚ)) =
        (ε : ℚ) • (fun c : Fin a => (h.getD c.1 0 : ℚ)) := by
      funext c; rw [hz_active c, Pi.smul_apply, smul_eq_mul]
      rcases hsg c with hs | hs <;> simp [hs]
    rw [hvec_eq] at hmemH
    have hε_ne : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hh_memH : (fun c : Fin a => (h.getD c.1 0 : ℚ)) ∈ Submodule.span ℚ (Set.range H) := by
      simpa [smul_smul, inv_mul_cancel₀ hε_ne] using Submodule.smul_mem _ (ε : ℚ)⁻¹ hmemH
    have hker0 := (hspanH (fun c : Fin a => (h.getD c.1 0 : ℚ))).mpr hh_memH
    rw [isZeroVecZ, List.all_eq_true]
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hidx_d : idx < dKer := by rwa [hkerMul_len] at hidx
    have hget : (kerMulVecZ cert.ker h)[idx] = (kerMulVecZ cert.ker h).getD idx 0 := by
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget, hkerMul_get h hh_len ⟨idx, hidx_d⟩]
    have hQ := hker0 ⟨idx, hidx_d⟩
    have hZ : (∑ c : Fin a, (cert.ker.getD idx []).getD c.1 0 * h.getD c.1 0) = 0 := by exact_mod_cast hQ
    rw [hZ]; simp
  -- Helper: if `isZeroVecZ (kerMulVecZ cert.ker h) = true`, then `dotH(h) = 0`
  have hdot_zero_of_inSpan : ∀ (h : List ℤ), h.length = a →
      isZeroVecZ (kerMulVecZ cert.ker h) = true →
      (∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))) = 0 := by
    intro h hh_len his
    have hkh0 : ∀ d : Fin dKer, (kerMulVecZ cert.ker h).getD d.1 0 = 0 := fun d => by
      have hall := List.all_eq_true.mp his
      have hd : d.1 < (kerMulVecZ cert.ker h).length := by rw [hkerMul_len]; exact d.2
      have hget : (kerMulVecZ cert.ker h).getD d.1 0 = (kerMulVecZ cert.ker h)[d.1] := by
        simp [List.getD_eq_getElem?_getD, hd]
      rw [hget]; simpa using hall _ (List.getElem_mem hd)
    have hQ : ((∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℚ) = 0 := by
      have h1 : ((∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℚ) =
          ∑ c : Fin a, (h.getD c.1 0 : ℚ) * ∑ d : Fin dKer, u0 d * K' d c := by
        push_cast
        refine Finset.sum_congr rfl fun c _ => by have hc := hu0 c; push_cast at hc; rw [← hc]
      rw [h1]
      calc ∑ c : Fin a, (h.getD c.1 0 : ℚ) * ∑ d : Fin dKer, u0 d * K' d c
          = ∑ d : Fin dKer, u0 d * ∑ c : Fin a, K' d c * (h.getD c.1 0 : ℚ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ d : Fin dKer, u0 d * 0 := by
              refine Finset.sum_congr rfl fun d _ => by
                have hd0 := hkh0 d
                rw [hkerMul_get h hh_len d] at hd0
                have hdQ : (∑ c : Fin a, K' d c * (h.getD c.1 0 : ℚ)) = 0 := by dsimp only [K']; exact_mod_cast hd0
                rw [hdQ]
        _ = 0 := by simp
    exact_mod_cast hQ
  -- Grid bound for a FREE-PAIR term `(he, ho, fh, gh, a2h)`!
  have hterm_free_grid : ∀ (he ho : List ℤ) (fh gh a2h : ℚ) (ε : ℤ),
      he.length = a → (∀ x ∈ he, x = -1 ∨ x = 0 ∨ x = 1) → (he.map Int.natAbs).sum % 2 = 0 →
      ho.length = a → (∀ x ∈ ho, x = -1 ∨ x = 0 ∨ x = 1) → (ho.map Int.natAbs).sum % 2 = 1 →
      kerMulVecZ cert.ker he = kerMulVecZ cert.ker ho → (ε = 1 ∨ ε = -1) →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * ∑ c : Fin a, he.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        (((a2h : ℝ) : ℂ) * expH) * (P2 t : ℂ)).re =
      (N : ℝ) * (if isZeroVecZ (kerMulVecZ cert.ker he) = true then
        (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) + (krawchouk2Q 0 mOut : ℝ) * (a2h : ℝ)
      else 0) := by
    intro he ho fh gh a2h ε hle hte hpe hlo hto hpo hkeq hε
    rw [hgrid_expand he fh gh a2h ε hle hte hε]
    have hdot_eq := hdot_eq_of_ker_eq he ho hle hlo hkeq
    have h0_mem : (0 : Fin mOut → ℤ) ∈ ternaryBox mOut := by rw [mem_ternaryBox]; intro _; exact Or.inr (Or.inl rfl)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have herase0 :
        ∑ β ∈ (ternaryBox mOut).erase 0,
          (if ε * (∑ c : Fin a, he.getD c.1 0 * (sg c * (v (S c) : ℤ))) + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
            (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) +
              (krawchouk2Q (l1Weight β) mOut : ℝ) * (a2h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight β))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun β hβ_er => ?_
      have hβ_ne0 : β ≠ 0 := Finset.ne_of_mem_erase hβ_er
      have hβ_mem : β ∈ ternaryBox mOut := Finset.mem_of_mem_erase hβ_er
      split_ifs with hrel
      · exfalso
        by_cases hwo_par : l1Weight β % 2 = 1
        · exact hβ_ne0 (hz_odd_forbid he ε β hle hte hε hβ_mem hrel (Nat.odd_iff.mpr (by omega))).1
        · have hrel_o : ε * (∑ c : Fin a, ho.getD c.1 0 * (sg c * (v (S c) : ℤ))) +
              ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 := by rw [← hdot_eq]; exact hrel
          exact hβ_ne0 (hz_odd_forbid ho ε β hlo hto hε hβ_mem hrel_o (Nat.odd_iff.mpr (by omega))).1
      · rfl
    rw [herase0, add_zero]
    have hl1_0 : l1Weight (0 : Fin mOut → ℤ) = 0 := by simp [l1Weight]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hl1_0,
      Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
    by_cases his : isZeroVecZ (kerMulVecZ cert.ker he) = true
    · have hdot0 := hdot_zero_of_inSpan he hle his
      rw [hdot0, mul_zero]
      simp [his]
    · simp only [his, Bool.false_eq_true, ↓reduceIte, mul_zero]
      split_ifs with hrel0
      · exfalso
        have hrel_o : ε * (∑ c : Fin a, ho.getD c.1 0 * (sg c * (v (S c) : ℤ))) +
            ∑ j : Fin mOut, (0 : Fin mOut → ℤ) j * (vOut j : ℤ) = 0 := by
          rw [← hdot_eq]; simpa using hrel0
        have his_o := (hz_odd_forbid ho ε 0 hlo hto hε h0_mem hrel_o
          (Nat.odd_iff.mpr (by rw [hl1_0]; omega))).2
        rw [← hkeq] at his_o
        exact his his_o
      · rfl
  -- Grid bound for a single-parity `fgTern` term `(h, fh, gh, a2h)`!
  have hterm_deg2_grid : ∀ (h : List ℤ) (fh gh a2h : ℚ) (ε : ℤ),
      h.length = a → (∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1) → (ε = 1 ∨ ε = -1) →
      let wt := (h.map Int.natAbs).sum
      let inSpan := isZeroVecZ (kerMulVecZ cert.ker h)
      (wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
        (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) +
          (krawchouk2Q wo mOut : ℝ) * (a2h : ℝ) ≤ 0) →
      (wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
        0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) +
          (krawchouk2Q wo mOut : ℝ) * (a2h : ℝ)) →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        let expH : ℂ := Complex.exp (((ε * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I))
        (((gh : ℝ) : ℂ) * expH) * (P0 t : ℂ) +
        (((fh : ℝ) : ℂ) * expH) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        (((a2h : ℝ) : ℂ) * expH) * (P2 t : ℂ)).re ≤
      (N : ℝ) * (if inSpan = true then
        (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) + (krawchouk2Q 0 mOut : ℝ) * (a2h : ℝ)
      else 0) := by
    intro h fh gh a2h ε hh_len htern hε wt inSpan hEven hOdd
    rw [hgrid_expand h fh gh a2h ε hh_len htern hε]
    have h0_mem : (0 : Fin mOut → ℤ) ∈ ternaryBox mOut := by rw [mem_ternaryBox]; intro _; exact Or.inr (Or.inl rfl)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have herase_le0 :
        ∑ β ∈ (ternaryBox mOut).erase 0,
          (if ε * (∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))) + ∑ j : Fin mOut, β j * (vOut j : ℤ) = 0 then
            (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight β : ℝ)) * (fh : ℝ) +
              (krawchouk2Q (l1Weight β) mOut : ℝ) * (a2h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight β))
          else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun β hβ_er => ?_
      have hβ_ne0 : β ≠ 0 := Finset.ne_of_mem_erase hβ_er
      have hβ_mem : β ∈ ternaryBox mOut := Finset.mem_of_mem_erase hβ_er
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
        have hsum_even : (wt + l1Weight β) % 2 = 0 := by
          by_contra hodd_par
          exact hβ_ne0 (hz_odd_forbid h ε β hh_len htern hε hβ_mem hrel (Nat.odd_iff.mpr (by omega))).1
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
    have h0_term :
        (if ε * (∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))) +
            ∑ j : Fin mOut, (0 : Fin mOut → ℤ) j * (vOut j : ℤ) = 0 then
          (N : ℝ) * (((gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (l1Weight (0 : Fin mOut → ℤ) : ℝ)) * (fh : ℝ) +
            (krawchouk2Q (l1Weight (0 : Fin mOut → ℤ)) mOut : ℝ) * (a2h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight (0 : Fin mOut → ℤ)))
        else 0) ≤
        (N : ℝ) * (if inSpan = true then
          (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ)) * (fh : ℝ) + (krawchouk2Q 0 mOut : ℝ) * (a2h : ℝ)
        else 0) := by
      have hl1_0 : l1Weight (0 : Fin mOut → ℤ) = 0 := by simp [l1Weight]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hl1_0,
        Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
      by_cases his : inSpan = true
      · have hdot0 := hdot_zero_of_inSpan h hh_len his
        rw [hdot0, mul_zero]
        simp [his]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false his), mul_zero]
        by_cases hrel0 : ε * (∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))) = 0
        · simp only [hrel0, ↓reduceIte]
          have hwt_even : wt % 2 = 0 := by
            by_contra hwt_odd
            have hrel_full : ε * (∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ))) +
                ∑ j : Fin mOut, (0 : Fin mOut → ℤ) j * (vOut j : ℤ) = 0 := by simpa using hrel0
            exact his (hz_odd_forbid h ε 0 hh_len htern hε h0_mem hrel_full
              (Nat.odd_iff.mpr (by rw [hl1_0]; omega))).2
          have hwt_nz : wt ≠ 0 := by
            intro hw0; apply his
            dsimp only [inSpan]; rw [isZeroVecZ, List.all_eq_true]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx_d : idx < dKer := by rwa [hkerMul_len] at hidx
            have hget : (kerMulVecZ cert.ker h)[idx] = (kerMulVecZ cert.ker h).getD idx 0 := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [hget, hkerMul_get h hh_len ⟨idx, hidx_d⟩]
            have hwt_sum : wt = ∑ c : Fin a, (h.getD c.1 0).natAbs := by
              dsimp only [wt]
              have hof : h.map Int.natAbs = List.ofFn (fun c : Fin a => (h.getD c.1 0).natAbs) := by
                apply List.ext_getElem (by simp [hh_len])
                intro i hi1 hi2
                have hi_lt : i < h.length := by simpa using hi1
                simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hi_lt, Option.getD_some]
              rw [hof, List.sum_ofFn]
            rw [hwt_sum] at hw0
            have hall0 : ∀ c : Fin a, h.getD c.1 0 = 0 := fun c =>
              Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hw0) c (Finset.mem_univ _))
            simp_rw [hall0]; simp
          have h0_le0 := hEven hwt_even 0 (by simp [hwt_nz, his]) (Nat.zero_le _) rfl
          simp only [Nat.cast_zero, mul_zero, sub_zero] at h0_le0
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_posR) h0_le0
        · simp only [hrel0, ↓reduceIte, le_refl]
    linarith
  -- STEP 3: Sum over `freePairs` and `fgTern`, and conclude `0 ≤ N * mainObj < 0`!
  have hcExp_pos : ∀ (h : List ℤ), h.length = a → ∀ k : Fin N,
      let t := ((k : ℕ) : ℝ) / (N : ℝ)
      cExpZ2 (kerMulVecZ cert.ker h) (uOf t) =
        Complex.exp ((((1 : ℤ) * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I)) := fun h hh_len k => by
    dsimp only; unfold cExpZ2; rw [hfreq_h h hh_len]; congr 1; push_cast; ring
  have hcExp_neg : ∀ (h : List ℤ), h.length = a → ∀ k : Fin N,
      let t := ((k : ℕ) : ℝ) / (N : ℝ)
      cExpZ2 (vecNegZ (kerMulVecZ cert.ker h)) (uOf t) =
        Complex.exp ((((-1 : ℤ) * ∑ c : Fin a, h.getD c.1 0 * (sg c * (v (S c) : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * t * Complex.I)) := fun h hh_len k => by
    dsimp only; unfold cExpZ2; rw [freqDotZ2_neg (hkerMul_len h), hfreq_h h hh_len]; congr 1; push_cast; ring
  have hsplit_sum : ∀ (f1 f2 : Fin N → ℂ),
      (∑ k : Fin N, (f1 k + f2 k)).re = (∑ k : Fin N, f1 k).re + (∑ k : Fin N, f2 k).re := fun f1 f2 => by
    rw [Finset.sum_add_distrib, Complex.add_re]
  let emit (h : List ℤ) (c : ℚ) : List (List ℤ × ℚ) :=
    let kh := kerMulVecZ cert.ker h
    if h.all (· == 0) then [(kh, c)] else [(kh, c), (vecNegZ kh, c)]
  let mTerm (h : List ℤ) (fh gh a2h : ℚ) : ℚ :=
    if isZeroVecZ (kerMulVecZ cert.ker h) then
      (if h.all (· == 0) then (1 : ℚ) else 2) *
        (gh + ((mOut : ℚ) - cert.tVal) * fh + krawchouk2Q 0 mOut * a2h)
    else 0
  have hemit_flat : ∀ {α : Type} (x : α) (xs : List α) (f : α → List (List ℤ × ℚ)) (u : Fin dKer → ℝ),
      evalTrigQ2 ((x :: xs).flatMap f) u = evalTrigQ2 (f x) u + evalTrigQ2 (xs.flatMap f) u :=
    fun x xs f u => by rw [List.flatMap_cons, evalTrigQ2_append]
  have hfp_sum : ∀ fps : List (List ℤ × List ℤ × ℚ × ℚ × ℚ),
      checkFreePairsAllQ a cert.ker fps = true →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        evalTrigQ2 (fps.flatMap fun (he, _, _, gh, _) => emit he gh) (uOf t) * (P0 t : ℂ) +
        evalTrigQ2 (fps.flatMap fun (he, _, fh, _, _) => emit he fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        evalTrigQ2 (fps.flatMap fun (he, _, _, _, a2h) => emit he a2h) (uOf t) * (P2 t : ℂ)).re =
      (N : ℝ) * (((fps.map fun (he, _, fh, gh, a2h) => mTerm he fh gh a2h).sum : ℚ) : ℝ) := by
    intro fps; induction fps with
    | nil => intro _; simp [evalTrigQ2]
    | cons item rest ih =>
      intro hall
      rcases item with ⟨he, ho, fh, gh, a2h⟩
      unfold checkFreePairsAllQ at hall
      rw [List.all_cons, Bool.and_eq_true] at hall
      have hih := ih hall.2
      have h1 := hall.1
      unfold checkTernaryVecQ at h1
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h1
      rcases h1 with ⟨⟨⟨⟨⟨hle, hte_b⟩, ⟨hlo, hto_b⟩⟩, hpe⟩, hpo⟩, hkeq⟩
      have hte : ∀ x ∈ he, x = -1 ∨ x = 0 ∨ x = 1 := fun x hx => by
        rcases hte_b x hx with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)
      have hto : ∀ x ∈ ho, x = -1 ∨ x = 0 ∨ x = 1 := fun x hx => by
        rcases hto_b x hx with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)
      have hpos := hterm_free_grid he ho fh gh a2h 1 hle hte hpe hlo hto hpo hkeq (Or.inl rfl)
      have hneg := hterm_free_grid he ho fh gh a2h (-1) hle hte hpe hlo hto hpo hkeq (Or.inr rfl)
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
      by_cases hall0 : he.all (· == 0) = true
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            evalTrigQ2 (((he, ho, fh, gh, a2h) :: rest).flatMap fun (he, _, _, gh, _) => emit he gh) (uOf t) * (P0 t : ℂ) +
            evalTrigQ2 (((he, ho, fh, gh, a2h) :: rest).flatMap fun (he, _, fh, _, _) => emit he fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
            evalTrigQ2 (((he, ho, fh, gh, a2h) :: rest).flatMap fun (he, _, _, _, a2h) => emit he a2h) (uOf t) * (P2 t : ℂ) =
            ((((gh : ℝ) : ℂ) * cExpZ2 (kerMulVecZ cert.ker he) (uOf t)) * (P0 t : ℂ) +
             (((fh : ℝ) : ℂ) * cExpZ2 (kerMulVecZ cert.ker he) (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
             (((a2h : ℝ) : ℂ) * cExpZ2 (kerMulVecZ cert.ker he) (uOf t)) * (P2 t : ℂ)) +
            (evalTrigQ2 (rest.flatMap fun (he, _, _, gh, _) => emit he gh) (uOf t) * (P0 t : ℂ) +
             evalTrigQ2 (rest.flatMap fun (he, _, fh, _, _) => emit he fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
             evalTrigQ2 (rest.flatMap fun (he, _, _, _, a2h) => emit he a2h) (uOf t) * (P2 t : ℂ)) := fun k => by
          dsimp only
          rw [hemit_flat, hemit_flat, hemit_flat]
          dsimp only [emit]
          simp only [hall0, ↓reduceIte, evalTrigQ2, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          ring
        simp_rw [hrearr]; rw [hsplit_sum]; simp_rw [hcExp_pos he hle]
        rw [hpos, hih]; congr 1
        dsimp only [mTerm]; simp only [hall0, ↓reduceIte]
        by_cases his : isZeroVecZ (kerMulVecZ cert.ker he) = true <;>
          simp [his, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            let kh := kerMulVecZ cert.ker he
            evalTrigQ2 (((he, ho, fh, gh, a2h) :: rest).flatMap fun (he, _, _, gh, _) => emit he gh) (uOf t) * (P0 t : ℂ) +
            evalTrigQ2 (((he, ho, fh, gh, a2h) :: rest).flatMap fun (he, _, fh, _, _) => emit he fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
            evalTrigQ2 (((he, ho, fh, gh, a2h) :: rest).flatMap fun (he, _, _, _, a2h) => emit he a2h) (uOf t) * (P2 t : ℂ) =
            (((((gh : ℝ) : ℂ) * cExpZ2 kh (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ2 kh (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
              (((a2h : ℝ) : ℂ) * cExpZ2 kh (uOf t)) * (P2 t : ℂ)) +
             ((((gh : ℝ) : ℂ) * cExpZ2 (vecNegZ kh) (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ2 (vecNegZ kh) (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
              (((a2h : ℝ) : ℂ) * cExpZ2 (vecNegZ kh) (uOf t)) * (P2 t : ℂ))) +
            (evalTrigQ2 (rest.flatMap fun (he, _, _, gh, _) => emit he gh) (uOf t) * (P0 t : ℂ) +
             evalTrigQ2 (rest.flatMap fun (he, _, fh, _, _) => emit he fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
             evalTrigQ2 (rest.flatMap fun (he, _, _, _, a2h) => emit he a2h) (uOf t) * (P2 t : ℂ)) := fun k => by
          dsimp only
          rw [hemit_flat, hemit_flat, hemit_flat]
          dsimp only [emit]
          simp only [hall0, Bool.false_eq_true, ↓reduceIte, evalTrigQ2, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          ring
        simp_rw [hrearr]; rw [hsplit_sum, hsplit_sum]; simp_rw [hcExp_pos he hle, hcExp_neg he hle]
        rw [hpos, hneg, hih]; congr 1
        dsimp only [mTerm]; simp only [hall0, Bool.false_eq_true, ↓reduceIte]
        by_cases his : isZeroVecZ (kerMulVecZ cert.ker he) = true
        · simp only [his, ↓reduceIte, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
          ring
        · simp [his]
  have hfg_sum : ∀ fgs : List (List ℤ × ℚ × ℚ × ℚ),
      checkFGTernDeg2AllQ a mOut cert.ker cert.tVal fgs = true →
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        evalTrigQ2 (fgs.flatMap fun (h, _, gh, _) => emit h gh) (uOf t) * (P0 t : ℂ) +
        evalTrigQ2 (fgs.flatMap fun (h, fh, _, _) => emit h fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        evalTrigQ2 (fgs.flatMap fun (h, _, _, a2h) => emit h a2h) (uOf t) * (P2 t : ℂ)).re ≤
      (N : ℝ) * (((fgs.map fun (h, fh, gh, a2h) => mTerm h fh gh a2h).sum : ℚ) : ℝ) := by
    intro fgs; induction fgs with
    | nil => intro _; simp [evalTrigQ2]
    | cons item rest ih =>
      intro hall
      rcases item with ⟨h, fh, gh, a2h⟩
      unfold checkFGTernDeg2AllQ at hall
      dsimp only at hall
      rw [List.all_cons, Bool.and_eq_true] at hall
      have hih := ih hall.2
      have h1 := hall.1
      unfold checkTernaryVecQ at h1
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h1
      obtain ⟨⟨hh_len, htern_b⟩, hwo_ok⟩ := h1
      have htern : ∀ x ∈ h, x = -1 ∨ x = 0 ∨ x = 1 := fun x hx => by
        rcases htern_b x hx with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)
      set wt := (h.map Int.natAbs).sum
      set inSpan := isZeroVecZ (kerMulVecZ cert.ker h)
      have hEven : wt % 2 = 0 → ∀ wo : ℕ, (if wt = 0 ∨ inSpan = true then 2 else 0) ≤ wo → wo ≤ mOut → wo % 2 = 0 →
          (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) +
            (krawchouk2Q wo mOut : ℝ) * (a2h : ℝ) ≤ 0 := by
        intro hpar wo hge hle hwo_ev
        simp only [hpar, ↓reduceIte, List.all_eq_true, List.mem_range] at hwo_ok
        have hw := hwo_ok wo (by omega)
        rw [ite_eq_left ⟨decide_eq_true (by split_ifs at hge ⊢ <;> omega), hwo_ev⟩, decide_eq_true_eq] at hw
        have hq := Rat.cast_le (K := ℝ).mpr hw
        push_cast at hq; exact hq
      have hOdd : wt % 2 = 1 → ∀ wo : ℕ, 1 ≤ wo → wo ≤ mOut → wo % 2 = 1 →
          0 ≤ (gh : ℝ) + ((mOut : ℝ) - (cert.tVal : ℝ) - 2 * (wo : ℝ)) * (fh : ℝ) +
            (krawchouk2Q wo mOut : ℝ) * (a2h : ℝ) := by
        intro hpar wo hge hle hwo_od
        have hpar_ne : wt % 2 ≠ 0 := by omega
        simp only [hpar_ne, ↓reduceIte, List.all_eq_true, List.mem_range] at hwo_ok
        have hw := hwo_ok wo (by omega)
        rw [ite_eq_left ⟨decide_eq_true hge, hwo_od⟩, decide_eq_true_eq] at hw
        have hq := Rat.cast_le (K := ℝ).mpr hw
        push_cast at hq; exact hq
      have hpos := hterm_deg2_grid h fh gh a2h 1 hh_len htern (Or.inl rfl) hEven hOdd
      have hneg := hterm_deg2_grid h fh gh a2h (-1) hh_len htern (Or.inr rfl) hEven hOdd
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
      by_cases hall0 : h.all (· == 0) = true
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            evalTrigQ2 (((h, fh, gh, a2h) :: rest).flatMap fun (h, _, gh, _) => emit h gh) (uOf t) * (P0 t : ℂ) +
            evalTrigQ2 (((h, fh, gh, a2h) :: rest).flatMap fun (h, fh, _, _) => emit h fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
            evalTrigQ2 (((h, fh, gh, a2h) :: rest).flatMap fun (h, _, _, a2h) => emit h a2h) (uOf t) * (P2 t : ℂ) =
            ((((gh : ℝ) : ℂ) * cExpZ2 (kerMulVecZ cert.ker h) (uOf t)) * (P0 t : ℂ) +
             (((fh : ℝ) : ℂ) * cExpZ2 (kerMulVecZ cert.ker h) (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
             (((a2h : ℝ) : ℂ) * cExpZ2 (kerMulVecZ cert.ker h) (uOf t)) * (P2 t : ℂ)) +
            (evalTrigQ2 (rest.flatMap fun (h, _, gh, _) => emit h gh) (uOf t) * (P0 t : ℂ) +
             evalTrigQ2 (rest.flatMap fun (h, fh, _, _) => emit h fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
             evalTrigQ2 (rest.flatMap fun (h, _, _, a2h) => emit h a2h) (uOf t) * (P2 t : ℂ)) := fun k => by
          dsimp only
          rw [hemit_flat, hemit_flat, hemit_flat]
          dsimp only [emit]
          simp only [hall0, ↓reduceIte, evalTrigQ2, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          ring
        simp_rw [hrearr]; rw [hsplit_sum]; simp_rw [hcExp_pos h hh_len]
        dsimp only [mTerm]; simp only [hall0, ↓reduceIte]
        by_cases his : isZeroVecZ (kerMulVecZ cert.ker h) = true
        · simp only [his, ↓reduceIte, one_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast] at hpos ⊢
          linarith
        · simp only [his, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero] at hpos ⊢
          linarith
      · have hrearr : ∀ k : Fin N,
            let t := ((k : ℕ) : ℝ) / (N : ℝ)
            let kh := kerMulVecZ cert.ker h
            evalTrigQ2 (((h, fh, gh, a2h) :: rest).flatMap fun (h, _, gh, _) => emit h gh) (uOf t) * (P0 t : ℂ) +
            evalTrigQ2 (((h, fh, gh, a2h) :: rest).flatMap fun (h, fh, _, _) => emit h fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
            evalTrigQ2 (((h, fh, gh, a2h) :: rest).flatMap fun (h, _, _, a2h) => emit h a2h) (uOf t) * (P2 t : ℂ) =
            (((((gh : ℝ) : ℂ) * cExpZ2 kh (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ2 kh (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
              (((a2h : ℝ) : ℂ) * cExpZ2 kh (uOf t)) * (P2 t : ℂ)) +
             ((((gh : ℝ) : ℂ) * cExpZ2 (vecNegZ kh) (uOf t)) * (P0 t : ℂ) +
              (((fh : ℝ) : ℂ) * cExpZ2 (vecNegZ kh) (uOf t)) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
              (((a2h : ℝ) : ℂ) * cExpZ2 (vecNegZ kh) (uOf t)) * (P2 t : ℂ))) +
            (evalTrigQ2 (rest.flatMap fun (h, _, gh, _) => emit h gh) (uOf t) * (P0 t : ℂ) +
             evalTrigQ2 (rest.flatMap fun (h, fh, _, _) => emit h fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
             evalTrigQ2 (rest.flatMap fun (h, _, _, a2h) => emit h a2h) (uOf t) * (P2 t : ℂ)) := fun k => by
          dsimp only
          rw [hemit_flat, hemit_flat, hemit_flat]
          dsimp only [emit]
          simp only [hall0, Bool.false_eq_true, ↓reduceIte, evalTrigQ2, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          ring
        simp_rw [hrearr]; rw [hsplit_sum, hsplit_sum]; simp_rw [hcExp_pos h hh_len, hcExp_neg h hh_len]
        dsimp only [mTerm]; simp only [hall0, Bool.false_eq_true, ↓reduceIte]
        by_cases his : isZeroVecZ (kerMulVecZ cert.ker h) = true
        · simp only [his, ↓reduceIte, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat] at hpos hneg ⊢
          linarith
        · simp only [his, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero] at hpos hneg ⊢
          linarith
  have hphi_split :
      (∑ k : Fin N, Phi (((k : ℕ) : ℝ) / (N : ℝ))).re =
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        evalTrigQ2 (cert.freePairs.flatMap fun (he, _, _, gh, _) => emit he gh) (uOf t) * (P0 t : ℂ) +
        evalTrigQ2 (cert.freePairs.flatMap fun (he, _, fh, _, _) => emit he fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        evalTrigQ2 (cert.freePairs.flatMap fun (he, _, _, _, a2h) => emit he a2h) (uOf t) * (P2 t : ℂ)).re +
      (∑ k : Fin N,
        let t := ((k : ℕ) : ℝ) / (N : ℝ)
        evalTrigQ2 (cert.fgTern.flatMap fun (h, _, gh, _) => emit h gh) (uOf t) * (P0 t : ℂ) +
        evalTrigQ2 (cert.fgTern.flatMap fun (h, fh, _, _) => emit h fh) (uOf t) * ((P1 t - (cert.tVal : ℝ) * P0 t : ℝ) : ℂ) +
        evalTrigQ2 (cert.fgTern.flatMap fun (h, _, _, a2h) => emit h a2h) (uOf t) * (P2 t : ℂ)).re := by
    rw [← hsplit_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Phi, fProj, gProj, a2Proj, proj, deg2ProjectQ]
    simp only [evalTrigQ2_append, emit]; ring
  have h1 := hfp_sum cert.freePairs hfp_ok
  have h2 := hfg_sum cert.fgTern hfg_ok
  have hmainR : (deg2MainObjQ cert.ker mOut cert.tVal cert.freePairs cert.fgTern : ℝ) < 0 := by
    exact_mod_cast hmain_lt0
  have hmain_eq : (deg2MainObjQ cert.ker mOut cert.tVal cert.freePairs cert.fgTern : ℝ) =
      (((cert.freePairs.map fun (he, _, fh, gh, a2h) => mTerm he fh gh a2h).sum : ℚ) : ℝ) +
      (((cert.fgTern.map fun (h, fh, gh, a2h) => mTerm h fh gh a2h).sum : ℚ) : ℝ) := by
    unfold deg2MainObjQ; dsimp only [mTerm]
    exact Rat.cast_add _ _
  nlinarith

end Soundness

/-! ## §3. Pure-Kernel `krawchouk2Q` Checks & Tightened `(17, 5, 7)` Relation-Cell Caps -/

section Caps17

theorem krawchouk2Q_sample_checks :
    krawchouk2Q 0 10 = 45 ∧
    krawchouk2Q 1 10 = 27 ∧
    krawchouk2Q 2 10 = 13 ∧
    krawchouk2Q 5 10 = -5 ∧
    krawchouk2Q 10 10 = 45 := by
  decide +kernel

/-- Tightened sound `n = 17` (`k = 18`, 30 cells) relation-cell cap table:
replaces the pure-DFS cap `(5, 7) ≤ 963` in `GenumCaps.genumCaps17_clean` with the
exact `lr-genum` certified `mOut = 10` Ternary-Riesz SOS cap `(5, 7) ≤ 531`
(`152/157` total orbits and `64/65` orbits with `g ≥ 453` — including all 4 top orbits
`g ∈ {900, 936, 960, 963}` — refuted by exact rational certificates passing both
`RelationCapsCore.checkThmKMOutCert` and `checkThmKMOutDeg2Cert`, `MAXG_FINAL = 531`),
unlocking `-5.0600` nats on `k = 18` Track `G` (`509.7219 → 504.6619` under `WLin`,
`508.65 → ~503.59` under `WSqrt`). -/
def genumCaps17_deg2 : List GenumCaps.CellCapEntry :=
  GenumCaps.genumCaps17_clean.map fun e =>
    if e.r == 5 && e.a == 7 then { e with maxg := 531 } else e

theorem genumCaps17_deg2_checks :
    GenumCaps.cellMaxg? genumCaps17_deg2 5 7 = some 531 ∧
    GenumCaps.cellMaxg? genumCaps17_deg2 5 8 = some 960 ∧
    GenumCaps.cellMaxg? genumCaps17_deg2 6 7 = some 5364 ∧
    genumCaps17_deg2.length = 30 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Caps17

end LonelyRunner.RelationCapsDeg2
