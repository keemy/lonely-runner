module

public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4333
public import LonelyRunner.Sieve.SpecConeV5Shards.G5Refute

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` General `4×4` Gram Checker (`exactGram4_v5`) & Combined Dispatcher

Formalizes:
1. `evalSt4`: pure-kernel `4×4` state evaluator with `o5_unique_supp` `O_5`-coset `D_0` branching.
2. `tree4` & `solveAllSplits4`: `e4_sum_o5_ternary_imp_E6` + `normSq_six_sum_odd_ternary_imp_E6`
   binary splitting over `e6Vecs` from `enumBox4`.
3. `sb4` & `checkMat4`: `orth3_at_least_two_disjoint_pairs`, `orth3_pm1_overlap_nonternary`,
   and `orth3_overlap2_sum_ternary_imp_E` (`can_c3 = (w0 == 6 && w1 == 6)`).
4. `exactGram4_v5` & master refutation theorem `gram4_refuted : ... → ProfileRefuted`.
5. `extraCertV5` & `extraCertV5_refuted`: tag-dispatched pure-kernel leaf certifier combining
   `G5Anchor` (`g5Any`), `exactGram3_v5` (`cumKBound` and `specConeKBoundSkip 3`),
   `exactGram4_3333_v5`, and `exactGram4_v5`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsSpecCone LonelyRunner.RelationCapsSpecConeV2
open LonelyRunner.RelationCapsSpecConeV3

section ExactGram4

/-! ## §1. `Vec4` Algebraic Helpers -/

@[inline] def diag4 (d0 d1 d2 d3 : ℕ) (i : Fin 4) : ℕ :=
  match i with
  | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3

@[inline] def unitVec4 (i : Fin 4) (s : ℤ) : Vec4 :=
  match i with
  | ⟨0, _⟩ => (s, 0, 0, 0) | ⟨1, _⟩ => (0, s, 0, 0)
  | ⟨2, _⟩ => (0, 0, s, 0) | ⟨3, _⟩ => (0, 0, 0, s)

@[inline] def addVec4 (u v : Vec4) : Vec4 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

@[inline] def triVec4 (i j k : Fin 4) (si sj sk : ℤ) : Vec4 :=
  addVec4 (addVec4 (unitVec4 i si) (unitVec4 j sj)) (unitVec4 k sk)

lemma linComb4_unitVec4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) (i : Fin 4) (s : ℤ) :
    linComb4 h (unitVec4 i s) = s • h i := by
  ext t; fin_cases i <;> simp [linComb4, vec4ToFn, unitVec4, Fin.sum_univ_four]

lemma linComb4_addVec4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) (u v : Vec4) :
    linComb4 h (addVec4 u v) = linComb4 h u + linComb4 h v := by
  ext t; simp [linComb4, vec4ToFn, addVec4, Fin.sum_univ_four]; ring

lemma linComb4_triVec4 {a : ℕ} (h : Fin 4 → Fin a → ℤ) (i j k : Fin 4) (si sj sk : ℤ) :
    linComb4 h (triVec4 i j k si sj sk) = si • h i + sj • h j + sk • h k := by
  unfold triVec4
  rw [linComb4_addVec4, linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4, linComb4_unitVec4]

lemma unitVec4_add_ne_zero {i j : Fin 4} (hij : i ≠ j) {si sj : ℤ} (hsi : si ≠ 0) :
    addVec4 (unitVec4 i si) (unitVec4 j sj) ≠ (0, 0, 0, 0) := by
  intro h0
  fin_cases i <;> fin_cases j <;> simp [addVec4, unitVec4] at hij h0 <;> omega

lemma triVec4_ne_zero {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) {si sj sk : ℤ} (hsi : si ≠ 0) :
    triVec4 i j k si sj sk ≠ (0, 0, 0, 0) := by
  intro h0
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [triVec4, addVec4, unitVec4] at hij hik h0 <;> omega

/-! ## §2. Pure-Kernel `exactGram4_v5` Checker -/

/-- Pure-kernel `4×4` state evaluator with bounded `o5_unique_supp` `D_0` branching. -/
def evalSt4 (nOdd dNum dDen d0 d1 d2 d3 wEvalMax : ℕ)
    (g01 g02 g03 g12 g13 g23 : ℤ) (jwFn mBase : ℕ → ℕ)
    (e4Vecs : List Vec4) (d0_4 : ℕ) (oddVecs : List (ℕ × Vec4)) :
    ℕ → List Vec4 → ℕ → List Vec4 → Bool
  | fuel, fvecs, e4x, e6s =>
    let e6u := e6s.dedup
    let mA : ℕ → ℕ := fun w =>
      let jw := jwFn w
      if jw == 0 then 0
      else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w)
      else mBase w
    let ab := r6AbelSum nOdd dNum dDen mA
    let mk := abelMInt nOdd mA
    let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
    let (seN, seC) :=
      if !has333 then (0, 0)
      else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10)
      else (1, 4)
    let d0_6 := (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum
    let d0_tot := d0_4 + d0_6
    let m4_eff := max e4Vecs.length e4x
    if dedupExactMkOk ab mk nOdd dNum dDen m4_eff e6u.length d0_tot seN seC then true
    else
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        if e4Vecs.isEmpty then false
        else
          let d0_w5 := d0Unit nOdd dNum dDen 4 5
          ([7, 11, 13, 14] : List ℕ).any fun mskU =>
            let q5s := oddVecs.filterMap fun qv =>
              if parMask4 qv.2 == mskU && qv.1 == 5 && !(qv.2 ∈ fvecs) then some qv.2 else none
            match q5s with
            | [ux] =>
              if minMask4 oddVecs fvecs 4 mskU == 5 then
                let hits := (e4Vecs.filter fun ex =>
                  dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex ux != 0).length
                if hits > 0 &&
                    dedupExactMkOk ab mk nOdd dNum dDen m4_eff e6u.length (d0_tot + hits * d0_w5) seN seC then
                  evalSt4 nOdd dNum dDen d0 d1 d2 d3 wEvalMax g01 g02 g03 g12 g13 g23
                    jwFn mBase e4Vecs d0_4 oddVecs fuel' (ux :: fvecs) e4x e6s
                else false
              else false
            | _ => false

/-- Binary splitting tree over `e6_forbids` (`normSq_six_sum_odd_ternary_imp_E6`). -/
def tree4 (eval : List Vec4 → ℕ → List Vec4 → Bool) :
    List (Vec4 × List Vec4) → ℕ → List Vec4 → ℕ → List Vec4 → Bool
  | [], _, fv, e4x, e6s => eval fv e4x e6s
  | _, 0, fv, e4x, e6s => eval fv e4x e6s
  | (ev, fset) :: rest, dp + 1, fv, e4x, e6s =>
    if eval fv e4x e6s then true
    else if ev ∈ e6s || fset.all (fun c => c ∈ fv) then
      tree4 eval rest (dp + 1) fv e4x e6s
    else
      tree4 eval rest dp fv e4x (ev :: e6s) && tree4 eval rest dp (fset ++ fv) e4x e6s

/-- Combined `e4_sum_o5_ternary_imp_E6` + `tree4` solver. -/
def solveAllSplits4 (eval : List Vec4 → ℕ → List Vec4 → Bool)
    (e4O5Rules : List (Vec4 × ℤ × Vec4 × ℤ × Vec4))
    (e6Forbids : List (Vec4 × List Vec4))
    (fv : List Vec4) (e4x : ℕ) (e6s : List Vec4) (depthE6 : ℕ) (useE4O5 : Bool) : Bool :=
  if eval fv e4x e6s then true
  else
    let okRule :=
      if !useE4O5 then false
      else
        e4O5Rules.any fun (cv, w1, e1v, w2, e2v) =>
          if cv ∈ fv then false
          else if (w1 == 6 && e1v ∈ e6s) || (w2 == 6 && e2v ∈ e6s) then false
          else if w1 == 6 || w2 == 6 then
            tree4 eval e6Forbids depthE6 (cv :: fv) e4x e6s &&
            (if w1 == 6 then tree4 eval e6Forbids depthE6 fv e4x (e1v :: e6s)
             else if w1 == 4 then tree4 eval e6Forbids depthE6 fv (max e4x 1) e6s
             else false) &&
            (if w2 == 6 then tree4 eval e6Forbids depthE6 fv e4x (e2v :: e6s)
             else if w2 == 4 then tree4 eval e6Forbids depthE6 fv (max e4x 1) e6s
             else false)
          else false
    if okRule then true
    else tree4 eval e6Forbids depthE6 fv e4x e6s

/-- Sound `orth3_overlap2_sum_ternary_imp_E` rule branching on `4×4` matrices. -/
def sb4 (solve : List Vec4 → ℕ → List Vec4 → Bool) :
    List (Vec4 × Bool × Bool × List Vec4) → List Vec4 → ℕ → List Vec4 → Bool
  | [], fv, e4x, e6s => solve fv e4x e6s
  | (cv, he4, he6, ep) :: rest, fv, e4x, e6s =>
    if solve fv e4x e6s then true
    else
      sb4 solve rest (cv :: fv) e4x e6s &&
      (if he4 then sb4 solve rest fv (max e4x 1) e6s else true) &&
      (if he6 then sb4 solve rest fv e4x (ep ++ e6s) else true)

/-- Build `e4_o5_rules` from `(3, 3)` pairs with `|g_{ij}| = 1` and weight-5 `k_o`. -/
def buildE4O5Rules4 (d0 d1 d2 d3 : ℕ) (g01 g02 g03 g12 g13 g23 : ℤ)
    (oddVecs : List (ℕ × Vec4)) : List (Vec4 × ℤ × Vec4 × ℤ × Vec4) :=
  let dg := diag4 d0 d1 d2 d3
  let gE := gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
  ([(0, 1), (0, 2), (1, 2)] : List (Fin 4 × Fin 4)).flatMap fun (ip, jp) =>
    if dg ip == 3 && dg jp == 3 && (gE ip jp).natAbs == 1 then
      let sj := -(gE ip jp)
      ([0, 1, 2, 3] : List (Fin 4)).flatMap fun ko =>
        if ko == ip || ko == jp || dg ko != 5 then []
        else
          ([(1 : ℤ), -1]).filterMap fun sk =>
            let cv := canon4 (triVec4 ip jp ko 1 sj sk)
            if oddVecs.any (fun qv => qv.2 == cv) then
              let w1 : ℤ := 8 + 2 * sk * gE ip ko
              let w2 : ℤ := 8 + 2 * sj * sk * gE jp ko
              let e1v := canon4 (addVec4 (unitVec4 ip 1) (unitVec4 ko sk))
              let e2v := canon4 (addVec4 (unitVec4 jp sj) (unitVec4 ko sk))
              some (cv, w1, e1v, w2, e2v)
            else none
    else []

/-- Build `e6_forbids` from `e6Vecs` (`normSq_six_sum_odd_ternary_imp_E6`). -/
def buildE6Forbids4 (d0 d1 d2 d3 : ℕ) (e6Vecs : List Vec4)
    (oddVecs : List (ℕ × Vec4)) : List (Vec4 × List Vec4) :=
  let dg := diag4 d0 d1 d2 d3
  e6Vecs.filterMap fun ev =>
    let fset := (([0, 1, 2, 3] : List (Fin 4)).flatMap fun i =>
      ([(1 : ℤ), -1]).filterMap fun sgn =>
        let cv := canon4 (addVec4 ev (unitVec4 i sgn))
        if oddVecs.any (fun qv => qv.2 == cv && qv.1 > dg i + 2) then some cv else none).dedup
    if fset.isEmpty then none else some (ev, fset)

def checkMat4 (nOdd dNum dDen d0 d1 d2 d3 detMin wEvalMax : ℕ)
    (jwFn mBase : ℕ → ℕ) (g01 g02 g03 g12 g13 g23 : ℤ) : Bool :=
  let c33 := detSym3 d0 d1 d2 g01 g02 g12
  if c33 ≤ 0 || c33 * (d3 : ℤ) < (detMin : ℤ) then true
  else
    let c22 := detSym3 d0 d1 d3 g01 g03 g13
    if c22 ≤ 0 || c22 * (d2 : ℤ) < (detMin : ℤ) then true
    else
      let c11 := detSym3 d0 d2 d3 g02 g03 g23
      if c11 ≤ 0 || c11 * (d1 : ℤ) < (detMin : ℤ) then true
      else
        let c00 := detSym3 d1 d2 d3 g12 g13 g23
        if c00 ≤ 0 || c00 * (d0 : ℤ) < (detMin : ℤ) then true
        else
          let det := (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1
          if det < (detMin : ℤ) then true
          else
            let b0 := Nat.sqrt (wEvalMax * c00.toNat / det.toNat)
            let b1 := Nat.sqrt (wEvalMax * c11.toNat / det.toNat)
            let b2 := Nat.sqrt (wEvalMax * c22.toNat / det.toNat)
            let b3 := Nat.sqrt (wEvalMax * c33.toNat / det.toNat)
            match enumBox4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b0 b1 b2 b3 with
            | none => true
            | some (e4Vecs, e6Vecs, oddVecs) =>
              let d0_4 := (e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum
              let eval := evalSt4 nOdd dNum dDen d0 d1 d2 d3 wEvalMax g01 g02 g03 g12 g13 g23
                jwFn mBase e4Vecs d0_4 oddVecs 4
              let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
              let p01 : List Vec4 := [(1, 1, 0, 0), (1, -1, 0, 0)]
              let p02 : List Vec4 := [(1, 0, 1, 0), (1, 0, -1, 0)]
              let p12 : List Vec4 := [(0, 1, 1, 0), (0, 1, -1, 0)]
              if has333 && g01 == 0 && g02 == 0 && g12 == 0 &&
                  eval [] 0 (p01 ++ p02) && eval [] 0 (p01 ++ p12) && eval [] 0 (p02 ++ p12) then true
              else if eval [] 0 [] then true
              else
                let e4O5Rules := buildE4O5Rules4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 oddVecs
                let e6Forbids := buildE6Forbids4 d0 d1 d2 d3 e6Vecs oddVecs
                let solve := solveAllSplits4 eval e4O5Rules e6Forbids
                if solve [] 0 [] 4 true then true
                else
                  let dg := diag4 d0 d1 d2 d3
                  let gE := gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23
                  let zCnt := (if g01 == 0 then 1 else 0) + (if g02 == 0 then 1 else 0) + (if g12 == 0 then 1 else 0)
                  let pCnt := (if g01.natAbs == 1 then 1 else 0) + (if g02.natAbs == 1 then 1 else 0) + (if g12.natAbs == 1 then 1 else 0)
                  let pm1Killed :=
                    if has333 && zCnt == 2 && pCnt == 1 then
                      let f7 := oddVecs.filterMap fun qv =>
                        let v := qv.2
                        if parMask4 v == 7 && v.2.2.2 == 0 &&
                            v.1.natAbs == 1 && v.2.1.natAbs == 1 && v.2.2.1.natAbs == 1 then some v else none
                      let (e6A, e6B) :=
                        if g01 != 0 then (p02, p12)
                        else if g02 != 0 then (p01, p12)
                        else (p01, p02)
                      solve [] 0 e6A 3 true && solve [] 0 e6B 3 true && solve f7 0 [] 3 true
                    else false
                  if pm1Killed then true
                  else
                    ([(0, 1), (0, 2), (1, 2)] : List (Fin 4 × Fin 4)).any fun (ip, jp) =>
                      if !(dg ip == 3 && dg jp == 3 && gE ip jp == 0) then false
                      else
                        let e6A : List Vec4 := [canon4 (addVec4 (unitVec4 ip 1) (unitVec4 jp 1)),
                                                canon4 (addVec4 (unitVec4 ip 1) (unitVec4 jp (-1)))]
                        if !solve [] 0 e6A 3 true then false
                        else
                          let cands : List (Fin 4 × ℤ × ℤ) :=
                            ([0, 1, 2, 3] : List (Fin 4)).flatMap fun ko =>
                              if ko == ip || ko == jp || dg ko != 5 then []
                              else [(ko, 1, 1), (ko, 1, -1), (ko, -1, 1), (ko, -1, -1)]
                          let (fImp, bRules) := cands.foldl
                            (fun (acc : List Vec4 × List (Vec4 × Bool × Bool × List Vec4)) t =>
                              let (ko, s1, s2) := t
                              let cv := canon4 (triVec4 ip jp ko 1 s1 s2)
                              if !oddVecs.any (fun qv => qv.2 == cv) then acc
                              else
                                let w0 : ℤ := 8 + 2 * s2 * gE ip ko
                                let w1 : ℤ := 8 + 2 * s1 * s2 * gE jp ko
                                let c1 := (w0 == 4)
                                let c2 := (w1 == 4)
                                let c3 := (w0 == 6) && (w1 == 6)
                                if !(c1 || c2 || c3) then (cv :: acc.1, acc.2)
                                else
                                  let e0v := canon4 (addVec4 (unitVec4 ip 1) (unitVec4 ko s2))
                                  let e1v := canon4 (addVec4 (unitVec4 jp s1) (unitVec4 ko s2))
                                  (acc.1, (cv, c1 || c2, c3, [e0v, e1v]) :: acc.2))
                            ([], [])
                          sb4 (fun fv e4x e6s => solve fv e4x e6s 3 true) bRules fImp 0 []

/-- Pure-kernel general `4×4` Gram certifier (`exactGram4_v5`). -/
def exactGram4_v5 (a T dNum dDen : ℕ) (s : List ℕ) : Bool :=
  let p := s.foldl (· * ·) 1
  if 4 * T < p || s.length < 4 then false
  else
    let d0 := s.getD 0 0
    let d1 := s.getD 1 0
    let d2 := s.getD 2 0
    let d3 := s.getD 3 0
    if d2 > 7 || d3 > 7 || d0 < 3 || d0 > d1 || d1 > d2 || d2 > d3 ||
        d0 * d1 * d2 * d3 > 1225 then false
    else
      let nOdd := a - 1 + a % 2
      if nOdd < 7 || nOdd > 21 then false
      else
        let pTail := (s.drop 4).prod
        if pTail == 0 then false
        else
          let detMin := T / pTail + 1
          if detMin > d0 * d1 * d2 * d3 then true
          else
            let jwFn : ℕ → ℕ := fun w => (s.filter (· ≤ w)).length
            let wEvalMax :=
              if jwFn 9 == 4 && 9 ≤ nOdd then 9
              else if jwFn 7 == 4 && 7 ≤ nOdd then 7
              else if jwFn 5 == 4 && 5 ≤ nOdd then 5
              else if jwFn 3 == 4 then 3
              else 0
            if wEvalMax == 0 then false
            else
              let mBase := cumKBound a s
              let b01 := bndOf d0 d1; let b02 := bndOf d0 d2; let b03 := bndOf d0 d3
              let b12 := bndOf d1 d2; let b13 := bndOf d1 d3; let b23 := bndOf d2 d3
              allNatRange 0 (b01 + 1) fun g01 =>
                if (d0 : ℤ) * d1 - (g01 : ℤ) * g01 ≤ 0 then true
                else
                  allNatRange 0 (b02 + 1) fun g02 =>
                    let lo12 : ℤ := if g01 = 0 then 0 else -(b12 : ℤ)
                    let cnt12 : ℕ := if g01 = 0 then b12 + 1 else 2 * b12 + 1
                    allIntRange lo12 cnt12 fun g12 =>
                      let c33 := detSym3 d0 d1 d2 g01 g02 g12
                      if c33 ≤ 0 || c33 * (d3 : ℤ) < (detMin : ℤ) then true
                      else
                        let lo03 : ℕ := if d2 = d3 then g02 else 0
                        allNatRange lo03 (b03 + 1 - lo03) fun g03 =>
                          allIntRange (-(b13 : ℤ)) (2 * b13 + 1) fun g13 =>
                            let c22 := detSym3 d0 d1 d3 g01 g03 g13
                            if c22 ≤ 0 || c22 * (d2 : ℤ) < (detMin : ℤ) then true
                            else
                              allIntRange (-(b23 : ℤ)) (2 * b23 + 1) fun g23 =>
                                checkMat4 nOdd dNum dDen d0 d1 d2 d3 detMin wEvalMax jwFn mBase
                                  (g01 : ℤ) (g02 : ℤ) (g03 : ℤ) g12 g13 g23

/-! ## §3. Soundness Proofs for `exactGram4_v5` -/

/-- Valid state predicate for `evalSt4` / `tree4` / `solveAllSplits4` / `sb4`. -/
def StateValid4 {a : ℕ} (v : Fin a → ℕ) (h : Fin 4 → Fin a → ℤ) (Epos : Finset (Fin a → ℤ))
    (fv : List Vec4) (e4x : ℕ) (e6s : List Vec4) : Prop :=
  (∀ c ∈ fv, linComb4 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z))) ∧
  e4x ≤ (Epos.filter fun e => l1Weight e = 4).card ∧
  (∀ c ∈ e6s, isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 6)

set_option maxHeartbeats 1000000 in
lemma evalSt4_sound {a nOdd dNum dDen d0 d1 d2 d3 wEvalMax : ℕ}
    {g01 g02 g03 g12 g13 g23 : ℤ} {jwFn mBase : ℕ → ℕ}
    {e4Vecs : List Vec4} {oddVecs : List (ℕ × Vec4)}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ < (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    (hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 4 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 4, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y)
    (hO_supp : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), supp x ∈ K.image supp)
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
    (hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
    (hE_sum : ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e =
      ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e)
    (hdedup :
      let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
      let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
      let S_K := ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
      let M_K := ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤
      S_K + ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e))
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mBase w)
    (hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0)
    (hspan_jw : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 4 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec4, isLexPos4 c = true ∧ (x = linComb4 h c ∨ x = -linComb4 h c) ∧
          (l1Weight x, c) ∈ oddVecs ∧
          (jwFn w < 4 → c.2.2.2 = 0) ∧ (jwFn w < 3 → c.2.2.1 = 0) ∧ (jwFn w < 2 → c.2.1 = 0))
    (he4_nd : e4Vecs.Nodup)
    (he4_ok : ∀ c ∈ e4Vecs, isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 4)
    (hov_ok : ∀ qv ∈ oddVecs, isLexPos4 qv.2 = true ∧ intNormSq (linComb4 h qv.2) = qv.1)
    (fuel : ℕ) :
    ∀ {fvecs : List Vec4} {e4x : ℕ} {e6s : List Vec4},
      StateValid4 v h Epos fvecs e4x e6s →
      evalSt4 nOdd dNum dDen d0 d1 d2 d3 wEvalMax g01 g02 g03 g12 g13 g23 jwFn mBase
        e4Vecs (e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum
        oddVecs fuel fvecs e4x e6s = true → False := by
  classical
  have ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have hK_h : ∀ i : Fin 4, ∃ y ∈ K, supp y = supp (h i) := fun i => by
    obtain ⟨y, hyK, hys⟩ := Finset.mem_image.mp (hO_supp (h i) (hh_O i)); exact ⟨y, hyK, hys⟩
  have hsafe4 : ∀ i : Fin 4, safeIdx4 d0 d1 d2 d3 i = true →
      l1Weight (h i) ≤ 5 ∨ ∀ t : Fin 4, l1Weight (h t) = l1Weight (h i) → t = i := fun i hi => by
    have ⟨hd0, hd1, hd2, hd3⟩ := hd
    fin_cases i <;>
      simp only [safeIdx4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    · rcases hi with hle | ⟨⟨h1, h2⟩, h3⟩
      · left; exact hd0.symm ▸ hle
      · right; intro t ht'; fin_cases t
        · rfl
        · exfalso; change l1Weight (h 1) = l1Weight (h 0) at ht'; omega
        · exfalso; change l1Weight (h 2) = l1Weight (h 0) at ht'; omega
        · exfalso; change l1Weight (h 3) = l1Weight (h 0) at ht'; omega
    · rcases hi with hle | ⟨⟨h1, h2⟩, h3⟩
      · left; exact hd1.symm ▸ hle
      · right; intro t ht'; fin_cases t
        · exfalso; change l1Weight (h 0) = l1Weight (h 1) at ht'; omega
        · rfl
        · exfalso; change l1Weight (h 2) = l1Weight (h 1) at ht'; omega
        · exfalso; change l1Weight (h 3) = l1Weight (h 1) at ht'; omega
    · rcases hi with hle | ⟨⟨h1, h2⟩, h3⟩
      · left; exact hd2.symm ▸ hle
      · right; intro t ht'; fin_cases t
        · exfalso; change l1Weight (h 0) = l1Weight (h 2) at ht'; omega
        · exfalso; change l1Weight (h 1) = l1Weight (h 2) at ht'; omega
        · rfl
        · exfalso; change l1Weight (h 3) = l1Weight (h 2) at ht'; omega
    · rcases hi with hle | ⟨⟨h1, h2⟩, h3⟩
      · left; exact hd3.symm ▸ hle
      · right; intro t ht'; fin_cases t
        · exfalso; change l1Weight (h 0) = l1Weight (h 3) at ht'; omega
        · exfalso; change l1Weight (h 1) = l1Weight (h 3) at ht'; omega
        · exfalso; change l1Weight (h 2) = l1Weight (h 3) at ht'; omega
        · rfl
  have hsafe_d0 : ∀ (w_e : ℕ) (ev : Vec4),
      d0For4 nOdd dNum dDen w_e d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ev ≤
        ∑ S ∈ (Finset.univ.filter fun i : Fin 4 =>
            safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (linComb4 h ev)) (supp (h i))).image (fun i => supp (h i)),
          d0Unit nOdd dNum dDen w_e S.card := fun w_e ev => by
    have hd_dot := dotZ_basis_linComb4 hd ht hg
    rw [Finset.sum_image (fun p hp q _ heq =>
      safe_idx_supp_inj hv_pos hv_inj (fun m => (Finset.mem_filter.mp (hh_O m)).1) hh_li
        (hsafe4 p (Finset.mem_filter.mp hp).2.1) heq)]
    have hcard : ∀ i : Fin 4, (supp (h i)).card = l1Weight (h i) := fun i =>
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht i))
    simp only [hcard]
    rw [Finset.sum_filter, Fin.sum_univ_four]
    unfold d0For4
    have hterm : ∀ (i : Fin 4) (di : ℕ), l1Weight (h i) = di →
        (if safeIdx4 d0 d1 d2 d3 i && dotRow4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i ev != 0 then
          d0Unit nOdd dNum dDen w_e di else 0) ≤
        if safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (linComb4 h ev)) (supp (h i)) then
          d0Unit nOdd dNum dDen w_e (l1Weight (h i)) else 0 := fun i di hdi => by
      split_ifs with h1 h2
      · rw [hdi]
      · exfalso; apply h2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        refine ⟨h1.1, fun hdj => h1.2 ?_⟩
        rw [← hd_dot i ev]; unfold dotZ
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hte : linComb4 h ev t = 0
        · simp [hte]
        · have hti : h i t = 0 := by
            by_contra hne
            exact Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hte⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hti]
      · exact Nat.zero_le _
      · exact le_rfl
    have h0' := hterm 0 d0 hd.1; have h1' := hterm 1 d1 hd.2.1
    have h2' := hterm 2 d2 hd.2.2.1; have h3' := hterm 3 d3 hd.2.2.2
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0' h1') h2') h3'
  have hse_agg_of : ∀ (fvecs : List Vec4),
      let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
      let se : ℕ × ℕ :=
        if !has333 then (0, 0)
        else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10)
        else (1, 4)
      se.1 = 0 ∧ se.2 = 0 ∨
        ((se.1 : ℝ) * δ + (se.2 : ℝ)) / 8 ≤
          ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e := fun fvecs => by
    dsimp only
    by_cases h333 : ((d0 == 3) && (d1 == 3) && (d2 == 3)) = true
    · simp only [h333, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h333
      obtain ⟨⟨hd0, hd1⟩, hd2⟩ := h333
      have ha3 : 3 ≤ a := by
        have h3 : (supp (h 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (ht 0)), hd.1, hd0]
        exact h3 ▸ (Finset.card_le_univ _).trans (by simp)
      let h3 : Fin 3 → Fin a → ℤ := fun j => h ⟨j.1, by omega⟩
      have hh3_li : LinearIndependent ℚ (fun j : Fin 3 => vecQ (h3 j)) :=
        hh_li.comp (fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 4))
          (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
      have hh3_wt : ∀ j : Fin 3, l1Weight (h3 j) = 3 := fun j => by
        fin_cases j
        · exact hd.1.trans hd0
        · exact hd.2.1.trans hd1
        · exact hd.2.2.1.trans hd2
      have hT3 := riesz_T3_se_agg_lower ha3 hv_pos hv_inj
        (fun j => (Finset.mem_filter.mp (hh_O ⟨j.1, by omega⟩)).1) hh3_wt hh3_li (le_trans (by positivity) hδ_lo)
      by_cases hm7 : minMask4 oddVecs fvecs 3 7 ≤ 3
      · simp only [hm7, ↓reduceIte]; right
        obtain ⟨qv, hqv_m, hqv_le, hqv_pm, _, hqv3, _⟩ := exists_mem_of_minMask4_le (by omega) hm7
        have hqv3_0 : qv.2.2.2.2 = 0 := hqv3 (by omega)
        have ⟨hlp_q, hns_q⟩ := hov_ok qv hqv_m
        have hne_q : linComb4 h qv.2 ≠ 0 := fun h0 => by
          obtain ⟨i0, _, hi0⟩ := (isLexPos4_iff qv.2).mp hlp_q
          have hcomb : ∑ i : Fin 4, (vec4ToFn qv.2 i : ℚ) • vecQ (h i) = 0 := by
            funext t; have ht0 := congrFun h0 t
            simp only [linComb4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
            exact_mod_cast ht0
          have hz := Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i0); omega
        have horth_q : ∑ t : Fin a, linComb4 h qv.2 t * (v t : ℤ) = 0 :=
          linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec4ToFn qv.2)
        have hns_eq3 : intNormSq (linComb4 h qv.2) = 3 := by
          by_contra hne3; exact normSq_two_false hv_pos hv_inj horth_q hne_q (by omega)
        obtain ⟨hz_ter, hwt3_z⟩ := intNormSq_three_imp_ternary hns_eq3
        have hz_r : linComb4 h qv.2 ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hz_ter, horth_q⟩
        let c3 : Vec3 := (qv.2.1, qv.2.2.1, qv.2.2.2.1)
        have hlc3_eq : linComb3 h3 c3 = linComb4 h qv.2 := by
          ext t; simp [linComb3, linComb4, vec3ToFn, vec4ToFn, h3, c3, Fin.sum_univ_three, Fin.sum_univ_four, hqv3_0]
        have hpm3_7 : parMask3 c3 = 7 := by
          unfold parMask4 at hqv_pm; unfold parMask3; simp [c3, hqv3_0] at hqv_pm ⊢; exact hqv_pm
        have hnz0 : c3.1 ≠ 0 := fun h0 => by unfold parMask3 at hpm3_7; simp [h0] at hpm3_7; omega
        have hnz1 : c3.2.1 ≠ 0 := fun h0 => by unfold parMask3 at hpm3_7; simp [h0] at hpm3_7; omega
        have hnz2 : c3.2.2 ≠ 0 := fun h0 => by unfold parMask3 at hpm3_7; simp [h0] at hpm3_7; omega
        let cs : Finset Vec3 :=
          {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), c3, (-c3.1, -c3.2.1, -c3.2.2)}
        have hcs_card : cs.card = 8 := by
          simp only [cs]
          rcases hc3_eta : c3 with ⟨a0, a1, a2⟩
          rw [hc3_eta] at hnz0 hnz1 hnz2
          dsimp only at hnz0 hnz1 hnz2
          repeat rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; omega)]
          rfl
        let O3 := ((ternaryRels v).filter
          (fun z => vecQ z ∈ Submodule.span ℚ (Set.range (fun j : Fin 3 => vecQ (h3 j))))).filter
          (fun z => Odd (l1Weight z))
        have hlc_inj : Set.InjOn (linComb3 h3) ↑cs := fun u _ w _ heq => by
          have hcomb : ∑ j : Fin 3, ((vec3ToFn u j : ℚ) - (vec3ToFn w j : ℚ)) • vecQ (h3 j) = 0 := by
            funext t; have ht' := congrFun heq t
            simp only [linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply,
              sub_mul, Finset.sum_sub_distrib] at ht' ⊢
            exact sub_eq_zero.mpr (by exact_mod_cast ht')
          have hfn : ∀ j : Fin 3, vec3ToFn u j = vec3ToFn w j := fun j =>
            Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hh3_li _ hcomb j))
          have h0 := hfn 0; have h1 := hfn 1; have h2 := hfn 2
          rcases u with ⟨u0, u1, u2⟩; rcases w with ⟨w0, w1, w2⟩
          simp [vec3ToFn] at h0 h1 h2; exact Prod.ext h0 (Prod.ext h1 h2)
        have hmem_O3 : ∀ u : Vec3, linComb3 h3 u ∈ ternaryRels v → l1Weight (linComb3 h3 u) = 3 →
            linComb3 h3 u ∈ O3.filter (fun x => l1Weight x = 3) := fun u hur huw => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hur, ?_⟩, huw ▸ ⟨1, rfl⟩⟩, huw⟩
          have hveq : vecQ (linComb3 h3 u) = ∑ j : Fin 3, (vec3ToFn u j : ℚ) • vecQ (h3 j) := by
            funext t; simp only [vecQ, linComb3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
          rw [hveq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hneg_r : ∀ y : Fin a → ℤ, y ∈ ternaryRels v → -y ∈ ternaryRels v ∧ l1Weight (-y) = l1Weight y := fun y hy =>
          ⟨mem_ternaryRels.mpr ⟨fun i => by rcases (mem_ternaryRels.mp hy).1 i with a|a|a <;> simp [a], by
            have : ∑ i : Fin a, (-y) i * (v i : ℤ) = -(∑ i : Fin a, y i * (v i : ℤ)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
            rw [this, (mem_ternaryRels.mp hy).2, neg_zero]⟩, by unfold l1Weight; simp [Int.natAbs_neg]⟩
        have hcs_sub : cs.image (linComb3 h3) ⊆ O3.filter (fun x => l1Weight x = 3) := by
          intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          simp only [cs, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, h3, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O 0)).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hh3_wt 0)
          · have hnr := hneg_r (h3 0) (Finset.mem_filter.mp (hh_O 0)).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.2.trans (hh3_wt 0))
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, h3, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O 1)).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hh3_wt 1)
          · have hnr := hneg_r (h3 1) (Finset.mem_filter.mp (hh_O 1)).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.2.trans (hh3_wt 1))
          · exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, h3, Fin.sum_univ_three] using (Finset.mem_filter.mp (hh_O 2)).1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hh3_wt 2)
          · have hnr := hneg_r (h3 2) (Finset.mem_filter.mp (hh_O 2)).1
            exact hmem_O3 _ (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.1)
              (by simpa [linComb3, vec3ToFn, Fin.sum_univ_three] using hnr.2.trans (hh3_wt 2))
          · exact hmem_O3 _ (hlc3_eq ▸ hz_r) (hlc3_eq ▸ hwt3_z)
          · have hnr := hneg_r (linComb3 h3 c3) (hlc3_eq ▸ hz_r)
            exact hmem_O3 (-c3.1, -c3.2.1, -c3.2.2) (by rw [linComb3_neg]; exact hnr.1) (by rw [linComb3_neg, hnr.2, hlc3_eq, hwt3_z])
        have h8_card : 8 ≤ (O3.filter fun x => l1Weight x = 3).card := by
          calc 8 = cs.card := hcs_card.symm
            _ = (cs.image (linComb3 h3)).card := (Finset.card_image_of_injOn hlc_inj).symm
            _ ≤ (O3.filter fun x => l1Weight x = 3).card := Finset.card_le_card hcs_sub
        have hT := hT3.2 h8_card
        push_cast; exact hT
      · simp only [hm7, ↓reduceIte]; right; simpa [one_mul] using hT3.1
    · have h333f : ((d0 == 3) && (d1 == 3) && (d2 == 3)) = false := Bool.eq_false_iff.mpr h333
      simp [h333f]
  induction fuel with
  | zero =>
    intro fvecs e4x e6s hst hev
    unfold evalSt4 at hev; dsimp only at hev
    let e6u := e6s.dedup
    let mA : ℕ → ℕ := fun w =>
      let jw := jwFn w
      if jw == 0 then 0
      else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w)
      else mBase w
    let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
    let se : ℕ × ℕ :=
      if !has333 then (0, 0)
      else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10)
      else (1, 4)
    have hchk : dedupExactMkOk (r6AbelSum nOdd dNum dDen mA) (abelMInt nOdd mA) nOdd dNum dDen
        (max e4Vecs.length e4x) e6u.length
        ((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
         (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum)
        se.1 se.2 = true := by
      by_contra hnf
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnf)] at hev
      cases hev
    -- Base `dedup_exact_mk_sound` step!
    have hcap_mA : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mA w := by
      intro w hw1 hw2 hw3; dsimp only [mA]
      by_cases hj0 : jwFn w = 0
      · simp [hj0, hjw_zero w hj0]
      have hj0f : (jwFn w == 0) = false := beq_false_of_ne hj0
      simp only [hj0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hjw_ev : jwFn w ≤ 4 ∧ w ≤ wEvalMax
      · have htrue : (decide (jwFn w ≤ 4) && decide (w ≤ wEvalMax)) = true := by simp [hjw_ev.1, hjw_ev.2]
        simp only [htrue, ↓reduceIte]
        refine le_min (hcap_base w hw1 hw2 hw3) ?_
        exact card_K_le_two_mul_countMasks4 hh_O hh_li hK_sub hK_uniq hst.1 (by omega) hjw_ev.1 hjw_ev.2
          (fun x hxK hxw => hspan_jw w (by omega) hjw_ev.1 hjw_ev.2 x hxK hxw)
      · have hfalse : (decide (jwFn w ≤ 4) && decide (w ≤ wEvalMax)) = false := by
          by_cases h1 : jwFn w ≤ 4
          · simp [h1] at hjw_ev ⊢; omega
          · simp [h1]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact hcap_base w hw1 hw2 hw3
    have hE4 := eVecs_to_Epos_bound (k := 4) (nOdd := nOdd) (w_e := 4) hdDen (by omega) ⟨2, rfl⟩ hδ_lo hh_li hEpos_anti hEpos_cover
      (L := e4Vecs.map vec4ToFn) (he4_nd.map vec4ToFn_inj)
      (fun cf hcf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        have ⟨h1, h2, h3⟩ := he4_ok c hc
        exact ⟨(isLexPos4_iff c).mp h1, h2, h3⟩)
      (fun cf => (Finset.univ.filter fun i : Fin 4 =>
        safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (h i))).image (fun i => supp (h i)))
      (fun cf _ S hS => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨y, hyK, hys⟩ := hK_h i
        exact ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, (Finset.mem_filter.mp hi).2.2⟩)
      (fun cf => d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3))
      (fun cf hcf => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcf
        exact hsafe_d0 4 c)
    have hE6 := eVecs_to_Epos_bound (k := 4) (nOdd := nOdd) (w_e := 6) hdDen (by omega) ⟨3, rfl⟩ hδ_lo hh_li hEpos_anti hEpos_cover
      (L := e6u.map vec4ToFn) ((List.nodup_dedup e6s).map vec4ToFn_inj)
      (fun cf hcf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
        have ⟨h1, h2, h3⟩ := hst.2.2 c (List.mem_dedup.mp hc)
        exact ⟨(isLexPos4_iff c).mp h1, h2, h3⟩)
      (fun cf => (Finset.univ.filter fun i : Fin 4 =>
        safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (h i))).image (fun i => supp (h i)))
      (fun cf _ S hS => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨y, hyK, hys⟩ := hK_h i
        exact ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, (Finset.mem_filter.mp hi).2.2⟩)
      (fun cf => d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3))
      (fun cf hcf => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcf
        exact hsafe_d0 6 c)
    have hE4_sum : ((e4Vecs.map vec4ToFn).map fun cf =>
        d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3)).sum =
        (e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum := by
      rw [List.map_map]; rfl
    have hE6_sum : ((e6u.map vec4ToFn).map fun cf =>
        d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3)).sum =
        (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum := by
      rw [List.map_map]; rfl
    rw [List.length_map, hE4_sum] at hE4
    rw [List.length_map, hE6_sum] at hE6
    let E0_4 := Epos.filter fun e => l1Weight e = 4
    let E0_6 := Epos.filter fun e => l1Weight e = 6
    have hdisj46 : Disjoint E0_4 E0_6 := Finset.disjoint_left.mpr fun e h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd0_comb :
        let D0 : (Fin a → ℤ) → ℝ := fun e =>
          ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
            2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
        (((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
          (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum : ℕ) : ℝ) /
            ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
          ∑ e ∈ E0_4 ∪ E0_6, D0 e / (2 : ℝ) ^ l1Weight e := by
      intro D0; rw [Nat.cast_add, add_div, Finset.sum_union hdisj46]
      have hs4 : ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ 4 :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      have hs6 : ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ 6 :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [hs4, hs6]; linarith [hE4.2, hE6.2]
    have hsound := dedup_exact_mk_sound (seAggNum := se.1) (seAggConst := se.2) hnOdd_odd hnOdd_ge3 hdDen hδ_lo hδ_hi
      hv_pos hv_inj hO_le hK_sub hEpos_ge4 hE_sum hdedup hcap_mA
      (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) (max_le hE4.1 hst.2.1)
      (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) hE6.1
      hd0_comb (hse_agg_of fvecs) hchk
    linarith
  | succ fuel' ih =>
    intro fvecs e4x e6s hst hev
    unfold evalSt4 at hev; dsimp only at hev
    by_cases hbase : dedupExactMkOk
        (r6AbelSum nOdd dNum dDen (fun w => let jw := jwFn w; if jw == 0 then 0
          else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w) else mBase w))
        (abelMInt nOdd (fun w => let jw := jwFn w; if jw == 0 then 0
          else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w) else mBase w))
        nOdd dNum dDen (max e4Vecs.length e4x) e6s.dedup.length
        ((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
         (e6s.dedup.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum)
        (if !((d0 == 3) && (d1 == 3) && (d2 == 3)) then (0, 0)
         else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10) else (1, 4)).1
        (if !((d0 == 3) && (d1 == 3) && (d2 == 3)) then (0, 0)
         else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10) else (1, 4)).2 = true
    · exact ih hst (by unfold evalSt4; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hbase h])
    simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hev
    by_cases hemp : e4Vecs.isEmpty = true
    · simp [hemp] at hev
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hev
    obtain ⟨mskU, hmsk_m, hmsk_ok⟩ := List.any_eq_true.mp hev
    set q5s := oddVecs.filterMap fun qv =>
      if parMask4 qv.2 == mskU && qv.1 == 5 && !(qv.2 ∈ fvecs) then some qv.2 else none
    cases hq5 : q5s with
    | nil => rw [hq5] at hmsk_ok; cases hmsk_ok
    | cons ux rest =>
      cases rest with
      | cons _ _ => rw [hq5] at hmsk_ok; cases hmsk_ok
      | nil =>
        rw [hq5] at hmsk_ok
        dsimp only at hmsk_ok
        by_cases hmin5 : (minMask4 oddVecs fvecs 4 mskU == 5) = true
        swap; · rw [ite_eq_right_of_eq_false _ _ (eq_false hmin5)] at hmsk_ok; cases hmsk_ok
        rw [ite_eq_left_iff.mpr fun h => absurd hmin5 h] at hmsk_ok
        by_cases hhit_chk : (decide ((e4Vecs.filter fun ex =>
            dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex ux != 0).length > 0) &&
            dedupExactMkOk
              (r6AbelSum nOdd dNum dDen (fun w => let jw := jwFn w; if jw == 0 then 0
                else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w) else mBase w))
              (abelMInt nOdd (fun w => let jw := jwFn w; if jw == 0 then 0
                else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w) else mBase w))
              nOdd dNum dDen (max e4Vecs.length e4x) e6s.dedup.length
              ((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
               (e6s.dedup.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
               (e4Vecs.filter fun ex => dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex ux != 0).length *
                 d0Unit nOdd dNum dDen 4 5)
              (if !((d0 == 3) && (d1 == 3) && (d2 == 3)) then (0, 0)
               else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10) else (1, 4)).1
              (if !((d0 == 3) && (d1 == 3) && (d2 == 3)) then (0, 0)
               else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10) else (1, 4)).2) = true
        swap; · rw [ite_eq_right_of_eq_false _ _ (eq_false hhit_chk)] at hmsk_ok; cases hmsk_ok
        rw [ite_eq_left_iff.mpr fun h => absurd hhit_chk h] at hmsk_ok
        have hchk_w5 := ((Bool.and_eq_true _ _).mp hhit_chk).2
        by_cases huxO : linComb4 h ux ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))
        · -- `ux ∈ O_5`! By `o5_unique_supp`, `supp (linComb4 h ux)` is a distinct `K`-support of card 5!
          have hux_mem : ux ∈ q5s := by rw [hq5]; exact List.mem_cons_self ..
          obtain ⟨qv, hqv_m, hsome⟩ := List.mem_filterMap.mp hux_mem
          split_ifs at hsome with hcond
          injection hsome with hqv_eq; subst hqv_eq
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have ⟨hpm_ux, hq5_ux⟩ := hcond.1
          have hwt5_ux : l1Weight (linComb4 h qv.2) = 5 := by
            rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp huxO).1).1,
                (hov_ok qv hqv_m).2, hq5_ux]
          have hsupp_in_K : supp (linComb4 h qv.2) ∈ K.image supp := hO_supp _ huxO
          have hsupp_ne_h : ∀ i : Fin 4, supp (linComb4 h qv.2) ≠ supp (h i) := fun i hsp => by
            have hpm_3 : (qv.2.1.natAbs % 2) + (qv.2.2.1.natAbs % 2) + (qv.2.2.2.1.natAbs % 2) + (qv.2.2.2.2.natAbs % 2) = 3 := by
              unfold parMask4 at hpm_ux
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmsk_m
              rcases hmsk_m with rfl | rfl | rfl | rfl <;> omega
            rcases o5_unique_supp hv_pos hv_inj (Finset.mem_filter.mp huxO).1
                (Finset.mem_filter.mp (hh_O i)).1 hsp (by omega) with heq | heq
            · have hcomb : ∑ k : Fin 4, ((vec4ToFn qv.2 k : ℚ) - if k = i then 1 else 0) • vecQ (h k) = 0 := by
                funext t; have ht' := congrFun heq t
                simp only [linComb4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply,
                  sub_mul, Finset.sum_sub_distrib] at ht' ⊢
                have hsum_i : ∑ k : Fin 4, (if k = i then (1 : ℚ) else 0) * (h k t : ℚ) = (h i t : ℚ) := by
                  rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
                  simp
                rw [hsum_i]
                exact sub_eq_zero.mpr (by exact_mod_cast ht'.symm)
              have hall0 : ∀ k : Fin 4, k ≠ i → vec4ToFn qv.2 k = 0 := fun k hk => by
                have hz := Fintype.linearIndependent_iff.mp hh_li _ hcomb k
                simp only [hk, ↓reduceIte, sub_zero] at hz; exact Int.cast_eq_zero.mp hz
              fin_cases i
              · have h1 := hall0 1 (by decide); have h2 := hall0 2 (by decide); have h3 := hall0 3 (by decide)
                simp [vec4ToFn] at h1 h2 h3; simp [h1, h2, h3] at hpm_3; omega
              · have h0 := hall0 0 (by decide); have h2 := hall0 2 (by decide); have h3 := hall0 3 (by decide)
                simp [vec4ToFn] at h0 h2 h3; simp [h0, h2, h3] at hpm_3; omega
              · have h0 := hall0 0 (by decide); have h1 := hall0 1 (by decide); have h3 := hall0 3 (by decide)
                simp [vec4ToFn] at h0 h1 h3; simp [h0, h1, h3] at hpm_3; omega
              · have h0 := hall0 0 (by decide); have h1 := hall0 1 (by decide); have h2 := hall0 2 (by decide)
                simp [vec4ToFn] at h0 h1 h2; simp [h0, h1, h2] at hpm_3; omega
            · have hcomb : ∑ k : Fin 4, ((vec4ToFn qv.2 k : ℚ) + if k = i then 1 else 0) • vecQ (h k) = 0 := by
                funext t; have ht' := congrFun heq t
                simp only [linComb4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply,
                  Pi.neg_apply, add_mul, Finset.sum_add_distrib] at ht' ⊢
                have hsum_i : ∑ k : Fin 4, (if k = i then (1 : ℚ) else 0) * (h k t : ℚ) = (h i t : ℚ) := by
                  rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
                  simp
                rw [hsum_i]
                have hadd : (∑ k : Fin 4, vec4ToFn qv.2 k * h k t) + h i t = 0 := by omega
                exact_mod_cast hadd
              have hall0 : ∀ k : Fin 4, k ≠ i → vec4ToFn qv.2 k = 0 := fun k hk => by
                have hz := Fintype.linearIndependent_iff.mp hh_li _ hcomb k
                simp only [hk, ↓reduceIte, add_zero] at hz; exact Int.cast_eq_zero.mp hz
              fin_cases i
              · have h1 := hall0 1 (by decide); have h2 := hall0 2 (by decide); have h3 := hall0 3 (by decide)
                simp [vec4ToFn] at h1 h2 h3; simp [h1, h2, h3] at hpm_3; omega
              · have h0 := hall0 0 (by decide); have h2 := hall0 2 (by decide); have h3 := hall0 3 (by decide)
                simp [vec4ToFn] at h0 h2 h3; simp [h0, h2, h3] at hpm_3; omega
              · have h0 := hall0 0 (by decide); have h1 := hall0 1 (by decide); have h3 := hall0 3 (by decide)
                simp [vec4ToFn] at h0 h1 h3; simp [h0, h1, h3] at hpm_3; omega
              · have h0 := hall0 0 (by decide); have h1 := hall0 1 (by decide); have h2 := hall0 2 (by decide)
                simp [vec4ToFn] at h0 h1 h2; simp [h0, h1, h2] at hpm_3; omega
          -- Now apply `dedup_exact_mk_sound` with the EXTRA `supp (linComb4 h qv.2)` hit on `e4Vecs`!
          have hcard_ux : (supp (linComb4 h qv.2)).card = 5 := by
            rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp huxO).1).1), hwt5_ux]
          let e6u := e6s.dedup
          let mA : ℕ → ℕ := fun w =>
            let jw := jwFn w
            if jw == 0 then 0
            else if jw ≤ 4 && w ≤ wEvalMax then min (mBase w) (2 * countMasks4 oddVecs fvecs jw w)
            else mBase w
          have hcap_mA : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mA w := by
            intro w hw1 hw2 hw3; dsimp only [mA]
            by_cases hj0 : jwFn w = 0
            · simp [hj0, hjw_zero w hj0]
            have hj0f : (jwFn w == 0) = false := beq_false_of_ne hj0
            simp only [hj0f, Bool.false_eq_true, ↓reduceIte]
            by_cases hjw_ev : jwFn w ≤ 4 ∧ w ≤ wEvalMax
            · have htrue : (decide (jwFn w ≤ 4) && decide (w ≤ wEvalMax)) = true := by simp [hjw_ev.1, hjw_ev.2]
              simp only [htrue, ↓reduceIte]
              refine le_min (hcap_base w hw1 hw2 hw3) ?_
              exact card_K_le_two_mul_countMasks4 hh_O hh_li hK_sub hK_uniq hst.1 (by omega) hjw_ev.1 hjw_ev.2
                (fun x hxK hxw => hspan_jw w (by omega) hjw_ev.1 hjw_ev.2 x hxK hxw)
            · have hfalse : (decide (jwFn w ≤ 4) && decide (w ≤ wEvalMax)) = false := by
                by_cases h1 : jwFn w ≤ 4
                · simp [h1] at hjw_ev ⊢; omega
                · simp [h1]
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
              exact hcap_base w hw1 hw2 hw3
          let hit4Extra : (Fin 4 → ℤ) → Finset (Finset (Fin a)) := fun cf =>
            ((Finset.univ.filter fun i : Fin 4 =>
              safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (h i))).image
                (fun i => supp (h i))) ∪
            (if ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (linComb4 h qv.2)) then
              {supp (linComb4 h qv.2)} else ∅)
          let d0_4_extra : (Fin 4 → ℤ) → ℕ := fun cf =>
            let ex : Vec4 := (cf 0, cf 1, cf 2, cf 3)
            d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex +
            if dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0 then d0Unit nOdd dNum dDen 4 5 else 0
          have hE4_ext := eVecs_to_Epos_bound (k := 4) (nOdd := nOdd) (w_e := 4) hdDen (by omega) ⟨2, rfl⟩
            hδ_lo hh_li hEpos_anti hEpos_cover
            (L := e4Vecs.map vec4ToFn) (he4_nd.map vec4ToFn_inj)
            (fun cf hcf => by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
              have ⟨h1, h2, h3⟩ := he4_ok c hc
              exact ⟨(isLexPos4_iff c).mp h1, h2, h3⟩)
            hit4Extra
            (fun cf _ S hS => by
              rcases Finset.mem_union.mp hS with hB | hU
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
                obtain ⟨y, hyK, hys⟩ := hK_h i
                exact ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, (Finset.mem_filter.mp hi).2.2⟩
              · by_cases hdj : Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (linComb4 h qv.2))
                · simp only [hdj, not_true_eq_false, ↓reduceIte, Finset.notMem_empty] at hU
                · simp only [hdj, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at hU
                  rw [hU]; exact ⟨hsupp_in_K, hdj⟩)
            d0_4_extra
            (fun cf hcf => by
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcf
              dsimp only [d0_4_extra, hit4Extra]
              have hlc_eq : (∑ k : Fin 4, vec4ToFn c k • h k) = linComb4 h c := rfl
              rw [hlc_eq]
              have hdisj_u : Disjoint
                  ((Finset.univ.filter fun i : Fin 4 =>
                    safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (linComb4 h c)) (supp (h i))).image (fun i => supp (h i)))
                  (if ¬ Disjoint (supp (linComb4 h c)) (supp (linComb4 h qv.2)) then {supp (linComb4 h qv.2)} else ∅) := by
                by_cases hdj : Disjoint (supp (linComb4 h c)) (supp (linComb4 h qv.2))
                · simp only [hdj, not_true_eq_false, ↓reduceIte, Finset.disjoint_empty_right]
                · simp only [hdj, not_false_eq_true, ↓reduceIte, Finset.disjoint_singleton_right]
                  intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
                  exact hsupp_ne_h i hi.symm
              rw [Finset.sum_union hdisj_u]
              have h1 := hsafe_d0 4 c
              have h2 : (if dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c qv.2 != 0 then d0Unit nOdd dNum dDen 4 5 else 0) ≤
                  ∑ S ∈ (if ¬ Disjoint (supp (linComb4 h c)) (supp (linComb4 h qv.2)) then {supp (linComb4 h qv.2)} else ∅),
                    d0Unit nOdd dNum dDen 4 S.card := by
                by_cases hnz : dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c qv.2 ≠ 0
                · have hnd : ¬ Disjoint (supp (linComb4 h c)) (supp (linComb4 h qv.2)) := by
                    have hdq := dotZ_linComb4_linComb4 hd ht hg c qv.2
                    intro hdj; apply hnz; rw [← hdq]; unfold dotZ
                    refine Finset.sum_eq_zero fun t _ => ?_
                    by_cases ht1 : linComb4 h c t = 0
                    · simp [ht1]
                    · have ht2 : linComb4 h qv.2 t = 0 := by
                        by_contra hne
                        exact Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩)
                          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                      simp [ht2]
                  have hnzb : (dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c qv.2 != 0) = true := bne_iff_ne.mpr hnz
                  rw [ite_eq_left_iff.mpr (fun h => absurd hnzb h),
                      ite_eq_left_iff.mpr (fun h => absurd hnd h),
                      Finset.sum_singleton, hcard_ux]
                · push Not at hnz
                  have hnzb : (dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 c qv.2 != 0) = false := by simp [hnz]
                  simp only [hnzb, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
              exact Nat.add_le_add h1 h2)
          have hE4_ext_sum : ((e4Vecs.map vec4ToFn).map d0_4_extra).sum =
              (e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
              (e4Vecs.filter fun ex => dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0).length *
                d0Unit nOdd dNum dDen 4 5 := by
            rw [List.map_map]
            have hgen : ∀ l : List Vec4,
                (l.map fun ex =>
                  d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex +
                  if dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0 then d0Unit nOdd dNum dDen 4 5 else 0).sum =
                (l.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
                (l.filter fun ex => dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0).length *
                  d0Unit nOdd dNum dDen 4 5 := fun l => by
              induction l with
              | nil => simp
              | cons ex tl ih' =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                split_ifs with hnz
                · simp only [List.length_cons, ih']; ring
                · omega
            exact hgen e4Vecs
          rw [List.length_map, hE4_ext_sum] at hE4_ext
          have hE6 := eVecs_to_Epos_bound (k := 4) (nOdd := nOdd) (w_e := 6) hdDen (by omega) ⟨3, rfl⟩
            hδ_lo hh_li hEpos_anti hEpos_cover
            (L := e6u.map vec4ToFn) ((List.nodup_dedup e6s).map vec4ToFn_inj)
            (fun cf hcf => by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcf
              have ⟨h1, h2, h3⟩ := hst.2.2 c (List.mem_dedup.mp hc)
              exact ⟨(isLexPos4_iff c).mp h1, h2, h3⟩)
            (fun cf => (Finset.univ.filter fun i : Fin 4 =>
              safeIdx4 d0 d1 d2 d3 i = true ∧ ¬ Disjoint (supp (∑ k : Fin 4, cf k • h k)) (supp (h i))).image (fun i => supp (h i)))
            (fun cf _ S hS => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
              obtain ⟨y, hyK, hys⟩ := hK_h i
              exact ⟨Finset.mem_image.mpr ⟨y, hyK, hys⟩, (Finset.mem_filter.mp hi).2.2⟩)
            (fun cf => d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3))
            (fun cf hcf => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcf; exact hsafe_d0 6 c)
          have hE6_sum : ((e6u.map vec4ToFn).map fun cf =>
              d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 (cf 0, cf 1, cf 2, cf 3)).sum =
              (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum := by
            rw [List.map_map]; rfl
          rw [List.length_map, hE6_sum] at hE6
          let E0_4 := Epos.filter fun e => l1Weight e = 4
          let E0_6 := Epos.filter fun e => l1Weight e = 6
          have hdisj46 : Disjoint E0_4 E0_6 := Finset.disjoint_left.mpr fun e h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hd0_comb :
              let D0 : (Fin a → ℤ) → ℝ := fun e =>
                ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
                  2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
              (((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
                (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
                (e4Vecs.filter fun ex => dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0).length *
                  d0Unit nOdd dNum dDen 4 5 : ℕ) : ℝ) / ((dDen : ℝ) * (2 : ℝ) ^ nOdd) ≤
                ∑ e ∈ E0_4 ∪ E0_6, D0 e / (2 : ℝ) ^ l1Weight e := by
            intro D0
            have hadd_re : (((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
                (e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
                (e4Vecs.filter fun ex => dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0).length *
                  d0Unit nOdd dNum dDen 4 5 : ℕ) : ℝ) =
                (((e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum +
                  (e4Vecs.filter fun ex => dotQuad4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ex qv.2 != 0).length *
                    d0Unit nOdd dNum dDen 4 5 : ℕ) : ℝ) +
                ((e6u.map (d0For4 nOdd dNum dDen 6 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum : ℝ) := by
              push_cast; ring
            rw [hadd_re, add_div, Finset.sum_union hdisj46]
            have hs4 : ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_4, D0 e / (2 : ℝ) ^ 4 :=
              Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
            have hs6 : ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ l1Weight e = ∑ e ∈ E0_6, D0 e / (2 : ℝ) ^ 6 :=
              Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
            rw [hs4, hs6]; linarith [hE4_ext.2, hE6.2]
          let has333 := (d0 == 3) && (d1 == 3) && (d2 == 3)
          let se : ℕ × ℕ :=
            if !has333 then (0, 0)
            else if minMask4 oddVecs fvecs 3 7 ≤ 3 then (3, 10)
            else (1, 4)
          have hsound := dedup_exact_mk_sound (seAggNum := se.1) (seAggConst := se.2) hnOdd_odd hnOdd_ge3 hdDen hδ_lo hδ_hi
            hv_pos hv_inj hO_le hK_sub hEpos_ge4 hE_sum hdedup hcap_mA
            (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) (max_le hE4_ext.1 hst.2.1)
            (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2) hE6.1
            hd0_comb (hse_agg_of fvecs) hchk_w5
          linarith
        · exact ih ⟨fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ huxO) (hst.1 c), hst.2⟩ hmsk_ok

/-- Soundness of `tree4` for any rule list satisfying the `normSq_six_sum_odd_ternary_imp_E6` invariant. -/
lemma tree4_sound {a : ℕ} {v : Fin a → ℕ} {h : Fin 4 → Fin a → ℤ} {Epos : Finset (Fin a → ℤ)}
    {eval : List Vec4 → ℕ → List Vec4 → Bool}
    (heval : ∀ fv e4x e6s, StateValid4 v h Epos fv e4x e6s → eval fv e4x e6s = true → False)
    (rules : List (Vec4 × List Vec4))
    (hrules : ∀ r ∈ rules, isLexPos4 r.1 = true ∧
      ∀ c ∈ r.2, linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        linComb4 h r.1 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.1) = 6) :
    ∀ dp fv e4x e6s, StateValid4 v h Epos fv e4x e6s → tree4 eval rules dp fv e4x e6s = true → False := by
  induction rules with
  | nil =>
    intro dp fv e4x e6s hst ht
    unfold tree4 at ht; exact heval fv e4x e6s hst ht
  | cons r rest ih =>
    intro dp fv e4x e6s hst ht
    rcases r with ⟨ev, fset⟩
    cases dp with
    | zero => unfold tree4 at ht; exact heval fv e4x e6s hst ht
    | succ dp' =>
      unfold tree4 at ht
      by_cases he : eval fv e4x e6s = true
      · exact heval fv e4x e6s hst he
      simp only [he, Bool.false_eq_true, ↓reduceIte] at ht
      have hrest := fun r' hr' => hrules r' (List.mem_cons_of_mem _ hr')
      by_cases hskip : (decide (ev ∈ e6s) || fset.all fun c => decide (c ∈ fv)) = true
      · simp only [hskip, ↓reduceIte] at ht
        exact ih hrest (dp' + 1) fv e4x e6s hst ht
      simp only [hskip, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
      have ⟨hlp_ev, himp⟩ := hrules (ev, fset) (List.mem_cons_self ..)
      by_cases hE6 : linComb4 h ev ∈ ternaryRels v ∧ l1Weight (linComb4 h ev) = 6
      · exact ih hrest dp' fv e4x (ev :: e6s)
          ⟨hst.1, hst.2.1, fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ ⟨hlp_ev, hE6⟩) (hst.2.2 c)⟩ ht.1
      · exact ih hrest dp' (fset ++ fv) e4x e6s
          ⟨fun c hc => (List.mem_append.mp hc).elim (fun hm hO => hE6 (himp c hm hO)) (hst.1 c), hst.2⟩ ht.2

/-- Soundness of `solveAllSplits4`. -/
lemma solveAllSplits4_sound {a : ℕ} {v : Fin a → ℕ} {h : Fin 4 → Fin a → ℤ} {Epos : Finset (Fin a → ℤ)}
    {eval : List Vec4 → ℕ → List Vec4 → Bool}
    (heval : ∀ fv e4x e6s, StateValid4 v h Epos fv e4x e6s → eval fv e4x e6s = true → False)
    {e4O5Rules : List (Vec4 × ℤ × Vec4 × ℤ × Vec4)}
    (he4o5 : ∀ r ∈ e4O5Rules,
      linComb4 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        ((r.2.1 = 4 ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
         (r.2.1 = 6 ∧ isLexPos4 r.2.2.1 = true ∧ linComb4 h r.2.2.1 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.2.2.1) = 6) ∨
         (r.2.1 ≠ 4 ∧ r.2.1 ≠ 6)) ∨
        ((r.2.2.2.1 = 4 ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
         (r.2.2.2.1 = 6 ∧ isLexPos4 r.2.2.2.2 = true ∧ linComb4 h r.2.2.2.2 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.2.2.2.2) = 6) ∨
         (r.2.2.2.1 ≠ 4 ∧ r.2.2.2.1 ≠ 6)))
    {e6Forbids : List (Vec4 × List Vec4)}
    (he6f : ∀ r ∈ e6Forbids, isLexPos4 r.1 = true ∧
      ∀ c ∈ r.2, linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        linComb4 h r.1 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.1) = 6)
    {fv : List Vec4} {e4x : ℕ} {e6s : List Vec4} {depthE6 : ℕ} {useE4O5 : Bool}
    (hst : StateValid4 v h Epos fv e4x e6s)
    (hs : solveAllSplits4 eval e4O5Rules e6Forbids fv e4x e6s depthE6 useE4O5 = true) : False := by
  unfold solveAllSplits4 at hs; dsimp only at hs
  by_cases he : eval fv e4x e6s = true
  · exact heval fv e4x e6s hst he
  simp only [he, Bool.false_eq_true, ↓reduceIte] at hs
  have htree := tree4_sound heval e6Forbids he6f
  by_cases hok : (if !useE4O5 then false else
      e4O5Rules.any fun (cv, w1, e1v, w2, e2v) =>
        if cv ∈ fv then false
        else if (w1 == 6 && e1v ∈ e6s) || (w2 == 6 && e2v ∈ e6s) then false
        else if w1 == 6 || w2 == 6 then
          tree4 eval e6Forbids depthE6 (cv :: fv) e4x e6s &&
          (if w1 == 6 then tree4 eval e6Forbids depthE6 fv e4x (e1v :: e6s)
           else if w1 == 4 then tree4 eval e6Forbids depthE6 fv (max e4x 1) e6s
           else false) &&
          (if w2 == 6 then tree4 eval e6Forbids depthE6 fv e4x (e2v :: e6s)
           else if w2 == 4 then tree4 eval e6Forbids depthE6 fv (max e4x 1) e6s
           else false)
        else false) = true
  · cases useE4O5
    · simp at hok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨⟨cv, w1, e1v, w2, e2v⟩, hrm, hcond⟩ := List.any_eq_true.mp hok
      dsimp only at hcond
      by_cases h1 : cv ∈ fv
      · rw [ite_eq_left_iff.mpr fun h => absurd h1 h] at hcond; cases hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hcond
      by_cases h2 : ((w1 == 6 && decide (e1v ∈ e6s)) || (w2 == 6 && decide (e2v ∈ e6s))) = true
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h] at hcond; cases hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hcond
      by_cases h3 : (w1 == 6 || w2 == 6) = true
      swap; · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hcond; cases hcond
      rw [ite_eq_left_iff.mpr fun h => absurd h3 h] at hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨ht_miss, ht1⟩, ht2⟩ := hcond
      by_cases hcvO : linComb4 h cv ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))
      · rcases he4o5 (cv, w1, e1v, w2, e2v) hrm hcvO with
          (⟨hw1, hcard⟩ | ⟨hw1, hlp1, hr1, hl1⟩ | ⟨hn4, hn6⟩) |
          (⟨hw2, hcard⟩ | ⟨hw2, hlp2, hr2, hl2⟩ | ⟨hn4, hn6⟩)
        · subst hw1
          simp only [show ((4 : ℤ) == 6) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ht1
          exact htree depthE6 fv (max e4x 1) e6s ⟨hst.1, max_le hst.2.1 hcard, hst.2.2⟩ ht1
        · subst hw1; simp only [beq_self_eq_true, ↓reduceIte] at ht1
          exact htree depthE6 fv e4x (e1v :: e6s)
            ⟨hst.1, hst.2.1, fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ ⟨hlp1, hr1, hl1⟩) (hst.2.2 c)⟩ ht1
        · simp only [beq_iff_eq, hn6, hn4, ↓reduceIte] at ht1; cases ht1
        · subst hw2
          simp only [show ((4 : ℤ) == 6) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ht2
          exact htree depthE6 fv (max e4x 1) e6s ⟨hst.1, max_le hst.2.1 hcard, hst.2.2⟩ ht2
        · subst hw2; simp only [beq_self_eq_true, ↓reduceIte] at ht2
          exact htree depthE6 fv e4x (e2v :: e6s)
            ⟨hst.1, hst.2.1, fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ ⟨hlp2, hr2, hl2⟩) (hst.2.2 c)⟩ ht2
        · simp only [beq_iff_eq, hn6, hn4, ↓reduceIte] at ht2; cases ht2
      · exact htree depthE6 (cv :: fv) e4x e6s
          ⟨fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ hcvO) (hst.1 c), hst.2⟩ ht_miss
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hok)] at hs
    exact htree depthE6 fv e4x e6s hst hs

/-- Soundness of `sb4`. -/
lemma sb4_sound {a : ℕ} {v : Fin a → ℕ} {h : Fin 4 → Fin a → ℤ} {Epos : Finset (Fin a → ℤ)}
    {solve : List Vec4 → ℕ → List Vec4 → Bool}
    (hsolve : ∀ fv e4x e6s, StateValid4 v h Epos fv e4x e6s → solve fv e4x e6s = true → False)
    (rules : List (Vec4 × Bool × Bool × List Vec4))
    (hr : ∀ r ∈ rules, linComb4 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      (r.2.1 = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
      (r.2.2.1 = true ∧ ∀ ev ∈ r.2.2.2, isLexPos4 ev = true ∧ linComb4 h ev ∈ ternaryRels v ∧ l1Weight (linComb4 h ev) = 6)) :
    ∀ fv e4x e6s, StateValid4 v h Epos fv e4x e6s → sb4 solve rules fv e4x e6s = true → False := by
  induction rules with
  | nil => intro fv e4x e6s hst hs; exact hsolve fv e4x e6s hst hs
  | cons r rest ih =>
    intro fv e4x e6s hst hsb
    rcases r with ⟨cv, he4, he6, ep⟩
    unfold sb4 at hsb
    by_cases he : solve fv e4x e6s = true
    · exact hsolve fv e4x e6s hst he
    simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsb
    obtain ⟨⟨hmiss, hbe4⟩, hbe6⟩ := hsb
    have hrest := fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')
    by_cases hcvO : linComb4 h cv ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))
    · rcases hr (cv, he4, he6, ep) (List.mem_cons_self ..) hcvO with ⟨h4t, hcard1⟩ | ⟨h6t, hep_ok⟩
      · dsimp only at h4t; simp only [h4t, ↓reduceIte] at hbe4
        exact ih hrest fv (max e4x 1) e6s ⟨hst.1, max_le hst.2.1 hcard1, hst.2.2⟩ hbe4
      · dsimp only at h6t; simp only [h6t, ↓reduceIte] at hbe6
        exact ih hrest fv e4x (ep ++ e6s)
          ⟨hst.1, hst.2.1, fun c hc => (List.mem_append.mp hc).elim (hep_ok c) (hst.2.2 c)⟩ hbe6
    · exact ih hrest (cv :: fv) e4x e6s
        ⟨fun c hc => (List.mem_cons.mp hc).elim (fun h' => h' ▸ hcvO) (hst.1 c), hst.2⟩ hmiss

set_option maxHeartbeats 1200000 in
lemma checkMat4_sound {a nOdd dNum dDen d0 d1 d2 d3 detMin wEvalMax : ℕ}
    {g01 g02 g03 g12 g13 g23 : ℤ} {jwFn mBase : ℕ → ℕ}
    (hnOdd_odd : Odd nOdd) (hnOdd_ge3 : 3 ≤ nOdd) (hdDen : 0 < dDen)
    {δ : ℝ} (hδ_lo : (dNum : ℝ) / (dDen : ℝ) ≤ δ) (hδ_hi : δ ≤ ((dNum + 2 : ℕ) : ℝ) / (dDen : ℝ))
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ < (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    (hO_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), l1Weight x ≤ nOdd)
    {h : Fin 4 → Fin a → ℤ}
    (hh_O : ∀ i : Fin 4, h i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun i => vecQ (h i)))
    (hd : l1Weight (h 0) = d0 ∧ l1Weight (h 1) = d1 ∧ l1Weight (h 2) = d2 ∧ l1Weight (h 3) = d3)
    (hg : dotZ (h 0) (h 1) = g01 ∧ dotZ (h 0) (h 2) = g02 ∧ dotZ (h 0) (h 3) = g03 ∧
          dotZ (h 1) (h 2) = g12 ∧ dotZ (h 1) (h 3) = g13 ∧ dotZ (h 2) (h 3) = g23)
    (hdet_ge : (detMin : ℤ) ≤ (gramMatZ h).det) (hdet_pos : 0 < detMin)
    {K Epos : Finset (Fin a → ℤ)}
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y)
    (hO_supp : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), supp x ∈ K.image supp)
    (hEpos_ge4 : ∀ e ∈ Epos, 4 ≤ l1Weight e)
    (hEpos_cover : ∀ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), e ∈ Epos ∨ -e ∈ Epos)
    (hEpos_anti : ∀ e ∈ Epos, -e ∉ Epos)
    (hE_sum : ∑ e ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e =
      ∑ e ∈ Epos, 2 * (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e)
    (hdedup :
      let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
      let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
      let S_K := ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
      let M_K := ∑ x ∈ K, (1 : ℝ) / (2 : ℝ) ^ l1Weight x
      let D0 : (Fin a → ℤ) → ℝ := fun e =>
        ∑ S ∈ (K.image supp).filter (fun S => ¬ Disjoint (supp e) S),
          2 * (δ + (l1Weight e : ℝ) + (S.card : ℝ)) / (2 : ℝ) ^ S.card
      (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
        (∑ e ∈ E, (δ + (l1Weight e : ℝ)) / (2 : ℝ) ^ l1Weight e) ≤
      S_K + ∑ e ∈ Epos, (1 / (2 : ℝ) ^ l1Weight e) *
        (S_K + (l1Weight e : ℝ) * M_K - 2 * (δ + (l1Weight e : ℝ)) - D0 e))
    (hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤ mBase w)
    (hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0)
    (hspan_jw4 : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 4 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec4, x = linComb4 h c ∧
          (jwFn w < 4 → c.2.2.2 = 0) ∧ (jwFn w < 3 → c.2.2.1 = 0) ∧ (jwFn w < 2 → c.2.1 = 0))
    (hgreedy4 : ∀ c : Vec4, linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb4 h c) = 3 →
        (c.2.2.2 ≠ 0 → d3 ≤ 3) ∧ (c.2.2.1 ≠ 0 → d2 ≤ 3) ∧ (c.2.1 ≠ 0 → d1 ≤ 3) ∧ d0 ≤ 3)
    (hchk : checkMat4 nOdd dNum dDen d0 d1 d2 d3 detMin wEvalMax jwFn mBase g01 g02 g03 g12 g13 g23 = true) :
    False := by
  classical
  have ht : ∀ i : Fin 4, ∀ t, h i t = -1 ∨ h i t = 0 ∨ h i t = 1 := fun i =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).1
  have hdg_eq : ∀ i : Fin 4, diag4 d0 d1 d2 d3 i = l1Weight (h i) := fun i => by
    fin_cases i <;> simp [diag4, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  have hgE_eq : ∀ i j : Fin 4, gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 i j = dotZ (h i) (h j) := fun i j => by
    have hd_dot : dotZ (h 0) (h 0) = d0 ∧ dotZ (h 1) (h 1) = d1 ∧ dotZ (h 2) (h 2) = d2 ∧ dotZ (h 3) (h 3) = d3 :=
      ⟨by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 0), hd.1],
       by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 1), hd.2.1],
       by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 2), hd.2.2.1],
       by rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (ht 3), hd.2.2.2]⟩
    have hsym : ∀ u w : Fin 4, dotZ (h w) (h u) = dotZ (h u) (h w) := fun u w => by
      unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have h10 : dotZ (h 1) (h 0) = g01 := (hsym 0 1).trans hg.1
    have h20 : dotZ (h 2) (h 0) = g02 := (hsym 0 2).trans hg.2.1
    have h30 : dotZ (h 3) (h 0) = g03 := (hsym 0 3).trans hg.2.2.1
    have h21 : dotZ (h 2) (h 1) = g12 := (hsym 1 2).trans hg.2.2.2.1
    have h31 : dotZ (h 3) (h 1) = g13 := (hsym 1 3).trans hg.2.2.2.2.1
    have h32 : dotZ (h 3) (h 2) = g23 := (hsym 2 3).trans hg.2.2.2.2.2
    fin_cases i <;> fin_cases j <;>
      simp [gEntry4, hd_dot.1, hd_dot.2.1, hd_dot.2.2.1, hd_dot.2.2.2,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2,
        h10, h20, h30, h21, h31, h32]
  obtain ⟨hc00, hc11, hc22, hc33, hdet_ge'⟩ := cofactors4_props hh_O hd hg hdet_ge hdet_pos
  unfold checkMat4 at hchk; dsimp only at hchk
  have hf33 : (decide (detSym3 d0 d1 d2 g01 g02 g12 ≤ 0) || decide (detSym3 d0 d1 d2 g01 g02 g12 * d3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf22 : (decide (detSym3 d0 d1 d3 g01 g03 g13 ≤ 0) || decide (detSym3 d0 d1 d3 g01 g03 g13 * d2 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf11 : (decide (detSym3 d0 d2 d3 g02 g03 g23 ≤ 0) || decide (detSym3 d0 d2 d3 g02 g03 g23 * d1 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hf00 : (decide (detSym3 d1 d2 d3 g12 g13 g23 ≤ 0) || decide (detSym3 d1 d2 d3 g12 g13 g23 * d0 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hfdet : ¬ ((adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1 < (detMin : ℤ)) := by omega
  simp only [hf33, hf22, hf11, hf00, hfdet, Bool.false_eq_true, ↓reduceIte] at hchk
  set det := (adjSym4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23).1
  set b0 := Nat.sqrt (wEvalMax * (detSym3 d1 d2 d3 g12 g13 g23).toNat / det.toNat)
  set b1 := Nat.sqrt (wEvalMax * (detSym3 d0 d2 d3 g02 g03 g23).toNat / det.toNat)
  set b2 := Nat.sqrt (wEvalMax * (detSym3 d0 d1 d3 g01 g03 g13).toNat / det.toNat)
  set b3 := Nat.sqrt (wEvalMax * (detSym3 d0 d1 d2 g01 g02 g12).toNat / det.toNat)
  have henum := enumBox4_spec (wEvalMax := wEvalMax) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
    hv_pos hv_inj hh_O hh_li hd hg hgreedy4
  cases hm : enumBox4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 wEvalMax b0 b1 b2 b3 with
  | none => rw [hm] at henum; exact henum
  | some res =>
    rw [hm] at henum hchk
    rcases res with ⟨e4Vecs, e6Vecs, oddVecs⟩
    dsimp only at hchk
    obtain ⟨he4_nd, he4_ok, he6_ok, hov_ok, hov_cov⟩ := henum
    have hspan_jw : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 4 → w ≤ wEvalMax →
        ∀ x ∈ K, l1Weight x ≤ w →
          ∃ c : Vec4, isLexPos4 c = true ∧ (x = linComb4 h c ∨ x = -linComb4 h c) ∧
            (l1Weight x, c) ∈ oddVecs ∧
            (jwFn w < 4 → c.2.2.2 = 0) ∧ (jwFn w < 3 → c.2.2.1 = 0) ∧ (jwFn w < 2 → c.2.1 = 0) := by
      intro w hj1 hj4 hwe x hxK hxw
      obtain ⟨c0, rfl, h3, h2, h1⟩ := hspan_jw4 w hj1 hj4 hwe x hxK hxw
      have hxO := hK_sub hxK
      have hc0_ne : c0 ≠ (0, 0, 0, 0) := fun h0 => by
        subst h0; have h0' : linComb4 h (0, 0, 0, 0) = 0 := by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]
        have hodd := (Finset.mem_filter.mp hxO).2; rw [h0', l1Weight_zero] at hodd; exact Nat.not_odd_zero hodd
      let c := canon4 c0
      have hlp : isLexPos4 c = true := canon4_isLexPos4 hc0_ne
      have hpm : linComb4 h c0 = linComb4 h c ∨ linComb4 h c0 = -linComb4 h c := by
        rcases linComb4_canon4 h c0 with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (by rw [h', neg_neg])
      have hlcO : linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
        rcases hpm with h' | h'
        · rw [← h']; exact hxO
        · have heq : linComb4 h c = -linComb4 h c0 := by rw [h', neg_neg]
          rw [heq]; refine Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨fun i => ?_, ?_⟩, ?_⟩
          · rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1 i with a|a|a <;> simp [a]
          · have : ∑ i : Fin a, (-linComb4 h c0) i * (v i : ℤ) = -(∑ i : Fin a, linComb4 h c0 i * (v i : ℤ)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
            rw [this, (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).2, neg_zero]
          · simpa [l1Weight, Int.natAbs_neg] using (Finset.mem_filter.mp hxO).2
      have hwt_eq : l1Weight (linComb4 h c) = l1Weight (linComb4 h c0) := by
        rcases hpm with h'|h'
        · rw [h']
        · rw [h']; unfold l1Weight; simp [Int.natAbs_neg]
      have hns_le : intNormSq (linComb4 h c) ≤ wEvalMax := by
        rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hlcO).1).1, hwt_eq]; omega
      obtain ⟨hb0, hb1, hb2, hb3⟩ := cramer_box4 hd ht hg (by omega) (by omega) (by omega) (by omega) (by omega) c hns_le
      have hmem := hov_cov c hlp hb0 hb1 hb2 hb3 hlcO (by omega)
      rw [hwt_eq] at hmem
      exact ⟨c, hlp, hpm, hmem,
        fun hlt => by dsimp only [c, canon4]; split_ifs <;> simp [h3 hlt],
        fun hlt => by dsimp only [c, canon4]; split_ifs <;> simp [h2 hlt],
        fun hlt => by dsimp only [c, canon4]; split_ifs <;> simp [h1 hlt]⟩
    -- Common `evalSt4_sound` helper
    let eval := evalSt4 nOdd dNum dDen d0 d1 d2 d3 wEvalMax g01 g02 g03 g12 g13 g23 jwFn mBase
      e4Vecs (e4Vecs.map (d0For4 nOdd dNum dDen 4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23)).sum oddVecs 4
    have hov_ok' : ∀ qv ∈ oddVecs, isLexPos4 qv.2 = true ∧ intNormSq (linComb4 h qv.2) = qv.1 := fun qv hqv => by
      have ⟨h1, h2, _⟩ := hov_ok qv hqv
      have hns := intNormSq_linComb4 hd ht hg qv.2
      exact ⟨h1, by omega⟩
    have heval_s : ∀ fv e4x e6s, StateValid4 v h Epos fv e4x e6s → eval fv e4x e6s = true → False :=
      fun fv e4x e6s hst he =>
        evalSt4_sound hnOdd_odd hnOdd_ge3 hdDen hδ_lo hδ_hi hv_pos hv_inj hriesz hO_le hh_O hh_li hd hg
          hK_sub hK_uniq hO_supp hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup hcap_base hjw_zero hspan_jw
          he4_nd he4_ok hov_ok' 4 hst he
    have horth_e : ∀ z : Vec4, ∑ t : Fin a, linComb4 h z t * (v t : ℤ) = 0 := fun z =>
      linComb_orth_v (fun i => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2) (vec4ToFn z)
    have hne_e : ∀ z : Vec4, z ≠ (0, 0, 0, 0) → linComb4 h z ≠ 0 := fun z hz h0 => by
      obtain ⟨i0, _, hi0⟩ := (isLexPos4_iff (canon4 z)).mp (canon4_isLexPos4 hz)
      have h0' : linComb4 h (canon4 z) = 0 := by rcases linComb4_canon4 h z with h'|h' <;> simp [h', h0]
      have hcomb : ∑ i : Fin 4, (vec4ToFn (canon4 z) i : ℚ) • vecQ (h i) = 0 := by
        funext t; have ht0 := congrFun h0' t
        simp only [linComb4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht0 ⊢
        exact_mod_cast ht0
      have hz0 := Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hh_li _ hcomb i0); omega
    have hmk_e6 : ∀ z : Vec4, z ≠ (0, 0, 0, 0) →
        (∀ t, linComb4 h z t = -1 ∨ linComb4 h z t = 0 ∨ linComb4 h z t = 1) →
        intNormSq (linComb4 h z) = 6 →
        isLexPos4 (canon4 z) = true ∧ linComb4 h (canon4 z) ∈ ternaryRels v ∧ l1Weight (linComb4 h (canon4 z)) = 6 := by
      intro z hz htz hsq6
      have hwt6 : l1Weight (linComb4 h z) = 6 := by rw [← intNormSq_eq_l1Weight_of_ternary htz, hsq6]
      have hrz : linComb4 h z ∈ ternaryRels v := mem_ternaryRels.mpr ⟨htz, horth_e z⟩
      refine ⟨canon4_isLexPos4 hz, ?_⟩
      rcases linComb4_canon4 h z with h' | h'
      · rw [h']; exact ⟨hrz, hwt6⟩
      · rw [h']
        refine ⟨mem_ternaryRels.mpr ⟨fun i => by rcases htz i with a|a|a <;> simp [a], ?_⟩, ?_⟩
        · have : ∑ i : Fin a, (-linComb4 h z) i * (v i : ℤ) = -(∑ i : Fin a, linComb4 h z i * (v i : ℤ)) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp
          rw [this, horth_e z, neg_zero]
        · simpa [l1Weight, Int.natAbs_neg] using hwt6
    have hcard_e4 : ∀ z : Vec4, z ≠ (0, 0, 0, 0) → intNormSq (linComb4 h z) = 4 →
        1 ≤ (Epos.filter fun e => l1Weight e = 4).card := fun z hz hsq4 => by
      obtain ⟨hr, hw⟩ := normSq_four_imp_ternary_even hv_pos (horth_e z) hsq4
      obtain ⟨e, he, _, _, hlw⟩ := exists_Epos_rep hEpos_cover hr (hne_e z hz) (hw ▸ ⟨2, rfl⟩)
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hlw.trans hw⟩⟩
    have hpair_e6_valid : ∀ (i j : Fin 4) (v1 v2 : Vec4),
        l1Weight (h i) = 3 → l1Weight (h j) = 3 → Disjoint (supp (h i)) (supp (h j)) →
        isLexPos4 v1 = true → isLexPos4 v2 = true →
        linComb4 h v1 = h i + h j → linComb4 h v2 = h i - h j →
        ∀ c ∈ ([v1, v2] : List Vec4), isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 6 := by
      intro i j v1 v2 hwi hwj hdj hlp1 hlp2 hv1 hv2 c hc
      have hdisj_pm : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
          (h i + s • h j) ∈ ternaryRels v ∧ l1Weight (h i + s • h j) = 6 := fun s hs => by
        have hter : ∀ t, (h i + s • h j) t = -1 ∨ (h i + s • h j) t = 0 ∨ (h i + s • h j) t = 1 := fun t => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hti : h i t = 0
          · rcases hs with rfl | rfl <;> rcases ht j t with a|a|a <;> simp [hti, a]
          · have htj : h j t = 0 := by
              by_contra hne
              exact Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rcases ht i t with a|a|a <;> simp [htj, a]
        have horth : ∑ t : Fin a, (h i + s • h j) t * (v t : ℤ) = 0 := by
          have h1 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O i)).1).2
          have h2 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O j)).1).2
          calc ∑ t : Fin a, (h i t + s * h j t) * (v t : ℤ)
              = (∑ t : Fin a, h i t * (v t : ℤ)) + s * (∑ t : Fin a, h j t * (v t : ℤ)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [h1, h2]; ring
        have hdot0 : dotZ (h i) (h j) = 0 := by
          unfold dotZ; refine Finset.sum_eq_zero fun t _ => ?_
          by_cases hti : h i t = 0
          · simp [hti]
          · have htj : h j t = 0 := by
              by_contra hne
              exact Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [htj]
        have hsq : (intNormSq (h i + s • h j) : ℤ) = 6 := by
          have hsqi : (intNormSq (h i) : ℤ) = 3 := by rw [intNormSq_eq_l1Weight_of_ternary (ht i), hwi]; rfl
          have hsqj : (intNormSq (h j) : ℤ) = 3 := by rw [intNormSq_eq_l1Weight_of_ternary (ht j), hwj]; rfl
          have h1 : (intNormSq (h i + s • h j) : ℤ) = (intNormSq (h i) : ℤ) + s * s * (intNormSq (h j) : ℤ) + 2 * s * dotZ (h i) (h j) := by
            simp only [intNormSq, dotZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rcases hs with rfl | rfl <;> linarith
        exact ⟨mem_ternaryRels.mpr ⟨hter, horth⟩, by rw [← intNormSq_eq_l1Weight_of_ternary hter]; omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have h1 := hdisj_pm 1 (Or.inl rfl); rw [one_smul] at h1; exact ⟨hlp1, hv1 ▸ h1.1, hv1 ▸ h1.2⟩
      · have h2 := hdisj_pm (-1) (Or.inr rfl)
        have hsub : h i + (-1 : ℤ) • h j = h i - h j := by ext t; simp [sub_eq_add_neg]
        rw [hsub] at h2; exact ⟨hlp2, hv2 ▸ h2.1, hv2 ▸ h2.2⟩
    let p01 : List Vec4 := [(1, 1, 0, 0), (1, -1, 0, 0)]
    let p02 : List Vec4 := [(1, 0, 1, 0), (1, 0, -1, 0)]
    let p12 : List Vec4 := [(0, 1, 1, 0), (0, 1, -1, 0)]
    -- Branch 0: `d0 = d1 = d2 = 3, g01 = g02 = g12 = 0` (`orth3_at_least_two_disjoint_pairs`)
    by_cases hbr0 : (((d0 == 3) && (d1 == 3) && (d2 == 3)) && (g01 == 0) && (g02 == 0) && (g12 == 0) &&
        eval [] 0 (p01 ++ p02) && eval [] 0 (p01 ++ p12) && eval [] 0 (p02 ++ p12)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbr0
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hg01⟩, hg02⟩, hg12⟩, he0102⟩, he0112⟩, he0212⟩ := hbr0
      have h2d := orth3_at_least_two_disjoint_pairs hv_pos
        (Finset.mem_filter.mp (hh_O 0)).1 (by omega)
        (Finset.mem_filter.mp (hh_O 1)).1 (by omega)
        (Finset.mem_filter.mp (hh_O 2)).1 (by omega) (by omega) (by omega) (by omega)
      have hv01 : Disjoint (supp (h 0)) (supp (h 1)) → ∀ c ∈ p01, isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 6 :=
        fun hd' => hpair_e6_valid 0 1 (1,1,0,0) (1,-1,0,0) (by omega) (by omega) hd' (by decide) (by decide)
          (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)
      have hv02 : Disjoint (supp (h 0)) (supp (h 2)) → ∀ c ∈ p02, isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 6 :=
        fun hd' => hpair_e6_valid 0 2 (1,0,1,0) (1,0,-1,0) (by omega) (by omega) hd' (by decide) (by decide)
          (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)
      have hv12 : Disjoint (supp (h 1)) (supp (h 2)) → ∀ c ∈ p12, isLexPos4 c = true ∧ linComb4 h c ∈ ternaryRels v ∧ l1Weight (linComb4 h c) = 6 :=
        fun hd' => hpair_e6_valid 1 2 (0,1,1,0) (0,1,-1,0) (by omega) (by omega) hd' (by decide) (by decide)
          (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)
      rcases h2d with ⟨d01, d02⟩ | ⟨d01, d12⟩ | ⟨d02, d12⟩
      · exact heval_s [] 0 (p01 ++ p02) ⟨by simp, Nat.zero_le _, fun c hc => (List.mem_append.mp hc).elim (hv01 d01 c) (hv02 d02 c)⟩ he0102
      · exact heval_s [] 0 (p01 ++ p12) ⟨by simp, Nat.zero_le _, fun c hc => (List.mem_append.mp hc).elim (hv01 d01 c) (hv12 d12 c)⟩ he0112
      · exact heval_s [] 0 (p02 ++ p12) ⟨by simp, Nat.zero_le _, fun c hc => (List.mem_append.mp hc).elim (hv02 d02 c) (hv12 d12 c)⟩ he0212
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbr0)] at hchk
    -- Branch 1: `eval [] 0 []`
    by_cases hbr1 : eval [] 0 [] = true
    · exact heval_s [] 0 [] ⟨by simp, Nat.zero_le _, by simp⟩ hbr1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbr1)] at hchk
    -- Verify `buildE4O5Rules4` and `buildE6Forbids4` invariants!
    set e4O5Rules := buildE4O5Rules4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 oddVecs
    set e6Forbids := buildE6Forbids4 d0 d1 d2 d3 e6Vecs oddVecs
    have he4o5_ok : ∀ r ∈ e4O5Rules,
        linComb4 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          ((r.2.1 = 4 ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
           (r.2.1 = 6 ∧ isLexPos4 r.2.2.1 = true ∧ linComb4 h r.2.2.1 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.2.2.1) = 6) ∨
           (r.2.1 ≠ 4 ∧ r.2.1 ≠ 6)) ∨
          ((r.2.2.2.1 = 4 ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
           (r.2.2.2.1 = 6 ∧ isLexPos4 r.2.2.2.2 = true ∧ linComb4 h r.2.2.2.2 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.2.2.2.2) = 6) ∨
           (r.2.2.2.1 ≠ 4 ∧ r.2.2.2.1 ≠ 6)) := by
      intro r hr hcvO
      obtain ⟨⟨ip, jp⟩, hp_m, h1⟩ := List.mem_flatMap.mp hr
      dsimp only at h1
      split_ifs at h1 with hcond
      swap; · simp at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hdip, hdjp⟩, habs1⟩ := hcond
      have hip_ne_jp : ip ≠ jp := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_m
        rcases hp_m with h' | h' | h' <;> cases h' <;> decide
      obtain ⟨ko, _, h2⟩ := List.mem_flatMap.mp h1
      split_ifs at h2 with hko_bad
      · simp at h2
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hko_bad; push Not at hko_bad
      obtain ⟨⟨hko_ip, hko_jp⟩, hdko⟩ := hko_bad
      obtain ⟨sk, hsk_m, hsome⟩ := List.mem_filterMap.mp h2
      split_ifs at hsome with hmem_ov
      injection hsome with hreq; subst hreq
      dsimp only at hcvO ⊢
      have hsk : sk = 1 ∨ sk = -1 := by simpa using hsk_m
      set sj : ℤ := -(gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip jp)
      have hsj : sj = 1 ∨ sj = -1 := by dsimp only [sj]; omega
      have hdot_neg1 : dotZ (h ip) (sj • h jp) = -1 := by
        have hmul : dotZ (h ip) (sj • h jp) = sj * dotZ (h ip) (h jp) := by
          unfold dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp; ring
        rw [hmul, ← hgE_eq ip jp]; dsimp only [sj]
        have hg_pm : gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip jp = 1 ∨
            gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip jp = -1 := by omega
        rcases hg_pm with h'|h' <;> rw [h'] <;> ring
      have hhj_r : sj • h jp ∈ ternaryRels v := by
        have hr0 := (Finset.mem_filter.mp (hh_O jp)).1
        refine mem_ternaryRels.mpr ⟨fun t => ?_, ?_⟩
        · rcases hsj with h'|h' <;> rcases (mem_ternaryRels.mp hr0).1 t with a|a|a <;> simp [h', a]
        · have : ∑ t : Fin a, (sj • h jp) t * (v t : ℤ) = sj * ∑ t : Fin a, h jp t * (v t : ℤ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp; ring
          rw [this, (mem_ternaryRels.mp hr0).2, mul_zero]
      have hhj_wt : l1Weight (sj • h jp) = 3 := by
        have : l1Weight (sj • h jp) = l1Weight (h jp) := by
          unfold l1Weight; refine Finset.sum_congr rfl fun t _ => ?_
          rcases hsj with h'|h' <;> simp [h', Int.natAbs_neg]
        rw [this, ← hdg_eq jp, hdjp]
      have hsum_ter : ∀ t, (h ip + sj • h jp + sk • h ko) t = -1 ∨ (h ip + sj • h jp + sk • h ko) t = 0 ∨
          (h ip + sj • h jp + sk • h ko) t = 1 := fun t => by
        have hcv_t := (mem_ternaryRels.mp (Finset.mem_filter.mp hcvO).1).1 t
        have htri : linComb4 h (triVec4 ip jp ko 1 sj sk) = h ip + sj • h jp + sk • h ko := by
          rw [linComb4_triVec4, one_smul]
        rcases linComb4_canon4 h (triVec4 ip jp ko 1 sj sk) with h' | h'
        · rw [← htri, ← h']; exact hcv_t
        · have h'' : (h ip + sj • h jp + sk • h ko) t = -(linComb4 h (canon4 (triVec4 ip jp ko 1 sj sk)) t) := by
            rw [← htri]; have h't := congrFun h' t; simp only [Pi.neg_apply] at h't; omega
          rw [h'']; rcases hcv_t with a|a|a <;> simp [a]
      have hns_pair : ∀ (p : Fin 4) (sp : ℤ), (sp = 1 ∨ sp = -1) → l1Weight (h p) = 3 →
          (intNormSq (linComb4 h (addVec4 (unitVec4 p sp) (unitVec4 ko sk))) : ℤ) =
            8 + 2 * sp * sk * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p ko := fun p sp hsp hwp => by
        rw [linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4, hgE_eq p ko]
        have hsqp : (intNormSq (h p) : ℤ) = 3 := by rw [intNormSq_eq_l1Weight_of_ternary (ht p), hwp]; rfl
        have hsqk : (intNormSq (h ko) : ℤ) = 5 := by rw [intNormSq_eq_l1Weight_of_ternary (ht ko), ← hdg_eq ko, hdko]; rfl
        have h1 : (intNormSq (sp • h p + sk • h ko) : ℤ) =
            sp * sp * (intNormSq (h p) : ℤ) + sk * sk * (intNormSq (h ko) : ℤ) + 2 * sp * sk * dotZ (h p) (h ko) := by
          simp only [intNormSq, dotZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rcases hsp with rfl | rfl <;> rcases hsk with rfl | rfl <;> linarith
      rcases e4_sum_o5_ternary_imp_E6 hv_pos (Finset.mem_filter.mp (hh_O ip)).1 (by rw [← hdg_eq ip, hdip])
          hhj_r hhj_wt (ht ko) hdot_neg1 hsk hsum_ter with ht1 | ht2
      · left
        set w1 : ℤ := 8 + 2 * sk * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip ko
        have hsq1 : (intNormSq (linComb4 h (addVec4 (unitVec4 ip 1) (unitVec4 ko sk))) : ℤ) = w1 := by
          have := hns_pair ip 1 (Or.inl rfl) (by rw [← hdg_eq ip, hdip]); simpa [w1] using this
        have hne1 : addVec4 (unitVec4 ip 1) (unitVec4 ko sk) ≠ (0, 0, 0, 0) :=
          unitVec4_add_ne_zero (Ne.symm hko_ip) (by omega)
        by_cases hw4 : w1 = 4
        · exact Or.inl ⟨hw4, hcard_e4 _ hne1 (by omega)⟩
        by_cases hw6 : w1 = 6
        · refine Or.inr (Or.inl ⟨hw6, hmk_e6 _ hne1 ?_ (by omega)⟩)
          rw [linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4, one_smul]; exact ht1
        · exact Or.inr (Or.inr ⟨hw4, hw6⟩)
      · right
        set w2 : ℤ := 8 + 2 * sj * sk * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 jp ko
        have hsq2 : (intNormSq (linComb4 h (addVec4 (unitVec4 jp sj) (unitVec4 ko sk))) : ℤ) = w2 :=
          hns_pair jp sj hsj (by rw [← hdg_eq jp, hdjp])
        have hne2 : addVec4 (unitVec4 jp sj) (unitVec4 ko sk) ≠ (0, 0, 0, 0) :=
          unitVec4_add_ne_zero (Ne.symm hko_jp) (by omega)
        by_cases hw4 : w2 = 4
        · exact Or.inl ⟨hw4, hcard_e4 _ hne2 (by omega)⟩
        by_cases hw6 : w2 = 6
        · refine Or.inr (Or.inl ⟨hw6, hmk_e6 _ hne2 ?_ (by omega)⟩)
          rw [linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4]; exact ht2
        · exact Or.inr (Or.inr ⟨hw4, hw6⟩)
    have he6f_ok : ∀ r ∈ e6Forbids, isLexPos4 r.1 = true ∧
        ∀ c ∈ r.2, linComb4 h c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          linComb4 h r.1 ∈ ternaryRels v ∧ l1Weight (linComb4 h r.1) = 6 := by
      intro r hr
      obtain ⟨ev, hev_m, hsome⟩ := List.mem_filterMap.mp hr
      dsimp only at hsome
      split_ifs at hsome with hemp
      injection hsome with hreq; subst hreq
      have ⟨hlp_ev, hns_ev⟩ := he6_ok ev hev_m
      refine ⟨hlp_ev, fun c hc hcO => ?_⟩
      obtain ⟨i, _, hi_m⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hc)
      obtain ⟨sgn, hsgn_m, hsome2⟩ := List.mem_filterMap.mp hi_m
      split_ifs at hsome2 with hany
      injection hsome2 with hceq; subst hceq
      have hsgn : sgn = 1 ∨ sgn = -1 := by simpa using hsgn_m
      obtain ⟨qv, hqv_m, hqv_c⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqv_c
      obtain ⟨hqv_eq, hqv_gt⟩ := hqv_c
      have hwt_c : l1Weight (linComb4 h (canon4 (addVec4 ev (unitVec4 i sgn)))) = qv.1 := by
        rw [← intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hcO).1).1,
            ← hqv_eq, (hov_ok' qv hqv_m).2]
      have hsum_ter : ∀ t, (sgn • h i + linComb4 h ev) t = -1 ∨ (sgn • h i + linComb4 h ev) t = 0 ∨
          (sgn • h i + linComb4 h ev) t = 1 := fun t => by
        have hct := (mem_ternaryRels.mp (Finset.mem_filter.mp hcO).1).1 t
        have hadd : linComb4 h (addVec4 ev (unitVec4 i sgn)) = sgn • h i + linComb4 h ev := by
          rw [linComb4_addVec4, linComb4_unitVec4, add_comm]
        rcases linComb4_canon4 h (addVec4 ev (unitVec4 i sgn)) with h' | h'
        · rw [← hadd, ← h']; exact hct
        · have h'' : (sgn • h i + linComb4 h ev) t = -(linComb4 h (canon4 (addVec4 ev (unitVec4 i sgn))) t) := by
            rw [← hadd]; have h't := congrFun h' t; simp only [Pi.neg_apply] at h't; omega
          rw [h'']; rcases hct with a|a|a <;> simp [a]
      have hwt_add : l1Weight (sgn • h i + linComb4 h ev) = qv.1 := by
        have hadd : linComb4 h (addVec4 ev (unitVec4 i sgn)) = sgn • h i + linComb4 h ev := by
          rw [linComb4_addVec4, linComb4_unitVec4, add_comm]
        rw [← hadd]
        rcases linComb4_canon4 h (addVec4 ev (unitVec4 i sgn)) with h' | h'
        · rw [← h', hwt_c]
        · rw [← hwt_c, h']; unfold l1Weight; simp [Int.natAbs_neg]
      have hwt_si : l1Weight (sgn • h i) = l1Weight (h i) := by
        unfold l1Weight; refine Finset.sum_congr rfl fun t _ => ?_
        rcases hsgn with rfl | rfl <;> simp [Int.natAbs_neg]
      have hter_si : ∀ t, (sgn • h i) t = -1 ∨ (sgn • h i) t = 0 ∨ (sgn • h i) t = 1 := fun t => by
        rcases hsgn with rfl | rfl <;> rcases ht i t with a|a|a <;> simp [a]
      obtain ⟨hev_ter, hev_wt⟩ := normSq_six_sum_odd_ternary_imp_E6 hns_ev hter_si hsum_ter
        (by rw [hwt_add, hwt_si, ← hdg_eq i]; exact hqv_gt)
      exact ⟨mem_ternaryRels.mpr ⟨hev_ter, horth_e ev⟩, hev_wt⟩
    let solve := solveAllSplits4 eval e4O5Rules e6Forbids
    have hsolve_s : ∀ fv e4x e6s dp u, StateValid4 v h Epos fv e4x e6s → solve fv e4x e6s dp u = true → False :=
      fun _ _ _ _ _ hst hs => solveAllSplits4_sound heval_s he4o5_ok he6f_ok hst hs
    -- Branch 2: `solve [] 0 [] 4 true`
    by_cases hbr2 : solve [] 0 [] 4 true = true
    · exact hsolve_s [] 0 [] 4 true ⟨by simp, Nat.zero_le _, by simp⟩ hbr2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbr2)] at hchk
    -- Branch 3: `has333` with 2 zeros and 1 `±1` among `(g01, g02, g12)` (`orth3_pm1_overlap_nonternary`)
    let zCnt := (if g01 == 0 then 1 else 0) + (if g02 == 0 then 1 else 0) + (if g12 == 0 then 1 else 0)
    let pCnt := (if g01.natAbs == 1 then 1 else 0) + (if g02.natAbs == 1 then 1 else 0) + (if g12.natAbs == 1 then 1 else 0)
    let pm1Killed : Bool :=
      if ((d0 == 3) && (d1 == 3) && (d2 == 3)) && zCnt == 2 && pCnt == 1 then
        let f7 := oddVecs.filterMap fun qv =>
          let v := qv.2
          if parMask4 v == 7 && v.2.2.2 == 0 &&
              v.1.natAbs == 1 && v.2.1.natAbs == 1 && v.2.2.1.natAbs == 1 then some v else none
        let (e6A, e6B) :=
          if g01 != 0 then (p02, p12)
          else if g02 != 0 then (p01, p12)
          else (p01, p02)
        solve [] 0 e6A 3 true && solve [] 0 e6B 3 true && solve f7 0 [] 3 true
      else false
    by_cases hpm1 : pm1Killed = true
    · -- Extract `hpm1`
      dsimp only [pm1Killed] at hpm1
      by_cases h333_cond : (((d0 == 3) && (d1 == 3) && (d2 == 3)) && zCnt == 2 && pCnt == 1) = true
      swap; · rw [ite_eq_right_of_eq_false _ _ (eq_false h333_cond)] at hpm1; cases hpm1
      rw [ite_eq_left_iff.mpr fun h => absurd h333_cond h] at hpm1
      simp only [Bool.and_eq_true, beq_iff_eq] at h333_cond hpm1
      obtain ⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hz2⟩, hp1⟩ := h333_cond
      obtain ⟨⟨hA, hB⟩, hF7⟩ := hpm1
      have hw3 : ∀ i : Fin 3, l1Weight (h ⟨i.1, by omega⟩) = 3 := fun i => by
        fin_cases i
        · exact hd.1.trans hd0
        · exact hd.2.1.trans hd1
        · exact hd.2.2.1.trans hd2
      have hsym : ∀ i j : Fin 4, dotZ (h j) (h i) = dotZ (h i) (h j) := fun i j => by
        unfold dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      have hpm_kill : ∀ (p0 p1 p2 : Fin 3) (e6A e6B : List Vec4),
          p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
          dotZ (h ⟨p0.1, by omega⟩) (h ⟨p1.1, by omega⟩) = 0 →
          dotZ (h ⟨p0.1, by omega⟩) (h ⟨p2.1, by omega⟩) = 0 →
          (dotZ (h ⟨p1.1, by omega⟩) (h ⟨p2.1, by omega⟩)).natAbs = 1 →
          (Disjoint (supp (h ⟨p0.1, by omega⟩)) (supp (h ⟨p1.1, by omega⟩)) → StateValid4 v h Epos [] 0 e6A) →
          (Disjoint (supp (h ⟨p0.1, by omega⟩)) (supp (h ⟨p2.1, by omega⟩)) → StateValid4 v h Epos [] 0 e6B) →
          solve [] 0 e6A 3 true = true → solve [] 0 e6B 3 true = true → False := by
        intro p0 p1 p2 e6A e6B h01n h02n h12n hd01 hd02 hpm12 hstA hstB hA' hB'
        rcases orth3_supp_inter_zero_or_two (ht ⟨p0.1, by omega⟩) (hw3 p0) (ht ⟨p1.1, by omega⟩) hd01 with hdj1 | hov1
        · exact hsolve_s [] 0 e6A 3 true (hstA hdj1) hA'
        rcases orth3_supp_inter_zero_or_two (ht ⟨p0.1, by omega⟩) (hw3 p0) (ht ⟨p2.1, by omega⟩) hd02 with hdj2 | hov2
        · exact hsolve_s [] 0 e6B 3 true (hstB hdj2) hB'
        refine hsolve_s _ 0 [] 3 true ⟨?_, Nat.zero_le _, by simp⟩ hF7
        intro c hc hcO
        obtain ⟨qv, _, hsome⟩ := List.mem_filterMap.mp hc
        split_ifs at hsome with hcond
        injection hsome with hqv_eq; subst hqv_eq
        obtain ⟨⟨⟨⟨_, hv3⟩, ha0⟩, ha1⟩, ha2⟩ := hcond
        have hpm_val : ∀ z : ℤ, z.natAbs = 1 → z = 1 ∨ z = -1 := fun z hz => by omega
        have hcv : ∀ i : Fin 3, vec4ToFn qv.2 ⟨i.1, by omega⟩ = 1 ∨ vec4ToFn qv.2 ⟨i.1, by omega⟩ = -1 := fun i => by
          fin_cases i
          · exact hpm_val _ ha0
          · exact hpm_val _ ha1
          · exact hpm_val _ ha2
        have hs0 := hcv p0; have hs1 := hcv p1; have hs2 := hcv p2
        have hter_c := (mem_ternaryRels.mp (Finset.mem_filter.mp hcO).1).1
        let q0 := vec4ToFn qv.2 ⟨p0.1, by omega⟩
        let q1 := vec4ToFn qv.2 ⟨p1.1, by omega⟩
        let q2 := vec4ToFn qv.2 ⟨p2.1, by omega⟩
        have hter_s : ∀ t, (h ⟨p0.1, by omega⟩ + (q0 * q1) • h ⟨p1.1, by omega⟩ +
            (q0 * q2) • h ⟨p2.1, by omega⟩) t = -1 ∨
            (h ⟨p0.1, by omega⟩ + (q0 * q1) • h ⟨p1.1, by omega⟩ +
            (q0 * q2) • h ⟨p2.1, by omega⟩) t = 0 ∨
            (h ⟨p0.1, by omega⟩ + (q0 * q1) • h ⟨p1.1, by omega⟩ +
            (q0 * q2) • h ⟨p2.1, by omega⟩) t = 1 := fun t => by
          have hlin : (h ⟨p0.1, by omega⟩ + (q0 * q1) • h ⟨p1.1, by omega⟩ +
              (q0 * q2) • h ⟨p2.1, by omega⟩) t = q0 * linComb4 h qv.2 t := by
            have huniv : ({p0, p1, p2} : Finset (Fin 3)) = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_insert_of_notMem (by simp [h01n, h02n]),
                  Finset.card_insert_of_notMem (by simp [h12n]), Finset.card_singleton]; rfl
            have hlc3 : linComb4 h qv.2 t = ∑ i : Fin 3, vec4ToFn qv.2 ⟨i.1, by omega⟩ * h ⟨i.1, by omega⟩ t := by
              simp [linComb4, vec4ToFn, Fin.sum_univ_three, Fin.sum_univ_four, hv3]
            rw [hlc3, ← huniv]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_insert (by simp [h01n, h02n] : p0 ∉ ({p1, p2} : Finset (Fin 3))),
              Finset.sum_insert (by simp [h12n] : p1 ∉ ({p2} : Finset (Fin 3))),
              Finset.sum_singleton]
            rcases hs0 with h0' | h0' <;> dsimp only [q0, q1, q2] <;> rw [h0'] <;> ring
          rw [hlin]
          rcases hs0 with h0' | h0' <;> rcases hter_c t with ht'|ht'|ht' <;> dsimp only [q0] <;> simp [h0', ht']
        exact orth3_pm1_overlap_nonternary (ht ⟨p0.1, by omega⟩) (hw3 p0) (ht ⟨p1.1, by omega⟩) (hw3 p1)
          (ht ⟨p2.1, by omega⟩) (hw3 p2) hd01 hd02 hpm12 hov1 hov2
          (by rcases hs0 with h0'|h0' <;> rcases hs1 with h1'|h1' <;> simp [q0, q1, h0', h1'])
          (by rcases hs0 with h0'|h0' <;> rcases hs2 with h2'|h2' <;> simp [q0, q2, h0', h2']) hter_s
      by_cases hg01 : g01 ≠ 0
      · have hcond1 : (g01 != 0) = true := by simp [hg01]
        simp only [hcond1, ↓reduceIte] at hA hB
        have hg02 : g02 = 0 := by dsimp only [zCnt] at hz2; simp only [beq_iff_eq] at hz2; split_ifs at hz2 <;> omega
        have hg12 : g12 = 0 := by dsimp only [zCnt] at hz2; simp only [beq_iff_eq] at hz2; split_ifs at hz2 <;> omega
        have ha01 : g01.natAbs = 1 := by dsimp only [pCnt] at hp1; simp only [beq_iff_eq] at hp1; split_ifs at hp1 <;> omega
        exact hpm_kill 2 0 1 p02 p12 (by decide) (by decide) (by decide)
          (by change dotZ (h 2) (h 0) = 0; rw [hsym, hg.2.1, hg02])
          (by change dotZ (h 2) (h 1) = 0; rw [hsym, hg.2.2.2.1, hg12])
          (by change (dotZ (h 0) (h 1)).natAbs = 1; rw [hg.1, ha01])
          (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 2 (1,0,1,0) (1,0,-1,0) (hw3 0) (hw3 2) hd'.symm
            (by decide) (by decide) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four])
            (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)⟩)
          (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 1 2 (0,1,1,0) (0,1,-1,0) (hw3 1) (hw3 2) hd'.symm
            (by decide) (by decide) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four])
            (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)⟩) hA hB
      · push Not at hg01
        have hcond1 : (g01 != 0) = false := by simp [hg01]
        simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hA hB
        by_cases hg02 : g02 ≠ 0
        · have hcond2 : (g02 != 0) = true := by simp [hg02]
          simp only [hcond2, ↓reduceIte] at hA hB
          have hg12 : g12 = 0 := by dsimp only [zCnt] at hz2; simp only [beq_iff_eq] at hz2; split_ifs at hz2 <;> omega
          have ha02 : g02.natAbs = 1 := by dsimp only [pCnt] at hp1; simp only [beq_iff_eq] at hp1; split_ifs at hp1 <;> omega
          exact hpm_kill 1 0 2 p01 p12 (by decide) (by decide) (by decide)
            (by change dotZ (h 1) (h 0) = 0; rw [hsym, hg.1, hg01])
            (by change dotZ (h 1) (h 2) = 0; rw [hg.2.2.2.1, hg12])
            (by change (dotZ (h 0) (h 2)).natAbs = 1; rw [hg.2.1, ha02])
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 1 (1,1,0,0) (1,-1,0,0) (hw3 0) (hw3 1) hd'.symm
              (by decide) (by decide) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four])
              (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)⟩)
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 1 2 (0,1,1,0) (0,1,-1,0) (hw3 1) (hw3 2) hd'
              (by decide) (by decide) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four])
              (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)⟩) hA hB
        · push Not at hg02
          have hcond2 : (g02 != 0) = false := by simp [hg02]
          simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hA hB
          have ha12 : g12.natAbs = 1 := by dsimp only [pCnt] at hp1; simp only [beq_iff_eq] at hp1; split_ifs at hp1 <;> omega
          exact hpm_kill 0 1 2 p01 p02 (by decide) (by decide) (by decide)
            (by change dotZ (h 0) (h 1) = 0; rw [hg.1, hg01])
            (by change dotZ (h 0) (h 2) = 0; rw [hg.2.1, hg02])
            (by change (dotZ (h 1) (h 2)).natAbs = 1; rw [hg.2.2.2.1, ha12])
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 1 (1,1,0,0) (1,-1,0,0) (hw3 0) (hw3 1) hd'
              (by decide) (by decide) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four])
              (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)⟩)
            (fun hd' => ⟨by simp, Nat.zero_le _, hpair_e6_valid 0 2 (1,0,1,0) (1,0,-1,0) (hw3 0) (hw3 2) hd'
              (by decide) (by decide) (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four])
              (by ext t; simp [linComb4, vec4ToFn, Fin.sum_univ_four]; ring)⟩) hA hB
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpm1)] at hchk
    -- Branch 4: `orth_pairs` loop (`orth3_overlap2_sum_ternary_imp_E` with `can_c3 = (w0 == 6 && w1 == 6)`)
    obtain ⟨⟨ip, jp⟩, hp_m, hpair_ok⟩ := List.any_eq_true.mp hchk
    dsimp only at hpair_ok
    split_ifs at hpair_ok with hnot_orth hnot_A
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnot_orth
    have horth_c : diag4 d0 d1 d2 d3 ip = 3 ∧ diag4 d0 d1 d2 d3 jp = 3 ∧
        gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip jp = 0 := by
      by_contra hnc; push Not at hnc
      by_cases h1 : diag4 d0 d1 d2 d3 ip = 3
      · by_cases h2 : diag4 d0 d1 d2 d3 jp = 3
        · exact hnot_orth (Or.inr (hnc h1 h2))
        · exact hnot_orth (Or.inl (Or.inr h2))
      · exact hnot_orth (Or.inl (Or.inl h1))
    have hip_ne_jp : ip ≠ jp := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_m
      rcases hp_m with h' | h' | h' <;> cases h' <;> decide
    have hsolA : solve [] 0 [canon4 (addVec4 (unitVec4 ip 1) (unitVec4 jp 1)),
        canon4 (addVec4 (unitVec4 ip 1) (unitVec4 jp (-1)))] 3 true = true := by
      simpa [solve] using hnot_A
    rcases orth3_supp_inter_zero_or_two (ht ip) (by rw [← hdg_eq ip, horth_c.1])
        (ht jp) (by rw [← hgE_eq ip jp, horth_c.2.2]) with hdisj | hov
    · refine hsolve_s [] 0 _ 3 true ⟨by simp, Nat.zero_le _, ?_⟩ hsolA
      have hne_p : addVec4 (unitVec4 ip 1) (unitVec4 jp 1) ≠ (0, 0, 0, 0) :=
        unitVec4_add_ne_zero hip_ne_jp (by omega)
      have hne_m : addVec4 (unitVec4 ip 1) (unitVec4 jp (-1)) ≠ (0, 0, 0, 0) :=
        unitVec4_add_ne_zero hip_ne_jp (by omega)
      have hdisj_pm : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
          linComb4 h (addVec4 (unitVec4 ip 1) (unitVec4 jp s)) ∈ ternaryRels v ∧
          l1Weight (linComb4 h (addVec4 (unitVec4 ip 1) (unitVec4 jp s))) = 6 := fun s hs => by
        rw [linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4, one_smul]
        have hter : ∀ t, (h ip + s • h jp) t = -1 ∨ (h ip + s • h jp) t = 0 ∨ (h ip + s • h jp) t = 1 := fun t => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hti : h ip t = 0
          · rcases hs with rfl | rfl <;> rcases ht jp t with a|a|a <;> simp [hti, a]
          · have htj : h jp t = 0 := by
              by_contra hne
              exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rcases ht ip t with a|a|a <;> simp [htj, a]
        have hsq : (intNormSq (h ip + s • h jp) : ℤ) = 6 := by
          have hsqi : (intNormSq (h ip) : ℤ) = 3 := by rw [intNormSq_eq_l1Weight_of_ternary (ht ip), ← hdg_eq ip, horth_c.1]; rfl
          have hsqj : (intNormSq (h jp) : ℤ) = 3 := by rw [intNormSq_eq_l1Weight_of_ternary (ht jp), ← hdg_eq jp, horth_c.2.1]; rfl
          have h1 : (intNormSq (h ip + s • h jp) : ℤ) = (intNormSq (h ip) : ℤ) + s * s * (intNormSq (h jp) : ℤ) + 2 * s * dotZ (h ip) (h jp) := by
            simp only [intNormSq, dotZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have hd0' : dotZ (h ip) (h jp) = 0 := by rw [← hgE_eq ip jp, horth_c.2.2]
          rcases hs with rfl | rfl <;> linarith
        refine ⟨mem_ternaryRels.mpr ⟨hter, ?_⟩, by rw [← intNormSq_eq_l1Weight_of_ternary hter]; omega⟩
        have h1 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ip)).1).2
        have h2 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O jp)).1).2
        calc ∑ t : Fin a, (h ip t + s * h jp t) * (v t : ℤ)
            = (∑ t : Fin a, h ip t * (v t : ℤ)) + s * (∑ t : Fin a, h jp t * (v t : ℤ)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [h1, h2]; ring
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have h1 := hdisj_pm 1 (Or.inl rfl)
        exact hmk_e6 _ hne_p (mem_ternaryRels.mp h1.1).1 (by rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp h1.1).1, h1.2])
      · have h2 := hdisj_pm (-1) (Or.inr rfl)
        exact hmk_e6 _ hne_m (mem_ternaryRels.mp h2.1).1 (by rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp h2.1).1, h2.2])
    · -- Overlap 2: verify every `(ko, s1, s2)` rule via `orth3_overlap2_sum_ternary_imp_E`!
      have hrule_ok : ∀ (ko : Fin 4) (s1 s2 : ℤ), ko ≠ ip → ko ≠ jp → diag4 d0 d1 d2 d3 ko = 5 →
          (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
          let cv := canon4 (triVec4 ip jp ko 1 s1 s2)
          let w0 : ℤ := 8 + 2 * s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip ko
          let w1 : ℤ := 8 + 2 * s1 * s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 jp ko
          let c1 := (w0 == 4); let c2 := (w1 == 4); let c3 := (w0 == 6) && (w1 == 6)
          linComb4 h cv ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
          ((c1 || c2) = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
          (c3 = true ∧ ∀ ev ∈ ([canon4 (addVec4 (unitVec4 ip 1) (unitVec4 ko s2)),
                                canon4 (addVec4 (unitVec4 jp s1) (unitVec4 ko s2))] : List Vec4),
            isLexPos4 ev = true ∧ linComb4 h ev ∈ ternaryRels v ∧ l1Weight (linComb4 h ev) = 6) := by
        intro ko s1 s2 hko_ip hko_jp hdko hs1 hs2 cv w0 w1 c1 c2 c3 hcvO
        have hcv_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hcvO).1).1
        have hsum_ter : ∀ t, (h ip + s1 • h jp + s2 • h ko) t = -1 ∨ (h ip + s1 • h jp + s2 • h ko) t = 0 ∨
            (h ip + s1 • h jp + s2 • h ko) t = 1 := fun t => by
          have htri : linComb4 h (triVec4 ip jp ko 1 s1 s2) = h ip + s1 • h jp + s2 • h ko := by
            rw [linComb4_triVec4, one_smul]
          rcases linComb4_canon4 h (triVec4 ip jp ko 1 s1 s2) with h' | h'
          · rw [← htri, ← h']; exact hcv_ter t
          · have h'' : (h ip + s1 • h jp + s2 • h ko) t = -(linComb4 h cv t) := by
              rw [← htri]; have h't := congrFun h' t; simp only [Pi.neg_apply] at h't; dsimp only [cv]; omega
            rw [h'']; rcases hcv_ter t with a|a|a <;> simp [a]
        have horth3 := orth3_overlap2_sum_ternary_imp_E
          (ht ip) (by rw [← hdg_eq ip, horth_c.1]) (ht jp) (by rw [← hdg_eq jp, horth_c.2.1])
          (ht ko) (by rw [← hdg_eq ko, hdko]) (by rw [← hgE_eq ip jp, horth_c.2.2]) hov hs1 hs2 hsum_ter
        have hns_pair : ∀ (p : Fin 4) (sp : ℤ), (sp = 1 ∨ sp = -1) → l1Weight (h p) = 3 →
            (intNormSq (sp • h p + s2 • h ko) : ℤ) =
              8 + 2 * sp * s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 p ko := fun p sp hsp hwp => by
          rw [hgE_eq p ko]
          have hsqp : (intNormSq (h p) : ℤ) = 3 := by rw [intNormSq_eq_l1Weight_of_ternary (ht p), hwp]; rfl
          have hsqk : (intNormSq (h ko) : ℤ) = 5 := by rw [intNormSq_eq_l1Weight_of_ternary (ht ko), ← hdg_eq ko, hdko]; rfl
          have h1 : (intNormSq (sp • h p + s2 • h ko) : ℤ) =
              sp * sp * (intNormSq (h p) : ℤ) + s2 * s2 * (intNormSq (h ko) : ℤ) + 2 * sp * s2 * dotZ (h p) (h ko) := by
            simp only [intNormSq, dotZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rcases hsp with rfl | rfl <;> rcases hs2 with rfl | rfl <;> linarith
        have hns_e0 : (intNormSq (h ip + s2 • h ko) : ℤ) = w0 := by
          have := hns_pair ip 1 (Or.inl rfl) (by rw [← hdg_eq ip, horth_c.1]); simpa [w0, one_smul] using this
        have hns_e1 : (intNormSq (s1 • h jp + s2 • h ko) : ℤ) = w1 :=
          hns_pair jp s1 hs1 (by rw [← hdg_eq jp, horth_c.2.1])
        have hne0 : addVec4 (unitVec4 ip 1) (unitVec4 ko s2) ≠ (0, 0, 0, 0) :=
          unitVec4_add_ne_zero (Ne.symm hko_ip) (by omega)
        have hne1 : addVec4 (unitVec4 jp s1) (unitVec4 ko s2) ≠ (0, 0, 0, 0) :=
          unitVec4_add_ne_zero (Ne.symm hko_jp) (by rcases hs1 with rfl | rfl <;> omega)
        have heq0 : linComb4 h (addVec4 (unitVec4 ip 1) (unitVec4 ko s2)) = h ip + s2 • h ko := by
          rw [linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4, one_smul]
        have heq1 : linComb4 h (addVec4 (unitVec4 jp s1) (unitVec4 ko s2)) = s1 • h jp + s2 • h ko := by
          rw [linComb4_addVec4, linComb4_unitVec4, linComb4_unitVec4]
        have hgt2_e0 : 2 < intNormSq (h ip + s2 • h ko) := by
          by_contra hle; exact normSq_two_false hv_pos hv_inj (heq0 ▸ horth_e _) (heq0 ▸ hne_e _ hne0) (by omega)
        have hgt2_e1 : 2 < intNormSq (s1 • h jp + s2 • h ko) := by
          by_contra hle; exact normSq_two_false hv_pos hv_inj (heq1 ▸ horth_e _) (heq1 ▸ hne_e _ hne1) (by omega)
        have hev0 : Even (intNormSq (h ip + s2 • h ko)) := by
          have : (intNormSq (h ip + s2 • h ko) : ℤ) =
              2 * (4 + s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip ko) := by rw [hns_e0]; dsimp only [w0]; ring
          exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp ⟨_, this⟩)
        have hev1 : Even (intNormSq (s1 • h jp + s2 • h ko)) := by
          have : (intNormSq (s1 • h jp + s2 • h ko) : ℤ) =
              2 * (4 + s1 * s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 jp ko) := by rw [hns_e1]; dsimp only [w1]; ring
          exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp ⟨_, this⟩)
        rcases horth3 with ⟨ht0, hw0⟩ | ⟨ht1, hw1⟩ | ⟨⟨ht0, hw0⟩, ⟨ht1, hw1⟩⟩
        · rw [← intNormSq_eq_l1Weight_of_ternary ht0] at hw0
          have hw0_eq : intNormSq (h ip + s2 • h ko) = 4 := by obtain ⟨m, hm⟩ := hev0; omega
          left; exact ⟨by simp [c1, show w0 = 4 by omega], hcard_e4 _ hne0 (heq0 ▸ hw0_eq)⟩
        · rw [← intNormSq_eq_l1Weight_of_ternary ht1] at hw1
          have hw1_eq : intNormSq (s1 • h jp + s2 • h ko) = 4 := by obtain ⟨m, hm⟩ := hev1; omega
          left; exact ⟨by simp [c2, show w1 = 4 by omega], hcard_e4 _ hne1 (heq1 ▸ hw1_eq)⟩
        · rw [← intNormSq_eq_l1Weight_of_ternary ht0] at hw0
          rw [← intNormSq_eq_l1Weight_of_ternary ht1] at hw1
          by_cases h40 : intNormSq (h ip + s2 • h ko) = 4
          · left; exact ⟨by simp [c1, show w0 = 4 by omega], hcard_e4 _ hne0 (heq0 ▸ h40)⟩
          by_cases h41 : intNormSq (s1 • h jp + s2 • h ko) = 4
          · left; exact ⟨by simp [c2, show w1 = 4 by omega], hcard_e4 _ hne1 (heq1 ▸ h41)⟩
          have h60 : intNormSq (h ip + s2 • h ko) = 6 := by obtain ⟨m, hm⟩ := hev0; omega
          have h61 : intNormSq (s1 • h jp + s2 • h ko) = 6 := by obtain ⟨m, hm⟩ := hev1; omega
          right; refine ⟨by simp [c3, show w0 = 6 by omega, show w1 = 6 by omega], fun ev hev_m => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_m
          rcases hev_m with rfl | rfl
          · exact hmk_e6 _ hne0 (heq0 ▸ ht0) (heq0 ▸ h60)
          · exact hmk_e6 _ hne1 (heq1 ▸ ht1) (heq1 ▸ h61)
      have hfold_ok : ∀ (cL : List (Fin 4 × ℤ × ℤ)) (acc : List Vec4 × List (Vec4 × Bool × Bool × List Vec4)),
          (∀ t ∈ cL, t.1 ≠ ip ∧ t.1 ≠ jp ∧ diag4 d0 d1 d2 d3 t.1 = 5 ∧ (t.2.1 = 1 ∨ t.2.1 = -1) ∧ (t.2.2 = 1 ∨ t.2.2 = -1)) →
          (∀ c ∈ acc.1, linComb4 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z))) →
          (∀ r ∈ acc.2, linComb4 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
            (r.2.1 = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
            (r.2.2.1 = true ∧ ∀ ev ∈ r.2.2.2, isLexPos4 ev = true ∧ linComb4 h ev ∈ ternaryRels v ∧ l1Weight (linComb4 h ev) = 6)) →
          let res := cL.foldl (fun (acc : List Vec4 × List (Vec4 × Bool × Bool × List Vec4)) t =>
            let (ko, s1, s2) := t
            let cv := canon4 (triVec4 ip jp ko 1 s1 s2)
            if !oddVecs.any (fun qv => qv.2 == cv) then acc
            else
              let w0 : ℤ := 8 + 2 * s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 ip ko
              let w1 : ℤ := 8 + 2 * s1 * s2 * gEntry4 d0 d1 d2 d3 g01 g02 g03 g12 g13 g23 jp ko
              let c1 := (w0 == 4); let c2 := (w1 == 4); let c3 := (w0 == 6) && (w1 == 6)
              if !(c1 || c2 || c3) then (cv :: acc.1, acc.2)
              else
                let e0v := canon4 (addVec4 (unitVec4 ip 1) (unitVec4 ko s2))
                let e1v := canon4 (addVec4 (unitVec4 jp s1) (unitVec4 ko s2))
                (acc.1, (cv, c1 || c2, c3, [e0v, e1v]) :: acc.2)) acc
          (∀ c ∈ res.1, linComb4 h c ∉ (ternaryRels v).filter (fun z => Odd (l1Weight z))) ∧
          (∀ r ∈ res.2, linComb4 h r.1 ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
            (r.2.1 = true ∧ 1 ≤ (Epos.filter fun e => l1Weight e = 4).card) ∨
            (r.2.2.1 = true ∧ ∀ ev ∈ r.2.2.2, isLexPos4 ev = true ∧ linComb4 h ev ∈ ternaryRels v ∧ l1Weight (linComb4 h ev) = 6)) := by
        intro cL
        induction cL with
        | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
        | cons t tl ih =>
          intro acc htL h1 h2
          simp only [List.foldl_cons]
          obtain ⟨hko_ip, hko_jp, hdko, hs1, hs2⟩ := htL t (List.mem_cons_self ..)
          have htl := fun t' ht' => htL t' (List.mem_cons_of_mem _ ht')
          split_ifs with hno hfim
          · exact ih acc htl h1 h2
          · refine ih _ htl (fun c hc => (List.mem_cons.mp hc).elim ?_ (h1 c)) h2
            rintro rfl hcvO
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hfim
            rcases hrule_ok t.1 t.2.1 t.2.2 hko_ip hko_jp hdko hs1 hs2 hcvO with ⟨h12, _⟩ | ⟨h3, _⟩
            · rw [hfim.1.1, hfim.1.2] at h12; cases h12
            · rw [hfim.2] at h3; cases h3
          · refine ih _ htl h1 (fun r hr => (List.mem_cons.mp hr).elim ?_ (h2 r))
            rintro rfl hcvO
            exact hrule_ok t.1 t.2.1 t.2.2 hko_ip hko_jp hdko hs1 hs2 hcvO
      have hcands_ok : ∀ t ∈ (([0, 1, 2, 3] : List (Fin 4)).flatMap fun ko =>
            if ko == ip || ko == jp || diag4 d0 d1 d2 d3 ko != 5 then []
            else [(ko, (1 : ℤ), (1 : ℤ)), (ko, 1, -1), (ko, -1, 1), (ko, -1, -1)]),
          t.1 ≠ ip ∧ t.1 ≠ jp ∧ diag4 d0 d1 d2 d3 t.1 = 5 ∧ (t.2.1 = 1 ∨ t.2.1 = -1) ∧ (t.2.2 = 1 ∨ t.2.2 = -1) := by
        intro t ht'
        obtain ⟨ko, _, hm'⟩ := List.mem_flatMap.mp ht'
        split_ifs at hm' with hbad
        · simp at hm'
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hbad; push Not at hbad
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with rfl | rfl | rfl | rfl <;> exact ⟨hbad.1.1, hbad.1.2, hbad.2, by simp, by simp⟩
      have hfb := hfold_ok _ ([], []) hcands_ok (by simp) (by simp)
      exact sb4_sound (fun fv e4x e6s hst hs => hsolve_s fv e4x e6s 3 true hst hs) _ hfb.2 _ 0 []
        ⟨hfb.1, Nat.zero_le _, by simp⟩ hpair_ok

set_option maxHeartbeats 800000 in
/-- Master `ProfileRefuted` bridge for `exactGram4_v5`. -/
theorem gram4_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen) {s : List ℕ}
    (hs : exactGram4_v5 a T dNum dDen s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold exactGram4_v5 at hs
  dsimp only at hs
  have hprod_eq : s.foldl (· * ·) 1 = s.prod := by
    have : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· * ·) acc = acc * l.prod := fun l => by
      induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp [List.foldl_cons, ih, mul_assoc]
    simpa using this s 1
  by_cases h4T : (decide (4 * T < s.foldl (· * ·) 1) || decide (s.length < 4)) = true
  · simp [h4T] at hs
  simp only [h4T, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h4T; push Not at h4T
  obtain ⟨hp4', hlen4⟩ := h4T
  rw [hprod_eq] at hp4'
  refine ⟨hp4', ?_⟩
  intro r v δ h hδ hδhi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hs_eq hcoefZ hdetT _
  classical
  set d0 := s.getD 0 0; set d1 := s.getD 1 0; set d2 := s.getD 2 0; set d3 := s.getD 3 0
  by_cases hdchk : (decide (d2 > 7) || decide (d3 > 7) || decide (d0 < 3) || decide (d0 > d1) ||
      decide (d1 > d2) || decide (d2 > d3) || decide (d0 * d1 * d2 * d3 > 1225)) = true
  · simp [hdchk] at hs
  simp only [hdchk, Bool.false_eq_true, ↓reduceIte] at hs
  set nOdd := a - 1 + a % 2
  by_cases hnchk : (decide (nOdd < 7) || decide (nOdd > 21)) = true
  · simp [hnchk] at hs
  simp only [hnchk, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hnchk; push Not at hnchk
  set pTail := (s.drop 4).prod
  by_cases hpt0 : pTail = 0
  · simp [hpt0] at hs
  simp only [hpt0, beq_iff_eq, ↓reduceIte] at hs
  set detMin := T / pTail + 1
  subst hs_eq
  have hlenr : 4 ≤ r := by simpa using hlen4
  let h4 : Fin 4 → Fin a → ℤ := fun i => h ⟨i.1, by omega⟩
  have hh4_O : ∀ i : Fin 4, h4 i ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := fun i => hh_O _
  have hh4_li : LinearIndependent ℚ (fun i => vecQ (h4 i)) :=
    hh_li.comp (fun i : Fin 4 => (⟨i.1, by omega⟩ : Fin r))
      (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
  have hh4_wt : l1Weight (h4 0) = d0 ∧ l1Weight (h4 1) = d1 ∧ l1Weight (h4 2) = d2 ∧ l1Weight (h4 3) = d3 :=
    ⟨by show l1Weight (h ⟨0, by omega⟩) = d0; dsimp only [d0]; rw [ofFn_getD_eq _ 0 0 (by omega)],
     by show l1Weight (h ⟨1, by omega⟩) = d1; dsimp only [d1]; rw [ofFn_getD_eq _ 1 0 (by omega)],
     by show l1Weight (h ⟨2, by omega⟩) = d2; dsimp only [d2]; rw [ofFn_getD_eq _ 2 0 (by omega)],
     by show l1Weight (h ⟨3, by omega⟩) = d3; dsimp only [d3]; rw [ofFn_getD_eq _ 3 0 (by omega)]⟩
  have hdet_ge : (detMin : ℤ) ≤ (gramMatZ h4).det :=
    prefix_det_ge_of_div hlenr hh_O hdetT
  by_cases hdet_big : detMin > d0 * d1 * d2 * d3
  · have hhad := gramMat_det_le_prod_normSq (fun i : Fin 4 => vecR (h4 i))
    rw [gramMat_det_eq_int_cast h4, Fin.prod_univ_four] at hhad
    have hn : ∀ i : Fin 4, normSq (vecR (h4 i)) = (l1Weight (h4 i) : ℝ) := fun i => by
      rw [normSq_vecR_eq_intNormSq,
        intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh4_O i)).1).1]
    simp only [hn, hh4_wt.1, hh4_wt.2.1, hh4_wt.2.2.1, hh4_wt.2.2.2] at hhad
    have hhadZ : (gramMatZ h4).det ≤ (d0 : ℤ) * d1 * d2 * d3 := by exact_mod_cast hhad
    have : (detMin : ℤ) > (d0 : ℤ) * d1 * d2 * d3 := by exact_mod_cast hdet_big
    omega
  simp only [hdet_big, ↓reduceIte] at hs
  set jwFn : ℕ → ℕ := fun w => ((List.ofFn fun k : Fin r => l1Weight (h k)).filter (· ≤ w)).length
  set wEvalMax : ℕ :=
    if jwFn 9 == 4 && 9 ≤ nOdd then 9
    else if jwFn 7 == 4 && 7 ≤ nOdd then 7
    else if jwFn 5 == 4 && 5 ≤ nOdd then 5
    else if jwFn 3 == 4 then 3
    else 0
  have hwf : (if wEvalMax = 0 then false else
      allNatRange 0 (bndOf d0 d1 + 1) fun g01 =>
        if (d0 : ℤ) * d1 - (g01 : ℤ) * g01 ≤ 0 then true
        else
          allNatRange 0 (bndOf d0 d2 + 1) fun g02 =>
            allIntRange (if g01 = 0 then 0 else -(bndOf d1 d2 : ℤ))
              (if g01 = 0 then bndOf d1 d2 + 1 else 2 * bndOf d1 d2 + 1) fun g12 =>
              if detSym3 d0 d1 d2 g01 g02 g12 ≤ 0 || detSym3 d0 d1 d2 g01 g02 g12 * d3 < detMin then true
              else
                allNatRange (if d2 = d3 then g02 else 0) (bndOf d0 d3 + 1 - if d2 = d3 then g02 else 0) fun g03 =>
                  allIntRange (-(bndOf d1 d3 : ℤ)) (2 * bndOf d1 d3 + 1) fun g13 =>
                    if detSym3 d0 d1 d3 g01 g03 g13 ≤ 0 || detSym3 d0 d1 d3 g01 g03 g13 * d2 < detMin then true
                    else
                      allIntRange (-(bndOf d2 d3 : ℤ)) (2 * bndOf d2 d3 + 1) fun g23 =>
                        checkMat4 nOdd dNum dDen d0 d1 d2 d3 detMin wEvalMax jwFn
                          (cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)))
                          (g01 : ℤ) (g02 : ℤ) (g03 : ℤ) g12 g13 g23) = true := by
    simpa only [jwFn, wEvalMax, beq_iff_eq] using hs
  by_cases hw0 : wEvalMax = 0
  · simp [hw0] at hwf
  simp only [hw0, ↓reduceIte] at hwf
  -- Sign + equal-weight-`(2,3)`-swap normalize `h4` via `exists_norm_fin4`!
  obtain ⟨sg, σ, hsg, hσ_wt, hσ_fix, hg01, hg02, hg03, hg12_0, hg23_ord⟩ := exists_norm_fin4 h4
  let h' : Fin 4 → Fin a → ℤ := signPermBasis h4 sg σ
  obtain ⟨hh'_O, hh'_wt, hh'_li, hh'_det, _, _⟩ := signPermBasis_props hh4_O hh4_li sg hsg σ hσ_wt
  have hh'_wt4 : l1Weight (h' 0) = d0 ∧ l1Weight (h' 1) = d1 ∧ l1Weight (h' 2) = d2 ∧ l1Weight (h' 3) = d3 :=
    ⟨(hh'_wt 0).trans hh4_wt.1, (hh'_wt 1).trans hh4_wt.2.1, (hh'_wt 2).trans hh4_wt.2.2.1, (hh'_wt 3).trans hh4_wt.2.2.2⟩
  set g01 := dotZ (h' 0) (h' 1); set g02 := dotZ (h' 0) (h' 2); set g03 := dotZ (h' 0) (h' 3)
  set g12 := dotZ (h' 1) (h' 2); set g13 := dotZ (h' 1) (h' 3); set g23 := dotZ (h' 2) (h' 3)
  have hbnd : ∀ i j : Fin 4, i ≠ j → (dotZ (h' i) (h' j)).natAbs ≤ bndOf (l1Weight (h' i)) (l1Weight (h' j)) := fun i j hij => by
    have hb := offdiag_dotZ_bound hv_pos hv_inj
      (Finset.mem_filter.mp (hh'_O i)).1 (Finset.mem_filter.mp (hh'_O i)).2
      (Finset.mem_filter.mp (hh'_O j)).1 (Finset.mem_filter.mp (hh'_O j)).2 (fun heq => by
      have hcomb : ∑ k : Fin 4, ((if k = i then (1 : ℚ) else 0) + if k = j then 1 else 0) • vecQ (h' k) = 0 := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single j (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        exact_mod_cast (show h' i t + h' j t = 0 from congrFun heq t)
      have hi0 := Fintype.linearIndependent_iff.mp hh'_li _ hcomb i; simp [hij] at hi0) (fun heq => by
      have hcomb : ∑ k : Fin 4, ((if k = i then (1 : ℚ) else 0) - if k = j then 1 else 0) • vecQ (h' k) = 0 := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single j (fun k _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        exact_mod_cast (show h' i t - h' j t = 0 from congrFun heq t)
      have hi0 := Fintype.linearIndependent_iff.mp hh'_li _ hcomb i; simp [hij] at hi0)
    unfold bndOf; exact hb
  have hb01 : g01.natAbs ≤ bndOf d0 d1 := by simpa [g01, hh'_wt4.1, hh'_wt4.2.1] using hbnd 0 1 (by decide)
  have hb02 : g02.natAbs ≤ bndOf d0 d2 := by simpa [g02, hh'_wt4.1, hh'_wt4.2.2.1] using hbnd 0 2 (by decide)
  have hb03 : g03.natAbs ≤ bndOf d0 d3 := by simpa [g03, hh'_wt4.1, hh'_wt4.2.2.2] using hbnd 0 3 (by decide)
  have hb12 : g12.natAbs ≤ bndOf d1 d2 := by simpa [g12, hh'_wt4.2.1, hh'_wt4.2.2.1] using hbnd 1 2 (by decide)
  have hb13 : g13.natAbs ≤ bndOf d1 d3 := by simpa [g13, hh'_wt4.2.1, hh'_wt4.2.2.2] using hbnd 1 3 (by decide)
  have hb23 : g23.natAbs ≤ bndOf d2 d3 := by simpa [g23, hh'_wt4.2.2.1, hh'_wt4.2.2.2] using hbnd 2 3 (by decide)
  obtain ⟨_, _, hc22, hc33, _⟩ := cofactors4_props hh'_O hh'_wt4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (hh'_det ▸ hdet_ge) (Nat.succ_pos _)
  change 0 < detSym3 d0 d1 d3 g01 g03 g13 ∧ (detMin : ℤ) ≤ detSym3 d0 d1 d3 g01 g03 g13 * d2 at hc22
  change 0 < detSym3 d0 d1 d2 g01 g02 g12 ∧ (detMin : ℤ) ≤ detSym3 d0 d1 d2 g01 g02 g12 * d3 at hc33
  -- `d0 * d1 - g01^2 > 0` from Fischer bound on `(h' 0, h' 1, h' 2)` and `hc33.1 : 0 < detSym3 d0 d1 d2 g01 g02 g12`
  have h2x2_pos : (0 : ℤ) < (d0 : ℤ) * d1 - g01 * g01 := by
    let h3' : Fin 3 → Fin a → ℤ := fun j => h' ⟨j.1, by omega⟩
    have h1 := gramMat_det_le_cofactor_mul_diag h3' 2
    rw [gramMat_det_eq_int_cast, gramMat_det_eq_int_cast] at h1
    have hns2 : intNormSq (h3' 2) = d2 := by
      change intNormSq (h' 2) = d2
      rw [intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 2)).1).1, hh'_wt4.2.2.1]
    have h1Z : (gramMatZ h3').det ≤ (gramMatZ (fun j : Fin 2 => h3' (skipFin 2 j))).det * (d2 : ℤ) := by
      rw [hns2] at h1; exact_mod_cast h1
    have hd0' : dotZ (h' 0) (h' 0) = d0 := by
      rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 0)).1).1, hh'_wt4.1]
    have hd1' : dotZ (h' 1) (h' 1) = d1 := by
      rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 1)).1).1, hh'_wt4.2.1]
    have hd2' : dotZ (h' 2) (h' 2) = d2 := by
      rw [← intNormSq_eq_dotZ, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp (hh'_O 2)).1).1, hh'_wt4.2.2.1]
    have hsym10 : dotZ (h' 1) (h' 0) = g01 := by unfold g01 dotZ; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have hdet3 : (gramMatZ h3').det = detSym3 d0 d1 d2 g01 g02 g12 := by
      rw [gramMatZ_det_fin3]; simp [h3', hd0', hd1', hd2', g01, g02, g12]
    have hdet2 : (gramMatZ (fun j : Fin 2 => h3' (skipFin 2 j))).det = (d0 : ℤ) * d1 - g01 * g01 := by
      rw [Matrix.det_fin_two]; simp [gramMatZ, h3', skipFin, hd0', hd1', g01, hsym10]
    rw [hdet3, hdet2] at h1Z
    have hd2_pos : (0 : ℤ) < d2 := by obtain ⟨m, hm⟩ := (Finset.mem_filter.mp (hh'_O 2)).2; rw [hh'_wt4.2.2.1] at hm; omega
    nlinarith [hc33.1]
  have hg01_eq : (g01.toNat : ℤ) = g01 := Int.toNat_of_nonneg hg01
  have hg02_eq : (g02.toNat : ℤ) = g02 := Int.toNat_of_nonneg hg02
  have hg03_eq : (g03.toNat : ℤ) = g03 := Int.toNat_of_nonneg hg03
  have h1 := allNatRange_spec hwf g01.toNat (Nat.zero_le _) (by omega)
  rw [hg01_eq] at h1
  have hf2 : ¬ ((d0 : ℤ) * d1 - g01 * g01 ≤ 0) := by omega
  simp only [hf2, ↓reduceIte] at h1
  have h2 := allNatRange_spec h1 g02.toNat (Nat.zero_le _) (by omega)
  have h3 := allIntRange_spec h2 g12
    (by by_cases h0 : g01.toNat = 0
        · simp only [h0, ↓reduceIte]; exact hg12_0 (by omega)
        · simp only [h0, ↓reduceIte]; omega)
    (by by_cases h0 : g01.toNat = 0 <;> simp only [h0, ↓reduceIte] <;> omega)
  rw [hg02_eq] at h3
  have hf33 : (decide (detSym3 d0 d1 d2 g01 g02 g12 ≤ 0) || decide (detSym3 d0 d1 d2 g01 g02 g12 * d3 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf33, Bool.false_eq_true, ↓reduceIte] at h3
  have hlo03 : (if d2 = d3 then g02.toNat else 0) ≤ g03.toNat := by
    split_ifs with h23
    · have := hg23_ord (by rw [hh4_wt.2.2.1, hh4_wt.2.2.2, h23]); omega
    · exact Nat.zero_le _
  have h4' := allNatRange_spec h3 g03.toNat hlo03 (by omega)
  have h5 := allIntRange_spec h4' g13 (by omega) (by omega)
  rw [hg03_eq] at h5
  have hf22 : (decide (detSym3 d0 d1 d3 g01 g03 g13 ≤ 0) || decide (detSym3 d0 d1 d3 g01 g03 g13 * d2 < detMin)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf22, Bool.false_eq_true, ↓reduceIte] at h5
  have h6_chk := allIntRange_spec h5 g23 (by omega) (by omega)
  -- Universal support dedup + `checkMat4_sound`
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, Epos, hK_sub, hK_uniqV, hO_supp, _, hEpos_anti, hEpos_cover, hEpos_ge4, hE_sum, hdedup⟩ :=
    universal_support_dedup_exact_mk hv_pos hv_inj hδ0
  have ⟨hnOdd_odd, hnOdd_ge3, hO_le⟩ := nOdd_props (v := v) (by omega : 3 ≤ a)
  have hK_uniq : ∀ x ∈ K, ∀ y ∈ K, supp x = supp y → x = y ∨ x = -y := fun x hx y hy hsp => by
    apply hK_uniqV x hx y hy; funext t
    have hxt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hx)).1).1 t
    have hyt := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hy)).1).1 t
    have ht : x t ≠ 0 ↔ y t ≠ 0 := by have := Finset.ext_iff.mp hsp t; simpa [supp] using this
    unfold suppVec; clear * - hxt hyt ht; rcases hxt with a|a|a <;> rcases hyt with b|b|b <;> simp_all
  have hcap_base : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd → (K.filter fun x => l1Weight x ≤ w).card ≤
      cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w := fun w _ _ _ =>
    card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV w
  have hjw_zero : ∀ w, jwFn w = 0 → (K.filter fun x => l1Weight x ≤ w).card = 0 := fun w hj0 => by
    have hcu := card_K_le_cumKBound_v5 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniqV w
    have h0 : cumKBound a (List.ofFn fun k : Fin r => l1Weight (h k)) w = 0 := by
      unfold cumKBound; change (if jwFn w == 0 then 0 else _) = 0; simp [hj0]
    omega
  -- Notice `σ` fixes `0, 1` and only swaps `2 ↔ 3` when `l1Weight (h4 2) = l1Weight (h4 3)` (i.e. `d2 = d3`),
  -- so `∀ i : Fin 4, jwFn w ≤ (σ i).1 ↔ jwFn w ≤ i.1` whenever `jwFn w < 4`!
  have hσ_pres : ∀ w (i : Fin 4), jwFn w ≤ i.1 → w < l1Weight (h4 (σ i)) := by
    intro w i hi
    have hk_gt : ∀ k : Fin r, jwFn w ≤ k.1 → w < l1Weight (h k) := fun k hk => by
      by_contra hle; push Not at hle
      have hcnt : k.1 + 1 ≤ jwFn w := by
        dsimp only [jwFn]
        have hsub : (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) ⊆
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w) := fun j hj => by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, le_trans (hh_mono j k (Fin.mk_le_mk.mpr hj.2)) hle⟩
        have hlen_f : ((List.ofFn fun j : Fin r => l1Weight (h j)).filter (· ≤ w)).length =
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w).card := by
          rw [← List.countP_eq_length_filter, List.countP_ofFn, Finset.card_filter]; simp [decide_eq_true_eq]
        rw [hlen_f]
        calc k.1 + 1 = (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1).card := by
              rw [show (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) = Finset.Iic k from Finset.ext fun j => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def], Fin.card_Iic]
          _ ≤ _ := Finset.card_le_card hsub
      omega
    rw [hσ_wt i]
    exact hk_gt ⟨i.1, by omega⟩ hi
  have hspan_jw4 : ∀ w, 1 ≤ jwFn w → jwFn w ≤ 4 → w ≤ wEvalMax →
      ∀ x ∈ K, l1Weight x ≤ w →
        ∃ c : Vec4, x = linComb4 h' c ∧
          (jwFn w < 4 → c.2.2.2 = 0) ∧ (jwFn w < 3 → c.2.2.1 = 0) ∧ (jwFn w < 2 → c.2.1 = 0) := by
    intro w hj1 hj4 _ x hxK hxw
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ x (hK_sub hxK)
    have hk_gt : ∀ k : Fin r, jwFn w ≤ k.1 → w < l1Weight (h k) := fun k hk => by
      by_contra hle; push Not at hle
      have hcnt : k.1 + 1 ≤ jwFn w := by
        dsimp only [jwFn]
        have hsub : (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) ⊆
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w) := fun j hj => by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, le_trans (hh_mono j k (Fin.mk_le_mk.mpr hj.2)) hle⟩
        have hlen_f : ((List.ofFn fun j : Fin r => l1Weight (h j)).filter (· ≤ w)).length =
            (Finset.univ.filter fun j : Fin r => l1Weight (h j) ≤ w).card := by
          rw [← List.countP_eq_length_filter, List.countP_ofFn, Finset.card_filter]; simp [decide_eq_true_eq]
        rw [hlen_f]
        calc k.1 + 1 = (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1).card := by
              rw [show (Finset.univ.filter fun j : Fin r => j.1 ≤ k.1) = Finset.Iic k from Finset.ext fun j => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def], Fin.card_Iic]
          _ ≤ _ := Finset.card_le_card hsub
      omega
    have hcr_zero : ∀ k : Fin r, jwFn w ≤ k.1 → cr k = 0 := fun k hk => hcr0 k (by have := hk_gt k hk; omega)
    let c : Vec4 := (sg 0 * cr ⟨(σ 0).1, by omega⟩, sg 1 * cr ⟨(σ 1).1, by omega⟩,
                     sg 2 * cr ⟨(σ 2).1, by omega⟩, sg 3 * cr ⟨(σ 3).1, by omega⟩)
    refine ⟨c, ?_,
      fun hlt4 => by
        have hgt := hσ_pres w 3 (show jwFn w ≤ 3 by omega)
        have h30 := hcr0 ⟨(σ 3).1, by omega⟩ (by show l1Weight x < l1Weight (h4 (σ 3)); omega)
        simp [c, h30],
      fun hlt3 => by
        have hgt := hσ_pres w 2 (show jwFn w ≤ 2 by omega)
        have h20 := hcr0 ⟨(σ 2).1, by omega⟩ (by show l1Weight x < l1Weight (h4 (σ 2)); omega)
        simp [c, h20],
      fun hlt2 => by
        have hgt := hσ_pres w 1 (show jwFn w ≤ 1 by omega)
        have h10 := hcr0 ⟨(σ 1).1, by omega⟩ (by show l1Weight x < l1Weight (h4 (σ 1)); omega)
        simp [c, h10]⟩
    rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 4)]
    have htail0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 4), cr k • h k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hcr_zero k (by have := (Finset.mem_filter.mp hk).2; omega), zero_smul]
    rw [htail0, add_zero]
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 4), cr k • h k =
        ∑ i : Fin 4, cr ⟨(σ i).1, by omega⟩ • h4 (σ i) := by
      have hbij1 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 4), cr k • h k =
          ∑ i : Fin 4, cr ⟨i.1, by omega⟩ • h4 i :=
        Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 4))
          (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ => rfl)
      rw [hbij1]
      exact (Equiv.sum_comp σ (fun i : Fin 4 => cr ⟨i.1, by omega⟩ • h4 i)).symm
    rw [hbij]
    ext t; simp only [linComb4, vec4ToFn, h', signPermBasis, Fin.sum_univ_four,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : ∀ i : Fin 4, sg i * sg i = 1 := fun i => by rcases hsg i with h'|h' <;> simp [h']
    have s0 := hsq 0; have s1 := hsq 1; have s2 := hsq 2; have s3 := hsq 3
    linear_combination -(cr ⟨(σ 0).1, by omega⟩ * h4 (σ 0) t * s0) - cr ⟨(σ 1).1, by omega⟩ * h4 (σ 1) t * s1 -
      cr ⟨(σ 2).1, by omega⟩ * h4 (σ 2) t * s2 - cr ⟨(σ 3).1, by omega⟩ * h4 (σ 3) t * s3
  have hgreedy4 : ∀ c : Vec4, linComb4 h' c ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      l1Weight (linComb4 h' c) = 3 →
        (c.2.2.2 ≠ 0 → d3 ≤ 3) ∧ (c.2.2.1 ≠ 0 → d2 ≤ 3) ∧ (c.2.1 ≠ 0 → d1 ≤ 3) ∧ d0 ≤ 3 := by
    intro c hcO hwt3
    obtain ⟨cr, hcr, hcr0⟩ := hcoefZ (linComb4 h' c) hcO
    have hcomb : ∑ k : Fin r,
        ((cr k : ℚ) - if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) •
          vecQ (h k) = 0 := by
      funext t; have ht := congrFun hcr t
      have hlc : linComb4 h' c t = ∑ k : Fin r,
          (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < 4)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < 4),
            (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        have hbij2 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < 4),
            (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t =
            ∑ i : Fin 4, (vec4ToFn c (σ.symm i) * sg (σ.symm i)) * h4 i t :=
          Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 4))
            (fun _ _ => Finset.mem_univ _) (fun x _ y _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2, h4])
        rw [hbij2, ← Equiv.sum_comp σ (fun i : Fin 4 => (vec4ToFn c (σ.symm i) * sg (σ.symm i)) * h4 i t)]
        simp [linComb4, h', signPermBasis, Fin.sum_univ_four, mul_assoc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at ht ⊢
      have htQ : (∑ k : Fin r, (cr k : ℚ) * (h k t : ℚ)) =
          ∑ k : Fin r, (if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) * (h k t : ℚ) := by
        have h1 : (∑ k : Fin r, cr k * h k t) =
            ∑ k : Fin r, (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t :=
          ht.symm.trans hlc
        have h2 : ((∑ k : Fin r, cr k * h k t : ℤ) : ℚ) =
            ((∑ k : Fin r, (if hk : k.1 < 4 then vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) else 0) * h k t : ℤ) : ℚ) := by
          exact_mod_cast h1
        push_cast at h2
        convert h2 using 2 with k
        split_ifs <;> push_cast <;> rfl
      calc ∑ k : Fin r, ((cr k : ℚ) - if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) * (h k t : ℚ)
          = (∑ k : Fin r, (cr k : ℚ) * (h k t : ℚ)) -
            (∑ k : Fin r, (if hk : k.1 < 4 then (vec4ToFn c (σ.symm ⟨k.1, hk⟩) * sg (σ.symm ⟨k.1, hk⟩) : ℚ) else 0) * (h k t : ℚ)) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := sub_eq_zero.mpr htQ
    have hceq : ∀ i : Fin 4, cr ⟨(σ i).1, by omega⟩ = vec4ToFn c i * sg i := fun i => by
      have hz := Fintype.linearIndependent_iff.mp hh_li _ hcomb ⟨(σ i).1, by omega⟩
      simp only [(σ i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at hz
      have hq : (cr ⟨(σ i).1, by omega⟩ : ℚ) = ((vec4ToFn c i * sg i : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective hq
    have hd0_le : d0 ≤ 3 := by
      have hg0 := hh_greedy ⟨0, by omega⟩ (linComb4 h' c) hcO (by
        simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
        intro h0
        have : linComb4 h' c = 0 := funext fun t => Int.cast_eq_zero.mp (congrFun h0 t)
        rw [this, l1Weight_zero] at hwt3; omega)
      have hg0' : l1Weight (h ⟨0, by omega⟩) ≤ 3 := by simpa [hwt3] using hg0
      have : l1Weight (h ⟨0, by omega⟩) = d0 := hh4_wt.1
      omega
    have hcoord_le : ∀ (i : Fin 4) (di : ℕ), l1Weight (h4 i) = di → vec4ToFn c i ≠ 0 → di ≤ 3 := fun i di hdi hci => by
      by_contra hgt; push Not at hgt
      have h0 := hcr0 ⟨(σ i).1, by omega⟩ (by
        show l1Weight (linComb4 h' c) < l1Weight (h4 (σ i))
        rw [hwt3, hσ_wt i, hdi]; exact hgt)
      rw [hceq i] at h0
      rcases hsg i with h'|h' <;> simp [h'] at h0 <;> exact hci h0
    exact ⟨fun hc3 => hcoord_le 3 d3 hh4_wt.2.2.2 (by simpa [vec4ToFn] using hc3),
           fun hc2 => hcoord_le 2 d2 hh4_wt.2.2.1 (by simpa [vec4ToFn] using hc2),
           fun hc1 => hcoord_le 1 d1 hh4_wt.2.1 (by simpa [vec4ToFn] using hc1),
           hd0_le⟩
  exact checkMat4_sound hnOdd_odd hnOdd_ge3 hdDen hδ hδhi hv_pos hv_inj hriesz hO_le
    hh'_O hh'_li hh'_wt4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (hh'_det ▸ hdet_ge) (Nat.succ_pos _)
    hK_sub hK_uniq hO_supp hEpos_ge4 hEpos_cover hEpos_anti hE_sum hdedup
    hcap_base hjw_zero hspan_jw4 hgreedy4 h6_chk

end ExactGram4

/-! ## §4. Tag-Dispatched Pure-Kernel `SpecConeV5` Leaf Certifier (`extraCertV5`) -/

section ExtraCertV5

/-- Method tag for `extraCertV5`:
- `0`: `g5Any` (via pre-verified `G5Anchor` table — O(1) lookup!)
- `1`: `exactGram3_v5 ... false` (`cumKBound`)
- `2`: `exactGram3_v5 ... true` (`specConeKBoundSkip 3`)
- `3`: `exactGram4_3333_v5`
- `4`: `exactGram4_v5`
Profiles not in `hints` return `false` immediately (allowing `V3F2` certificates to handle them
without paying wasted `G4`/`G3` work). -/
def lookupTag (hints : List (List ℕ × UInt8)) (s : List ℕ) : Option UInt8 :=
  match hints with
  | [] => none
  | (k, tag) :: rest => if k == s then some tag else lookupTag rest s

def extraCertV5 (a T dNum dDen : ℕ) (anchors : List G5Anchor)
    (hints : List (List ℕ × UInt8)) (s : List ℕ) : Bool :=
  match lookupTag hints s with
  | none => false
  | some tag =>
    if tag == 0 then g5Any a T dNum dDen anchors s
    else if tag == 1 then exactGram3_v5 a T dNum dDen s false
    else if tag == 2 then exactGram3_v5 a T dNum dDen s true
    else if tag == 3 then exactGram4_3333_v5 a T dNum dDen s
    else if tag == 4 then exactGram4_v5 a T dNum dDen s
    else false

theorem extraCertV5_refuted {a T dNum dDen : ℕ} (hdDen : 0 < dDen)
    {anchors : List G5Anchor} (hanchors : ∀ g ∈ anchors, g.ok dNum dDen = true)
    (hints : List (List ℕ × UInt8)) {s : List ℕ}
    (hs : extraCertV5 a T dNum dDen anchors hints s = true) :
    s.prod ≤ 4 * T ∧ ProfileRefuted a T dNum dDen s := by
  unfold extraCertV5 at hs
  cases h : lookupTag hints s with
  | none => rw [h] at hs; cases hs
  | some tag =>
    rw [h] at hs
    dsimp only at hs
    split_ifs at hs with h0 h1 h2 h3 h4
    · exact g5Any_refuted hdDen hanchors hs
    · exact gram3_refuted hdDen hs
    · exact gram3_refuted hdDen hs
    · exact gram4_3333_refuted hdDen hs
    · exact gram4_refuted hdDen hs

end ExtraCertV5

end LonelyRunner.RelationCapsSpecConeV5
