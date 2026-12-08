module

public import LonelyRunner.Sieve.CompositeTightBase

@[expose] public section

/-!
# Pure-Kernel Symmetry-Reduced RUP Certificate Verifier (`CompositeTightRUP`)

Provides a fast pure-kernel (`by decide +kernel`, zero `native_decide`, zero extra axioms)
Reverse Unit Propagation (RUP) verifier over pre-validated interval-model box clauses and
`d(d - 1)` symmetry-breaking clauses (derived from `witnessFreeLiftBase_diag_shift` and
`witnessFreeLiftBase_unit_smul`).

## Kernel-Speed Architecture

1. **4-way Nat Trie (`Trie4`)** with structural fuel recursion (`setFuel 10`, supporting up to
   `4^10 = 1,048,576` clause IDs) for `O(log₄ N)` clause storage with zero well-founded recursion.
2. **Single-`ℕ` Bitmask Assignment (`bitHas` / `bitSet`)**: uses only C++ GMP kernel builtins
   (`Nat.pow`, `Nat.div`, `Nat.mod`, `Nat.add`, `Nat.beq`) for `O(1)` literal lookup/insertion
   inside `scanClause` and `checkHints`.
3. **Pure-`ℕ` Box Validation & Clause Generation (`BoxNat`)**: avoids `mkRat`/`Nat.gcd`/`ℤ`
   overhead by storing `(aNum, aDen, bNum, bDen, s) : ℕ × ℕ × ℕ × ℕ × ℕ` directly and validating
   `1 / Q₀ < bNum / bDen - aNum / aDen` and floor constancy via pure `ℕ` arithmetic.
4. **Soundness**: `diagLiftBase_of_checkRUPCert` and `diagLift_of_checkRUPCert` close
   `WitnessFreeLift → DiagLift` with strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.CompositeTight

/-! ### §1  4-Way Nat Trie (`Trie4`) with Structural Fuel Recursion -/

/-- 4-way trie keyed by `ℕ` for fast `O(log₄ N)` lookup and insertion in the Lean kernel. -/
inductive Trie4 (α : Type) where
  | empty : Trie4 α
  | node : Option α → Trie4 α → Trie4 α → Trie4 α → Trie4 α → Trie4 α

def Trie4.get {α : Type} : Trie4 α → ℕ → Option α
  | .empty, _ => none
  | .node v c0 c1 c2 c3, k =>
    if k == 0 then v
    else
      let q := k / 4
      match k % 4 with
      | 0 => c0.get q
      | 1 => c1.get q
      | 2 => c2.get q
      | _ => c3.get q

/-- Structurally recursive trie insertion with explicit depth `fuel` (`fuel = 10` supports keys
`< 4^10 = 1,048,576`). -/
def Trie4.setFuel {α : Type} : ℕ → Trie4 α → ℕ → α → Trie4 α
  | 0, _, _, _ => .empty
  | fuel + 1, .empty, k, x =>
    if k == 0 then .node (some x) .empty .empty .empty .empty
    else
      let q := k / 4
      match k % 4 with
      | 0 => .node none (Trie4.setFuel fuel .empty q x) .empty .empty .empty
      | 1 => .node none .empty (Trie4.setFuel fuel .empty q x) .empty .empty
      | 2 => .node none .empty .empty (Trie4.setFuel fuel .empty q x) .empty
      | _ => .node none .empty .empty .empty (Trie4.setFuel fuel .empty q x)
  | fuel + 1, .node v c0 c1 c2 c3, k, x =>
    if k == 0 then .node (some x) c0 c1 c2 c3
    else
      let q := k / 4
      match k % 4 with
      | 0 => .node v (Trie4.setFuel fuel c0 q x) c1 c2 c3
      | 1 => .node v c0 (Trie4.setFuel fuel c1 q x) c2 c3
      | 2 => .node v c0 c1 (Trie4.setFuel fuel c2 q x) c3
      | _ => .node v c0 c1 c2 (Trie4.setFuel fuel c3 q x)

def Trie4.set {α : Type} (t : Trie4 α) (k : ℕ) (x : α) : Trie4 α :=
  Trie4.setFuel 10 t k x

private theorem Trie4.get_empty {α : Type} (k : ℕ) : (Trie4.empty : Trie4 α).get k = none := rfl

private theorem Trie4.get_setFuel_or {α : Type} :
    ∀ (fuel : ℕ) (t : Trie4 α) (k : ℕ) (x : α) (k' : ℕ) (y : α),
      (Trie4.setFuel fuel t k x).get k' = some y → (k' = k ∧ y = x) ∨ t.get k' = some y
  | 0, _, _, _, _, _, hget => by
    simp [Trie4.setFuel, Trie4.get_empty] at hget
  | fuel + 1, .empty, k, x, k', y, hget => by
    unfold Trie4.setFuel at hget
    by_cases hk : k = 0
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Trie4.get] at hget
      by_cases hk' : k' = 0
      · subst hk'
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        exact Or.inl ⟨rfl, hget.symm⟩
      · have hbk' : (k' == 0) = false := beq_false_of_ne hk'
        simp only [hbk', Bool.false_eq_true, ↓reduceIte] at hget
        have hmod : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm <;> simp [hm] at hget
    · have hbk : (k == 0) = false := beq_false_of_ne hk
      simp only [hbk, Bool.false_eq_true, ↓reduceIte] at hget
      have hmk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      have hmk' : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
      by_cases hk' : k' = 0
      · subst hk'
        rcases hmk with hm | hm | hm | hm <;> simp [hm, Trie4.get] at hget
      · have hbk' : (k' == 0) = false := beq_false_of_ne hk'
        rcases hmk with hm | hm | hm | hm <;>
        · simp only [hm, Trie4.get, hbk', Bool.false_eq_true, ↓reduceIte] at hget
          rcases hmk' with hm' | hm' | hm' | hm' <;>
          · simp only [hm'] at hget
            first
            | (simp at hget)
            | (rcases Trie4.get_setFuel_or fuel .empty (k / 4) x (k' / 4) y hget with ⟨hqeq, hy⟩ | hnone
               · exact Or.inl ⟨by omega, hy⟩
               · simp [Trie4.get_empty] at hnone)
  | fuel + 1, .node v c0 c1 c2 c3, k, x, k', y, hget => by
    unfold Trie4.setFuel at hget
    by_cases hk : k = 0
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Trie4.get] at hget
      by_cases hk' : k' = 0
      · subst hk'
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        exact Or.inl ⟨rfl, hget.symm⟩
      · have hbk' : (k' == 0) = false := beq_false_of_ne hk'
        simp only [hbk', Bool.false_eq_true, ↓reduceIte] at hget
        exact Or.inr (by simp [Trie4.get, hbk', hget])
    · have hbk : (k == 0) = false := beq_false_of_ne hk
      simp only [hbk, Bool.false_eq_true, ↓reduceIte] at hget
      have hmk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      have hmk' : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
      by_cases hk' : k' = 0
      · subst hk'
        rcases hmk with hm | hm | hm | hm <;>
        · simp only [hm, Trie4.get, beq_self_eq_true, ↓reduceIte] at hget
          exact Or.inr (by simp [Trie4.get, hget])
      · have hbk' : (k' == 0) = false := beq_false_of_ne hk'
        rcases hmk with hm | hm | hm | hm <;>
        · simp only [hm, Trie4.get, hbk', Bool.false_eq_true, ↓reduceIte] at hget
          rcases hmk' with hm' | hm' | hm' | hm' <;>
          · simp only [hm'] at hget
            first
            | (rcases Trie4.get_setFuel_or fuel _ (k / 4) x (k' / 4) y hget with ⟨hqeq, hy⟩ | hold
               · exact Or.inl ⟨by omega, hy⟩
               · exact Or.inr (by simp [Trie4.get, hbk', hm', hold]))
            | exact Or.inr (by simp [Trie4.get, hbk', hm', hget])

private theorem Trie4.get_set_or {α : Type} (t : Trie4 α) (k : ℕ) (x : α)
    (k' : ℕ) (y : α) (hget : (t.set k x).get k' = some y) :
    (k' = k ∧ y = x) ∨ t.get k' = some y :=
  Trie4.get_setFuel_or 10 t k x k' y hget

/-! ### §2  Single-`ℕ` Bitmask Helpers (Kernel-Accelerated GMP Operations) -/

/-- Test bit `l` in `asgn : ℕ` using direct C++ GMP kernel builtins (zero typeclass dispatch). -/
def bitHas (asgn l : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div asgn (Nat.pow 2 l)) 2) 1

/-- Set bit `l` in `asgn : ℕ` using direct C++ GMP kernel builtins (zero typeclass dispatch). -/
def bitSet (asgn l : ℕ) : ℕ :=
  let p := Nat.pow 2 l
  match Nat.beq (Nat.mod (Nat.div asgn p) 2) 1 with
  | true => asgn
  | false => Nat.add asgn p

private theorem bitHas_zero (l : ℕ) : bitHas 0 l = false := by
  change (0 / 2 ^ l % 2 == 1) = false
  simp

private theorem bitHas_bitSet_or (asgn l k : ℕ) (h : bitHas (bitSet asgn l) k = true) :
    k = l ∨ bitHas asgn k = true := by
  by_cases hkl : k = l
  · exact Or.inl hkl
  · right
    unfold bitSet at h
    by_cases hset : (asgn / 2 ^ l) % 2 = 1
    · have hbt : Nat.beq (Nat.mod (Nat.div asgn (Nat.pow 2 l)) 2) 1 = true := by
        change ((asgn / 2 ^ l) % 2 == 1) = true; simp [hset]
      simp only [hbt] at h
      exact h
    · have h0 : (asgn / 2 ^ l) % 2 = 0 := by omega
      have hbf : Nat.beq (Nat.mod (Nat.div asgn (Nat.pow 2 l)) 2) 1 = false := by
        change ((asgn / 2 ^ l) % 2 == 1) = false
        simp [h0]
      simp only [hbf] at h
      change ((asgn + 2 ^ l) / 2 ^ k % 2 == 1) = true at h
      change (asgn / 2 ^ k % 2 == 1) = true
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · -- `k < l`: `2 ^ l = 2 ^ k * (2 * 2 ^ (l - k - 1))`
        have hexp : 2 ^ l = 2 ^ k * (2 * 2 ^ (l - k - 1)) := by
          have hl : l = k + (1 + (l - k - 1)) := by omega
          conv_lhs => rw [hl]
          rw [pow_add, pow_add, pow_one]
        have hdiv : (asgn + 2 ^ l) / 2 ^ k = asgn / 2 ^ k + 2 * 2 ^ (l - k - 1) := by
          rw [hexp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
        rw [hdiv, Nat.add_mul_mod_self_left] at h
        exact h
      · -- `l < k`: since bit `l` of `asgn` is 0, adding `2 ^ l` produces no carry past bit `l`.
        have hdiv_step : (asgn + 2 ^ l) / (2 ^ l * 2) = asgn / (2 ^ l * 2) := by
          have hq : asgn = 2 ^ l * (asgn / 2 ^ l) + asgn % 2 ^ l := (Nat.div_add_mod asgn (2 ^ l)).symm
          have hr : asgn % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
          have h2q : asgn / 2 ^ l = 2 * ((asgn / 2 ^ l) / 2) := by omega
          set m := (asgn / 2 ^ l) / 2
          set r := asgn % 2 ^ l
          have hasgn : asgn = (2 ^ l * 2) * m + r := by
            calc asgn = 2 ^ l * (2 * m) + r := by rw [← h2q]; exact hq
              _ = (2 ^ l * 2) * m + r := by ring
          have hasgn' : asgn + 2 ^ l = (2 ^ l * 2) * m + (r + 2 ^ l) := by
            rw [hasgn]; ring
          have hpos : 0 < 2 ^ l * 2 := Nat.mul_pos (Nat.two_pow_pos l) (by decide)
          have h1 : asgn / (2 ^ l * 2) = m := by
            rw [hasgn, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have h2 : (asgn + 2 ^ l) / (2 ^ l * 2) = m := by
            rw [hasgn', Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [h1, h2]
        have hexp : 2 ^ k = (2 ^ l * 2) * 2 ^ (k - l - 1) := by
          have hk : k = l + 1 + (k - l - 1) := by omega
          conv_lhs => rw [hk]
          rw [pow_add, pow_add, pow_one]
        have hdiv : (asgn + 2 ^ l) / 2 ^ k = asgn / 2 ^ k := by
          rw [hexp, ← Nat.div_div_eq_div_mul (asgn + 2 ^ l) (2 ^ l * 2),
            ← Nat.div_div_eq_div_mul asgn (2 ^ l * 2), hdiv_step]
        rwa [hdiv] at h

/-! ### §3  Literal & Clause Semantics over `m₀ : Fin K → Fin d` -/

/-- Clause stored as a list of encoded literals:
`2 * (i * d + a)` encodes `m₀ i = a`, and `2 * (i * d + a) + 1` encodes `m₀ i ≠ a`. -/
abbrev RUPClause := List ℕ

/-- Truth value of variable `v = i * d + a` under `m₀ : Fin K → Fin d`. -/
def varVal {K d : ℕ} (m₀ : Fin K → Fin d) (v : ℕ) : Bool :=
  if h : v / d < K then decide ((m₀ ⟨v / d, h⟩).1 = v % d) else false

/-- Truth value of encoded literal `l` (`2*v` positive, `2*v+1` negative) under `m₀`. -/
def litVal {K d : ℕ} (m₀ : Fin K → Fin d) (l : ℕ) : Bool :=
  if l % 2 == 0 then varVal m₀ (l / 2) else !(varVal m₀ (l / 2))

/-- Complement of an encoded literal `l` (zero typeclass dispatch). -/
def negLit (l : ℕ) : ℕ :=
  match Nat.beq (Nat.mod l 2) 0 with
  | true => Nat.add l 1
  | false => Nat.sub l 1

/-- A clause holds under `m₀` iff at least one literal evaluates to `true`. -/
def clauseHolds {K d : ℕ} (m₀ : Fin K → Fin d) (cl : RUPClause) : Prop :=
  ∃ l ∈ cl, litVal m₀ l = true

private theorem varVal_encode {K d : ℕ} (hd : 0 < d) (m₀ : Fin K → Fin d)
    (i : Fin K) (a : Fin d) :
    varVal m₀ (i.1 * d + a.1) = decide ((m₀ i).1 = a.1) := by
  have hdiv : (i.1 * d + a.1) / d = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt a.2, Nat.add_zero]
  have hmod : (i.1 * d + a.1) % d = a.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
  unfold varVal
  rw [hdiv, hmod]
  simp only [i.2, ↓reduceDIte]

private theorem litVal_pos_encode {K d : ℕ} (hd : 0 < d) (m₀ : Fin K → Fin d)
    (i : Fin K) (a : Fin d) :
    litVal m₀ (2 * (i.1 * d + a.1)) = decide ((m₀ i).1 = a.1) := by
  unfold litVal
  have hmod : (2 * (i.1 * d + a.1)) % 2 = 0 := by omega
  have hdiv : (2 * (i.1 * d + a.1)) / 2 = i.1 * d + a.1 := by omega
  simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv]
  exact varVal_encode hd m₀ i a

private theorem litVal_neg_encode {K d : ℕ} (hd : 0 < d) (m₀ : Fin K → Fin d)
    (i : Fin K) (a : Fin d) :
    litVal m₀ (2 * (i.1 * d + a.1) + 1) = !(decide ((m₀ i).1 = a.1)) := by
  unfold litVal
  have hmod : (2 * (i.1 * d + a.1) + 1) % 2 = 1 := by omega
  have hdiv : (2 * (i.1 * d + a.1) + 1) / 2 = i.1 * d + a.1 := by omega
  simp only [hmod, show ((1 : ℕ) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hdiv]
  rw [varVal_encode hd m₀ i a]

private theorem litVal_negLit {K d : ℕ} (m₀ : Fin K → Fin d) (l : ℕ) :
    litVal m₀ (negLit l) = !(litVal m₀ l) := by
  unfold negLit litVal
  by_cases h : l % 2 = 0
  · have hbt : Nat.beq (Nat.mod l 2) 0 = true := by
      change (l % 2 == 0) = true; simp [h]
    have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [hbt, h, h1, h2]
  · have hmod : l % 2 = 1 := by omega
    have hbf : Nat.beq (Nat.mod l 2) 0 = false := by
      change (l % 2 == 0) = false; simp [hmod]
    have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [hbf, hmod, h1, h2]

/-! ### §4  Pure-Kernel Bitmask RUP Proof Checker & Soundness -/

/-- Scan a hint clause `cl` against the bitmask `asgn : ℕ` of literals assumed false:
* returns `0` on conflict (all literals assumed false),
* returns `u + 2` if `u` is the unique non-assumed-false literal (unit propagation),
* returns `1` if two or more literals are not assumed false. -/
def scanClause (asgn : ℕ) : RUPClause → ℕ → ℕ
  | [], acc => acc
  | l :: ls, acc =>
    match bitHas asgn l with
    | true => scanClause asgn ls acc
    | false =>
      match acc with
      | 0 => scanClause asgn ls (Nat.add l 2)
      | _ => 1

/-- Follow a sequence of LRAT/RUP clause-ID hints to a conflict. -/
def checkHints (db : Trie4 RUPClause) (asgn : ℕ) : List ℕ → Bool
  | [] => false
  | h :: hs =>
    match db.get h with
    | none => false
    | some cl =>
      match scanClause asgn cl 0 with
      | 0 => true
      | 1 => false
      | k =>
        let u := k - 2
        checkHints db (bitSet asgn (negLit u)) hs

/-- Set all literal bits of `cl` in bitmask `asgn` (representing the assumption `¬ cl`). -/
def assumeNegs : RUPClause → ℕ → ℕ
  | [], mask => mask
  | l :: ls, mask => assumeNegs ls (bitSet mask l)

/-- Check a sequence of RUP derivation steps `(cl, hints)` terminating in the empty clause `[]`. -/
def checkRUPSteps (db : Trie4 RUPClause) (nextId : ℕ) : List (RUPClause × List ℕ) → Bool
  | [] => false
  | (cl, hints) :: rest =>
    if checkHints db (assumeNegs cl 0) hints then
      if cl.isEmpty then true
      else checkRUPSteps (db.set nextId cl) (nextId + 1) rest
    else false

/-- Load a list of clauses into `Trie4` with consecutive IDs starting at `nextId`. -/
def loadClauses (db : Trie4 RUPClause) (nextId : ℕ) : List RUPClause → Trie4 RUPClause × ℕ
  | [] => (db, nextId)
  | cl :: rest => loadClauses (db.set nextId cl) (nextId + 1) rest

private def DBValid {K d : ℕ} (m₀ : Fin K → Fin d) (db : Trie4 RUPClause) : Prop :=
  ∀ id cl, db.get id = some cl → clauseHolds m₀ cl

private def MaskValid {K d : ℕ} (m₀ : Fin K → Fin d) (asgn : ℕ) : Prop :=
  ∀ l, bitHas asgn l = true → litVal m₀ l = false

private theorem dbValid_set {K d : ℕ} {m₀ : Fin K → Fin d} {db : Trie4 RUPClause}
    (hdb : DBValid m₀ db) (id : ℕ) {cl : RUPClause} (hcl : clauseHolds m₀ cl) :
    DBValid m₀ (db.set id cl) := by
  intro k cl' hget
  rcases Trie4.get_set_or db id cl k cl' hget with ⟨_, rfl⟩ | hold
  · exact hcl
  · exact hdb k cl' hold

private theorem maskValid_bitSet {K d : ℕ} {m₀ : Fin K → Fin d} {asgn : ℕ}
    (ha : MaskValid m₀ asgn) {l : ℕ} (hl : litVal m₀ l = false) :
    MaskValid m₀ (bitSet asgn l) := by
  intro k hk
  rcases bitHas_bitSet_or asgn l k hk with rfl | hold
  · exact hl
  · exact ha k hold

private theorem maskValid_assumeNegs {K d : ℕ} {m₀ : Fin K → Fin d} :
    ∀ (cl : RUPClause) (asgn : ℕ),
      MaskValid m₀ asgn → (∀ l ∈ cl, litVal m₀ l = false) →
      MaskValid m₀ (assumeNegs cl asgn)
  | [], _asgn, ha, _ => ha
  | l :: ls, asgn, ha, hfalse =>
    maskValid_assumeNegs ls (bitSet asgn l)
      (maskValid_bitSet ha (hfalse l List.mem_cons_self))
      (fun l' hl' => hfalse l' (List.mem_cons_of_mem l hl'))

private theorem scanClause_sound {K d : ℕ} {m₀ : Fin K → Fin d} {asgn : ℕ}
    (ha : MaskValid m₀ asgn) :
    ∀ (cl : RUPClause) (acc : ℕ),
      (scanClause asgn cl acc = 0 → ∀ l ∈ cl, litVal m₀ l = false) ∧
      (∀ u : ℕ, scanClause asgn cl acc = u + 2 →
        (acc = u + 2 ∧ ∀ l ∈ cl, litVal m₀ l = false) ∨
        (acc = 0 ∧ ∀ l ∈ cl, l ≠ u → litVal m₀ l = false))
  | [], acc => by
    constructor
    · intro _ _ h; cases h
    · intro u h
      simp only [scanClause] at h
      exact Or.inl ⟨h, fun _ hm => by cases hm⟩
  | l :: ls, acc => by
    constructor
    · intro h0 l' hl'
      unfold scanClause at h0
      cases hbit : bitHas asgn l with
      | true =>
        simp only [hbit] at h0
        rcases List.mem_cons.mp hl' with rfl | hls
        · exact ha l' hbit
        · exact (scanClause_sound ha ls acc).1 h0 l' hls
      | false =>
        simp only [hbit] at h0
        cases acc with
        | zero =>
          have hne : scanClause asgn ls (Nat.add l 2) ≠ 0 := by
            clear h0 l' hl' hbit
            suffices ∀ (xs : RUPClause) (a : ℕ), a ≠ 0 → scanClause asgn xs a ≠ 0 from
              this ls (Nat.add l 2) (by change l + 2 ≠ 0; omega)
            intro xs
            induction xs with
            | nil => intro a ha0; simpa [scanClause] using ha0
            | cons x xs ih =>
              intro a ha0
              unfold scanClause
              cases bitHas asgn x with
              | true => exact ih a ha0
              | false =>
                cases a with
                | zero => exact (ha0 rfl).elim
                | succ _ => simp
          exact (hne h0).elim
        | succ _ => simp at h0
    · intro u hu
      unfold scanClause at hu
      cases hbit : bitHas asgn l with
      | true =>
        simp only [hbit] at hu
        rcases (scanClause_sound ha ls acc).2 u hu with ⟨hacc, hall⟩ | ⟨hacc, hall⟩
        · left
          refine ⟨hacc, fun l' hl' => ?_⟩
          rcases List.mem_cons.mp hl' with rfl | hls
          · exact ha l' hbit
          · exact hall l' hls
        · right
          refine ⟨hacc, fun l' hl' hne => ?_⟩
          rcases List.mem_cons.mp hl' with rfl | hls
          · exact ha l' hbit
          · exact hall l' hls hne
      | false =>
        simp only [hbit] at hu
        cases acc with
        | zero =>
          rcases (scanClause_sound ha ls (Nat.add l 2)).2 u hu with ⟨heq, hall⟩ | ⟨himp, _⟩
          · right
            refine ⟨rfl, fun l' hl' hne => ?_⟩
            rcases List.mem_cons.mp hl' with rfl | hls
            · exfalso
              change l' + 2 = u + 2 at heq
              exact hne (by omega)
            · exact hall l' hls
          · change l + 2 = 0 at himp; omega
        | succ _ => simp at hu

private theorem checkHints_sound {K d : ℕ} {m₀ : Fin K → Fin d} {db : Trie4 RUPClause}
    (hdb : DBValid m₀ db) :
    ∀ (hints : List ℕ) (asgn : ℕ),
      MaskValid m₀ asgn → checkHints db asgn hints = true → False
  | [], _, _, h => by simp [checkHints] at h
  | hId :: hs, asgn, ha, hchk => by
    unfold checkHints at hchk
    cases hget : db.get hId with
    | none => simp [hget] at hchk
    | some cl =>
      simp only [hget] at hchk
      have hcl : clauseHolds m₀ cl := hdb hId cl hget
      obtain ⟨l₀, hl₀_mem, hl₀_true⟩ := hcl
      cases hsc : scanClause asgn cl 0 with
      | zero =>
        have hf := (scanClause_sound ha cl 0).1 hsc l₀ hl₀_mem
        rw [hl₀_true] at hf; cases hf
      | succ k' =>
        cases k' with
        | zero =>
          simp [hsc] at hchk
        | succ u =>
          simp only [hsc] at hchk
          have hu_eq : (u + 2) - 2 = u := by omega
          have hsub : checkHints db (bitSet asgn (negLit u)) hs = true := by
            simpa [hu_eq] using hchk
          have hall : ∀ l ∈ cl, l ≠ u → litVal m₀ l = false := by
            rcases (scanClause_sound ha cl 0).2 u hsc with ⟨himp, _⟩ | ⟨_, hall⟩
            · omega
            · exact hall
          have hl₀_eq : l₀ = u := by
            by_contra hne
            have hf := hall l₀ hl₀_mem hne
            rw [hl₀_true] at hf; cases hf
          subst hl₀_eq
          have hneg_false : litVal m₀ (negLit l₀) = false := by
            rw [litVal_negLit, hl₀_true]; rfl
          exact checkHints_sound hdb hs (bitSet asgn (negLit l₀))
            (maskValid_bitSet ha hneg_false) hsub

private theorem checkRUPSteps_sound {K d : ℕ} {m₀ : Fin K → Fin d} :
    ∀ (steps : List (RUPClause × List ℕ)) (db : Trie4 RUPClause) (nextId : ℕ),
      DBValid m₀ db → checkRUPSteps db nextId steps = true → False
  | [], _, _, _, h => by simp [checkRUPSteps] at h
  | (cl, hints) :: rest, db, nextId, hdb, hchk => by
    unfold checkRUPSteps at hchk
    by_cases hh : checkHints db (assumeNegs cl 0) hints = true
    · have hcl : clauseHolds m₀ cl := by
        by_contra hnc
        have hall_false : ∀ l ∈ cl, litVal m₀ l = false := by
          intro l hl
          cases hv : litVal m₀ l with
          | false => rfl
          | true => exact (hnc ⟨l, hl, hv⟩).elim
        have ha : MaskValid m₀ (assumeNegs cl 0) :=
          maskValid_assumeNegs cl 0 (fun l h => by simp [bitHas_zero] at h) hall_false
        exact checkHints_sound hdb hints _ ha hh
      simp only [hh, ↓reduceIte] at hchk
      cases cl with
      | nil =>
        obtain ⟨l, hl, _⟩ := hcl
        cases hl
      | cons l ls =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hchk
        exact checkRUPSteps_sound rest (db.set nextId (l :: ls)) (nextId + 1)
          (dbValid_set hdb nextId hcl) hchk
    · simp [hh] at hchk

private theorem loadClauses_valid {K d : ℕ} {m₀ : Fin K → Fin d} :
    ∀ (cls : List RUPClause) (db : Trie4 RUPClause) (nextId : ℕ),
      DBValid m₀ db → (∀ cl ∈ cls, clauseHolds m₀ cl) →
      DBValid m₀ (loadClauses db nextId cls).1
  | [], _db, _, hdb, _ => hdb
  | cl :: rest, db, nextId, hdb, hall =>
    loadClauses_valid rest (db.set nextId cl) (nextId + 1)
      (dbValid_set hdb nextId (hall cl List.mem_cons_self))
      (fun c hc => hall c (List.mem_cons_of_mem cl hc))

/-! ### §5  Structural Clauses (`d(d - 1)` Symmetry) & Pure-`ℕ` Box Clauses -/

/-- Structural CNF clauses for a normalized `m₀ : Fin K → Fin d` (`0 < r`, `m₀ i = 0` for `i < r`,
`m₀ r = 1`). -/
def structClauses (K d : ℕ) : List RUPClause :=
  let alo : List RUPClause :=
    (List.finRange K).map fun i =>
      (List.finRange d).map fun a => 2 * (i.1 * d + a.1)
  let amo : List RUPClause :=
    (List.finRange K).flatMap fun i =>
      (List.finRange d).flatMap fun a =>
        (List.finRange d).filterMap fun b =>
          if a.1 < b.1 then some [2 * (i.1 * d + a.1) + 1, 2 * (i.1 * d + b.1) + 1] else none
  let sym0 : RUPClause := [2 * (0 * d + 0)]
  let symNZ : RUPClause :=
    (List.finRange K).filterMap fun i =>
      if 0 < i.1 then some (2 * (i.1 * d + 0) + 1) else none
  let symUnit : List RUPClause :=
    (List.finRange K).flatMap fun i =>
      if 0 < i.1 then
        let prefixLits : List ℕ :=
          (List.finRange K).filterMap fun j =>
            if 0 < j.1 && j.1 < i.1 then some (2 * (j.1 * d + 0) + 1) else none
        (List.finRange d).filterMap fun v =>
          if 2 ≤ v.1 then some (prefixLits ++ [2 * (i.1 * d + v.1) + 1]) else none
      else []
  alo ++ amo ++ [sym0, symNZ] ++ symUnit

private theorem structClauses_valid {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {m₀ : Fin K → Fin d} {r : Fin K} (hr_pos : 0 < r.1)
    (hm₀_lt : ∀ i : Fin K, i.1 < r.1 → (m₀ i).1 = 0) (hm₀_r : (m₀ r).1 = 1) :
    ∀ cl ∈ structClauses K d, clauseHolds m₀ cl := by
  intro cl hmem
  unfold structClauses at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (((halo | hamo) | (rfl | rfl)) | hunit)
  · rw [List.mem_map] at halo
    obtain ⟨i, _, rfl⟩ := halo
    refine ⟨2 * (i.1 * d + (m₀ i).1), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨m₀ i, List.mem_finRange _, rfl⟩
    · rw [litVal_pos_encode hd m₀ i (m₀ i)]; simp
  · rw [List.mem_flatMap] at hamo
    obtain ⟨i, _, hamo⟩ := hamo
    rw [List.mem_flatMap] at hamo
    obtain ⟨a, _, hamo⟩ := hamo
    rw [List.mem_filterMap] at hamo
    obtain ⟨b, _, hb⟩ := hamo
    by_cases hab : a.1 < b.1
    · simp only [hab, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      by_cases hma : (m₀ i).1 = a.1
      · refine ⟨2 * (i.1 * d + b.1) + 1, by simp, ?_⟩
        rw [litVal_neg_encode hd m₀ i b]
        have hne : (m₀ i).1 ≠ b.1 := by omega
        simp [hne]
      · refine ⟨2 * (i.1 * d + a.1) + 1, by simp, ?_⟩
        rw [litVal_neg_encode hd m₀ i a]
        simp [hma]
    · simp [hab] at hb
  · refine ⟨2 * (0 * d + 0), by simp, ?_⟩
    have hm0 : (m₀ ⟨0, hK⟩).1 = 0 := hm₀_lt ⟨0, hK⟩ hr_pos
    have hv := litVal_pos_encode hd m₀ ⟨0, hK⟩ ⟨0, hd⟩
    simpa [hm0] using hv
  · refine ⟨2 * (r.1 * d + 0) + 1, ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨r, List.mem_finRange r, ?_⟩
      simp [hr_pos]
    · have hv := litVal_neg_encode hd m₀ r ⟨0, hd⟩
      simpa [hm₀_r] using hv
  · rw [List.mem_flatMap] at hunit
    obtain ⟨i, _, hunit⟩ := hunit
    by_cases hi0 : 0 < i.1
    · simp only [hi0, ↓reduceIte] at hunit
      rw [List.mem_filterMap] at hunit
      obtain ⟨v, _, hv⟩ := hunit
      by_cases hv2 : 2 ≤ v.1
      · simp only [hv2, ↓reduceIte, Option.some.injEq] at hv
        subst hv
        by_cases hri : r.1 < i.1
        · refine ⟨2 * (r.1 * d + 0) + 1, ?_, ?_⟩
          · refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨r, List.mem_finRange r, ?_⟩)
            simp [hr_pos, hri]
          · have hval := litVal_neg_encode hd m₀ r ⟨0, hd⟩
            simpa [hm₀_r] using hval
        · refine ⟨2 * (i.1 * d + v.1) + 1, by simp, ?_⟩
          rw [litVal_neg_encode hd m₀ i v]
          have hne : (m₀ i).1 ≠ v.1 := by
            by_cases hir : i.1 < r.1
            · have := hm₀_lt i hir; omega
            · have heq : i = r := Fin.ext (by omega)
              rw [heq, hm₀_r]; omega
          simp [hne]
      · simp [hv2] at hv
    · simp [hi0] at hunit

/-- Pure-`ℕ` representation of an interval box `(aNum / aDen, bNum / bDen, s)` (zero `mkRat` /
`Nat.gcd` overhead in the kernel). -/
abbrev BoxNat := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Pure-`ℕ` interval validity check for `(aNum / aDen, bNum / bDen)` at threshold `Q₀`. -/
def checkBoxNatValid (K : ℕ) (base : Fin K → ℕ) (Q0 : ℕ) (b : BoxNat) : Bool :=
  let (aNum, aDen, bNum, bDen, _) := b
  decide (0 < Q0) &&
  decide (0 < aDen) &&
  decide (0 < bDen) &&
  decide (aDen * bDen + Q0 * aNum * bDen < Q0 * bNum * aDen) &&
  allFin K fun i =>
    let bi := base i
    let ci := (K + 1) * bi
    let Ai := (ci * aNum) / aDen
    decide (0 < bi) &&
    decide (ci * bNum ≤ (Ai + 1) * bDen)

/-- Compute the positive box clause `⋁_{bad (i, v)} (m₀ i = v)` for `b : BoxNat` using pure `ℕ`
arithmetic (`Nat.div`, `Nat.mod`). -/
def boxNatClauseOf (K : ℕ) (base : Fin K → ℕ) (d : ℕ) (b : BoxNat) : RUPClause :=
  let (aNum, aDen, _, _, s) := b
  let step := s * ((K + 1) / d)
  (List.finRange K).flatMap fun i =>
    let Ai := (((K + 1) * base i) * aNum) / aDen
    (List.finRange d).filterMap fun v =>
      let rem := (Ai + step * v.1) % (K + 1)
      if rem == 0 || rem == K then some (2 * (i.1 * d + v.1)) else none

private theorem boxNatClauseOf_valid {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hd : 0 < d) {m₀ : Fin K → Fin d}
    (hm₀ : IntervalModelBadBase K Q0 d base (fun i => ((m₀ i).1 : ℤ)))
    {b : BoxNat} (hvalid : checkBoxNatValid K base Q0 b = true) :
    clauseHolds m₀ (boxNatClauseOf K base d b) := by
  rcases b with ⟨aNum, aDen, bNum, bDen, s⟩
  unfold checkBoxNatValid at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at hvalid
  obtain ⟨⟨⟨⟨hQ0, haDen⟩, hbDen⟩, hlen⟩, hall⟩ := hvalid
  have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have haDenR : (0 : ℝ) < (aDen : ℝ) := by exact_mod_cast haDen
  have hbDenR : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast hbDen
  set α : ℝ := (aNum : ℝ) / (aDen : ℝ)
  set β : ℝ := (bNum : ℝ) / (bDen : ℝ)
  have hlenR : 1 / (Q0 : ℝ) < β - α := by
    have h1 : ((aDen * bDen + Q0 * aNum * bDen : ℕ) : ℝ) < ((Q0 * bNum * aDen : ℕ) : ℝ) := by
      exact_mod_cast hlen
    push_cast at h1
    rw [← sub_pos]
    have heq : β - α - 1 / (Q0 : ℝ) =
        ((Q0 : ℝ) * (bNum : ℝ) * (aDen : ℝ) - ((aDen : ℝ) * (bDen : ℝ) +
          (Q0 : ℝ) * (aNum : ℝ) * (bDen : ℝ))) / ((Q0 : ℝ) * (aDen : ℝ) * (bDen : ℝ)) := by
      dsimp only [α, β]; field_simp; ring
    rw [heq]
    exact div_pos (by linarith) (by positivity)
  let A : Fin K → ℤ := fun i => ((((K + 1) * base i * aNum) / aDen : ℕ) : ℤ)
  have hAR : ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) < (A i : ℝ) + 1 := by
    intro τ hατ hτβ i
    set ci : ℕ := (K + 1) * base i
    set Ai : ℕ := (ci * aNum) / aDen
    have hci_pos : (0 : ℝ) < (ci : ℝ) := by
      dsimp only [ci]
      exact_mod_cast Nat.mul_pos (Nat.succ_pos K) (hall i).1
    have hlo_nat : aDen * Ai ≤ ci * aNum := Nat.mul_div_le (ci * aNum) aDen
    have hlo_R : (Ai : ℝ) ≤ (ci : ℝ) * α := by
      have h1 : ((aDen * Ai : ℕ) : ℝ) ≤ ((ci * aNum : ℕ) : ℝ) := by exact_mod_cast hlo_nat
      push_cast at h1
      dsimp only [α]
      rw [mul_div_assoc', le_div_iff₀ haDenR]
      linarith
    have hhi_R : (ci : ℝ) * β ≤ (Ai : ℝ) + 1 := by
      have h1 : ((ci * bNum : ℕ) : ℝ) ≤ (((Ai + 1) * bDen : ℕ) : ℝ) := by
        exact_mod_cast (hall i).2
      push_cast at h1
      dsimp only [β]
      rw [mul_div_assoc', div_le_iff₀ hbDenR]
      linarith
    have hprod : ((K + 1 : ℕ) : ℝ) * τ * (base i : ℝ) = (ci : ℝ) * τ := by
      dsimp only [ci]; push_cast; ring
    have hAeq : (A i : ℝ) = (Ai : ℝ) := by dsimp only [A, Ai, ci]; norm_cast
    rw [hprod, hAeq]
    exact ⟨lt_of_le_of_lt hlo_R (mul_lt_mul_of_pos_left hατ hci_pos),
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hτβ hci_pos) hhi_R⟩
  obtain ⟨i, hi⟩ := hm₀ α β A (s : ℤ) hlenR hAR
  set Ai : ℕ := ((K + 1) * base i * aNum) / aDen
  set remN : ℕ := (Ai + (s * ((K + 1) / d)) * (m₀ i).1) % (K + 1)
  have hrem_cast : (A i + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * ((m₀ i).1 : ℤ)) %
      ((K + 1 : ℕ) : ℤ) = (remN : ℤ) := by
    have hsum : A i + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * ((m₀ i).1 : ℤ) =
        ((Ai + (s * ((K + 1) / d)) * (m₀ i).1 : ℕ) : ℤ) := by
      dsimp only [A, Ai]
      push_cast
      ring
    rw [hsum]
    exact (Int.natCast_emod _ _).symm
  rw [hrem_cast] at hi
  have hrem_or : remN = 0 ∨ remN = K := by
    rcases hi with h0 | hK
    · left; exact_mod_cast h0
    · right; omega
  refine ⟨2 * (i.1 * d + (m₀ i).1), ?_, ?_⟩
  · unfold boxNatClauseOf
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    refine List.mem_filterMap.mpr ⟨m₀ i, List.mem_finRange (m₀ i), ?_⟩
    have hcond : (remN == 0 || remN == K) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact hrem_or
    change (if (remN == 0 || remN == K) = true then some (2 * (i.1 * d + (m₀ i).1)) else none) =
      some (2 * (i.1 * d + (m₀ i).1))
    simp only [hcond, ↓reduceIte]
  · rw [litVal_pos_encode hd m₀ i (m₀ i)]; simp

/-- Top-level pure-kernel RUP certificate checker:
1. Checks `0 < Q₀` and pure-`ℕ` `checkBoxNatValid` on every box in `boxes`.
2. Loads `structClauses K d` followed by `boxes.map (boxNatClauseOf ...)` into `Trie4` starting at ID `1`.
3. Runs `checkRUPSteps` (with single-`ℕ` bitmask assignment) to derive the empty clause `[]`. -/
def checkRUPCert (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ)
    (boxes : List BoxNat) (steps : List (RUPClause × List ℕ)) : Bool :=
  decide (0 < Q0) &&
  boxes.all (checkBoxNatValid K base Q0) &&
  let boxCls := boxes.map (boxNatClauseOf K base d)
  let (db, nextId) := loadClauses .empty 1 (structClauses K d ++ boxCls)
  checkRUPSteps db nextId steps

/-- **Soundness of `checkRUPCert` for arbitrary `base`** (using the `d(d - 1)` symmetry lemmas
`witnessFreeLiftBase_diag_shift` and `witnessFreeLiftBase_unit_smul`):
if `d` is prime, `d ∣ K + 1`, `Nat.Coprime (base 0) d`, and `checkRUPCert K base d Q0 boxes steps = true`,
then every `WitnessFreeLiftBase K Q d base m` with `Q ≥ Q₀` is `DiagLiftBase K d base m`. -/
theorem diagLiftBase_of_checkRUPCert {K d Q0 : ℕ} {base : Fin K → ℕ}
    (hK : 0 < K) (hd_prime : d.Prime) (hd : d ∣ K + 1)
    (hcop0 : Nat.Coprime (base ⟨0, hK⟩) d)
    {boxes : List BoxNat} {steps : List (RUPClause × List ℕ)}
    (hcert : checkRUPCert K base d Q0 boxes steps = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    DiagLiftBase K d base m := by
  unfold checkRUPCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨hQ0, hboxes⟩, hrup⟩ := hcert
  by_contra hnd
  obtain ⟨m₀, r, hr_pos, hm₀_bad, hm₀_lt, hm₀_r⟩ :=
    exists_normalized_base_of_not_diagLiftBase hK hd_prime hd hcop0 hQ0 hQ hm hnd
  have hall_orig : ∀ cl ∈ structClauses K d ++
      boxes.map (boxNatClauseOf K base d), clauseHolds m₀ cl := by
    intro cl hcl
    rcases List.mem_append.mp hcl with hs | hb
    · exact structClauses_valid hK hd_prime.pos hr_pos hm₀_lt hm₀_r cl hs
    · rw [List.mem_map] at hb
      obtain ⟨b, hb_mem, rfl⟩ := hb
      exact boxNatClauseOf_valid hd_prime.pos hm₀_bad (hboxes b hb_mem)
  have hdb : DBValid m₀ (loadClauses .empty 1
      (structClauses K d ++ boxes.map (boxNatClauseOf K base d))).1 :=
    loadClauses_valid _ .empty 1 (fun _ _ h => by simp [Trie4.get_empty] at h) hall_orig
  exact checkRUPSteps_sound steps _ _ hdb hrup

/-- Standard base `fun i => i.1 + 1` matching `CompositeTightOrbit`. -/
def stdBase (K : ℕ) : Fin K → ℕ := fun i => i.1 + 1

theorem witnessFreeLiftBase_std_of_witnessFreeLift {K Q d : ℕ} {m : Fin K → ℤ}
    (hm : WitnessFreeLift K Q d m) :
    WitnessFreeLiftBase K Q d (stdBase K) m := by
  have heq : liftVecBase Q (stdBase K) m = liftVec Q m := by
    funext i
    simp only [liftVecBase, liftVec, stdBase, Nat.cast_add, Nat.cast_one]
  unfold WitnessFreeLiftBase
  rwa [heq]

theorem diagLift_of_diagLiftBase_std {K d : ℕ} {m : Fin K → ℤ}
    (h : DiagLiftBase K d (stdBase K) m) :
    DiagLift K d m := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun i => ?_⟩
  simpa [stdBase, Nat.cast_add, Nat.cast_one] using hj i

/-- **Soundness of `checkRUPCert` for standard tight orbits** (`base i = i + 1`):
closes `DiagLift K d m` for any prime `d ∣ K + 1` and all `Q ≥ Q₀` in pure kernel Lean. -/
theorem diagLift_of_checkRUPCert {K d Q0 : ℕ}
    (hK : 0 < K) (hd_prime : d.Prime) (hd : d ∣ K + 1)
    {boxes : List BoxNat} {steps : List (RUPClause × List ℕ)}
    (hcert : checkRUPCert K (stdBase K) d Q0 boxes steps = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hcop0 : Nat.Coprime (stdBase K ⟨0, hK⟩) d := by simp [stdBase]
  exact diagLift_of_diagLiftBase_std
    (diagLiftBase_of_checkRUPCert hK hd_prime hd hcop0 hcert hQ
      (witnessFreeLiftBase_std_of_witnessFreeLift hm))

/-! ### §6  Static 8-Way Trie & Parallel-Chunked Range RUP Verifier (`Trie8` / `checkRUPRange`) -/

/-- Static 8-way trie keyed by `ℕ` (depth ≤ 6 for `< 262,144` clauses, zero insertion overhead
during kernel verification). -/
inductive Trie8 (α : Type) where
  | empty : Trie8 α
  | node : Option α →
      Trie8 α → Trie8 α → Trie8 α → Trie8 α →
      Trie8 α → Trie8 α → Trie8 α → Trie8 α → Trie8 α

def Trie8.get {α : Type} : Trie8 α → ℕ → Option α
  | .empty, _ => none
  | .node v c0 c1 c2 c3 c4 c5 c6 c7, k =>
    match Nat.beq k 0 with
    | true => v
    | false =>
      let q := Nat.div k 8
      match Nat.mod k 8 with
      | 0 => c0.get q
      | 1 => c1.get q
      | 2 => c2.get q
      | 3 => c3.get q
      | 4 => c4.get q
      | 5 => c5.get q
      | 6 => c6.get q
      | _ => c7.get q

/-- Prefix-validity invariant on a static clause database `db : Trie8 RUPClause`:
every clause stored at an ID `< bound` holds under `m₀`. -/
def DBPrefixValid {K d : ℕ} (m₀ : Fin K → Fin d) (db : Trie8 RUPClause) (bound : ℕ) : Prop :=
  ∀ id < bound, ∀ cl, db.get id = some cl → clauseHolds m₀ cl

/-- Follow RUP hints in a static `Trie8`, enforcing `h < bound` via direct `Nat.blt`
(zero typeclass dispatch). -/
def checkHints8Bound (db : Trie8 RUPClause) (bound : ℕ) (asgn : ℕ) : List ℕ → Bool
  | [] => false
  | h :: hs =>
    match Nat.blt h bound with
    | false => false
    | true =>
      match db.get h with
      | none => false
      | some cl =>
        match scanClause asgn cl 0 with
        | 0 => true
        | 1 => false
        | u + 2 => checkHints8Bound db bound (bitSet asgn (negLit u)) hs

/-- Check a contiguous range `[cur, cur + steps.length)` of derived RUP clauses in static `db`,
where each entry only stores its hint list (the clause itself is fetched from `db.get cur`). -/
def checkRUPRange (db : Trie8 RUPClause) (cur : ℕ) : List (List ℕ) → Bool
  | [] => true
  | hints :: rest =>
    match db.get cur with
    | none => false
    | some cl =>
      match checkHints8Bound db cur (assumeNegs cl 0) hints with
      | true => checkRUPRange db (Nat.add cur 1) rest
      | false => false

/-- Verify that `db.get (cur + j) = some cls[j]` for every clause in `cls`. -/
def checkOrigMatch (db : Trie8 RUPClause) (cur : ℕ) : List RUPClause → Bool
  | [] => true
  | cl :: rest =>
    (db.get cur == some cl) && checkOrigMatch db (cur + 1) rest

/-- Check original box validity and exact database match starting at ID `0`. -/
def checkStaticOrig (K : ℕ) (base : Fin K → ℕ) (d Q0 : ℕ)
    (db : Trie8 RUPClause) (boxes : List BoxNat) : Bool :=
  decide (0 < Q0) &&
  boxes.all (checkBoxNatValid K base Q0) &&
  checkOrigMatch db 0 (structClauses K d ++ boxes.map (boxNatClauseOf K base d))

private theorem checkHints8Bound_sound {K d : ℕ} {m₀ : Fin K → Fin d}
    {db : Trie8 RUPClause} {bound : ℕ} (hdb : DBPrefixValid m₀ db bound) :
    ∀ (hints : List ℕ) (asgn : ℕ),
      MaskValid m₀ asgn → checkHints8Bound db bound asgn hints = true → False
  | [], _, _, h => by simp [checkHints8Bound] at h
  | hId :: hs, asgn, ha, hchk => by
    unfold checkHints8Bound at hchk
    cases hblt : Nat.blt hId bound with
    | false => simp [hblt] at hchk
    | true =>
      have hlt : hId < bound := Nat.le_of_ble_eq_true hblt
      simp only [hblt] at hchk
      cases hget : db.get hId with
      | none => simp [hget] at hchk
      | some cl =>
        simp only [hget] at hchk
        have hcl : clauseHolds m₀ cl := hdb hId hlt cl hget
        obtain ⟨l₀, hl₀_mem, hl₀_true⟩ := hcl
        cases hsc : scanClause asgn cl 0 with
        | zero =>
          have hf := (scanClause_sound ha cl 0).1 hsc l₀ hl₀_mem
          rw [hl₀_true] at hf; cases hf
        | succ k' =>
          cases k' with
          | zero => simp [hsc] at hchk
          | succ u =>
            simp only [hsc] at hchk
            have hall : ∀ l ∈ cl, l ≠ u → litVal m₀ l = false := by
              rcases (scanClause_sound ha cl 0).2 u hsc with ⟨himp, _⟩ | ⟨_, hall⟩
              · omega
              · exact hall
            have hl₀_eq : l₀ = u := by
              by_contra hne
              have hf := hall l₀ hl₀_mem hne
              rw [hl₀_true] at hf; cases hf
            subst hl₀_eq
            have hneg_false : litVal m₀ (negLit l₀) = false := by
              rw [litVal_negLit, hl₀_true]; rfl
            exact checkHints8Bound_sound hdb hs (bitSet asgn (negLit l₀))
              (maskValid_bitSet ha hneg_false) hchk

/-- Soundness of a single `checkRUPRange` chunk: advances `DBPrefixValid` from `cur` to
`cur + steps.length`, allowing large RUP proofs to be verified in parallel across independent
Lean modules. -/
theorem checkRUPRange_sound {K d : ℕ} {m₀ : Fin K → Fin d} {db : Trie8 RUPClause} :
    ∀ (steps : List (List ℕ)) (cur : ℕ),
      DBPrefixValid m₀ db cur →
      checkRUPRange db cur steps = true →
      DBPrefixValid m₀ db (cur + steps.length)
  | [], cur, hprev, _ => by simpa using hprev
  | hints :: rest, cur, hprev, hchk => by
    unfold checkRUPRange at hchk
    cases hget : db.get cur with
    | none => simp [hget] at hchk
    | some cl =>
      simp only [hget] at hchk
      cases hh : checkHints8Bound db cur (assumeNegs cl 0) hints with
      | false => simp [hh] at hchk
      | true =>
        simp only [hh] at hchk
        have hcl : clauseHolds m₀ cl := by
          by_contra hnc
          have hall_false : ∀ l ∈ cl, litVal m₀ l = false := by
            intro l hl
            cases hv : litVal m₀ l with
            | false => rfl
            | true => exact (hnc ⟨l, hl, hv⟩).elim
          have ha : MaskValid m₀ (assumeNegs cl 0) :=
            maskValid_assumeNegs cl 0 (fun l h => by simp [bitHas_zero] at h) hall_false
          exact checkHints8Bound_sound hprev hints _ ha hh
        have hnext : DBPrefixValid m₀ db (cur + 1) := by
          intro id hid cl' hget'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hid with hlt | rfl
          · exact hprev id hlt cl' hget'
          · rw [hget] at hget'
            cases hget'
            exact hcl
        have hres := checkRUPRange_sound rest (cur + 1) hnext hchk
        have hlen : cur + 1 + rest.length = cur + (hints :: rest).length := by
          simp only [List.length_cons]; omega
        rwa [hlen] at hres

private theorem checkOrigMatch_sound {K d : ℕ} {m₀ : Fin K → Fin d} {db : Trie8 RUPClause} :
    ∀ (cls : List RUPClause) (cur : ℕ),
      DBPrefixValid m₀ db cur →
      (∀ cl ∈ cls, clauseHolds m₀ cl) →
      checkOrigMatch db cur cls = true →
      DBPrefixValid m₀ db (cur + cls.length)
  | [], cur, hprev, _, _ => by simpa using hprev
  | cl :: rest, cur, hprev, hall, hchk => by
    unfold checkOrigMatch at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have hnext : DBPrefixValid m₀ db (cur + 1) := by
      intro id hid cl' hget'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hid with hlt | rfl
      · exact hprev id hlt cl' hget'
      · rw [hchk.1] at hget'
        cases hget'
        exact hall cl List.mem_cons_self
    have hres := checkOrigMatch_sound rest (cur + 1) hnext
      (fun c hc => hall c (List.mem_cons_of_mem cl hc)) hchk.2
    have hlen : cur + 1 + rest.length = cur + (cl :: rest).length := by
      simp only [List.length_cons]; omega
    rwa [hlen] at hres

/-- Soundness of parallel-chunked static `Trie8` RUP proofs for arbitrary `base`. -/
theorem diagLiftBase_of_staticRUP {K d Q0 nOrig nTotal emptyId : ℕ} {base : Fin K → ℕ}
    (hK : 0 < K) (hd_prime : d.Prime) (hd : d ∣ K + 1)
    (hcop0 : Nat.Coprime (base ⟨0, hK⟩) d)
    {db : Trie8 RUPClause} {boxes : List BoxNat}
    (horig : checkStaticOrig K base d Q0 db boxes = true)
    (hnOrig : nOrig = (structClauses K d).length + boxes.length)
    (hchain : ∀ m₀ : Fin K → Fin d,
      DBPrefixValid m₀ db nOrig → DBPrefixValid m₀ db nTotal)
    (hempty_lt : emptyId < nTotal)
    (hempty_get : db.get emptyId = some [])
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLiftBase K Q d base m) :
    DiagLiftBase K d base m := by
  unfold checkStaticOrig at horig
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at horig
  obtain ⟨⟨hQ0, hboxes⟩, hmatch⟩ := horig
  by_contra hnd
  obtain ⟨m₀, r, hr_pos, hm₀_bad, hm₀_lt, hm₀_r⟩ :=
    exists_normalized_base_of_not_diagLiftBase hK hd_prime hd hcop0 hQ0 hQ hm hnd
  have hall_orig : ∀ cl ∈ structClauses K d ++
      boxes.map (boxNatClauseOf K base d), clauseHolds m₀ cl := by
    intro cl hcl
    rcases List.mem_append.mp hcl with hs | hb
    · exact structClauses_valid hK hd_prime.pos hr_pos hm₀_lt hm₀_r cl hs
    · rw [List.mem_map] at hb
      obtain ⟨b, hb_mem, rfl⟩ := hb
      exact boxNatClauseOf_valid hd_prime.pos hm₀_bad (hboxes b hb_mem)
  have hdb0 : DBPrefixValid m₀ db 0 := fun _ h => by omega
  have hdb_orig := checkOrigMatch_sound _ 0 hdb0 hall_orig hmatch
  have hlen : 0 + (structClauses K d ++ boxes.map (boxNatClauseOf K base d)).length = nOrig := by
    simp [hnOrig]
  rw [hlen] at hdb_orig
  have hdb_all := hchain m₀ hdb_orig
  obtain ⟨l, hl, _⟩ := hdb_all emptyId hempty_lt [] hempty_get
  cases hl

/-- Soundness of parallel-chunked static `Trie8` RUP proofs for standard tight orbits. -/
theorem diagLift_of_staticRUP {K d Q0 nOrig nTotal emptyId : ℕ}
    (hK : 0 < K) (hd_prime : d.Prime) (hd : d ∣ K + 1)
    {db : Trie8 RUPClause} {boxes : List BoxNat}
    (horig : checkStaticOrig K (stdBase K) d Q0 db boxes = true)
    (hnOrig : nOrig = (structClauses K d).length + boxes.length)
    (hchain : ∀ m₀ : Fin K → Fin d,
      DBPrefixValid m₀ db nOrig → DBPrefixValid m₀ db nTotal)
    (hempty_lt : emptyId < nTotal)
    (hempty_get : db.get emptyId = some [])
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hcop0 : Nat.Coprime (stdBase K ⟨0, hK⟩) d := by simp [stdBase]
  exact diagLift_of_diagLiftBase_std
    (diagLiftBase_of_staticRUP hK hd_prime hd hcop0 horig hnOrig hchain hempty_lt hempty_get hQ
      (witnessFreeLiftBase_std_of_witnessFreeLift hm))

end LonelyRunner.CompositeTight
