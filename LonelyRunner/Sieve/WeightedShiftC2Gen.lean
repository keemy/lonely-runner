module

public import LonelyRunner.Sieve.WeightedShiftC2

@[expose] public section

/-!
# General-`n` Binary-Lift Tight-Orbit Kill (`WeightedShiftC2Gen`)

Generalizes Toner's Prop C.2 binary-lift tight-orbit elimination and Lemma C.3 weighted-shift
pruning (`WeightedShiftC2`, originally specialized to `k = 19`, `n = 18`) to arbitrary `n ≥ 2`
and odd prime `K = n + 1`:

* **Executable General-`n` Checker (`isGcdObstructionGen`, `isUnitMultGen`, `isKilledGen`,
  `dfsLiftGen`, `c2StepGen`, `c2StagesGen`, `c2CertGen`):**
  Parameterizes `c2Cert` by `(n p j : ℕ)` and `useW : Bool`, using `badMask (n + 1)` and
  `isWeightedShiftBool n`.
* **General Soundness (`c2_tight_orbit_kill_gen`, `no_stageImproper_of_c2_stage`,
  `dvd_speedProd_of_c2_stage`):**
  For any `n ≥ 2`, prime `K = n + 1`, prime `p > n + 1`, and `n * (n + 1) < 2 ^ j * p`,
  `c2CertGen n p j useW = true` kills the tight orbit at level `2 ^ j * (n + 1)` and bridges
  stage-1 tight-orbit certificates (`isStageImproper useW ell p u → inTightOrbit (n + 1) p u`)
  to `p ∣ speedProd v`.
* **Pure-Kernel `by decide` Prime Checks (`k = 7, 11, 13, 17`):**
  Zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`) and Toner's Prop C.2 / Lemma C.3 (Zenodo `23552885`).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Executable General-`n` C.2 Checker -/

/-- GCD obstruction check for an `n`-tuple (`n ≥ 1`) at modulus `M` (when `2 ∣ M`). -/
def isGcdObstructionGen (n M : ℕ) (w : List ℕ) : Bool :=
  decide (0 < n) &&
  decide (M % 2 == 0) &&
  decide (w.countP (fun x => x % 2 != 0) ≤ 1)

/-- Leaf kill predicate for `n` coordinates: GCD obstruction, or (if `useW`) weighted shift
at level `L`. -/
def isKilledGen (n L M : ℕ) (useW : Bool) (w : List ℕ) : Bool :=
  isGcdObstructionGen n M w || (useW && isWeightedShiftBool n L w)

/-- Bitmask-pruned DFS over binary lifts `base[i] + {0, half}` for general `n`. -/
def dfsLiftGen (n fullMask half : ℕ) (useW : Bool) (L M : ℕ) :
    List ℕ → List (ℕ × ℕ) → List ℕ → ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | [], _, _, cov, revAcc, acc =>
    if cov == fullMask then
      let w := revAcc.reverse
      if isKilledGen n L M useW w then acc else w :: acc
    else acc
  | x :: xs, (m0, m1) :: os, s_cur :: ss, cov, revAcc, acc =>
    if (cov ||| s_cur) != fullMask then acc
    else
      let acc1 := dfsLiftGen n fullMask half useW L M xs os ss (cov ||| m0) (x :: revAcc) acc
      dfsLiftGen n fullMask half useW L M xs os ss (cov ||| m1) ((x + half) :: revAcc) acc1
  | _, _, _, _, _, acc => acc

/-- One binary-lift step from level `2^m` to `2^(m+1)` for `n` moving runners (`K = n + 1`). -/
def c2StepGen (n p m : ℕ) (useW : Bool) (cur : List (List ℕ)) : List (List ℕ) :=
  let L := 2 ^ m
  let half := L * p
  let M := 2 * half
  let full := (1 <<< M) - 1
  cur.foldl (fun acc base =>
    let opts := base.map fun x => (badMask (n + 1) M x, badMask (n + 1) M (x + half))
    let suf := mkSuffix opts
    dfsLiftGen n full half useW (2 * L) M base opts suf 0 [] acc
  ) []

/-- Incremental survivor list `S_m` at level `2^m` (`S_0 = [[1, …, n]]`). -/
def c2StagesGen (n p : ℕ) (useW : Bool) : ℕ → List (List ℕ)
  | 0 => [List.range' 1 n]
  | m + 1 => c2StepGen n p m useW (c2StagesGen n p useW m)

/-- Check that `w` has the form `B * (i + 1) mod (L * p)` with `Nat.Coprime B L` and `B % p = 1`. -/
def isUnitMultGen (n L p : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => false
  | B :: _ =>
    decide (Nat.gcd B L == 1) &&
    decide (B % p == 1) &&
    (List.finRange n).all fun i => decide (w.getD i.val 0 == (B * (i.val + 1)) % (L * p))

/-- **General executable C.2 certificate:** verifies `2 ≤ n`, `n < p`, and that every
non-excluded improper lift of `[1, …, n]` to level `2^j` is a unit multiple
`B * (1, …, n) mod (2^j * p)` with `Nat.Coprime B (2^j * p)` and `B % p = 1`. -/
def c2CertGen (n p j : ℕ) (useW : Bool) : Bool :=
  decide (2 ≤ n) &&
  decide (n < p) &&
  (c2StagesGen n p useW j).all (isUnitMultGen n (2 ^ j) p)

/-! ### General-`n` Soundness of `c2CertGen` -/

theorem isGcdObstructionGen_sound {n M : ℕ} {u : Fin n → ℕ}
    (h : isGcdObstructionGen n M ((List.finRange n).map u) = true) :
    ∃ i : Fin n, Nat.gcd (gcdExcept u i) M ≠ 1 := by
  unfold isGcdObstructionGen at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hn, hM2⟩, hcnt⟩ := h
  have h2M : 2 ∣ M := Nat.dvd_of_mod_eq_zero hM2
  set O : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ 2 ∣ u i
  have hO_card : O.card ≤ 1 := by
    have hcount : ((List.finRange n).map u).countP (fun x => x % 2 != 0) =
        (List.finRange n).countP (fun i => u i % 2 != 0) := by
      rw [List.countP_map]; rfl
    have hO_eq : O.card = (List.finRange n).countP (fun i => u i % 2 != 0) := by
      have hfin : O = ((List.finRange n).filter fun i => u i % 2 != 0).toFinset := by
        ext i
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, List.mem_finRange, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
      rw [hfin, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
        ← List.countP_eq_length_filter]
    rw [hO_eq, ← hcount]
    exact hcnt
  have hex : ∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → 2 ∣ u j := by
    by_cases h0 : O.card = 0
    · refine ⟨⟨0, hn⟩, fun j _ => ?_⟩
      by_contra hnd
      have hj : j ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩
      have hpos : 0 < O.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    · have h1 : O.card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      refine ⟨i₀, fun j hj => ?_⟩
      by_contra hnd
      have hjO : j ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩
      rw [hi₀, Finset.mem_singleton] at hjO
      exact hj hjO
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_⟩
  have hd_ge : 2 ∣ gcdExcept u i₀ := by
    refine Finset.dvd_gcd fun j hj => ?_
    rw [Finset.mem_erase] at hj
    exact hi₀ j hj.1
  have hd_gcd : 2 ∣ Nat.gcd (gcdExcept u i₀) M := Nat.dvd_gcd hd_ge h2M
  intro h1
  rw [h1] at hd_gcd
  omega

theorem sum_map_finRange_gen (n : ℕ) (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have huniv : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [← huniv, List.sum_toFinset g hnodup]

theorem weightedShiftCheckD_sound_gen {n d L p : ℕ} (hd : 2 ≤ d) (hdL : d ∣ L)
    {u : Fin n → ℕ}
    (h : weightedShiftCheckD n d ((List.finRange n).map u) = true) :
    hasWeightedShift n L p u := by
  unfold weightedShiftCheckD at h
  simp only [Bool.and_eq_true, List.any_map, List.any_eq_true, List.mem_finRange,
    true_and, Function.comp_apply, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨i₀, hi₀⟩, hsum_lt⟩ := h
  have hd_dvd : d ∣ L * p := hdL.mul_right p
  have hi₀_dvd : d ∣ u i₀ := Nat.dvd_of_mod_eq_zero hi₀
  have hsum_eq :
      (((List.finRange n).map u).map fun x =>
        if x % d = 0 then 0
        else
          let g := Nat.gcd x d
          g * ((2 * (d / g) - 1) / (n + 1) + 1)).sum =
      (Finset.univ.filter fun i : Fin n => ¬ d ∣ u i).sum fun i =>
        Nat.gcd (u i) d * ((2 * (d / Nat.gcd (u i) d) - 1) / (n + 1) + 1) := by
    rw [List.map_map, sum_map_finRange_gen]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hdi : d ∣ u i
    · have hm : u i % d = 0 := Nat.mod_eq_zero_of_dvd hdi
      simp [hdi, hm]
    · have hm : u i % d ≠ 0 := fun h0 => hdi (Nat.dvd_of_mod_eq_zero h0)
      simp [hdi, hm]
  rw [hsum_eq] at hsum_lt
  exact ⟨d, hd, hd_dvd, ⟨i₀, hi₀_dvd⟩, hsum_lt⟩

theorem isWeightedShiftBoolAux_sound_gen {n d L p fuel : ℕ}
    (hd : 2 ≤ d) (hd_pow : ∃ k, d = 2 ^ k) (hL_pow : ∃ m, L = 2 ^ m)
    {u : Fin n → ℕ}
    (h : isWeightedShiftBoolAux n d L ((List.finRange n).map u) fuel = true) :
    hasWeightedShift n L p u := by
  induction fuel generalizing d with
  | zero => simp [isWeightedShiftBoolAux] at h
  | succ fuel ih =>
    unfold isWeightedShiftBoolAux at h
    split_ifs at h with hlt hchk
    · have hd_le : d ≤ L := Nat.le_of_not_lt hlt
      obtain ⟨k, rfl⟩ := hd_pow
      obtain ⟨m, rfl⟩ := hL_pow
      have hkm : k ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hd_le
      exact weightedShiftCheckD_sound_gen hd (Nat.pow_dvd_pow 2 hkm) hchk
    · obtain ⟨k, rfl⟩ := hd_pow
      refine ih (by omega) ⟨k + 1, by ring⟩ h

theorem isWeightedShiftBool_sound_gen {n m p : ℕ} {u : Fin n → ℕ}
    (h : isWeightedShiftBool n (2 ^ m) ((List.finRange n).map u) = true) :
    hasWeightedShift n (2 ^ m) p u :=
  isWeightedShiftBoolAux_sound_gen (by omega) ⟨2, rfl⟩ ⟨m, rfl⟩ h

theorem isKilledGen_sound {n m p : ℕ} {useW : Bool} {u : Fin n → ℕ}
    (h : isKilledGen n (2 ^ m) (2 ^ m * p) useW ((List.finRange n).map u) = true) :
    isStageProper useW (2 ^ m) p u := by
  unfold isKilledGen at h
  rw [Bool.or_eq_true] at h
  rcases h with hgcd | hws
  · exact isStageProper_of_extProper (Or.inl (Or.inl (isGcdObstructionGen_sound hgcd)))
  · cases useW
    · simp at hws
    · simp only [Bool.true_and] at hws
      exact Or.inr (isWeightedShiftBool_sound_gen hws)

theorem subset_dfsLiftGen {n fullMask half : ℕ} {useW : Bool} {L M : ℕ}
    (base_rem : List ℕ) (opts_rem : List (ℕ × ℕ)) (suf_rem : List ℕ)
    (cov : ℕ) (revAcc : List ℕ) (acc : List (List ℕ)) :
    ∀ x ∈ acc, x ∈ dfsLiftGen n fullMask half useW L M base_rem opts_rem suf_rem cov revAcc acc := by
  induction base_rem generalizing opts_rem suf_rem cov revAcc acc with
  | nil =>
    intro z hz
    cases opts_rem <;> cases suf_rem <;> simp only [dfsLiftGen]
    · split_ifs <;> simp [hz]
    · split_ifs <;> simp [hz]
    · split_ifs <;> simp [hz]
    · split_ifs <;> simp [hz]
  | cons x xs ih =>
    intro z hz
    cases opts_rem with
    | nil => simp [dfsLiftGen, hz]
    | cons p os =>
      cases suf_rem with
      | nil => simp [dfsLiftGen, hz]
      | cons s ss =>
        simp only [dfsLiftGen]
        split_ifs
        · exact hz
        · exact ih os ss (cov ||| p.2) ((x + half) :: revAcc)
            (dfsLiftGen n fullMask half useW L M xs os ss (cov ||| p.1) (x :: revAcc) acc) z
            (ih os ss (cov ||| p.1) (x :: revAcc) acc z hz)

theorem mem_dfsLiftGen {n half : ℕ} {useW : Bool} {L M : ℕ}
    (base_rem tail : List ℕ) (cov : ℕ) (revAcc : List ℕ) (acc : List (List ℕ))
    (hlen : tail.length = base_rem.length)
    (hlift : ∀ k (hk : k < tail.length),
      tail[k] = base_rem[k]'(hlen ▸ hk) ∨ tail[k] = base_rem[k]'(hlen ▸ hk) + half)
    (hcov_ge : ∀ t, M ≤ t → cov.testBit t = false)
    (hcov_lt : ∀ t, t < M → cov.testBit t = true ∨
      ∃ (k : ℕ) (hk : k < tail.length), (badMask (n + 1) M tail[k]).testBit t = true)
    (hnotkill : isKilledGen n L M useW (revAcc.reverse ++ tail) = false) :
    revAcc.reverse ++ tail ∈
      dfsLiftGen n ((1 <<< M) - 1) half useW L M base_rem
        (base_rem.map fun x => (badMask (n + 1) M x, badMask (n + 1) M (x + half)))
        (mkSuffix (base_rem.map fun x => (badMask (n + 1) M x, badMask (n + 1) M (x + half))))
        cov revAcc acc := by
  induction base_rem generalizing tail cov revAcc acc with
  | nil =>
    cases tail with
    | nil =>
      simp only [dfsLiftGen, List.append_nil]
      have hcov_eq : cov = (1 <<< M) - 1 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [testBit_fullMask]
        by_cases ht : t < M
        · simp only [ht, decide_true]
          rcases hcov_lt t ht with h1 | ⟨k, hk, _⟩
          · exact h1
          · simp at hk
        · have hge : M ≤ t := Nat.le_of_not_lt ht
          simp only [ht, decide_false]
          exact hcov_ge t hge
      have hnotkill' : isKilledGen n L M useW revAcc.reverse = false := by
        simpa using hnotkill
      simp [hcov_eq, hnotkill']
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases tail with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = xs.length := by simpa using hlen
      simp only [List.map_cons, mkSuffix, dfsLiftGen]
      set opts_xs := xs.map fun z => (badMask (n + 1) M z, badMask (n + 1) M (z + half))
      set suf_xs := mkSuffix opts_xs
      set s_cur := badMask (n + 1) M x ||| badMask (n + 1) M (x + half) ||| suf_xs.headD 0
      have hge_opts : ∀ q ∈ opts_xs, ∀ t, M ≤ t →
          q.1.testBit t = false ∧ q.2.testBit t = false := by
        intro q hq t ht
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨testBit_badMask_ge ht, testBit_badMask_ge ht⟩
      have hs_cur_ge : ∀ t, M ≤ t → s_cur.testBit t = false := by
        intro t ht
        dsimp only [s_cur]
        rw [Nat.testBit_or, Nat.testBit_or, testBit_badMask_ge ht, testBit_badMask_ge ht,
          testBit_mkSuffix_ge hge_opts ht]
        rfl
      have htail_in_scur : ∀ (base : List ℕ) (tl : List ℕ) (hl : tl.length = base.length),
          (∀ k (hk : k < tl.length),
            tl[k] = base[k]'(hl ▸ hk) ∨ tl[k] = base[k]'(hl ▸ hk) + half) →
          ∀ t k (hk : k < tl.length),
            (badMask (n + 1) M tl[k]).testBit t = true →
            ((mkSuffix (base.map fun z =>
              (badMask (n + 1) M z, badMask (n + 1) M (z + half)))).headD 0).testBit t = true := by
        intro base
        induction base with
        | nil =>
          intro tl hl _ t k hk
          cases tl with
          | nil => simp at hk
          | cons _ _ => simp at hl
        | cons b bs ihb =>
          intro tl hl hlf t k hk hbit
          cases tl with
          | nil => simp at hl
          | cons u us =>
            have hl' : us.length = bs.length := by simpa using hl
            change ((badMask (n + 1) M b ||| badMask (n + 1) M (b + half) |||
              (mkSuffix (bs.map fun z =>
                (badMask (n + 1) M z, badMask (n + 1) M (z + half)))).headD 0)).testBit t = true
            rw [Nat.testBit_or, Nat.testBit_or]
            cases k with
            | zero =>
              have hu := hlf 0 (by simp)
              simp only [List.getElem_cons_zero] at hu hbit
              rcases hu with rfl | rfl
              · simp [hbit]
              · simp [hbit]
            | succ k' =>
              have hk' : k' < us.length := by simpa using hk
              have hus : ∀ j (hj : j < us.length),
                  us[j] = bs[j]'(hl' ▸ hj) ∨ us[j] = bs[j]'(hl' ▸ hj) + half := fun j hj =>
                hlf (j + 1) (by simpa using hj)
              have ih_res := ihb us hl' hus t k' hk' (by simpa using hbit)
              rw [ih_res]
              simp
      have hnot_prune : cov ||| s_cur = (1 <<< M) - 1 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [testBit_fullMask, Nat.testBit_or]
        by_cases ht : t < M
        · simp only [ht, decide_true]
          rcases hcov_lt t ht with h1 | ⟨k, hk, hbit⟩
          · simp [h1]
          · have hs_bit := htail_in_scur (x :: xs) (y :: ys) hlen hlift t k hk hbit
            change s_cur.testBit t = true at hs_bit
            rw [hs_bit]
            simp
        · have hge : M ≤ t := Nat.le_of_not_lt ht
          simp only [ht, decide_false]
          rw [hcov_ge t hge, hs_cur_ge t hge]
          rfl
      have hcond_false : ((cov ||| s_cur) != (1 <<< M) - 1) = false := by
        simp [hnot_prune]
      rw [hcond_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlift_ys : ∀ k (hk : k < ys.length),
          ys[k] = xs[k]'(hlen' ▸ hk) ∨ ys[k] = xs[k]'(hlen' ▸ hk) + half :=
        fun k hk => hlift (k + 1) (by simpa using hk)
      have hhy := hlift 0 (by simp)
      simp only [List.getElem_cons_zero] at hhy
      have happend : ∀ z, (z :: revAcc).reverse ++ ys = revAcc.reverse ++ z :: ys := by
        intro z; simp [List.reverse_cons]
      rcases hhy with rfl | rfl
      · refine subset_dfsLiftGen xs opts_xs suf_xs (cov ||| badMask (n + 1) M (y + half))
          ((y + half) :: revAcc) _ _ ?_
        rw [← happend y]
        refine ih ys (cov ||| badMask (n + 1) M y) (y :: revAcc) acc hlen' hlift_ys ?_ ?_ ?_
        · intro t ht
          rw [Nat.testBit_or, hcov_ge t ht, testBit_badMask_ge ht]; rfl
        · intro t ht
          rcases hcov_lt t ht with h1 | ⟨k, hk, hbit⟩
          · left; rw [Nat.testBit_or, h1]; rfl
          · cases k with
            | zero =>
              left; rw [Nat.testBit_or]; simp at hbit; simp [hbit]
            | succ k' =>
              right; exact ⟨k', by simpa using hk, by simpa using hbit⟩
        · simpa [happend y] using hnotkill
      · rw [← happend (x + half)]
        refine ih ys (cov ||| badMask (n + 1) M (x + half)) ((x + half) :: revAcc) _
          hlen' hlift_ys ?_ ?_ ?_
        · intro t ht
          rw [Nat.testBit_or, hcov_ge t ht, testBit_badMask_ge ht]; rfl
        · intro t ht
          rcases hcov_lt t ht with h1 | ⟨k, hk, hbit⟩
          · left; rw [Nat.testBit_or, h1]; rfl
          · cases k with
            | zero =>
              left; rw [Nat.testBit_or]; simp at hbit; simp [hbit]
            | succ k' =>
              right; exact ⟨k', by simpa using hk, by simpa using hbit⟩
        · simpa [happend (x + half)] using hnotkill

theorem mem_c2StagesGen_of_stageImproper {n p : ℕ} {useW : Bool} (hp : n < p) :
    ∀ m (u : Fin n → ℕ),
      isStageImproper useW (2 ^ m) p u →
      (∀ i : Fin n, u i % p = i.val + 1) →
      (List.finRange n).map u ∈ c2StagesGen n p useW m := by
  intro m
  induction m with
  | zero =>
    intro u hu hu_p
    have himp := isImproper_of_isStageImproper hu
    have hu_eq : ∀ i : Fin n, u i = i.val + 1 := by
      intro i
      have hlt : u i < p := by simpa using (himp.1 i).1
      rw [← hu_p i, Nat.mod_eq_of_lt hlt]
    have hmap : (List.finRange n).map u = List.range' 1 n := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [hu_eq ⟨i, by simpa using h1⟩, add_comm]
    rw [hmap, c2StagesGen]
    simp
  | succ m ih =>
    intro u hu hu_p
    have hm_pos : 0 < 2 ^ m := pow_pos (by omega) m
    have hm1_pos : 0 < 2 ^ (m + 1) := pow_pos (by omega) (m + 1)
    have hp_pos : 0 < p := by omega
    have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ m)
    let v : Fin n → ℕ := fun i => u i % (2 ^ m * p)
    have hv : isStageImproper useW (2 ^ m) p v :=
      isStageImproper_of_dvd_level hm_pos hm1_pos hp_pos hdvd hu
    have hv_p : ∀ i : Fin n, v i % p = i.val + 1 := by
      intro i
      dsimp only [v]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p (2 ^ m)), hu_p i]
    have hv_mem : (List.finRange n).map v ∈ c2StagesGen n p useW m := ih v hv hv_p
    change (List.finRange n).map u ∈ c2StepGen n p m useW (c2StagesGen n p useW m)
    unfold c2StepGen
    set L := 2 ^ m
    set half := L * p
    set M := 2 * half
    have hM_eq : M = 2 ^ (m + 1) * p := by
      dsimp only [M, half, L]
      ring
    have h2L_eq : 2 * L = 2 ^ (m + 1) := by
      dsimp only [L]; ring
    have hnot_tw : ¬ hasTimeWitness (2 ^ (m + 1)) p u :=
      (isImproper_iff.mp (isImproper_of_isStageImproper hu)).2.2
    have hcov_lt : ∀ t, t < M → (0 : ℕ).testBit t = true ∨
        ∃ (k : ℕ) (hk : k < ((List.finRange n).map u).length),
          (badMask (n + 1) M ((List.finRange n).map u)[k]).testBit t = true := by
      intro t ht
      right
      have ht_lvl : t < 2 ^ (m + 1) * p := hM_eq ▸ ht
      have hbad : ∃ i : Fin n,
          distToInt ((t : ℝ) * u i / (2 ^ (m + 1) * p : ℕ)) < (1 : ℝ) / ((n : ℕ) + 1) := by
        by_contra hall
        push Not at hall
        exact hnot_tw ⟨t, ht_lvl, fun i => by simpa using hall i⟩
      obtain ⟨i, hi⟩ := hbad
      have hM_pos : 0 < M := by rw [hM_eq]; exact Nat.mul_pos hm1_pos hp_pos
      have hcast : ((t : ℝ) * (u i : ℝ) / (2 ^ (m + 1) * p : ℕ)) =
          (((t * u i : ℕ) : ℝ) / (M : ℕ)) := by
        rw [hM_eq]; push_cast; rfl
      rw [hcast] at hi
      have hnot_le : ¬ ((1 : ℝ) / ((n : ℕ) + 1) ≤ distToInt (((t * u i : ℕ) : ℝ) / (M : ℕ))) := by
        simpa using not_le_of_gt hi
      rw [le_distToInt_nat_div_iff n t (u i) M hM_pos] at hnot_le
      have hdist_lt : (n + 1) * min ((t * u i) % M) (M - (t * u i) % M) < M := by
        unfold distToIntNat at hnot_le; omega
      refine ⟨i.val, by simp [i.isLt], ?_⟩
      simp only [List.getElem_map, List.getElem_finRange]
      rw [testBit_badMask]
      simp [ht, hdist_lt]
    have hnot_kill : isKilledGen n (2 * L) M useW ([] ++ (List.finRange n).map u) = false := by
      simp only [List.nil_append]
      rw [h2L_eq, hM_eq]
      by_contra hkill
      have hkill_true :
          isKilledGen n (2 ^ (m + 1)) (2 ^ (m + 1) * p) useW ((List.finRange n).map u) = true := by
        cases hres :
          isKilledGen n (2 ^ (m + 1)) (2 ^ (m + 1) * p) useW ((List.finRange n).map u) <;>
          simp_all
      exact not_isStageImproper_of_proper (isKilledGen_sound hkill_true) hu
    have hlen : ((List.finRange n).map u).length = ((List.finRange n).map v).length := by simp
    have hlift : ∀ k (hk : k < ((List.finRange n).map u).length),
        ((List.finRange n).map u)[k] = ((List.finRange n).map v)[k]'(hlen ▸ hk) ∨
        ((List.finRange n).map u)[k] = ((List.finRange n).map v)[k]'(hlen ▸ hk) + half := by
      intro k hk
      have hkn : k < n := by simpa using hk
      let i : Fin n := ⟨k, hkn⟩
      simp only [List.getElem_map, List.getElem_finRange]
      change u i = v i ∨ u i = v i + half
      have hu_lt : u i < 2 * half := by
        have hlt := ((isImproper_of_isStageImproper hu).1 i).1
        rw [← hM_eq] at hlt
        exact hlt
      have hq_lt : u i / half < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm_pos hp_pos)).mpr (Nat.mul_comm 2 half ▸ hu_lt)
      have hdecomp : u i = half * (u i / half) + v i := (Nat.div_add_mod (u i) half).symm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq_lt) with h0 | h1
      · have hzero : u i / half = 0 := Nat.lt_one_iff.mp h0
        left; rw [hdecomp, hzero, mul_zero, zero_add]
      · right; rw [hdecomp, h1, mul_one, add_comm]
    let stepFn := fun (acc : List (List ℕ)) (base : List ℕ) =>
      let opts := base.map fun x => (badMask (n + 1) M x, badMask (n + 1) M (x + half))
      let suf := mkSuffix opts
      dfsLiftGen n ((1 <<< M) - 1) half useW (2 * L) M base opts suf 0 [] acc
    have hfold_mono : ∀ (l : List (List ℕ)) (init : List (List ℕ)),
        ∀ z ∈ init, z ∈ l.foldl stepFn init := by
      intro l
      induction l with
      | nil => intro init z hz; exact hz
      | cons b bs ihb =>
        intro init z hz
        apply ihb
        exact subset_dfsLiftGen b _ _ 0 [] init z hz
    have hfold_mem : ∀ (l : List (List ℕ)) (init : List (List ℕ)),
        (List.finRange n).map v ∈ l →
        (List.finRange n).map u ∈ l.foldl stepFn init := by
      intro l
      induction l with
      | nil => intro _ hmem; simp at hmem
      | cons b bs ihb =>
        intro init hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem_bs
        · dsimp only [List.foldl_cons]
          apply hfold_mono bs (stepFn init ((List.finRange n).map v))
          simpa [stepFn] using mem_dfsLiftGen ((List.finRange n).map v) ((List.finRange n).map u)
            0 [] init hlen hlift (fun _ _ => Nat.zero_testBit _) hcov_lt hnot_kill
        · exact ihb (stepFn init b) hmem_bs
    exact hfold_mem (c2StagesGen n p useW m) [] hv_mem

theorem c2CertGen_sound {n p j : ℕ} {useW : Bool} (hn : 2 ≤ n) (hp : n < p)
    (hcert : c2CertGen n p j useW = true) :
    ∀ u : Fin n → ℕ,
      isStageImproper useW (2 ^ j) p u →
      (∀ i : Fin n, u i % p = i.val + 1) →
      ∃ B : ℕ, Nat.Coprime B (2 ^ j * p) ∧ B % p = 1 ∧
        ∀ i : Fin n, u i = (B * (i.val + 1)) % (2 ^ j * p) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro u hu hu_p
  unfold c2CertGen at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  have hmem := mem_c2StagesGen_of_stageImproper hp j u hu hu_p
  have hum := hcert.2 ((List.finRange (n' + 1)).map u) hmem
  have hcons : (List.finRange (n' + 1)).map u =
      u ⟨0, Nat.zero_lt_succ n'⟩ :: (((List.finRange n').map Fin.succ).map u) := by
    rw [List.finRange_succ, List.map_cons]
    rfl
  rw [hcons] at hum
  unfold isUnitMultGen at hum
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hum
  obtain ⟨⟨hgcdL, hBp⟩, hcoords⟩ := hum
  refine ⟨u ⟨0, Nat.zero_lt_succ n'⟩, ?_, hBp, fun i => ?_⟩
  · have hcopL : Nat.Coprime (u ⟨0, Nat.zero_lt_succ n'⟩) (2 ^ j) :=
      Nat.coprime_iff_gcd_eq_one.mpr hgcdL
    have hcop_p : Nat.Coprime (u ⟨0, Nat.zero_lt_succ n'⟩) p := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : Nat.gcd (u ⟨0, Nat.zero_lt_succ n'⟩) p ∣ u ⟨0, Nat.zero_lt_succ n'⟩ % p :=
        (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)
      rw [hBp] at hdvd
      exact Nat.dvd_one.mp hdvd
    exact hcopL.mul_right hcop_p
  · have hci := hcoords i
    rw [← hcons] at hci
    have hget : ((List.finRange (n' + 1)).map u).getD i.val 0 = u i := by
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rwa [hget] at hci

/-- Normalize any tight-orbit improper tuple mod `p` to `u' i % p = i + 1` at arbitrary
level `ell` for general `n`. -/
theorem normalize_tightOrbit_stage_gen {useW : Bool} {n ell p c : ℕ}
    (hell : 0 < ell) (hp : Nat.Prime p) (hnp : n < p)
    (hcop_ell : Nat.Coprime ell p) (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool} {u : Fin n → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i))
    (hu : isStageImproper useW ell p u) :
    ∃ u' : Fin n → ℕ, isStageImproper useW ell p u' ∧
      ∀ i : Fin n, u' i % p = i.val + 1 := by
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨a, ha_cop, ha_one⟩ :=
    exists_unit_mul_mod_eq_one (ell := ell) (p := p) (x := c) hp1 hcop_ell hc
  let u1 := unitScale ell p a u
  have hu1 : isStageImproper useW ell p u1 :=
    isStageImproper_unitScale hell hp.pos ha_cop hu
  let flip : Fin n → Bool := fun j => ε (σ.symm j)
  let u2 := signFlip ell p flip u1
  have hu2 : isStageImproper useW ell p u2 := isStageImproper_signFlip flip hu1
  let u3 := u2 ∘ σ
  have hu3 : isStageImproper useW ell p u3 := isStageImproper_comp_perm σ hu2
  refine ⟨u3, hu3, fun i => ?_⟩
  have hi : i.val + 1 < p := by have := i.isLt; omega
  have hflip : flip (σ i) = ε i := by simp [flip]
  have hr0 : c * (i.val + 1) % p ≠ 0 := by
    intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    rcases hp.dvd_mul.mp hd with hdc | hik
    · exact hp.not_dvd_one (hc.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdc)
    · have : i.val + 1 = 0 := Nat.eq_zero_of_dvd_of_lt hik hi
      omega
  have hscale : (a * (c * (i.val + 1) % p)) % p = i.val + 1 := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, ha_one, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have hu1_B : ∀ j, inB ell p (u1 j) := (isImproper_of_isStageImproper hu1).1
  have hsf : signFlip ell p flip u1 (σ i) % p =
      if flip (σ i) then p - u1 (σ i) % p else u1 (σ i) % p := by
    unfold signFlip
    split_ifs with hf
    · exact sub_mod_prime (hu1_B (σ i))
    · rfl
  change signFlip ell p flip u1 (σ i) % p = i.val + 1
  rw [hsf, hflip, unitScale_mod_p u (σ i), horbit i]
  cases hε : ε i
  · simp only [tightSignedRes, Bool.false_eq_true, ↓reduceIte]
    exact hscale
  · simp only [tightSignedRes, ↓reduceIte]
    set r := c * (i.val + 1) % p
    have hrlt : r < p := Nat.mod_lt _ hp.pos
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hrmod : (p - r) % p = p - r := Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hrpos)
    have hane : (a * r) % p ≠ 0 := by
      have : (a * r) % p = i.val + 1 := hscale
      omega
    rw [hrmod, mul_neg_mod hp.pos (Nat.le_of_lt hrlt) hane]
    have : (a * r) % p = i.val + 1 := hscale
    rw [this]
    omega

/-- **General Toner Prop C.2 (Binary-Lift Tight-Orbit Kill for arbitrary `n ≥ 2`, prime `K = n + 1`):**
If `2 ≤ n`, `Nat.Prime (n + 1)`, `Nat.Prime p`, `n + 1 < p`, `n * (n + 1) < 2^j * p`, and
`c2CertGen n p j useW = true`, then no tuple in the tight orbit modulo `p` can be
`isStageImproper useW (2^j * (n + 1)) p`. -/
theorem c2_tight_orbit_kill_gen {useW : Bool} {n p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * (n + 1) < 2 ^ j * p)
    (hcert : c2CertGen n p j useW = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool} {u : Fin n → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isStageImproper useW (2 ^ j * (n + 1)) p u := by
  intro hu
  have : Fact (Nat.Prime (n + 1)) := ⟨hK⟩
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hell_pos : 0 < 2 ^ j * (n + 1) := Nat.mul_pos h2j_pos (by omega)
  have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
  have hcopK : Nat.Coprime (n + 1) p := (Nat.coprime_primes hK hp).mpr (by omega)
  have hcop_ell : Nat.Coprime (2 ^ j * (n + 1)) p := (hcop2.pow_left j).mul_left hcopK
  obtain ⟨u3, hu3, hu3_p⟩ :=
    normalize_tightOrbit_stage_gen hell_pos hp (by omega) hcop_ell hc horbit hu
  let v : Fin n → ℕ := fun i => u3 i % (2 ^ j * p)
  have hv : isStageImproper useW (2 ^ j) p v :=
    isStageImproper_of_dvd_level h2j_pos hell_pos hp.pos (dvd_mul_right (2 ^ j) (n + 1)) hu3
  have hv_p : ∀ i : Fin n, v i % p = i.val + 1 := fun i => by
    dsimp only [v]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p (2 ^ j)), hu3_p i]
  obtain ⟨B, hB_cop, _hB_p, hB_eq⟩ := c2CertGen_sound hn (by omega) hcert v hv hv_p
  have hM_ge2 : 2 ≤ 2 ^ j * p := by
    calc 2 ≤ p := by omega
      _ = 1 * p := (one_mul p).symm
      _ ≤ 2 ^ j * p := Nat.mul_le_mul_right p h2j_pos
  obtain ⟨a, ha_cop, ha_inv⟩ :=
    exists_unit_mul_mod_eq_one_composite (M := 2 ^ j * p) (ell := n + 1) (B := B)
      hM_ge2 (by omega) hB_cop
  have hmul_eq : (2 ^ j * (n + 1)) * p = (n + 1) * (2 ^ j * p) := by ring
  have ha_cop' : Nat.Coprime a ((2 ^ j * (n + 1)) * p) := by rwa [hmul_eq]
  let u4 := unitScale (2 ^ j * (n + 1)) p a u3
  have hu4 : isStageImproper useW (2 ^ j * (n + 1)) p u4 :=
    isStageImproper_unitScale hell_pos hp.pos ha_cop' hu3
  have hu4_mod : ∀ i : Fin ((n + 1) - 1), u4 i % (2 ^ j * p) = i.val + 1 := by
    intro i
    have hi : i.val + 1 < 2 ^ j * p := by
      have hi_lt : i.val < n := i.isLt
      have hnp : i.val + 1 < p := by omega
      calc i.val + 1 < p := hnp
        _ = 1 * p := (one_mul p).symm
        _ ≤ 2 ^ j * p := Nat.mul_le_mul_right p h2j_pos
    dsimp only [u4, unitScale]
    rw [hmul_eq, Nat.mod_mod_of_dvd _ (dvd_mul_left (2 ^ j * p) (n + 1))]
    rw [Nat.mul_mod, show u3 i % (2 ^ j * p) = (B * (i.val + 1)) % (2 ^ j * p) from hB_eq i]
    rw [← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (a * B), ha_inv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have hprop_K : isExtProper (n + 1) (2 ^ j * p) u4 :=
    tight_lifts_extProper_coprime (K := n + 1) (M := 2 ^ j * p) (by omega) hj hu4_mod
  have hprop_stage : isStageProper useW (2 ^ j * (n + 1)) p u4 :=
    (isStageProper_congr_level hmul_eq).mpr (isStageProper_of_extProper hprop_K)
  exact not_isStageImproper_of_proper hprop_stage hu4

/-- `c2_tight_orbit_kill_gen` specialized to `isExtImproper` (`useW = false`). -/
theorem c2_tight_orbit_kill_gen_ext {n p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * (n + 1) < 2 ^ j * p)
    (hcert : c2CertGen n p j false = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool} {u : Fin n → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isExtImproper (2 ^ j * (n + 1)) p u :=
  c2_tight_orbit_kill_gen hn hK hp hKp hj hcert hc horbit

/-- `c2_tight_orbit_kill_gen` specialized to `isWExtImproper` (`useW = true`). -/
theorem c2_tight_orbit_kill_gen_wExt {n p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * (n + 1) < 2 ^ j * p)
    (hcert : c2CertGen n p j true = true)
    {c : ℕ} (hc : Nat.Coprime c p)
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool} {u : Fin n → ℕ}
    (horbit : ∀ i, u (σ i) % p = tightSignedRes p c (i.val + 1) (ε i)) :
    ¬ isWExtImproper (2 ^ j * (n + 1)) p u :=
  c2_tight_orbit_kill_gen hn hK hp hKp hj hcert hc horbit

/-- **General stage-1 tight-orbit + C.2 emptiness:**
If every stage-improper tuple at level `ell` lies in the `K = n + 1` tight orbit mod `p`,
and `c2CertGen n p j useW = true` with `n * (n + 1) < 2^j * p`, then level
`Nat.lcm ell (2^j) * (n + 1)` has no stage-improper tuples. -/
theorem no_stageImproper_of_c2_stage {useW : Bool} {n ell p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * (n + 1) < 2 ^ j * p)
    (hell : 0 < ell) (hcert : c2CertGen n p j useW = true)
    (hstage : ∀ u : Fin n → ℕ,
      isStageImproper useW ell p u → inTightOrbit (n + 1) p u)
    (u : Fin n → ℕ) :
    ¬ isStageImproper useW (Nat.lcm ell (2 ^ j) * (n + 1)) p u := by
  intro hu
  have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hlcm_pos : 0 < Nat.lcm ell (2 ^ j) := Nat.lcm_pos hell h2j_pos
  have hfull_pos : 0 < Nat.lcm ell (2 ^ j) * (n + 1) := Nat.mul_pos hlcm_pos (by omega)
  have hdvd_ell : ell ∣ Nat.lcm ell (2 ^ j) * (n + 1) :=
    (Nat.dvd_lcm_left ell (2 ^ j)).trans (dvd_mul_right _ _)
  let u_ell : Fin n → ℕ := fun i => u i % (ell * p)
  have hu_ell : isStageImproper useW ell p u_ell :=
    isStageImproper_of_dvd_level hell hfull_pos hp.pos hdvd_ell hu
  obtain ⟨c, σ, ε, hc, horb⟩ := hstage u_ell hu_ell
  have hdvd_c2 : 2 ^ j * (n + 1) ∣ Nat.lcm ell (2 ^ j) * (n + 1) :=
    Nat.mul_dvd_mul_right (Nat.dvd_lcm_right ell (2 ^ j)) (n + 1)
  have hc2_pos : 0 < 2 ^ j * (n + 1) := Nat.mul_pos h2j_pos (by omega)
  let u_c2 : Fin n → ℕ := fun i => u i % ((2 ^ j * (n + 1)) * p)
  have hu_c2 : isStageImproper useW (2 ^ j * (n + 1)) p u_c2 :=
    isStageImproper_of_dvd_level hc2_pos hfull_pos hp.pos hdvd_c2 hu
  have horb_c2 : ∀ i : Fin n, u_c2 (σ i) % p = tightSignedRes p c (i.val + 1) (ε i) := by
    intro i
    have h1 : u_c2 (σ i) % p = u (σ i) % p :=
      Nat.mod_mod_of_dvd (u (σ i)) (dvd_mul_left p (2 ^ j * (n + 1)))
    have h2 : u_ell (σ i) % p = u (σ i) % p :=
      Nat.mod_mod_of_dvd (u (σ i)) (dvd_mul_left p ell)
    rw [h1, ← h2, horb i]
  exact c2_tight_orbit_kill_gen hn hK hp hKp hj hcert hc horb_c2 hu_c2

private theorem hasLR_fin2 {v : Fin 2 → ℕ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) : HasLR v := by
  have hne : v 0 ≠ v 1 := fun h => absurd (hinj h) (by decide)
  have hpair : ∀ {a b : ℕ}, 0 < a → a < b →
      ∃ t : ℝ, 0 < t ∧ (1 : ℝ) / 3 ≤ distToInt ((a : ℝ) * t) ∧
        (1 : ℝ) / 3 ≤ distToInt ((b : ℝ) * t) := by
    intro a b ha hab
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_trans ha hab)
    have habR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    by_cases h2 : b ≤ 2 * a
    · have h2R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast h2
      refine ⟨1 / (3 * (a : ℝ)), by positivity, ?_, ?_⟩
      · have h1 : (a : ℝ) * (1 / (3 * (a : ℝ))) = 1 / 3 := by field_simp
        rw [h1]
        exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
      · have hlo : ((0 : ℤ) : ℝ) + 1 / 3 ≤ (b : ℝ) * (1 / (3 * (a : ℝ))) := by
          rw [Int.cast_zero, zero_add, mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        have hhi : (b : ℝ) * (1 / (3 * (a : ℝ))) ≤ ((0 : ℤ) : ℝ) + 1 - 1 / 3 := by
          rw [Int.cast_zero, zero_add, mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        exact le_distToInt_of_mem_Icc 0 hlo hhi
    · have h2lt : 2 * a < b := Nat.lt_of_not_ge h2
      have h2R : 2 * (a : ℝ) < (b : ℝ) := by exact_mod_cast h2lt
      set u : ℝ := (b : ℝ) / (3 * (a : ℝ))
      set m : ℤ := ⌊u + 1 / 3⌋
      have hm_le : (m : ℝ) ≤ u + 1 / 3 := Int.floor_le _
      have hm_gt : u + 1 / 3 < (m : ℝ) + 1 := Int.lt_floor_add_one _
      by_cases hum : u ≤ (m : ℝ) + 1 / 3
      · refine ⟨((m : ℝ) + 1 / 3) / (b : ℝ), ?_, ?_, ?_⟩
        · have hu_pos : 0 < u := by positivity
          exact div_pos (by linarith) hbR
        · have heq : (a : ℝ) * (((m : ℝ) + 1 / 3) / (b : ℝ)) =
              ((m : ℝ) + 1 / 3) * ((a : ℝ) / (b : ℝ)) := by ring
          have hlo : ((0 : ℤ) : ℝ) + 1 / 3 ≤
              (a : ℝ) * (((m : ℝ) + 1 / 3) / (b : ℝ)) := by
            have hu1 : 1 / 3 ≤ u * ((a : ℝ) / (b : ℝ)) := by
              dsimp only [u]
              have : (b : ℝ) / (3 * (a : ℝ)) * ((a : ℝ) / (b : ℝ)) = 1 / 3 := by
                field_simp
              linarith
            have hab_nn : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
            have hmul : u * ((a : ℝ) / (b : ℝ)) ≤
                ((m : ℝ) + 1 / 3) * ((a : ℝ) / (b : ℝ)) :=
              mul_le_mul_of_nonneg_right hum hab_nn
            linarith
          have hhi : (a : ℝ) * (((m : ℝ) + 1 / 3) / (b : ℝ)) ≤
              ((0 : ℤ) : ℝ) + 1 - 1 / 3 := by
            have hm_bnd : (m : ℝ) + 1 / 3 ≤ u + 2 / 3 := by linarith
            have hab_nn : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
            have hmul : ((m : ℝ) + 1 / 3) * ((a : ℝ) / (b : ℝ)) ≤
                (u + 2 / 3) * ((a : ℝ) / (b : ℝ)) :=
              mul_le_mul_of_nonneg_right hm_bnd hab_nn
            have hexp : (u + 2 / 3) * ((a : ℝ) / (b : ℝ)) =
                1 / 3 + 2 / 3 * ((a : ℝ) / (b : ℝ)) := by
              dsimp only [u]; field_simp
            have hdiv_le : (a : ℝ) / (b : ℝ) ≤ 1 / 2 := (div_le_iff₀ hbR).mpr (by linarith)
            linarith
          exact le_distToInt_of_mem_Icc 0 hlo hhi
        · have heq : (b : ℝ) * (((m : ℝ) + 1 / 3) / (b : ℝ)) = (m : ℝ) + 1 / 3 := by
            field_simp
          rw [heq]
          exact le_distToInt_of_mem_Icc m (by linarith) (by linarith)
      · refine ⟨u / (b : ℝ), by positivity, ?_, ?_⟩
        · have heq : (a : ℝ) * (u / (b : ℝ)) = 1 / 3 := by
            dsimp only [u]; field_simp
          rw [heq]
          exact le_distToInt_of_mem_Icc 0 (by norm_num) (by norm_num)
        · have heq : (b : ℝ) * (u / (b : ℝ)) = u := by field_simp
          rw [heq]
          exact le_distToInt_of_mem_Icc m (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht, h0, h1⟩ := hpair (hpos 0) hlt
    refine ⟨t, ht, fun i => ?_⟩
    fin_cases i
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt ((v 0 : ℝ) * t); norm_num; exact h0
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt ((v 1 : ℝ) * t); norm_num; exact h1
  · obtain ⟨t, ht, h1, h0⟩ := hpair (hpos 1) hgt
    refine ⟨t, ht, fun i => ?_⟩
    fin_cases i
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt ((v 0 : ℝ) * t); norm_num; exact h0
    · change (1 : ℝ) / ((2 : ℕ) + 1) ≤ distToInt ((v 1 : ℝ) * t); norm_num; exact h1

/-- **General C.2 Prime Gate (`2 ≤ n`, odd prime `K = n + 1`):**
If every `isStageImproper useW ell p` tuple at level `ell` lies in the tight orbit mod `p`,
and `c2CertGen n p j useW = true` with `n * (n + 1) < 2^j * p`, then every injective positive
counterexample `v : Fin n → ℕ` satisfies `p ∣ speedProd v`. -/
theorem dvd_speedProd_of_c2_stage {useW : Bool} {n ell p j : ℕ}
    (hn : 2 ≤ n) (hK : Nat.Prime (n + 1)) (hp : Nat.Prime p)
    (hKp : n + 1 < p) (hj : n * (n + 1) < 2 ^ j * p)
    (hell : 0 < ell) (hcert : c2CertGen n p j useW = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hstage : ∀ u : Fin n → ℕ,
      isStageImproper useW ell p u → inTightOrbit (n + 1) p u)
    {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn3
  · exact absurd (hasLR_fin2 hinj hpos) hce
  · have h2j_pos : 0 < 2 ^ j := pow_pos (by omega) j
    have hfull_pos : 0 < Nat.lcm ell (2 ^ j) * (n + 1) :=
      Nat.mul_pos (Nat.lcm_pos hell h2j_pos) (by omega)
    have hno := no_stageImproper_of_c2_stage hn hK hp hKp hj hell hcert hstage
    cases useW
    · exact dvd_speedProd_of_not_hasLR_of_no_extImproper hn3 hfull_pos hp.pos hprev
        hno hinj hpos hce
    · exact dvd_speedProd_of_not_hasLR_of_no_wExtImproper hn3 hfull_pos hp.pos hprev
        hno hinj hpos hce

/-! ### Pure-Kernel `by decide` Prime Certifications (`k = 7, 11, 13, 17`) -/

/-! #### `k = 7` (`n = 6`, `K = 7`, `n * K = 42`) -/

theorem c2CertGen_6_31_1_false : c2CertGen 6 31 1 false = true := by decide +kernel
theorem c2CertGen_6_29_2_false : c2CertGen 6 29 2 false = true := by decide +kernel
theorem c2CertGen_6_37_2_false : c2CertGen 6 37 2 false = true := by decide +kernel
theorem c2CertGen_6_41_2_false : c2CertGen 6 41 2 false = true := by decide +kernel
theorem c2CertGen_6_23_3_false : c2CertGen 6 23 3 false = true := by decide +kernel
theorem c2CertGen_6_19_3_false : c2CertGen 6 19 3 false = true := by decide +kernel
theorem c2CertGen_6_17_3_true : c2CertGen 6 17 3 true = true := by decide +kernel

/-! #### `k = 11` (`n = 10`, `K = 11`, `n * K = 110`) -/

theorem c2CertGen_10_79_1_false : c2CertGen 10 79 1 false = true := by decide +kernel
theorem c2CertGen_10_101_1_false : c2CertGen 10 101 1 false = true := by decide +kernel
theorem c2CertGen_10_103_1_false : c2CertGen 10 103 1 false = true := by decide +kernel
theorem c2CertGen_10_107_1_false : c2CertGen 10 107 1 false = true := by decide +kernel
theorem c2CertGen_10_109_1_false : c2CertGen 10 109 1 false = true := by decide +kernel

theorem c2CertGen_10_53_2_false : c2CertGen 10 53 2 false = true := by decide +kernel
theorem c2CertGen_10_59_2_false : c2CertGen 10 59 2 false = true := by decide +kernel
theorem c2CertGen_10_71_2_false : c2CertGen 10 71 2 false = true := by decide +kernel
theorem c2CertGen_10_73_2_false : c2CertGen 10 73 2 false = true := by decide +kernel
theorem c2CertGen_10_83_2_false : c2CertGen 10 83 2 false = true := by decide +kernel
theorem c2CertGen_10_89_2_false : c2CertGen 10 89 2 false = true := by decide +kernel
theorem c2CertGen_10_97_2_false : c2CertGen 10 97 2 false = true := by decide +kernel

theorem c2CertGen_10_31_3_false : c2CertGen 10 31 3 false = true := by decide +kernel
theorem c2CertGen_10_37_3_false : c2CertGen 10 37 3 false = true := by decide +kernel
theorem c2CertGen_10_41_3_false : c2CertGen 10 41 3 false = true := by decide +kernel
theorem c2CertGen_10_43_3_false : c2CertGen 10 43 3 false = true := by decide +kernel
theorem c2CertGen_10_47_3_false : c2CertGen 10 47 3 false = true := by decide +kernel
theorem c2CertGen_10_61_3_false : c2CertGen 10 61 3 false = true := by decide +kernel
theorem c2CertGen_10_67_3_false : c2CertGen 10 67 3 false = true := by decide +kernel

/-! #### `k = 13` (`n = 12`, `K = 13`, `n * K = 156`) -/

theorem c2CertGen_12_97_1_false : c2CertGen 12 97 1 false = true := by decide +kernel
theorem c2CertGen_12_103_1_false : c2CertGen 12 103 1 false = true := by decide +kernel
theorem c2CertGen_12_107_1_false : c2CertGen 12 107 1 false = true := by decide +kernel
theorem c2CertGen_12_131_1_false : c2CertGen 12 131 1 false = true := by decide +kernel
theorem c2CertGen_12_139_1_false : c2CertGen 12 139 1 false = true := by decide +kernel
theorem c2CertGen_12_149_1_false : c2CertGen 12 149 1 false = true := by decide +kernel
theorem c2CertGen_12_151_1_false : c2CertGen 12 151 1 false = true := by decide +kernel

theorem c2CertGen_12_71_2_false : c2CertGen 12 71 2 false = true := by decide +kernel
theorem c2CertGen_12_73_2_false : c2CertGen 12 73 2 false = true := by decide +kernel
theorem c2CertGen_12_83_2_false : c2CertGen 12 83 2 false = true := by decide +kernel
theorem c2CertGen_12_89_2_false : c2CertGen 12 89 2 false = true := by decide +kernel
theorem c2CertGen_12_101_2_false : c2CertGen 12 101 2 false = true := by decide +kernel
theorem c2CertGen_12_109_2_false : c2CertGen 12 109 2 false = true := by decide +kernel
theorem c2CertGen_12_113_2_false : c2CertGen 12 113 2 false = true := by decide +kernel
theorem c2CertGen_12_127_2_false : c2CertGen 12 127 2 false = true := by decide +kernel
theorem c2CertGen_12_137_2_false : c2CertGen 12 137 2 false = true := by decide +kernel

theorem c2CertGen_12_43_3_true : c2CertGen 12 43 3 true = true := by decide +kernel
theorem c2CertGen_12_47_3_false : c2CertGen 12 47 3 false = true := by decide +kernel
theorem c2CertGen_12_53_3_true : c2CertGen 12 53 3 true = true := by decide +kernel
theorem c2CertGen_12_59_3_false : c2CertGen 12 59 3 false = true := by decide +kernel
theorem c2CertGen_12_61_3_false : c2CertGen 12 61 3 false = true := by decide +kernel
theorem c2CertGen_12_67_3_false : c2CertGen 12 67 3 false = true := by decide +kernel
theorem c2CertGen_12_79_3_true : c2CertGen 12 79 3 true = true := by decide +kernel

/-! #### `k = 17` (`n = 16`, `K = 17`, `n * K = 272`) -/

theorem c2CertGen_16_157_1_false : c2CertGen 16 157 1 false = true := by decide +kernel
theorem c2CertGen_16_173_1_false : c2CertGen 16 173 1 false = true := by decide +kernel
theorem c2CertGen_16_191_1_false : c2CertGen 16 191 1 false = true := by decide +kernel
theorem c2CertGen_16_193_1_false : c2CertGen 16 193 1 false = true := by decide +kernel
theorem c2CertGen_16_211_1_false : c2CertGen 16 211 1 false = true := by decide +kernel
theorem c2CertGen_16_223_1_false : c2CertGen 16 223 1 false = true := by decide +kernel
theorem c2CertGen_16_227_1_false : c2CertGen 16 227 1 false = true := by decide +kernel
theorem c2CertGen_16_229_1_false : c2CertGen 16 229 1 false = true := by decide +kernel
theorem c2CertGen_16_233_1_false : c2CertGen 16 233 1 false = true := by decide +kernel
theorem c2CertGen_16_239_1_false : c2CertGen 16 239 1 false = true := by decide +kernel
theorem c2CertGen_16_241_1_false : c2CertGen 16 241 1 false = true := by decide +kernel
theorem c2CertGen_16_257_1_false : c2CertGen 16 257 1 false = true := by decide +kernel
theorem c2CertGen_16_263_1_false : c2CertGen 16 263 1 false = true := by decide +kernel
theorem c2CertGen_16_269_1_false : c2CertGen 16 269 1 false = true := by decide +kernel
theorem c2CertGen_16_271_1_false : c2CertGen 16 271 1 false = true := by decide +kernel

theorem c2CertGen_16_97_2_false : c2CertGen 16 97 2 false = true := by decide +kernel
theorem c2CertGen_16_101_2_false : c2CertGen 16 101 2 false = true := by decide +kernel
theorem c2CertGen_16_103_2_true : c2CertGen 16 103 2 true = true := by decide +kernel
theorem c2CertGen_16_109_2_false : c2CertGen 16 109 2 false = true := by decide +kernel
theorem c2CertGen_16_113_2_false : c2CertGen 16 113 2 false = true := by decide +kernel
theorem c2CertGen_16_127_2_false : c2CertGen 16 127 2 false = true := by decide +kernel
theorem c2CertGen_16_131_2_false : c2CertGen 16 131 2 false = true := by decide +kernel
theorem c2CertGen_16_137_2_false : c2CertGen 16 137 2 false = true := by decide +kernel
theorem c2CertGen_16_139_2_false : c2CertGen 16 139 2 false = true := by decide +kernel
theorem c2CertGen_16_149_2_false : c2CertGen 16 149 2 false = true := by decide +kernel
theorem c2CertGen_16_151_2_false : c2CertGen 16 151 2 false = true := by decide +kernel
theorem c2CertGen_16_163_2_false : c2CertGen 16 163 2 false = true := by decide +kernel
theorem c2CertGen_16_167_2_false : c2CertGen 16 167 2 false = true := by decide +kernel
theorem c2CertGen_16_179_2_false : c2CertGen 16 179 2 false = true := by decide +kernel
theorem c2CertGen_16_181_2_false : c2CertGen 16 181 2 false = true := by decide +kernel
theorem c2CertGen_16_197_2_false : c2CertGen 16 197 2 false = true := by decide +kernel
theorem c2CertGen_16_199_2_false : c2CertGen 16 199 2 false = true := by decide +kernel
theorem c2CertGen_16_251_2_false : c2CertGen 16 251 2 false = true := by decide +kernel

theorem c2CertGen_16_83_3_false : c2CertGen 16 83 3 false = true := by decide +kernel
theorem c2CertGen_16_89_3_true : c2CertGen 16 89 3 true = true := by decide +kernel
theorem c2CertGen_16_107_3_false : c2CertGen 16 107 3 false = true := by decide +kernel

end LonelyRunner
