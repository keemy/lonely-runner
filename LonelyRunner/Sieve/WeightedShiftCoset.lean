module

public import LonelyRunner.Sieve.WeightedShiftC2

@[expose] public section

/-!
# Cyclic Coset-Shape Covering for Weighted Shift

Pure-kernel soundness proof for the cyclic coset-shape covering test (`ideas/COSET_SHAPE_WSHIFT.md`):
for any modulus `d ≥ 2` and exception speed `v₀`, the bad shifts `q ∈ {0, …, d - 1}`
at a real base time `t₀` are contained in a single translated coset mask `cosetMask n d v₀ a`
(`a < d / gcd(v₀, d)`). Consequently, if no choice of one translated mask per exception covers
all `d` bits `{0, …, d - 1}` (verified by the executable `cosetNoCover` checker), then some shift
`t₀ + q / d` is simultaneously good for all `n` runners.
-/

namespace LonelyRunner

/-- Single-bit predicate for the translated coset mask of exception speed `v` mod `d`:
true iff `q` falls in the circular interval of length `L = ⌈2h / (n + 1)⌉` starting at `a`
under `q ↦ (q * (v / g)) mod h`, where `g = gcd(v, d)` and `h = d / g`. -/
def cosetMaskBit (n d v a q : ℕ) : Bool :=
  let g := Nat.gcd v d
  let h := d / g
  let s := v / g
  let L := (2 * h - 1) / (n + 1) + 1
  decide (((q * s % h + h - a % h) % h) < L)

/-- `Nat` bitmask over `q ∈ {0, …, d - 1}` for exception speed `v` at translate `a`. -/
def cosetMask (n d v a : ℕ) : ℕ :=
  (List.range d).foldl
    (fun acc q => if cosetMaskBit n d v a q then acc ||| (1 <<< q) else acc) 0

/-- All `h = d / gcd(v, d)` translated coset masks for exception speed `v`. -/
def cosetMasks (n d v : ℕ) : List ℕ :=
  (List.range (d / Nat.gcd v d)).map (cosetMask n d v)

/-- One level of reachable bitwise-OR union masks (tail-recursive, deduplicated). -/
def cosetReachableStep (masks : List ℕ) (states : List ℕ) : List ℕ :=
  states.foldl (fun acc s =>
    masks.foldl (fun acc2 m =>
      let u := s ||| m
      if acc2.contains u then acc2 else u :: acc2) acc) []

/-- Recursive reachable-union covering check: returns `true` iff `full = 2^d - 1` is NOT reachable
from `states` by picking one translated mask per remaining exception in `vs`. -/
def cosetNoCoverAux (n d full : ℕ) : List ℕ → List ℕ → Bool
  | [], states => !states.contains full
  | [v], states =>
    let ms := cosetMasks n d v
    states.all fun s => ms.all fun m => (s ||| m) != full
  | v :: vs, states =>
    cosetNoCoverAux n d full vs (cosetReachableStep (cosetMasks n d v) states)

/-- Executable covering certificate: returns `true` iff the full mask `2^d - 1` is NOT reachable. -/
def cosetNoCover (n d : ℕ) (vs : List ℕ) : Bool :=
  cosetNoCoverAux n d (2 ^ d - 1) vs [0]

private theorem testBit_foldl_or (n d v a : ℕ) :
    ∀ (l : List ℕ) (acc k : ℕ),
      (l.foldl (fun s q => if cosetMaskBit n d v a q then s ||| (1 <<< q) else s) acc).testBit k =
        (acc.testBit k || (k ∈ l && cosetMaskBit n d v a k)) := by
  intro l
  induction l with
  | nil =>
    intro acc k
    simp
  | cons q qs ih =>
    intro acc k
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hbit : cosetMaskBit n d v a q = true
    · simp only [hbit, ite_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hkq : k = q
      · subst hkq
        simp [hbit]
      · have h1 : (decide (q ≤ k) && (1 : ℕ).testBit (k - q)) = false := by
          by_cases hle : q ≤ k
          · have hpos : k - q ≠ 0 := by omega
            have hlt : (1 : ℕ) < 2 ^ (k - q) := Nat.one_lt_two_pow hpos
            simp [hle, Nat.testBit_lt_two_pow hlt]
          · simp [hle]
        simp [hkq, h1]
    · have hbitF : cosetMaskBit n d v a q = false := Bool.eq_false_iff.mpr hbit
      simp only [hbitF, Bool.false_eq_true, ite_false]
      by_cases hkq : k = q
      · subst hkq
        simp [hbitF]
      · simp [hkq]

theorem testBit_cosetMask (n d v a k : ℕ) :
    (cosetMask n d v a).testBit k = (decide (k < d) && cosetMaskBit n d v a k) := by
  unfold cosetMask
  rw [testBit_foldl_or]
  simp [List.mem_range]

theorem cosetMask_lt_two_pow (n d v a : ℕ) : cosetMask n d v a < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [testBit_cosetMask]
  have : decide (k < d) = false := decide_eq_false (by omega)
  simp [this]

private theorem mem_foldl_or_insert {masks : List ℕ} {s : ℕ} :
    ∀ (acc : List ℕ) (x : ℕ), (x ∈ acc ∨ ∃ m ∈ masks, x = s ||| m) →
      x ∈ masks.foldl (fun acc2 m =>
        let u := s ||| m
        if acc2.contains u then acc2 else u :: acc2) acc := by
  induction masks with
  | nil =>
    intro acc x hx
    rcases hx with h | ⟨m, hm, _⟩
    · exact h
    · cases hm
  | cons m ms ih =>
    intro acc x hx
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : acc.contains (s ||| m) = true
    · simp only [hc, ite_true]
      rcases hx with h | ⟨m', hm', rfl⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact Or.inl (List.contains_iff_mem.mp hc)
        · exact Or.inr ⟨m', hm'', rfl⟩
    · simp only [hc, Bool.false_eq_true, ite_false]
      rcases hx with h | ⟨m', hm', rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr ⟨m', hm'', rfl⟩

private theorem mem_cosetReachableStep_aux {masks : List ℕ} :
    ∀ (states acc : List ℕ) (x : ℕ),
      (x ∈ acc ∨ ∃ s ∈ states, ∃ m ∈ masks, x = s ||| m) →
      x ∈ states.foldl (fun a s =>
        masks.foldl (fun a2 m =>
          let u := s ||| m
          if a2.contains u then a2 else u :: a2) a) acc := by
  intro states
  induction states with
  | nil =>
    intro acc x hx
    rcases hx with h | ⟨s, hs, _⟩
    · exact h
    · cases hs
  | cons s ss ih =>
    intro acc x hx
    simp only [List.foldl_cons]
    apply ih
    rcases hx with h | ⟨s', hs', m', hm', rfl⟩
    · exact Or.inl (mem_foldl_or_insert acc x (Or.inl h))
    · rcases List.mem_cons.mp hs' with rfl | hs''
      · exact Or.inl (mem_foldl_or_insert acc (s' ||| m') (Or.inr ⟨m', hm', rfl⟩))
      · exact Or.inr ⟨s', hs'', m', hm', rfl⟩

private theorem mem_cosetReachableStep {masks states : List ℕ} {s m : ℕ}
    (hs : s ∈ states) (hm : m ∈ masks) :
    (s ||| m) ∈ cosetReachableStep masks states :=
  mem_cosetReachableStep_aux states [] (s ||| m) (Or.inr ⟨s, hs, m, hm, rfl⟩)

private theorem foldl_or_ne_full_of_cosetNoCoverAux (n d full : ℕ) :
    ∀ (vs as : List ℕ) (hlen : as.length = vs.length),
      (∀ i (hi : i < vs.length), as[i]'(hlen ▸ hi) < d / Nat.gcd vs[i] d) →
      ∀ (states : List ℕ) (init : ℕ), init ∈ states →
      cosetNoCoverAux n d full vs states = true →
      (List.zipWith (cosetMask n d) vs as).foldl (· ||| ·) init ≠ full := by
  intro vs
  induction vs with
  | nil =>
    intro as hlen _ states init hinit hnc
    cases as with
    | nil =>
      simp only [cosetNoCoverAux, Bool.not_eq_true'] at hnc
      intro hEq
      have hmem : full ∈ states := hEq ▸ hinit
      have hct : states.contains full = true := List.contains_iff_mem.mpr hmem
      rw [hnc] at hct
      exact Bool.false_ne_true hct
    | cons _ _ => simp at hlen
  | cons v vs' ih =>
    intro as hlen hbound states init hinit hnc
    cases as with
    | nil => simp at hlen
    | cons a as' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ha : a < d / Nat.gcd v d := by
        have h0 := hbound 0 (by simp)
        simpa [List.getElem_cons_zero] using h0
      have hm : cosetMask n d v a ∈ cosetMasks n d v :=
        List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩
      cases vs' with
      | nil =>
        cases as' with
        | nil =>
          simp only [cosetNoCoverAux, List.all_eq_true, bne_iff_ne, ne_eq] at hnc
          simpa [List.zipWith_cons_cons] using hnc init hinit (cosetMask n d v a) hm
        | cons _ _ => simp at hlen
      | cons v2 vs2 =>
        simp only [cosetNoCoverAux] at hnc
        simp only [List.zipWith_cons_cons, List.foldl_cons]
        have hnext : (init ||| cosetMask n d v a) ∈ cosetReachableStep (cosetMasks n d v) states :=
          mem_cosetReachableStep hinit hm
        refine ih as' hlen ?_ (cosetReachableStep (cosetMasks n d v) states)
          (init ||| cosetMask n d v a) hnext hnc
        intro i hi
        have hi' := hbound (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simpa [List.getElem_cons_succ] using hi'

private theorem testBit_foldl_lor_eq_false {ms : List ℕ} {init k : ℕ}
    (h : (ms.foldl (· ||| ·) init).testBit k = false) :
    init.testBit k = false ∧ ∀ m ∈ ms, m.testBit k = false := by
  induction ms generalizing init with
  | nil => simpa using h
  | cons m ms' ih =>
    simp only [List.foldl_cons] at h
    have ⟨h1, h2⟩ := ih h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h1
    refine ⟨h1.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1.2
    · exact h2 x hx'

private theorem foldl_lor_lt_two_pow {ms : List ℕ} {init d : ℕ}
    (hinit : init < 2 ^ d) (hms : ∀ m ∈ ms, m < 2 ^ d) :
    ms.foldl (· ||| ·) init < 2 ^ d := by
  induction ms generalizing init with
  | nil => exact hinit
  | cons m ms' ih =>
    simp only [List.foldl_cons]
    refine ih ?_ (fun x hx => hms x (List.mem_cons_of_mem m hx))
    have hm : m < 2 ^ d := hms m (List.mem_cons_self ..)
    exact Nat.or_lt_two_pow hinit hm

/-- **Soundness of `cosetNoCover`:**
If `cosetNoCover n d vs = true`, then for every choice of translates `a_i < d / gcd(v_i, d)`,
there is some shift `q < d` outside every translated coset mask. -/
theorem cosetNoCover_sound {n d : ℕ} {vs : List ℕ}
    (hnc : cosetNoCover n d vs = true)
    (as : List ℕ) (hlen : as.length = vs.length)
    (hbound : ∀ i (hi : i < vs.length), as[i]'(hlen ▸ hi) < d / Nat.gcd vs[i] d) :
    ∃ q < d, ∀ i (hi : i < vs.length),
      cosetMaskBit n d vs[i] (as[i]'(hlen ▸ hi)) q = false := by
  set M := (List.zipWith (cosetMask n d) vs as).foldl (· ||| ·) 0
  have hM_ne : M ≠ 2 ^ d - 1 :=
    foldl_or_ne_full_of_cosetNoCoverAux n d (2 ^ d - 1) vs as hlen hbound [0] 0
      (List.mem_singleton_self 0) hnc
  have hM_lt : M < 2 ^ d := by
    refine foldl_lor_lt_two_pow (by positivity) fun m hm => ?_
    rw [List.mem_iff_getElem] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [List.getElem_zipWith]
    exact cosetMask_lt_two_pow n d _ _
  have hex : ∃ q < d, M.testBit q = false := by
    by_contra hall
    push Not at hall
    have hEq : M = 2 ^ d - 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hkd : k < d
      · have htrue : M.testBit k = true := by
          cases htk : M.testBit k
          · exact absurd htk (hall k hkd)
          · rfl
        rw [htrue, Nat.testBit_two_pow_sub_one, decide_eq_true hkd]
      · have hfalse : M.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hM_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hfalse, Nat.testBit_two_pow_sub_one, decide_eq_false hkd]
    exact hM_ne hEq
  obtain ⟨q, hqd, hqM⟩ := hex
  have hbits := (testBit_foldl_lor_eq_false hqM).2
  refine ⟨q, hqd, fun i hi => ?_⟩
  have hlen_zip : i < (List.zipWith (cosetMask n d) vs as).length := by
    simp [List.length_zipWith, hlen, hi]
  have hmem : cosetMask n d vs[i] (as[i]'(hlen ▸ hi)) ∈ List.zipWith (cosetMask n d) vs as := by
    rw [List.mem_iff_getElem]
    exact ⟨i, hlen_zip, by simp⟩
  have htb := hbits _ hmem
  rw [testBit_cosetMask, decide_eq_true hqd, Bool.true_and] at htb
  exact htb

/-- **Single-exception coset-mask containment:**
For `d ≥ 2`, `v₀ : ℕ`, and any real time `t₀ : ℝ`, there exists a translate `a < d / gcd(v₀, d)`
such that every shift `q` bad for `v₀` at `t₀ + q / d` satisfies `cosetMaskBit n d v₀ a q = true`. -/
theorem exists_translate_cosetMaskBit {n d v₀ : ℕ} (hd : 2 ≤ d) (t₀ : ℝ) :
    ∃ a < d / Nat.gcd v₀ d, ∀ q : ℕ,
      distToInt ((v₀ : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / ((n : ℝ) + 1) →
      cosetMaskBit n d v₀ a q = true := by
  set g : ℕ := Nat.gcd v₀ d
  set h : ℕ := d / g
  set s : ℕ := v₀ / g
  have hd_pos : 0 < d := by omega
  have hg_dvd_v : g ∣ v₀ := Nat.gcd_dvd_left v₀ d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right v₀ d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right v₀ hd_pos
  have hd_eq : d = g * h := (Nat.mul_div_cancel' hg_dvd_d).symm
  have hv_eq : v₀ = g * s := (Nat.mul_div_cancel' hg_dvd_v).symm
  have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  have hh_posR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hn1_posR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set y : ℝ := (v₀ : ℝ) * t₀
  set θ : ℝ := -(h : ℝ) * y
  set a_int : ℤ := ⌊θ - (h : ℝ) / ((n : ℝ) + 1)⌋ + 1
  set a : ℕ := (a_int % (h : ℤ)).toNat
  have ha_lt : a < h := by
    have hmod_nn : 0 ≤ a_int % (h : ℤ) := Int.emod_nonneg a_int (by omega)
    have hmod_lt : a_int % (h : ℤ) < (h : ℤ) := Int.emod_lt_of_pos a_int (by omega)
    omega
  refine ⟨a, ha_lt, fun q hbad => ?_⟩
  have hval : (v₀ : ℝ) * (t₀ + (q : ℝ) / d) = y + ((q * s : ℕ) : ℝ) / (h : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hhR : (h : ℝ) ≠ 0 := ne_of_gt hh_posR
    have hv_cast : (v₀ : ℝ) = (g : ℝ) * (s : ℝ) := by exact_mod_cast hv_eq
    have hd_cast : (d : ℝ) = (g : ℝ) * (h : ℝ) := by exact_mod_cast hd_eq
    dsimp only [y]
    rw [hv_cast, hd_cast]
    push_cast
    field_simp [hgR, hhR]
  rw [hval] at hbad
  set z : ℝ := y + ((q * s : ℕ) : ℝ) / (h : ℝ)
  have hex_m : ∃ m : ℤ, |z - (m : ℝ)| < (1 : ℝ) / ((n : ℝ) + 1) := by
    unfold distToInt at hbad
    rcases min_lt_iff.mp hbad with h1 | h2
    · refine ⟨⌊z⌋, ?_⟩
      rw [abs_lt]
      have hfr : Int.fract z = z - (⌊z⌋ : ℝ) := rfl
      have hnn : 0 ≤ Int.fract z := Int.fract_nonneg z
      constructor <;> linarith
    · refine ⟨⌊z⌋ + 1, ?_⟩
      rw [abs_lt]
      have hfr : Int.fract z = z - (⌊z⌋ : ℝ) := rfl
      have hlt1 : Int.fract z < 1 := Int.fract_lt_one z
      push_cast
      constructor <;> linarith
  obtain ⟨m, hm_abs⟩ := hex_m
  have hmul : |(h : ℝ) * (z - (m : ℝ))| < (h : ℝ) / ((n : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos hh_posR]
    calc (h : ℝ) * |z - (m : ℝ)|
        < (h : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left hm_abs hh_posR
      _ = (h : ℝ) / ((n : ℝ) + 1) := by ring
  have hsimp : (h : ℝ) * (z - (m : ℝ)) =
      ((q * s : ℕ) : ℝ) - ((m * (h : ℤ) : ℤ) : ℝ) - θ := by
    have hhR : (h : ℝ) ≠ 0 := ne_of_gt hh_posR
    dsimp only [z, θ]
    push_cast
    field_simp [hhR]
    ring
  rw [hsimp, abs_lt] at hmul
  have hlo : ((m * (h : ℤ) : ℤ) : ℝ) + (θ - (h : ℝ) / ((n : ℝ) + 1)) < ((q * s : ℕ) : ℝ) := by
    linarith [hmul.1]
  have hhi : ((q * s : ℕ) : ℝ) < ((m * (h : ℤ) : ℤ) : ℝ) + (θ + (h : ℝ) / ((n : ℝ) + 1)) := by
    linarith [hmul.2]
  have hfloor_lt : ⌊((m * (h : ℤ) : ℤ) : ℝ) + (θ - (h : ℝ) / ((n : ℝ) + 1))⌋ < ((q * s : ℕ) : ℤ) := by
    exact Int.floor_lt.mpr (by exact_mod_cast hlo)
  rw [Int.floor_intCast_add] at hfloor_lt
  have hge_int : m * (h : ℤ) + a_int ≤ ((q * s : ℕ) : ℤ) := by
    dsimp only [a_int]; omega
  set δ : ℕ := (((q * s : ℕ) : ℤ) - (m * (h : ℤ) + a_int)).toNat
  have hδ_eq : (δ : ℤ) = ((q * s : ℕ) : ℤ) - (m * (h : ℤ) + a_int) :=
    Int.toNat_of_nonneg (by omega)
  have ha_int_gt : θ - (h : ℝ) / ((n : ℝ) + 1) < (a_int : ℝ) := by
    dsimp only [a_int]
    push_cast
    exact Int.lt_floor_add_one _
  have hδ_ltR : (δ : ℝ) < 2 * (h : ℝ) / ((n : ℝ) + 1) := by
    have hδR : (δ : ℝ) = ((q * s : ℕ) : ℝ) - ((m * (h : ℤ) : ℤ) : ℝ) - (a_int : ℝ) := by
      have h1 : (δ : ℤ) = ((q * s : ℕ) : ℤ) - (m * (h : ℤ)) - a_int := by omega
      exact_mod_cast h1
    have h2div : 2 * (h : ℝ) / ((n : ℝ) + 1) = (h : ℝ) / ((n : ℝ) + 1) + (h : ℝ) / ((n : ℝ) + 1) := by
      ring
    linarith [hhi, ha_int_gt, hδR, h2div]
  have hδ_mul_lt : δ * (n + 1) < 2 * h := by
    have hR : ((δ * (n + 1) : ℕ) : ℝ) < ((2 * h : ℕ) : ℝ) := by
      push_cast
      have := (lt_div_iff₀ hn1_posR).mp hδ_ltR
      linarith
    exact_mod_cast hR
  have hδ_lt_L : δ < (2 * h - 1) / (n + 1) + 1 := by
    have hle : δ * (n + 1) ≤ 2 * h - 1 := by omega
    have hdiv : δ ≤ (2 * h - 1) / (n + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hle
    omega
  -- Relate `(q * s % h + h - a % h) % h` to `δ % h`.
  have ha_mod : a % h = a := Nat.mod_eq_of_lt ha_lt
  have ha_int_mod : (a : ℤ) = a_int % (h : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a_int (by omega))
  have hcong : (((q * s : ℕ) : ℤ) - (a : ℤ)) % (h : ℤ) = (δ : ℤ) % (h : ℤ) := by
    have h1 : ((q * s : ℕ) : ℤ) = m * (h : ℤ) + a_int + (δ : ℤ) := by omega
    rw [h1, ha_int_mod]
    have hsub : m * (h : ℤ) + a_int + (δ : ℤ) - a_int % (h : ℤ) =
        (m + a_int / (h : ℤ)) * (h : ℤ) + (δ : ℤ) := by
      have hdivmod := Int.mul_ediv_add_emod a_int (h : ℤ)
      linarith
    rw [hsub, Int.mul_add_emod_self_right]
  have hnat_mod : (q * s % h + h - a % h) % h = δ % h := by
    rw [ha_mod]
    have h_lhs_int : (((q * s % h + h - a) % h : ℕ) : ℤ) =
        (((q * s : ℕ) : ℤ) - (a : ℤ)) % (h : ℤ) := by
      have hsub_nn : a ≤ q * s % h + h := by omega
      rw [Int.natCast_emod, Nat.cast_sub hsub_nn, Nat.cast_add, Int.natCast_emod]
      have hdivmod := Int.mul_ediv_add_emod ((q * s : ℕ) : ℤ) (h : ℤ)
      have hrew : ((q * s : ℕ) : ℤ) - (a : ℤ) =
          (((q * s : ℕ) : ℤ) / (h : ℤ) - 1) * (h : ℤ) +
            (((q * s : ℕ) : ℤ) % (h : ℤ) + (h : ℤ) - (a : ℤ)) := by linarith
      rw [hrew, Int.mul_add_emod_self_right]
    have h_rhs_int : ((δ % h : ℕ) : ℤ) = (δ : ℤ) % (h : ℤ) := by exact_mod_cast rfl
    exact_mod_cast (h_lhs_int.trans (hcong.trans h_rhs_int.symm))
  unfold cosetMaskBit
  dsimp only [g, h, s] at hnat_mod hδ_lt_L ⊢
  rw [decide_eq_true_eq, hnat_mod]
  exact lt_of_le_of_lt (Nat.mod_le δ h) hδ_lt_L

/-- **Main Soundness Theorem (Cyclic Coset-Shape Weighted Shift):**
If `v : Fin n → ℕ` has injective positive speeds, `d ≥ 2`, `E = {i | ¬ d ∣ v i}`,
`vs` contains every exception speed `v i` (`i ∈ E`), `cosetNoCover n d vs = true`,
and `LonelyRunnerPosInt (n - |E|) (1 / (n - |E| + 1))` holds, then `HasLR v`. -/
theorem hasLR_of_cosetWeightedShift {n d : ℕ} (hd : 2 ≤ d)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (vs : List ℕ) (hvs : ∀ i : Fin n, ¬ d ∣ v i → v i ∈ vs)
    (hnc : cosetNoCover n d vs = true)
    (Hsmall : LonelyRunnerPosInt
      (n - (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card)
      ((1 : ℝ) / ((n - (Finset.univ.filter fun i : Fin n => ¬ d ∣ v i).card : ℕ) + 1))) :
    HasLR v := by
  classical
  set E : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ d ∣ v i
  set D : Finset (Fin n) := Finset.univ.filter fun i : Fin n => d ∣ v i
  have hDE_card : D.card + E.card = n := by
    have hdisj : Disjoint D E := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    have hunion : D ∪ E = Finset.univ := by
      ext i; simp only [D, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [em (d ∣ v i)]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hD_card : D.card = n - E.card := by omega
  let φ : Fin (n - E.card) ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let w : Fin (n - E.card) → ℕ := fun j => v (φ j).1
  have hw_inj : Function.Injective w := fun j₁ j₂ h =>
    φ.injective (Subtype.ext (hinj h))
  have hw_pos : ∀ j, 0 < w j := fun j => hpos (φ j).1
  obtain ⟨t₀, ht₀_pos, ht₀_gap⟩ := Hsmall w hw_inj hw_pos
  have hD_gap : ∀ i ∈ D, (1 : ℝ) / ((n : ℝ) + 1) ≤ distToInt ((v i : ℝ) * t₀) := by
    intro i hi
    have hle_gap : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / (((n - E.card : ℕ) : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hle : n - E.card ≤ n := Nat.sub_le n E.card
      have hleR : ((n - E.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    have hgi := ht₀_gap (φ.symm ⟨i, hi⟩)
    have hweq : w (φ.symm ⟨i, hi⟩) = v i := by
      dsimp only [w]; rw [Equiv.apply_symm_apply]
    rw [hweq] at hgi
    exact le_trans hle_gap hgi
  -- Choose one valid translate `a_j < d / gcd(vs[j], d)` for each `v₀ ∈ vs`.
  have hchoose : ∀ j : Fin vs.length,
      ∃ a < d / Nat.gcd vs[j] d, ∀ q : ℕ,
        distToInt ((vs[j] : ℝ) * (t₀ + (q : ℝ) / d)) < (1 : ℝ) / ((n : ℝ) + 1) →
        cosetMaskBit n d vs[j] a q = true :=
    fun j => exists_translate_cosetMaskBit hd t₀
  choose afunc hbound_f hbad_f using hchoose
  let as : List ℕ := List.ofFn afunc
  have hlen : as.length = vs.length := List.length_ofFn
  have hbound : ∀ i (hi : i < vs.length), as[i]'(hlen ▸ hi) < d / Nat.gcd vs[i] d := by
    intro i hi
    simpa [as] using hbound_f ⟨i, hi⟩
  obtain ⟨q, _hqd, hq_good⟩ := cosetNoCover_sound hnc as hlen hbound
  refine ⟨t₀ + (q : ℝ) / d, by positivity, fun i => ?_⟩
  by_cases hdi : d ∣ v i
  · obtain ⟨m, hm⟩ := hdi
    have hshift : (v i : ℝ) * (t₀ + (q : ℝ) / d) = (v i : ℝ) * t₀ + ((m * q : ℕ) : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [hm]; push_cast; field_simp [hd_ne]
    rw [hshift, distToInt_add_natCast]
    exact hD_gap i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨m, hm⟩⟩)
  · have hmem : v i ∈ vs := hvs i hdi
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hvj⟩ := hmem
    by_contra hlt
    push Not at hlt
    rw [← hvj] at hlt
    have htrue := hbad_f ⟨j, hj⟩ q hlt
    have hfalse := hq_good j hj
    simp only [as, List.getElem_ofFn] at hfalse
    exact absurd htrue (by simp [hfalse])

set_option maxRecDepth 8192 in
/-- Concrete kernel verification on the `d = 24` row `(8, 6, 4, 9, 1)` at `n = 19` (`k = 20`)
from `ideas/COSET_SHAPE_WSHIFT.md` (stock capacity = 24, yet no covering of `Z/24Z` exists). -/
theorem cosetNoCover_k20_d24_example :
    cosetNoCover 19 24 [8, 6, 4, 9, 1] = true := by
  decide

#print axioms hasLR_of_cosetWeightedShift
#print axioms cosetNoCover_k20_d24_example

end LonelyRunner
