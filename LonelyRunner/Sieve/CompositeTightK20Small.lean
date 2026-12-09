module

public import LonelyRunner.Sieve.CompositeTightOrbit
public import LonelyRunner.Sieve.CompositeTightK20
public import LonelyRunner.Sieve.PrimeGate

@[expose] public section

/-!
# Band-1 Small-Modulus Analysis for `k = 20, p = 37` (`CompositeTightK20Small`)

Provides pure-kernel Lean 4 theorems (zero `sorry`, zero `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`) completely characterizing the Band-1 prime
`p = 37` at `k = 20` (`K = 19, N = 20 = 2^2 · 5`):

1. **Pure-kernel Band-1 level-1 uniqueness (`isTightLift_19_37_of_not_hasLR`):**
   Every counterexample `v : Fin 19 → ℕ` with `¬ HasLR v` and `¬ 37 ∣ speedProd v`
   is automatically a tight lift modulo `37` (`IsTightLift 19 37 (fun i => (v i : ℤ))`),
   discharging the `l1_covers = 1` level-1 search in pure kernel Lean with zero solver axiom.
2. **Pure-kernel divisibility gate (`dvd_37_of_not_hasLR_of_tightLift`):**
   Reduces `37 ∣ speedProd v` directly to a tight-lift closure at `Q = 37`.
3. **Exact obstructions to `HypTightH 19 37` and the `1 / (20 · 37)` grid:**
   * `not_diagLift_19_4_at_37` and `not_diagLift_19_5_at_37`: explicit non-diagonal
     witness-free lifts at both maximal prime-power factors `d = 4` (`G = 148`) and
     `d = 5` (`G = 185`), proving `not_hypTightH_19_37 : ¬ HypTightH 19 37`.
   * `exists_primitive_witnessFree_19_740`: explicit primitive tight lift modulo `37`
     that is witness-free on all `740` grid points of `1 / (20 · 37)` while passing
     `speedGcd = 1`, `few_exc` (`2` odd coordinates, `18` coordinates not divisible by `5`),
     and the `d = 4` weighted-shift rule.
-/

namespace LonelyRunner.CompositeTight

open scoped BigOperators

/-! ### §1  Pure-Kernel Grid Witness-Free Checker -/

/-- Exact integer check that `x : List ℕ` has a bad coordinate (`distToInt < 1/(K+1)`)
at every grid time `T / G` (`T ∈ {0, …, G - 1}`). -/
def checkWitnessFreeList (K G : ℕ) (x : List ℕ) : Bool :=
  (List.range G).all fun T =>
    x.any fun xi =>
      let r := (T * xi) % G
      min r (G - r) * (K + 1) < G

private theorem distToInt_nat_div_lt_of_min {K G r : ℕ} (hG : 0 < G)
    (hlt : min r (G - r) * (K + 1) < G) (hr : r < G) :
    distToInt ((r : ℝ) / (G : ℝ)) < 1 / ((K : ℝ) + 1) := by
  have hGR : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hK1R : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ≤ (r : ℝ) / (G : ℝ) := by positivity
  have h1 : (r : ℝ) / (G : ℝ) ≤ 1 := (div_le_one hGR).mpr (by exact_mod_cast hr.le)
  rw [distToInt_of_mem_Icc h0 h1]
  have hsub : 1 - (r : ℝ) / (G : ℝ) = ((G - r : ℕ) : ℝ) / (G : ℝ) := by
    rw [Nat.cast_sub hr.le, sub_div, div_self hGR.ne']
  rw [hsub]
  have hmin_div : min ((r : ℝ) / (G : ℝ)) (((G - r : ℕ) : ℝ) / (G : ℝ)) =
      ((min r (G - r) : ℕ) : ℝ) / (G : ℝ) := by
    rw [min_div_div_right hGR.le]
    congr 1
    exact (Nat.cast_min r (G - r)).symm
  rw [hmin_div, div_lt_div_iff₀ hGR hK1R, one_mul]
  have hltR : ((min r (G - r) * (K + 1) : ℕ) : ℝ) < (G : ℝ) := by exact_mod_cast hlt
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hltR
  exact hltR

theorem witnessFree_of_checkWitnessFreeList {K G : ℕ} (hG : 0 < G) {x : List ℕ}
    (hlen : x.length = K) (hchk : checkWitnessFreeList K G x = true)
    {w : Fin K → ℤ} (hw : ∀ i : Fin K, w i ≡ (x.getD i.1 0 : ℤ) [ZMOD (G : ℤ)]) :
    WitnessFree K G w := by
  rw [witnessFree_congr hG hw]
  intro T
  have hGZ : (0 : ℤ) < (G : ℤ) := by exact_mod_cast hG
  have hmod0 : 0 ≤ T % (G : ℤ) := Int.emod_nonneg T hGZ.ne'
  have hmodlt : T % (G : ℤ) < (G : ℤ) := Int.emod_lt_of_pos T hGZ
  set tNat : ℕ := (T % (G : ℤ)).toNat
  have htNat_lt : tNat < G := by omega
  have htNat_mod : (tNat : ℤ) ≡ T [ZMOD (G : ℤ)] := by
    show (tNat : ℤ) % (G : ℤ) = T % (G : ℤ)
    rw [Int.toNat_of_nonneg hmod0, Int.emod_emod]
  have hall := List.all_eq_true.mp hchk tNat (List.mem_range.mpr htNat_lt)
  obtain ⟨xi, hxi_mem, hxi_ok⟩ := List.any_eq_true.mp hall
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hxi_mem
  have hidx_K : idx < K := hlen ▸ hidx_lt
  refine ⟨⟨idx, hidx_K⟩, ?_⟩
  unfold BadAt
  have hget : x.getD idx 0 = xi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
  change distToInt (((T * (x.getD idx 0 : ℤ) : ℤ) : ℝ) / (G : ℝ)) < 1 / ((K : ℝ) + 1)
  rw [hget]
  set r : ℕ := (tNat * xi) % G
  have hr_lt : r < G := Nat.mod_lt _ hG
  have hlt : min r (G - r) * (K + 1) < G := of_decide_eq_true hxi_ok
  have hcongr : T * (xi : ℤ) ≡ (r : ℤ) [ZMOD (G : ℤ)] := by
    have h1 : T * (xi : ℤ) ≡ (tNat : ℤ) * (xi : ℤ) [ZMOD (G : ℤ)] :=
      htNat_mod.symm.mul_right (xi : ℤ)
    have h2 : (tNat : ℤ) * (xi : ℤ) ≡ (r : ℤ) [ZMOD (G : ℤ)] := by
      show ((tNat : ℤ) * (xi : ℤ)) % (G : ℤ) = (r : ℤ) % (G : ℤ)
      have : (tNat : ℤ) * (xi : ℤ) = ((tNat * xi : ℕ) : ℤ) := by push_cast; rfl
      rw [this, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_mod]
    exact h1.trans h2
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hcongr
  have hGR : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have hdiv : ((T * (xi : ℤ) : ℤ) : ℝ) / (G : ℝ) = (r : ℝ) / (G : ℝ) + ((-q : ℤ) : ℝ) := by
    have hqR : (r : ℝ) - ((T * (xi : ℤ) : ℤ) : ℝ) = (G : ℝ) * (q : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at this ⊢
      linarith
    have hqR' : ((T * (xi : ℤ) : ℤ) : ℝ) = (r : ℝ) + (G : ℝ) * ((-q : ℤ) : ℝ) := by
      push_cast at hqR ⊢; linarith
    rw [hqR', add_div, mul_div_cancel_left₀ _ hGR]
  rw [hdiv, distToInt_add_intCast]
  exact distToInt_nat_div_lt_of_min hG hlt hr_lt

/-! ### §2  Pure-Kernel Band-1 Level-1 Tight-Orbit Uniqueness (`k = 20, p = 37`) -/

/-- Natural-number folded residue class modulo `p` in `0 .. (p - 1) / 2`. -/
def band1Fold (p x : ℕ) : ℕ := min (x % p) (p - x % p)

private theorem band1Fold_pos_of_not_dvd {p x : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ x) :
    0 < band1Fold p x := by
  unfold band1Fold
  have hne : x % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hlt : x % p < p := Nat.mod_lt x hp
  omega

private theorem band1Fold_le_half {p x : ℕ} : band1Fold p x ≤ p / 2 := by
  unfold band1Fold
  omega

private theorem band1Fold_eq_iff {p x c : ℕ} (hc1 : 1 ≤ c) (hc2 : 2 * c < p) :
    band1Fold p x = c ↔ (x : ℤ) ≡ (c : ℤ) [ZMOD (p : ℤ)] ∨ (x : ℤ) ≡ -(c : ℤ) [ZMOD (p : ℤ)] := by
  unfold band1Fold
  have hp : 0 < p := by omega
  have hlt : x % p < p := Nat.mod_lt x hp
  constructor
  · intro h
    by_cases hle : x % p ≤ p - x % p
    · rw [min_eq_left hle] at h
      left
      show (x : ℤ) % (p : ℤ) = (c : ℤ) % (p : ℤ)
      rw [← Int.natCast_emod, ← Int.natCast_emod, h, Nat.mod_eq_of_lt (by omega)]
    · rw [min_eq_right (le_of_not_ge hle)] at h
      right
      refine Int.modEq_iff_dvd.mpr ⟨-((x / p : ℕ) : ℤ) - 1, ?_⟩
      have hdiv : p * (x / p) + x % p = x := Nat.div_add_mod x p
      have hmod : x % p = p - c := by omega
      have h1 : (p : ℤ) * ((x / p : ℕ) : ℤ) + ((p - c : ℕ) : ℤ) = (x : ℤ) := by
        exact_mod_cast (hmod ▸ hdiv)
      have h2 : ((p - c : ℕ) : ℤ) = (p : ℤ) - (c : ℤ) := Nat.cast_sub (by omega)
      linarith
  · intro h
    rcases h with hpos | hneg
    · have hmod : x % p = c := by
        have hZ : ((x % p : ℕ) : ℤ) = ((c % p : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod]; exact hpos
        have hN : x % p = c % p := Int.ofNat.inj hZ
        rwa [Nat.mod_eq_of_lt (show c < p by omega)] at hN
      rw [hmod]
      omega
    · have hmod : x % p = p - c := by
        have h1 : (x : ℤ) ≡ ((p - c : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          refine hneg.trans (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
          have : ((p - c : ℕ) : ℤ) = (p : ℤ) - (c : ℤ) := Nat.cast_sub (by omega)
          linarith
        have hZ : ((x % p : ℕ) : ℤ) = (((p - c) % p : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod]; exact h1
        have hN : x % p = (p - c) % p := Int.ofNat.inj hZ
        rwa [Nat.mod_eq_of_lt (show p - c < p by omega)] at hN
      rw [hmod]
      omega

/-- Band-1 surjectivity: if `p` is an odd prime with `p < 2 * (K + 1)`, and `v : Fin K → ℕ`
satisfies `¬ HasLR v` and `¬ p ∣ speedProd v`, then every folded class `c ∈ {1, …, (p - 1) / 2}`
is realized by some coordinate `v i`. -/
theorem exists_band1Fold_eq_of_not_hasLR {K p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hp_band : p < 2 * (K + 1)) {v : Fin K → ℕ}
    (hnd : ¬ p ∣ speedProd v) (hce : ¬ HasLR v) :
    ∀ c : ℕ, 1 ≤ c → c ≤ (p - 1) / 2 → ∃ i : Fin K, band1Fold p (v i) = c := by
  intro c hc1 hc2
  have hp_pos : 0 < p := hp.pos
  have hc_lt : c < p := by omega
  have hcop : Nat.Coprime c p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1 hc_lt)).symm
  -- Find `a ∈ {1, …, p - 1}` with `a * c ≡ 1 [MOD p]`
  obtain ⟨u, w, hu⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  set a : ℕ := (u % (p : ℤ)).toNat
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have ha0 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u hpZ.ne'
  have ha_lt : a < p := by
    have := Int.emod_lt_of_pos u hpZ
    omega
  have hac : (a : ℤ) * (c : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    have ha_mod : (a : ℤ) ≡ u [ZMOD (p : ℤ)] := by
      show (a : ℤ) % (p : ℤ) = u % (p : ℤ)
      rw [Int.toNat_of_nonneg ha0, Int.emod_emod]
    have h1 := ha_mod.mul_right (c : ℤ)
    have h2 : u * (c : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨w, ?_⟩
      linarith
    exact h1.trans h2
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0' : a = 0 := by omega
    rw [ha0'] at hac
    simp only [Nat.cast_zero, zero_mul] at hac
    have hd : (p : ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp hac.symm
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
    exact hp.ne_one (Nat.dvd_one.mp this)
  -- Since `¬ HasLR v`, time `t = a / p` has a bad coordinate `i`.
  have hap_pos : (0 : ℝ) < (a : ℝ) / (p : ℝ) := by positivity
  have hnot : ¬ ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ distToInt ((v i : ℝ) * ((a : ℝ) / (p : ℝ))) := by
    intro hall
    exact hce ⟨(a : ℝ) / (p : ℝ), hap_pos, hall⟩
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, ?_⟩
  have hnd_i : ¬ p ∣ v i := fun hd => hnd (dvd_speedProd hd)
  -- Show `min ((a * v i) % p) (p - (a * v i) % p) = 1`.
  have hmul_eq : (v i : ℝ) * ((a : ℝ) / (p : ℝ)) = (((a * v i : ℕ) : ℝ)) / (p : ℝ) := by
    push_cast; ring
  rw [hmul_eq] at hi
  set r : ℕ := (a * v i) % p
  have hr_lt : r < p := Nat.mod_lt _ hp_pos
  have hr_ne0 : r ≠ 0 := by
    intro h0
    have hd : p ∣ a * v i := Nat.dvd_of_mod_eq_zero h0
    rcases hp.dvd_mul.mp hd with hda | hdv
    · exact Nat.not_dvd_of_pos_of_lt ha_pos ha_lt hda
    · exact hnd_i hdv
  have hdist_eq : distToInt (((a * v i : ℕ) : ℝ) / (p : ℝ)) = distToInt ((r : ℝ) / (p : ℝ)) := by
    have hdiv : a * v i = p * (a * v i / p) + r := (Nat.div_add_mod (a * v i) p).symm
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    set q : ℕ := a * v i / p
    have hsplit : (((a * v i : ℕ) : ℝ)) / (p : ℝ) = (r : ℝ) / (p : ℝ) + ((q : ℤ) : ℝ) := by
      have h1 : (((a * v i : ℕ) : ℝ)) = (p : ℝ) * (q : ℝ) + (r : ℝ) := by
        exact_mod_cast hdiv
      rw [h1, add_div, mul_div_cancel_left₀ _ hpR, Int.cast_natCast, add_comm]
    rw [hsplit, distToInt_add_intCast]
  rw [hdist_eq] at hi
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hK1R : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ≤ (r : ℝ) / (p : ℝ) := by positivity
  have h1 : (r : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast hr_lt.le)
  rw [distToInt_of_mem_Icc h0 h1] at hi
  have hsub : 1 - (r : ℝ) / (p : ℝ) = ((p - r : ℕ) : ℝ) / (p : ℝ) := by
    rw [Nat.cast_sub hr_lt.le, sub_div, div_self hpR.ne']
  rw [hsub] at hi
  have hmin_div : min ((r : ℝ) / (p : ℝ)) (((p - r : ℕ) : ℝ) / (p : ℝ)) =
      ((min r (p - r) : ℕ) : ℝ) / (p : ℝ) := by
    rw [min_div_div_right hpR.le]
    congr 1
    exact (Nat.cast_min r (p - r)).symm
  rw [hmin_div, div_lt_div_iff₀ hpR hK1R, one_mul] at hi
  have hmin_lt : min r (p - r) * (K + 1) < p := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul] at hi
    exact_mod_cast hi
  have hmin_eq1 : min r (p - r) = 1 := by
    have hpos : 0 < min r (p - r) := by omega
    have hlt2 : min r (p - r) < 2 := by nlinarith
    omega
  -- So `a * v i ≡ ±1 [ZMOD p]`, hence `v i ≡ ±c [ZMOD p]`.
  rw [band1Fold_eq_iff hc1 (by omega)]
  have hav_mod : ((a * v i : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
    show ((a * v i : ℕ) : ℤ) % (p : ℤ) = (r : ℤ) % (p : ℤ)
    rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_mod]
  by_cases hr1 : r = 1
  · left
    have h1 : (a : ℤ) * (v i : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      simpa [hr1] using hav_mod
    have h2 : (c : ℤ) * ((a : ℤ) * (v i : ℤ)) ≡ (c : ℤ) * 1 [ZMOD (p : ℤ)] := h1.mul_left (c : ℤ)
    have h3 : (c : ℤ) * ((a : ℤ) * (v i : ℤ)) ≡ (v i : ℤ) [ZMOD (p : ℤ)] := by
      have := hac.mul_right (v i : ℤ)
      rw [one_mul] at this
      rwa [show (c : ℤ) * ((a : ℤ) * (v i : ℤ)) = (a : ℤ) * (c : ℤ) * (v i : ℤ) by ring]
    exact h3.symm.trans (by simpa using h2)
  · right
    have hrp1 : r = p - 1 := by omega
    have h1a : (a : ℤ) * (v i : ℤ) ≡ ((p - 1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      simpa [hrp1] using hav_mod
    have h1 : (a : ℤ) * (v i : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
      refine h1a.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
      linarith
    have h2 : (c : ℤ) * ((a : ℤ) * (v i : ℤ)) ≡ (c : ℤ) * (-1) [ZMOD (p : ℤ)] := h1.mul_left (c : ℤ)
    have h3 : (c : ℤ) * ((a : ℤ) * (v i : ℤ)) ≡ (v i : ℤ) [ZMOD (p : ℤ)] := by
      have := hac.mul_right (v i : ℤ)
      rw [one_mul] at this
      rwa [show (c : ℤ) * ((a : ℤ) * (v i : ℤ)) = (a : ℤ) * (c : ℤ) * (v i : ℤ) by ring]
    exact h3.symm.trans (by simpa using h2)

/-- Pure-kernel Band-1 level-1 uniqueness for `k = 20, p = 37`: every counterexample
`v : Fin 19 → ℕ` with `¬ HasLR v` and `¬ 37 ∣ speedProd v` is a tight lift modulo `37`
(`IsTightLift 19 37 (fun i => (v i : ℤ))`). -/
theorem isTightLift_19_37_of_not_hasLR {v : Fin 19 → ℕ}
    (hnd : ¬ 37 ∣ speedProd v) (hce : ¬ HasLR v) :
    IsTightLift 19 37 (fun i => (v i : ℤ)) := by
  classical
  have hp37 : Nat.Prime 37 := by decide
  have hsurj := exists_band1Fold_eq_of_not_hasLR hp37 (by decide) (by decide) hnd hce
  -- Define `f : Fin 19 → Fin 18` by `f i = band1Fold 37 (v i) - 1`.
  have hf_lt : ∀ i : Fin 19, band1Fold 37 (v i) - 1 < 18 := by
    intro i
    have hnd_i : ¬ 37 ∣ v i := fun hd => hnd (dvd_speedProd hd)
    have hpos : 0 < band1Fold 37 (v i) := band1Fold_pos_of_not_dvd (by decide : 0 < 37) hnd_i
    have hle : band1Fold 37 (v i) ≤ 18 := band1Fold_le_half
    omega
  let f : Fin 19 → Fin 18 := fun i => ⟨band1Fold 37 (v i) - 1, hf_lt i⟩
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨i, hi⟩ := hsurj (y.1 + 1) (by omega) (by omega)
    exact ⟨i, Fin.ext (by simp [f, hi])⟩
  -- By pigeonhole, `f` is not injective, so there exist `i₁ ≠ i₂` with `f i₁ = f i₂`.
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have := Fintype.card_le_of_injective f hinj
    simp at this
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i₁, i₂, hfeq, hne⟩ := hnot_inj
  set c₀ : ℕ := (f i₁).1 + 1
  have hc₀_pos : 1 ≤ c₀ := by omega
  have hc₀_le : c₀ ≤ 18 := by omega
  -- Notice `18 * (-2) = -36 ≡ 1 [ZMOD 37]`, so `b = 35 * c₀` satisfies `b * 18 ≡ c₀`.
  let b : ℤ := (35 * (c₀ : ℤ))
  have hb_18 : b * 18 ≡ (c₀ : ℤ) [ZMOD 37] := by
    refine Int.modEq_iff_dvd.mpr ⟨-17 * (c₀ : ℤ), ?_⟩
    dsimp only [b]; ring
  have hcop_b : Nat.Coprime (35 * c₀) 37 := by
    have h1 : Nat.Coprime 35 37 := by decide
    have h2 : Nat.Coprime c₀ 37 :=
      (hp37.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc₀_pos (by omega))).symm
    exact h1.mul_left h2
  obtain ⟨b', w_b, hbb'_eq⟩ := Nat.isCoprime_iff_coprime.mpr hcop_b
  have hbb' : b * b' ≡ 1 [ZMOD 37] := by
    refine Int.modEq_iff_dvd.mpr ⟨w_b, ?_⟩
    dsimp only [b]
    push_cast at hbb'_eq
    linarith
  -- Now consider `w' i = (b' * v i) % 37` folded: `f' i = band1Fold 37 ((b' * v i % 37).toNat) - 1`.
  -- Every `c ∈ {1..18}` is still hit, and `f' i₁ = f' i₂ = 17`!
  have hfold_b' : ∀ i : Fin 19,
      band1Fold 37 ((b' * (v i : ℤ) % 37).toNat) = 18 ↔ f i = f i₁ := by
    intro i
    have hmod_nat : (((b' * (v i : ℤ) % 37).toNat : ℕ) : ℤ) ≡ b' * (v i : ℤ) [ZMOD 37] := by
      show ((b' * (v i : ℤ) % 37).toNat : ℤ) % 37 = (b' * (v i : ℤ)) % 37
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod]
    rw [band1Fold_eq_iff (by decide) (by decide)]
    have hnd_i : ¬ 37 ∣ v i := fun hd => hnd (dvd_speedProd hd)
    have hfi_pos : 1 ≤ band1Fold 37 (v i) :=
      band1Fold_pos_of_not_dvd (by decide) hnd_i
    have hfi_le : band1Fold 37 (v i) ≤ 18 := band1Fold_le_half
    have hvi_c₀ : f i = f i₁ ↔ (v i : ℤ) ≡ (c₀ : ℤ) [ZMOD 37] ∨ (v i : ℤ) ≡ -(c₀ : ℤ) [ZMOD 37] := by
      have : f i = f i₁ ↔ band1Fold 37 (v i) = c₀ := by
        constructor
        · intro h; have := congrArg Fin.val h; simp [f, c₀] at this ⊢; omega
        · intro h; exact Fin.ext (by simp [f, c₀, h])
      rw [this]
      simpa using band1Fold_eq_iff (p := 37) (x := v i) (c := c₀) hc₀_pos (by omega)
    rw [hvi_c₀]
    constructor
    · intro h
      rcases h with hpos | hneg
      · left
        have h1 : b * (b' * (v i : ℤ)) ≡ b * 18 [ZMOD 37] :=
          (hmod_nat.symm.trans hpos).mul_left b
        have h2 : b * (b' * (v i : ℤ)) ≡ (v i : ℤ) [ZMOD 37] := by
          have := hbb'.mul_right (v i : ℤ); rw [one_mul] at this
          rwa [show b * (b' * (v i : ℤ)) = b * b' * (v i : ℤ) by ring]
        exact h2.symm.trans (h1.trans hb_18)
      · right
        have h1 : b * (b' * (v i : ℤ)) ≡ b * (-18) [ZMOD 37] :=
          (hmod_nat.symm.trans hneg).mul_left b
        have h2 : b * (b' * (v i : ℤ)) ≡ (v i : ℤ) [ZMOD 37] := by
          have := hbb'.mul_right (v i : ℤ); rw [one_mul] at this
          rwa [show b * (b' * (v i : ℤ)) = b * b' * (v i : ℤ) by ring]
        have h3 : b * (-18) ≡ -(c₀ : ℤ) [ZMOD 37] := by
          simpa [mul_neg] using hb_18.neg
        exact h2.symm.trans (h1.trans h3)
    · intro h
      rcases h with hpos | hneg
      · left
        have h1 : b' * (v i : ℤ) ≡ b' * (c₀ : ℤ) [ZMOD 37] := hpos.mul_left b'
        have h2 : b' * (c₀ : ℤ) ≡ 18 [ZMOD 37] := by
          have h3 : b' * (b * 18) ≡ b' * (c₀ : ℤ) [ZMOD 37] := hb_18.mul_left b'
          have h4 : b' * (b * 18) ≡ 18 [ZMOD 37] := by
            have := hbb'.mul_right (18 : ℤ); rw [one_mul] at this
            rwa [show b' * (b * 18) = b * b' * 18 by ring]
          exact h3.symm.trans h4
        exact hmod_nat.trans (h1.trans h2)
      · right
        have h1 : b' * (v i : ℤ) ≡ b' * -(c₀ : ℤ) [ZMOD 37] := hneg.mul_left b'
        have h2 : b' * -(c₀ : ℤ) ≡ -18 [ZMOD 37] := by
          have h3 : b' * (b * 18) ≡ b' * (c₀ : ℤ) [ZMOD 37] := hb_18.mul_left b'
          have h4 : b' * (b * 18) ≡ 18 [ZMOD 37] := by
            have := hbb'.mul_right (18 : ℤ); rw [one_mul] at this
            rwa [show b' * (b * 18) = b * b' * 18 by ring]
          simpa [mul_neg] using (h3.symm.trans h4).neg
        exact hmod_nat.trans (h1.trans h2)
  -- Define `f' : Fin 19 → Fin 18` via `b' * v i mod 37`.
  have hnd_b' : ∀ i : Fin 19, ¬ 37 ∣ (b' * (v i : ℤ) % 37).toNat := by
    intro i hd
    have hZ : (37 : ℤ) ∣ ((b' * (v i : ℤ) % 37).toNat : ℤ) := Int.natCast_dvd_natCast.mpr hd
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))] at hZ
    have h0 : b' * (v i : ℤ) ≡ 0 [ZMOD 37] := by
      have hrem : b' * (v i : ℤ) % 37 = 0 := by
        have hlt := Int.emod_lt_of_pos (b' * (v i : ℤ)) (by decide : (0 : ℤ) < 37)
        have hge := Int.emod_nonneg (b' * (v i : ℤ)) (by decide : (37 : ℤ) ≠ 0)
        obtain ⟨k, hk⟩ := hZ
        have : k = 0 := by nlinarith
        omega
      exact Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hrem)
    have h1 : b * (b' * (v i : ℤ)) ≡ 0 [ZMOD 37] := by simpa using h0.mul_left b
    have h2 : b * (b' * (v i : ℤ)) ≡ (v i : ℤ) [ZMOD 37] := by
      have := hbb'.mul_right (v i : ℤ); rw [one_mul] at this
      rwa [show b * (b' * (v i : ℤ)) = b * b' * (v i : ℤ) by ring]
    have h3 : (37 : ℤ) ∣ (v i : ℤ) := Int.modEq_zero_iff_dvd.mp (h2.symm.trans h1)
    exact hnd (dvd_speedProd (Int.natCast_dvd_natCast.mp h3))
  let f' : Fin 19 → Fin 18 := fun i =>
    ⟨band1Fold 37 ((b' * (v i : ℤ) % 37).toNat) - 1, by
      have hpos := band1Fold_pos_of_not_dvd (by decide : 0 < 37) (hnd_b' i)
      have hle : band1Fold 37 ((b' * (v i : ℤ) % 37).toNat) ≤ 18 := band1Fold_le_half
      omega⟩
  -- `f'` is surjective onto `Fin 18` because `f` is surjective and `b'` is a unit mod 37.
  have hf'_surj : Function.Surjective f' := by
    intro y
    -- Find `c ∈ {1..18}` matching `b * (y + 1) mod 37` folded.
    set z : ℕ := (b * ((y.1 : ℤ) + 1) % 37).toNat
    have hz_nd : ¬ 37 ∣ z := by
      intro hd
      have hZ : (37 : ℤ) ∣ (z : ℤ) := Int.natCast_dvd_natCast.mpr hd
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))] at hZ
      have h0 : b * ((y.1 : ℤ) + 1) ≡ 0 [ZMOD 37] := by
        have hrem : b * ((y.1 : ℤ) + 1) % 37 = 0 := by
          have hlt := Int.emod_lt_of_pos (b * ((y.1 : ℤ) + 1)) (by decide : (0 : ℤ) < 37)
          have hge := Int.emod_nonneg (b * ((y.1 : ℤ) + 1)) (by decide : (37 : ℤ) ≠ 0)
          obtain ⟨k, hk⟩ := hZ
          have : k = 0 := by nlinarith
          omega
        exact Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hrem)
      have h1 : b' * (b * ((y.1 : ℤ) + 1)) ≡ 0 [ZMOD 37] := by simpa using h0.mul_left b'
      have h2 : b' * (b * ((y.1 : ℤ) + 1)) ≡ ((y.1 : ℤ) + 1) [ZMOD 37] := by
        have := hbb'.mul_right ((y.1 : ℤ) + 1); rw [one_mul] at this
        rwa [show b' * (b * ((y.1 : ℤ) + 1)) = b * b' * ((y.1 : ℤ) + 1) by ring]
      have h3 : (37 : ℤ) ∣ ((y.1 + 1 : ℕ) : ℤ) := by
        push_cast; exact Int.modEq_zero_iff_dvd.mp (h2.symm.trans h1)
      have h4 : 37 ∣ y.1 + 1 := Int.natCast_dvd_natCast.mp h3
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h4
    have hz_pos := band1Fold_pos_of_not_dvd (by decide : 0 < 37) hz_nd
    have hz_le : band1Fold 37 z ≤ 18 := band1Fold_le_half
    obtain ⟨i, hi⟩ := hsurj (band1Fold 37 z) hz_pos hz_le
    refine ⟨i, Fin.ext ?_⟩
    simp only [f']
    have hfold_eq : band1Fold 37 ((b' * (v i : ℤ) % 37).toNat) = y.1 + 1 := by
      rw [band1Fold_eq_iff (by omega) (by omega)]
      have hmod_nat : (((b' * (v i : ℤ) % 37).toNat : ℕ) : ℤ) ≡ b' * (v i : ℤ) [ZMOD 37] := by
        show ((b' * (v i : ℤ) % 37).toNat : ℤ) % 37 = (b' * (v i : ℤ)) % 37
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod]
      have hz_mod : (z : ℤ) ≡ b * ((y.1 : ℤ) + 1) [ZMOD 37] := by
        show (z : ℤ) % 37 = (b * ((y.1 : ℤ) + 1)) % 37
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod]
      have hvi_z : (v i : ℤ) ≡ (z : ℤ) [ZMOD 37] ∨ (v i : ℤ) ≡ -(z : ℤ) [ZMOD 37] := by
        have h1 := (band1Fold_eq_iff hz_pos (by omega)).mp hi
        have h2 := (band1Fold_eq_iff hz_pos (by omega)).mp (rfl : band1Fold 37 z = band1Fold 37 z)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (h1.trans (by have h2' := h2.neg.symm; simpa using h2'))
        · exact Or.inr (h1.trans h2.symm.neg)
        · exact Or.inl (h1.trans h2.symm)
      rcases hvi_z with hvz | hvz
      · left
        have h1 : b' * (v i : ℤ) ≡ b' * (b * ((y.1 : ℤ) + 1)) [ZMOD 37] :=
          (hvz.trans hz_mod).mul_left b'
        have h2 : b' * (b * ((y.1 : ℤ) + 1)) ≡ ((y.1 + 1 : ℕ) : ℤ) [ZMOD 37] := by
          have := hbb'.mul_right ((y.1 : ℤ) + 1); rw [one_mul] at this
          push_cast
          rwa [show b' * (b * ((y.1 : ℤ) + 1)) = b * b' * ((y.1 : ℤ) + 1) by ring]
        exact hmod_nat.trans (h1.trans h2)
      · right
        have h1 : b' * (v i : ℤ) ≡ b' * -(b * ((y.1 : ℤ) + 1)) [ZMOD 37] :=
          (hvz.trans hz_mod.neg).mul_left b'
        have h2 : b' * -(b * ((y.1 : ℤ) + 1)) ≡ -((y.1 + 1 : ℕ) : ℤ) [ZMOD 37] := by
          have := (hbb'.mul_right ((y.1 : ℤ) + 1)).neg; rw [one_mul] at this
          push_cast
          rwa [show b' * -(b * ((y.1 : ℤ) + 1)) = -(b * b' * ((y.1 : ℤ) + 1)) by ring]
        exact hmod_nat.trans (h1.trans h2)
    omega
  -- Now `f' i₁ = f' i₂ = 17` and `f'` is surjective onto `Fin 18`, so `g' : Fin 19 → Fin 19`
  -- defined by `g' i₂ = 18` and `g' i = (f' i).1` for `i ≠ i₂` is surjective, hence a bijection!
  have hf'_i1 : f' i₁ = ⟨17, by decide⟩ := by
    apply Fin.ext
    have h18 := (hfold_b' i₁).mpr rfl
    simp [f', h18]
  have hf'_i2 : f' i₂ = ⟨17, by decide⟩ := by
    apply Fin.ext
    have h18 := (hfold_b' i₂).mpr hfeq.symm
    simp [f', h18]
  let g' : Fin 19 → Fin 19 := fun i =>
    if i = i₂ then ⟨18, by decide⟩ else ⟨(f' i).1, by omega⟩
  have hg'_surj : Function.Surjective g' := by
    intro y
    by_cases hy : y.1 = 18
    · exact ⟨i₂, Fin.ext (by simp [g', hy])⟩
    · have hy18 : y.1 < 18 := by omega
      obtain ⟨i, hi⟩ := hf'_surj ⟨y.1, hy18⟩
      by_cases hi2 : i = i₂
      · subst hi2
        have h17 : y.1 = 17 := by
          have := congrArg Fin.val (hf'_i2.symm.trans hi)
          simpa using this.symm
        refine ⟨i₁, Fin.ext ?_⟩
        simp [g', hne, hf'_i1, h17]
      · refine ⟨i, Fin.ext ?_⟩
        simp [g', hi2, hi]
  have hg'_bij : Function.Bijective g' := ⟨Finite.injective_iff_surjective.mpr hg'_surj, hg'_surj⟩
  let σ : Equiv.Perm (Fin 19) := Equiv.ofBijective g' hg'_bij
  -- For each `i`, `b' * v i ≡ ±(σ i + 1) [ZMOD 37]`, hence `v i ≡ b * (ε i * (σ i + 1)) [ZMOD 37]`.
  have hmod_sig : ∀ i : Fin 19,
      (v i : ℤ) ≡ b * (1 * (((σ i : ℕ) : ℤ) + 1)) [ZMOD 37] ∨
      (v i : ℤ) ≡ b * ((-1) * (((σ i : ℕ) : ℤ) + 1)) [ZMOD 37] := by
    intro i
    have hmod_nat : (((b' * (v i : ℤ) % 37).toNat : ℕ) : ℤ) ≡ b' * (v i : ℤ) [ZMOD 37] := by
      show ((b' * (v i : ℤ) % 37).toNat : ℤ) % 37 = (b' * (v i : ℤ)) % 37
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod]
    have hfold_val : band1Fold 37 ((b' * (v i : ℤ) % 37).toNat) = (f' i).1 + 1 := by
      have hpos := band1Fold_pos_of_not_dvd (by decide : 0 < 37) (hnd_b' i)
      simp [f']; omega
    have hpm := (band1Fold_eq_iff (by omega) (by omega)).mp hfold_val
    have hsig_eq : (((σ i : ℕ) : ℤ) + 1) ≡ (((f' i).1 : ℤ) + 1) [ZMOD 37] ∨
        (((σ i : ℕ) : ℤ) + 1) ≡ -(((f' i).1 : ℤ) + 1) [ZMOD 37] := by
      by_cases hi2 : i = i₂
      · subst hi2
        right
        have h1 : ((σ i : ℕ) : ℤ) + 1 = 19 := by simp [σ, g']
        have h2 : (((f' i).1 : ℤ) + 1) = 18 := by simp [hf'_i2]
        rw [h1, h2]
        decide
      · left
        have h1 : ((σ i : ℕ) : ℤ) + 1 = (((f' i).1 : ℤ) + 1) := by simp [σ, g', hi2]
        rw [h1]
    have hbb'_v : b * (b' * (v i : ℤ)) ≡ (v i : ℤ) [ZMOD 37] := by
      have := hbb'.mul_right (v i : ℤ); rw [one_mul] at this
      rwa [show b * (b' * (v i : ℤ)) = b * b' * (v i : ℤ) by ring]
    rcases hpm with hp1 | hp1 <;> rcases hsig_eq with hs1 | hs1
    · left
      have h1 : b' * (v i : ℤ) ≡ (((σ i : ℕ) : ℤ) + 1) [ZMOD 37] := by
        have := hmod_nat.symm.trans hp1
        push_cast at this
        exact this.trans hs1.symm
      simpa [one_mul] using hbb'_v.symm.trans (h1.mul_left b)
    · right
      have h1 : b' * (v i : ℤ) ≡ -(((σ i : ℕ) : ℤ) + 1) [ZMOD 37] := by
        have := hmod_nat.symm.trans hp1
        push_cast at this
        exact this.trans (by simpa using hs1.neg.symm)
      simpa [neg_one_mul] using hbb'_v.symm.trans (h1.mul_left b)
    · right
      have h1 : b' * (v i : ℤ) ≡ -(((σ i : ℕ) : ℤ) + 1) [ZMOD 37] := by
        have := hmod_nat.symm.trans hp1
        push_cast at this
        exact this.trans hs1.neg.symm
      simpa [neg_one_mul] using hbb'_v.symm.trans (h1.mul_left b)
    · left
      have h1 : b' * (v i : ℤ) ≡ (((σ i : ℕ) : ℤ) + 1) [ZMOD 37] := by
        have := hmod_nat.symm.trans hp1
        push_cast at this
        exact this.trans (by simpa using hs1.symm)
      simpa [one_mul] using hbb'_v.symm.trans (h1.mul_left b)
  let ε : Fin 19 → ℤ := fun i =>
    if (v i : ℤ) ≡ b * (1 * (((σ i : ℕ) : ℤ) + 1)) [ZMOD 37] then 1 else -1
  refine ⟨b, b', ε, σ, hbb', fun i => by dsimp only [ε]; split_ifs <;> simp, fun i => ?_⟩
  dsimp only [ε]
  split_ifs with h
  · exact h
  · exact (hmod_sig i).resolve_left h

/-- Pure-kernel divisibility gate for `k = 20, p = 37`: any tight-lift closure at `Q = 37`
immediately forces `37 ∣ speedProd v` for every injective positive counterexample `v`
(zero solver axiom). -/
theorem dvd_37_of_not_hasLR_of_tightLift
    (hTL : ∀ v : Fin 19 → ℕ, speedGcd v = 1 → IsTightLift 19 37 (fun i => (v i : ℤ)) → HasLR v)
    {v : Fin 19 → ℕ} (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    37 ∣ speedProd v := by
  by_contra hnd
  let g := speedGcd v
  have hgpos : 0 < g := speedGcd_pos hpos (by decide)
  let v' : Fin 19 → ℕ := fun i => v i / g
  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  have hprim : speedGcd v' = 1 := speedGcd_div hgpos
  have hnot' : ¬ HasLR v' := fun hLR =>
    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)
  have hnd' : ¬ 37 ∣ speedProd v' := fun hp' =>
    hnd (by
      have hprod : speedProd v = g ^ 19 * speedProd v' := by
        unfold speedProd
        calc ∏ i : Fin 19, v i = ∏ i : Fin 19, (g * v' i) := by
                refine Finset.prod_congr rfl fun i _ => hv i
          _ = (∏ _ : Fin 19, g) * ∏ i : Fin 19, v' i := Finset.prod_mul_distrib
          _ = g ^ 19 * ∏ i : Fin 19, v' i := by simp
      rw [hprod]
      exact dvd_mul_of_dvd_right hp' _)
  exact hnot' (hTL v' hprim (isTightLift_19_37_of_not_hasLR hnd' hnot'))

/-! ### §3  Exact Pure-Kernel Obstructions for `k = 20, p = 37` -/

/-- Explicit non-diagonal witness-free lift for `K = 19, Q = 37, d = 4` (`G = 148`). -/
def m19_37_d4 : List ℕ := [2, 0, 0, 2, 1, 3, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Explicit non-diagonal witness-free lift for `K = 19, Q = 37, d = 5` (`G = 185`). -/
def m19_37_d5 : List ℕ := [1, 0, 2, 2, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def liftList (Q : ℕ) (m : List ℕ) : List ℕ :=
  m.zipIdx.map fun (mi, i) => (i + 1) + Q * mi

private theorem check_m19_37_d4_wf :
    checkWitnessFreeList 19 148 (liftList 37 m19_37_d4) = true := by decide

private theorem check_m19_37_d5_wf :
    checkWitnessFreeList 19 185 (liftList 37 m19_37_d5) = true := by decide

/-- `W(19, 37, 4) ⊄ D(4)`: there exists a non-diagonal witness-free lift at `d = 4, Q = 37`. -/
theorem not_diagLift_19_4_at_37 :
    ∃ m : Fin 19 → ℤ, WitnessFreeLift 19 37 4 m ∧ ¬ DiagLift 19 4 m := by
  refine ⟨fun i => (m19_37_d4.getD i.1 0 : ℤ), ?_, ?_⟩
  · apply witnessFree_of_checkWitnessFreeList (by decide : 0 < 148) (by decide) check_m19_37_d4_wf
    intro i
    fin_cases i <;> decide
  · rintro ⟨j, hj⟩
    have h0 := hj ⟨0, by decide⟩
    have h1 := hj ⟨1, by decide⟩
    simp only [m19_37_d4, List.getD_eq_getElem?_getD] at h0 h1
    norm_num at h0 h1
    -- `j ≡ 2 [ZMOD 4]` from `i = 0`, while `2 * j ≡ 0 [ZMOD 4]` from `i = 1`, wait: check `i = 4`!
    have h4 := hj ⟨4, by decide⟩
    simp only [m19_37_d4, List.getD_eq_getElem?_getD] at h4
    norm_num at h4
    -- `h0 : 2 ≡ j [ZMOD 4]` and `h4 : 1 ≡ j * 5 [ZMOD 4]`, contradiction since `2 * 5 = 10 ≡ 2 ≢ 1 [ZMOD 4]`.
    have hmul : (2 : ℤ) * 5 ≡ j * 5 [ZMOD 4] := h0.mul_right 5
    have hbad : (1 : ℤ) ≡ 10 [ZMOD 4] := h4.trans hmul.symm
    exact absurd hbad (by decide)

/-- `W(19, 37, 5) ⊄ D(5)`: there exists a non-diagonal witness-free lift at `d = 5, Q = 37`. -/
theorem not_diagLift_19_5_at_37 :
    ∃ m : Fin 19 → ℤ, WitnessFreeLift 19 37 5 m ∧ ¬ DiagLift 19 5 m := by
  refine ⟨fun i => (m19_37_d5.getD i.1 0 : ℤ), ?_, ?_⟩
  · apply witnessFree_of_checkWitnessFreeList (by decide : 0 < 185) (by decide) check_m19_37_d5_wf
    intro i
    fin_cases i <;> decide
  · rintro ⟨j, hj⟩
    have h0 := hj ⟨0, by decide⟩
    have h1 := hj ⟨1, by decide⟩
    simp only [m19_37_d5, List.getD_eq_getElem?_getD] at h0 h1
    norm_num at h0 h1
    have hmul : (1 : ℤ) * 2 ≡ j * 2 [ZMOD 5] := h0.mul_right 2
    have hbad : (0 : ℤ) ≡ 2 [ZMOD 5] := h1.trans hmul.symm
    exact absurd hbad (by decide)

/-- `HypTightH 19 37` is FALSE (blocked at both `d = 4` and `d = 5`). -/
theorem not_hypTightH_19_37 : ¬ HypTightH 19 37 := by
  intro hH
  obtain ⟨m, hwf, hnd⟩ := not_diagLift_19_4_at_37
  have hfac : (20 : ℕ).factorization 2 = 2 := by
    have h20 : 2 ^ 2 * 5 ^ 1 = 20 := by decide
    have h0 : (5 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h20, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self, h0]
  have hd := hH 2 Nat.prime_two (by decide) m (by rw [hfac]; exact hwf)
  rw [hfac] at hd
  exact hnd hd

/-- Explicit primitive tight lift modulo `37` that is witness-free on the full `1 / (20 · 37)`
grid (`G = 740`) and passes both `few_exc` (`2` odd coordinates, `18` non-multiples of `5`)
and the `d = 4` weighted-shift rule. -/
def x19_37_full740 : List ℕ :=
  [38, 594, 484, 300, 42, 672, 44, 452, 194, 528, 566, 641, 124, 532, 274, 16, 572, 129, 722]

private theorem check_x19_37_full740_wf :
    checkWitnessFreeList 19 740 x19_37_full740 = true := by decide +kernel

/-- Full-grid `1 / (20 · 37)` obstruction for `k = 20, p = 37`: there exists a primitive,
strictly positive, injective tuple `v : Fin 19 → ℕ` with `IsTightLift 19 37 v`,
`WitnessFree 19 (20 * 37) v`, `2` odd coordinates, and `18` coordinates not divisible by `5`. -/
theorem exists_primitive_witnessFree_19_740 :
    ∃ v : Fin 19 → ℕ,
      Function.Injective v ∧ (∀ i, 0 < v i) ∧ speedGcd v = 1 ∧
      IsTightLift 19 37 (fun i => (v i : ℤ)) ∧
      WitnessFree 19 (20 * 37) (fun i => (v i : ℤ)) ∧
      2 ≤ (Finset.univ.filter fun i : Fin 19 => ¬ 2 ∣ v i).card ∧
      5 ≤ (Finset.univ.filter fun i : Fin 19 => ¬ 5 ∣ v i).card := by
  let v : Fin 19 → ℕ := fun i => x19_37_full740.getD i.1 0
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnodup : x19_37_full740.Nodup := by decide
    have hlen : x19_37_full740.length = 19 := by decide
    intro i j hij
    have hi : i.1 < x19_37_full740.length := by omega
    have hj : j.1 < x19_37_full740.length := by omega
    have hget : x19_37_full740[i.1]'hi = x19_37_full740[j.1]'hj := by
      simpa [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget)
  · intro i; fin_cases i <;> decide
  · show Finset.univ.gcd v = 1; decide
  · refine ⟨1, 1, fun _ => 1, Equiv.refl _, by decide, fun _ => Or.inl rfl, fun i => ?_⟩
    fin_cases i <;> decide
  · apply witnessFree_of_checkWitnessFreeList (by decide : 0 < 740) (by decide) check_x19_37_full740_wf
    intro i; rfl
  · decide
  · decide

end LonelyRunner.CompositeTight
