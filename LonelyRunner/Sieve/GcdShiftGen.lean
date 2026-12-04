module

public import LonelyRunner.Sieve.GcdShift
public import LonelyRunner.Sieve.FlagGeometry
public import LonelyRunner.Sieve.StagedClosure

@[expose] public section

/-!
# Generalized GCD-Shift (`dmaxTable`) & Prime-Free `Dmax` Heavy-Class Closure

Extends `LonelyRunner.Sieve.GcdShift` (Rosenfeld Lemma 5 for `e = 1`) to arbitrary excluded-set
sizes `e ≥ 1`:

1. **Bad-residue and bad-shift counting:**
   * `card_bad_residues_le`: at most `⌊(2q + n) / (n + 1)⌋` residues `u : Fin q` lie within
     `< 1 / (n + 1)` of an integer along `α + u / q`.
   * `card_bad_shifts_le`: lifting modulo `d` via `g = gcd d v_m`, at most
     `g * ⌊(2(d / g) + n) / (n + 1)⌋` shifts `r : Fin d` are bad for coordinate `v_m`.
2. **Executable `Dmax` inductive bound & certified tables (`n = 6..20`):**
   * `checkDmaxStep` and `d_le_of_checkDmaxStep`.
   * `checkDmaxTable`, `gcd_le_Dmax_of_subset_dvd`, and `gcd_le_Dmax_of_table`.
   * Certified tables `dmaxTable n` via `decide +kernel` for `n = 6..20` (`gcd_le_Dmax_n`).
3. **Prime-free `Dmax` heavy-class closure (`U_bound_mono`, `heavy_class_closed_Dmax`):**
   * `checkDmaxWitnessH0FreeSharp` (unified sharp/AM-GM `H₀`-free `W`-cancelled checker) and
     `heavy_class_closed_Dmax_of_witness_H0Free` / `heavy_class_closed_Dmax_of_table`.

All proofs use strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.GcdShiftGen

open scoped BigOperators Matrix

/-! ## §1  Bad-Residue and Bad-Shift Counting -/

section BadShifts

/-- At most `(2 * q + n) / (n + 1)` residues `u : Fin q` satisfy
`distToInt (α + u / q) < 1 / (n + 1)`. -/
theorem card_bad_residues_le (q n : ℕ) (hq : 0 < q) (α : ℝ) :
    (Finset.univ.filter fun u : Fin q =>
      distToInt (α + (u : ℝ) / q) < 1 / ((n : ℝ) + 1)).card ≤ (2 * q + n) / (n + 1) := by
  set S : Finset (Fin q) :=
    Finset.univ.filter fun u : Fin q => distToInt (α + (u : ℝ) / q) < 1 / ((n : ℝ) + 1)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  let x : Fin q → ℝ := fun u => α + (u : ℝ) / q - (round (α + (u : ℝ) / q) : ℝ)
  have hx_abs : ∀ u ∈ S, |x u| < δ := by
    intro u hu
    have hlt : distToInt (α + (u : ℝ) / q) < δ := (Finset.mem_filter.mp hu).2
    dsimp only [x]
    rwa [← distToInt_eq_abs_sub_round]
  let b : Fin q → ℕ := fun u => Nat.floor ((x u + δ) * q)
  let B : ℕ := (2 * q - 1) / (n + 1) + 1
  have hb_mem : ∀ u ∈ S, b u ∈ Finset.range B := by
    intro u hu
    rw [Finset.mem_range]
    have hxu := abs_lt.mp (hx_abs u hu)
    have hpos : 0 < (x u + δ) * q := mul_pos (by linarith) hqR
    have hlt_top : (x u + δ) * q < 2 * (q : ℝ) / ((n : ℝ) + 1) := by
      have h2 : x u + δ < 2 * δ := by linarith
      calc (x u + δ) * (q : ℝ) < (2 * δ) * (q : ℝ) := mul_lt_mul_of_pos_right h2 hqR
        _ = 2 * (q : ℝ) / ((n : ℝ) + 1) := by dsimp [δ]; ring
    have hfloor_le : ((b u : ℕ) : ℝ) ≤ (x u + δ) * q := Nat.floor_le hpos.le
    have hmul_lt : ((b u : ℕ) : ℝ) * ((n : ℝ) + 1) < 2 * (q : ℝ) := by
      have h1 : ((b u : ℕ) : ℝ) < 2 * (q : ℝ) / ((n : ℝ) + 1) := lt_of_le_of_lt hfloor_le hlt_top
      exact (lt_div_iff₀ hn1R).mp h1
    have hnat_lt : b u * (n + 1) < 2 * q := by
      exact_mod_cast hmul_lt
    have hnat_le : b u * (n + 1) ≤ 2 * q - 1 := by omega
    have hdiv_le : b u ≤ (2 * q - 1) / (n + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hnat_le
    exact Nat.lt_succ_of_le hdiv_le
  have hb_inj : Set.InjOn b S := by
    intro u₁ hu₁ u₂ hu₂ hbeq
    by_contra hne
    have h1 := abs_lt.mp (hx_abs u₁ hu₁)
    have h2 := abs_lt.mp (hx_abs u₂ hu₂)
    have hpos₁ : 0 < (x u₁ + δ) * q := mul_pos (by linarith) hqR
    have hpos₂ : 0 < (x u₂ + δ) * q := mul_pos (by linarith) hqR
    set k : ℕ := b u₁
    have hk₁_lo : (k : ℝ) ≤ (x u₁ + δ) * q := Nat.floor_le hpos₁.le
    have hk₁_hi : (x u₁ + δ) * q < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbeqR : (b u₁ : ℝ) = (b u₂ : ℝ) := by exact_mod_cast hbeq
    have hk₂_lo : (k : ℝ) ≤ (x u₂ + δ) * q := by
      dsimp only [k]
      rw [hbeqR]
      exact Nat.floor_le hpos₂.le
    have hk₂_hi : (x u₂ + δ) * q < (k : ℝ) + 1 := by
      dsimp only [k]
      rw [hbeqR]
      exact Nat.lt_floor_add_one _
    have hdiff_lt : |(x u₁ - x u₂) * q| < 1 := by
      have heq : (x u₁ - x u₂) * q = (x u₁ + δ) * q - (x u₂ + δ) * q := by ring
      rw [heq, abs_lt]
      constructor <;> linarith
    let N : ℤ := (u₁.1 : ℤ) - (u₂.1 : ℤ) -
      (q : ℤ) * (round (α + (u₁ : ℝ) / q) - round (α + (u₂ : ℝ) / q))
    have hdiff_eq : (x u₁ - x u₂) * q = (N : ℝ) := by
      dsimp only [x, N]
      push_cast
      field_simp [hqR.ne']
      ring
    have hN_ne : N ≠ 0 := by
      intro hN0
      have hdvd : (q : ℤ) ∣ (u₁.1 : ℤ) - (u₂.1 : ℤ) := by
        refine ⟨round (α + (u₁ : ℝ) / q) - round (α + (u₂ : ℝ) / q), ?_⟩
        dsimp only [N] at hN0
        linarith
      rcases hdvd with ⟨m, hm⟩
      have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
      have hu₁_lt : (u₁.1 : ℤ) < q := Int.ofNat_lt.mpr u₁.2
      have hu₂_lt : (u₂.1 : ℤ) < q := Int.ofNat_lt.mpr u₂.2
      have hu₁_nn : (0 : ℤ) ≤ u₁.1 := Int.natCast_nonneg _
      have hu₂_nn : (0 : ℤ) ≤ u₂.1 := Int.natCast_nonneg _
      rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
      · have hmq : (q : ℤ) * m ≤ -(q : ℤ) := by nlinarith
        omega
      · exact hne (Fin.ext (by omega))
      · have hmq : (q : ℤ) ≤ (q : ℤ) * m := by nlinarith
        omega
    have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
      have h1_int : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
      exact_mod_cast h1_int
    rw [hdiff_eq] at hdiff_lt
    linarith
  have hcard : S.card ≤ (Finset.range B).card :=
    Finset.card_le_card_of_injOn b hb_mem hb_inj
  rw [Finset.card_range] at hcard
  have hB_eq : B = (2 * q + n) / (n + 1) := by
    dsimp only [B]
    rw [← Nat.add_div_right (2 * q - 1) (Nat.succ_pos n)]
    congr 1
    omega
  exact hB_eq ▸ hcard

/-- For any positive `d` and `v_m`, at most `g * ((2 * (d / g) + n) / (n + 1))` shifts
`r : Fin d` satisfy `distToInt (α + r * v_m / d) < 1 / (n + 1)`, where `g = Nat.gcd d v_m`. -/
theorem card_bad_shifts_le (d v_m n : ℕ) (hd : 0 < d) (_hv_m : 0 < v_m) (α : ℝ) :
    (Finset.univ.filter fun r : Fin d =>
      distToInt (α + (r : ℝ) * v_m / d) < 1 / ((n : ℝ) + 1)).card ≤
      Nat.gcd d v_m * ((2 * (d / Nat.gcd d v_m) + n) / (n + 1)) := by
  set g : ℕ := Nat.gcd d v_m
  set q : ℕ := d / g
  set a : ℕ := v_m / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v_m hd
  have hd_eq : g * q = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d v_m)
  have hv_eq : g * a = v_m := Nat.mul_div_cancel' (Nat.gcd_dvd_right d v_m)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d v_m)) hg_pos
  have hcop : Nat.Coprime a q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set k := Nat.gcd a q
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right a hq_pos
    have hgk_dvd_g : g * k ∣ g :=
      Nat.dvd_gcd (hd_eq ▸ Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right a q))
        (hv_eq ▸ Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left a q))
    have hgk_le : g * k ≤ g := Nat.le_of_dvd hg_pos hgk_dvd_g
    have hk_le : k ≤ 1 := by nlinarith
    omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  let T : Finset (Fin q) :=
    Finset.univ.filter fun u : Fin q => distToInt (α + (u : ℝ) / q) < 1 / ((n : ℝ) + 1)
  let S : Finset (Fin d) :=
    Finset.univ.filter fun r : Fin d => distToInt (α + (r : ℝ) * v_m / d) < 1 / ((n : ℝ) + 1)
  let φ : Fin d → Fin q × Fin g := fun r =>
    (⟨(r.1 * a) % q, Nat.mod_lt _ hq_pos⟩,
     ⟨r.1 / q, Nat.div_lt_of_lt_mul (by rw [mul_comm, hd_eq]; exact r.2)⟩)
  have hmem : ∀ r ∈ S, φ r ∈ T ×ˢ (Finset.univ : Finset (Fin g)) := by
    intro r hr
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    have hr_bad : distToInt (α + (r : ℝ) * v_m / d) < 1 / ((n : ℝ) + 1) :=
      (Finset.mem_filter.mp hr).2
    have hr_eq : α + (r : ℝ) * v_m / d = α + ((r.1 * a : ℕ) : ℝ) / q := by
      have hdR : (d : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hd_eq.symm
      have hvR : (v_m : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hv_eq.symm
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [hdR, hvR]
      push_cast
      field_simp [hgR, hqR]
    rw [hr_eq, distToInt_add_div_mod α (r.1 * a) q hq_pos] at hr_bad
    exact hr_bad
  have hinj : Set.InjOn φ S := by
    intro r₁ _ r₂ _ hφ
    have hfst : (r₁.1 * a) % q = (r₂.1 * a) % q := congrArg (fun p => p.1.1) hφ
    have hsnd : r₁.1 / q = r₂.1 / q := congrArg (fun p => p.2.1) hφ
    have hcast : ((r₁.1 * a : ℕ) : ZMod q) = ((r₂.1 * a : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff (r₁.1 * a) (r₂.1 * a) q).mpr hfst
    let u := ZMod.unitOfCoprime a hcop
    have ha : (a : ZMod q) = u := (ZMod.coe_unitOfCoprime a hcop).symm
    rw [Nat.cast_mul, Nat.cast_mul, ha] at hcast
    have hmul_inv : ((u : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hrZ : (r₁.1 : ZMod q) = (r₂.1 : ZMod q) := by
      calc (r₁.1 : ZMod q)
          = (r₁.1 : ZMod q) * ((u : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) := by rw [hmul_inv, mul_one]
        _ = ((r₁.1 : ZMod q) * (u : ZMod q)) * (u⁻¹ : (ZMod q)ˣ) := by ring
        _ = ((r₂.1 : ZMod q) * (u : ZMod q)) * (u⁻¹ : (ZMod q)ˣ) := by rw [hcast]
        _ = (r₂.1 : ZMod q) * ((u : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) := by ring
        _ = (r₂.1 : ZMod q) := by rw [hmul_inv, mul_one]
    have hmod : r₁.1 % q = r₂.1 % q := (ZMod.natCast_eq_natCast_iff r₁.1 r₂.1 q).mp hrZ
    have h1 := Nat.div_add_mod r₁.1 q
    have h2 := Nat.div_add_mod r₂.1 q
    exact Fin.ext (by rw [← h1, ← h2, hsnd, hmod])
  have hcard : S.card ≤ (T ×ˢ (Finset.univ : Finset (Fin g))).card :=
    Finset.card_le_card_of_injOn φ hmem hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard
  exact hcard.trans (Nat.mul_le_mul_left g (card_bad_residues_le q n hq_pos α))

end BadShifts

/-! ## §2  Executable `Dmax` Step/Table Verifiers & Inductive Soundness -/

section DmaxTable

/-- Maximum bad-shift bound `g * ((2 * (d / g) + n) / (n + 1))` over divisors `1 ≤ g ≤ M`
of `d`. -/
def maxBadFromDiv (n d : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 =>
    let cur := if d % (g + 1) == 0 then (g + 1) * ((2 * (d / (g + 1)) + n) / (n + 1)) else 0
    max cur (maxBadFromDiv n d g)

private theorem maxBadFromDiv_ge (n d : ℕ) :
    ∀ M g : ℕ, 1 ≤ g → g ≤ M → g ∣ d →
      g * ((2 * (d / g) + n) / (n + 1)) ≤ maxBadFromDiv n d M := by
  intro M
  induction M with
  | zero =>
    intro g hg1 hg0 _
    omega
  | succ M ih =>
    intro g hg1 hgM hdvd
    unfold maxBadFromDiv
    rcases Nat.lt_or_eq_of_le hgM with hlt | rfl
    · exact (ih g hg1 (Nat.le_of_lt_succ hlt) hdvd).trans (le_max_right _ _)
    · have hmod : (d % (M + 1) == 0) = true := by
        simpa [beq_iff_eq] using Nat.mod_eq_zero_of_dvd hdvd
      simp only [hmod, ↓reduceIte]
      exact le_max_left _ _

/-- Checks `e * maxBadFromDiv n d (min Dprev d) < d` across `dStart ≤ d < dStart + len`. -/
def checkDmaxRange (n e Dprev dStart : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    decide (e * maxBadFromDiv n dStart (min Dprev dStart) < dStart) &&
      checkDmaxRange n e Dprev (dStart + 1) len

private theorem checkDmaxRange_sound (n e Dprev : ℕ) :
    ∀ len dStart : ℕ, checkDmaxRange n e Dprev dStart len = true →
      ∀ d : ℕ, dStart ≤ d → d < dStart + len →
        e * maxBadFromDiv n d (min Dprev d) < d := by
  intro len
  induction len with
  | zero =>
    intro dStart _ d hlo hhi
    omega
  | succ len ih =>
    intro dStart hchk d hlo hhi
    unfold checkDmaxRange at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (dStart + 1) hchk.2 d hlt (by omega)

/-- Executable step verifier for `Dmax(n, e)`:
checks `0 < e`, `1 ≤ Dprev`, `1 ≤ Dcur`, `2 * e < n + 1`, and checks every
`d ∈ [Dcur + 1, (e * n * Dprev) / (n + 1 - 2 * e) + 1]`. -/
def checkDmaxStep (n e Dprev Dcur : ℕ) : Bool :=
  decide (0 < e ∧ 1 ≤ Dprev ∧ 1 ≤ Dcur ∧ 2 * e < n + 1) &&
    let upper := (e * n * Dprev) / (n + 1 - 2 * e) + 1
    checkDmaxRange n e Dprev (Dcur + 1) (upper - Dcur)

/-- Soundness of `checkDmaxStep`: any positive `d` covered by `e` divisors `g ∣ d` with
`g ≤ Dprev` must satisfy `d ≤ Dcur`. -/
theorem d_le_of_checkDmaxStep (n e Dprev Dcur : ℕ)
    (hchk : checkDmaxStep n e Dprev Dcur = true) {d : ℕ} (hd : 0 < d)
    (hex : ∃ g : ℕ, g ∣ d ∧ g ≤ Dprev ∧ d ≤ e * (g * ((2 * (d / g) + n) / (n + 1)))) :
    d ≤ Dcur := by
  unfold checkDmaxStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_he_pos, _hDprev, _hDcur, h2e⟩, hrange⟩
  rcases hex with ⟨g, hgd, hg_le, hd_le⟩
  set upper : ℕ := (e * n * Dprev) / (n + 1 - 2 * e) + 1
  by_cases hle_up : d ≤ upper
  · by_contra hgt
    have hd_lo : Dcur + 1 ≤ d := by omega
    have hd_hi : d < (Dcur + 1) + (upper - Dcur) := by omega
    have hlt_bad := checkDmaxRange_sound n e Dprev (upper - Dcur) (Dcur + 1) hrange d hd_lo hd_hi
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hd
    have hg_min : g ≤ min Dprev d := le_min hg_le (Nat.le_of_dvd hd hgd)
    have hbad_ge := maxBadFromDiv_ge n d (min Dprev d) g hg_pos hg_min hgd
    have hmul_le := Nat.mul_le_mul_left e hbad_ge
    omega
  · have hden_pos : 0 < n + 1 - 2 * e := by omega
    have hdiv_lt : (e * n * Dprev) / (n + 1 - 2 * e) < d := by omega
    have hmul_lt : e * n * Dprev < d * (n + 1 - 2 * e) :=
      (Nat.div_lt_iff_lt_mul hden_pos).mp hdiv_lt
    have hmul_sub : d * (n + 1 - 2 * e) + d * (2 * e) = d * (n + 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h2e.le]
    have hub : 2 * e * d + e * n * Dprev < d * (n + 1) := by
      linarith
    set q : ℕ := d / g
    have hq_eq : g * q = d := Nat.mul_div_cancel' hgd
    have h1 : d * (n + 1) ≤ e * (g * ((2 * q + n) / (n + 1))) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hd_le
    have h2 : e * (g * ((2 * q + n) / (n + 1))) * (n + 1) =
        e * g * (((2 * q + n) / (n + 1)) * (n + 1)) := by ring
    have h3 : e * g * (((2 * q + n) / (n + 1)) * (n + 1)) ≤ e * g * (2 * q + n) :=
      Nat.mul_le_mul_left (e * g) (Nat.div_mul_le_self (2 * q + n) (n + 1))
    have h4 : e * g * (2 * q + n) = 2 * e * (g * q) + e * n * g := by ring
    have h5 : 2 * e * (g * q) + e * n * g ≤ 2 * e * d + e * n * Dprev := by
      rw [hq_eq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (e * n) hg_le) (2 * e * d)
    omega

/-- Auxiliary checker for `checkDmaxTable` starting at step index `e`. -/
def checkDmaxTableAux (n e : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | Dprev, Dcur :: rest =>
    checkDmaxStep n e Dprev Dcur && checkDmaxTableAux n (e + 1) Dcur rest

/-- Executable verifier for a full `Dmax` table `tab = [D₀, D₁, ..., D_E]`:
verifies `tab.head? = some 1` and `checkDmaxStep n e (tab.getD (e - 1) 1) (tab.getD e 1)`
for every `1 ≤ e < tab.length`. -/
def checkDmaxTable (n : ℕ) : List ℕ → Bool
  | [] => false
  | d0 :: rest => decide (d0 = 1) && checkDmaxTableAux n 1 d0 rest

private theorem checkDmaxTableAux_getD (n : ℕ) :
    ∀ (rest : List ℕ) (e₀ Dprev k : ℕ),
      checkDmaxTableAux n e₀ Dprev rest = true →
      k < rest.length →
      checkDmaxStep n (e₀ + k)
        (match k with | 0 => Dprev | k' + 1 => rest.getD k' 1)
        (rest.getD k 1) = true := by
  intro rest
  induction rest with
  | nil =>
    intro _ _ _ _ hk
    simp at hk
  | cons Dcur tl ih =>
    intro e₀ Dprev k hchk hk
    unfold checkDmaxTableAux at hchk
    rw [Bool.and_eq_true] at hchk
    cases k with
    | zero =>
      simpa using hchk.1
    | succ k' =>
      have hk' : k' < tl.length := by simpa using hk
      have hsub := ih (e₀ + 1) Dcur k' hchk.2 hk'
      have hidx : e₀ + 1 + k' = e₀ + (k' + 1) := by omega
      rw [hidx] at hsub
      cases k' with
      | zero => simpa using hsub
      | succ k'' => simpa using hsub

theorem checkDmaxTable_getD {n : ℕ} {tab : List ℕ}
    (htab : checkDmaxTable n tab = true) :
    tab.getD 0 1 = 1 ∧
      ∀ e : ℕ, 1 ≤ e → e < tab.length →
        checkDmaxStep n e (tab.getD (e - 1) 1) (tab.getD e 1) = true := by
  cases tab with
  | nil =>
    simp [checkDmaxTable] at htab
  | cons d0 rest =>
    unfold checkDmaxTable at htab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
    rcases htab with ⟨rfl, haux⟩
    refine ⟨rfl, fun e he1 hel => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hk : k < rest.length := by simpa using hel
    have hsub := checkDmaxTableAux_getD n rest 1 1 k haux hk
    have hidx : 1 + k = k + 1 := by omega
    rw [hidx] at hsub
    cases k with
    | zero => simpa using hsub
    | succ k' => simpa using hsub

/-- **Inductive `Dmax` step (`gcd_le_Dmax_of_subset_dvd`):**
if the conjecture holds below `n`, `v : Fin n → ℕ` is a positive counterexample (`¬ HasLR v`),
every subset of size `n - (e - 1)` has gcd `≤ Dprev`, and `checkDmaxStep n e Dprev Dcur = true`,
then any `d` dividing all speeds in a subset `C` of size `n - e` satisfies `d ≤ Dcur`. -/
theorem gcd_le_Dmax_of_subset_dvd {n e Dprev Dcur : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    (hstep : checkDmaxStep n e Dprev Dcur = true)
    (hIH : ∀ C' : Finset (Fin n), C'.card = n - (e - 1) →
      ∀ d' : ℕ, (∀ i ∈ C', d' ∣ v i) → d' ≤ Dprev)
    (C : Finset (Fin n)) (hC : C.card = n - e) (d : ℕ) (hdiv : ∀ i ∈ C, d ∣ v i) :
    d ≤ Dcur := by
  have hstep' := hstep
  unfold checkDmaxStep at hstep'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep'
  rcases hstep' with ⟨⟨he_pos, _, _, h2e⟩, _⟩
  have he_lt_n : e < n := by omega
  have hC_pos : 0 < C.card := by omega
  rcases Finset.card_pos.mp hC_pos with ⟨i₀, hi₀⟩
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (hdiv i₀ hi₀) (hv i₀)
  let S : Finset ℕ := C.image v
  have hS_lt_n : S.card < n := by
    have hle : S.card ≤ C.card := Finset.card_image_le
    omega
  let eFin := S.equivFin
  let w : Fin S.card → ℕ := fun k => (eFin.symm k).1
  have hw_inj : Function.Injective w := fun a b hab =>
    eFin.symm.injective (Subtype.ext hab)
  have hw_pos : ∀ k, 0 < w k := by
    intro k
    have hmem : (eFin.symm k).1 ∈ S := (eFin.symm k).2
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨i, _, hi⟩
    dsimp only [w]
    rw [← hi]
    exact hv i
  obtain ⟨τ, hτ_pos, hτ_dist⟩ := hprev S.card hS_lt_n w hw_inj hw_pos
  have hgap_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((S.card : ℝ) + 1) := by
    have hm1 : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
    have hmn : (S.card : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Nat.succ_le_succ hS_lt_n.le)
    exact one_div_le_one_div_of_le hm1 hmn
  have hτ_good : ∀ i ∈ C, (1 : ℝ) / ((n : ℝ) + 1) ≤ distToInt ((v i : ℝ) * τ) := by
    intro i hi
    have hmem : v i ∈ S := Finset.mem_image_of_mem v hi
    let k : Fin S.card := eFin ⟨v i, hmem⟩
    have hk : w k = v i := by simp only [w, k, Equiv.symm_apply_apply]
    have hdi := hτ_dist k
    rw [hk] at hdi
    exact hgap_le.trans hdi
  let bad : Fin n → Finset (Fin d) := fun j =>
    Finset.univ.filter fun r : Fin d =>
      distToInt ((v j : ℝ) * τ + (r : ℝ) * (v j : ℝ) / d) < 1 / ((n : ℝ) + 1)
  have hcover : (Finset.univ : Finset (Fin d)) ⊆ Cᶜ.biUnion bad := by
    intro r _
    let t : ℝ := τ + (r : ℝ) / d
    have ht_pos : 0 < t := add_pos_of_pos_of_nonneg hτ_pos (by positivity)
    have hnot : ¬ ∀ j : Fin n, (1 : ℝ) / ((n : ℝ) + 1) ≤ distToInt ((v j : ℝ) * t) := by
      intro hgood
      exact hce ⟨t, ht_pos, hgood⟩
    rw [not_forall] at hnot
    rcases hnot with ⟨j, hj_bad⟩
    rw [not_le] at hj_bad
    have hj_compl : j ∈ Cᶜ := by
      rw [Finset.mem_compl]
      intro hjC
      have hdiv_j : d ∣ v j := hdiv j hjC
      have hvj_eq : (v j : ℝ) * t = (v j : ℝ) * τ + ((r.1 * (v j / d) : ℕ) : ℝ) := by
        have hvd : (v j : ℝ) = (d : ℝ) * ((v j / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdiv_j).symm
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        dsimp only [t]
        rw [mul_add]
        congr 1
        rw [hvd]
        push_cast
        field_simp [hdR]
      rw [hvj_eq, distToInt_add_natCast] at hj_bad
      exact absurd hj_bad (not_lt.mpr (hτ_good j hjC))
    refine Finset.mem_biUnion.mpr ⟨j, hj_compl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hvj_mul : (v j : ℝ) * t = (v j : ℝ) * τ + (r : ℝ) * (v j : ℝ) / d := by
      dsimp only [t]; ring
    rwa [← hvj_mul]
  have hsum_ge : d ≤ ∑ j ∈ Cᶜ, (bad j).card := by
    calc d = (Finset.univ : Finset (Fin d)).card := (Fintype.card_fin d).symm
      _ ≤ (Cᶜ.biUnion bad).card := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Cᶜ, (bad j).card := Finset.card_biUnion_le
  let f : Fin n → ℕ := fun j =>
    Nat.gcd d (v j) * ((2 * (d / Nat.gcd d (v j)) + n) / (n + 1))
  have hsum_le_f : ∑ j ∈ Cᶜ, (bad j).card ≤ ∑ j ∈ Cᶜ, f j :=
    Finset.sum_le_sum fun j _ => card_bad_shifts_le d (v j) n hd (hv j) ((v j : ℝ) * τ)
  have hCc_card : Cᶜ.card = e := by
    rw [Finset.card_compl, Fintype.card_fin, hC]
    omega
  have hCc_ne : Cᶜ.Nonempty := Finset.card_pos.mp (hCc_card ▸ he_pos)
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image Cᶜ f hCc_ne
  have hsum_le_mul : ∑ j ∈ Cᶜ, f j ≤ e * f j₀ := by
    calc ∑ j ∈ Cᶜ, f j
        ≤ ∑ _j ∈ Cᶜ, f j₀ := Finset.sum_le_sum fun j hj => hj₀_max j hj
      _ = Cᶜ.card * f j₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ = e * f j₀ := by rw [hCc_card]
  have hd_le_mul : d ≤ e * f j₀ := hsum_ge.trans (hsum_le_f.trans hsum_le_mul)
  set g : ℕ := Nat.gcd d (v j₀)
  have hgd : g ∣ d := Nat.gcd_dvd_left d (v j₀)
  have hgvj : g ∣ v j₀ := Nat.gcd_dvd_right d (v j₀)
  have hj₀_notC : j₀ ∉ C := Finset.mem_compl.mp hj₀_mem
  have hC'_card : (insert j₀ C).card = n - (e - 1) := by
    rw [Finset.card_insert_of_notMem hj₀_notC, hC]
    omega
  have hC'_div : ∀ i ∈ insert j₀ C, g ∣ v i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiC
    · exact hgvj
    · exact hgd.trans (hdiv i hiC)
  have hg_le : g ≤ Dprev := hIH (insert j₀ C) hC'_card g hC'_div
  exact d_le_of_checkDmaxStep n e Dprev Dcur hstep hd ⟨g, hgd, hg_le, hd_le_mul⟩

/-- **Certified `Dmax` Table Soundness (`gcd_le_Dmax_of_table`):**
given any table `tab` passing `checkDmaxTable n tab = true`, any primitive positive
counterexample `v : Fin n → ℕ` (assuming `LonelyRunnerPosInt m (1 / (m + 1))` for all `m < n`)
satisfies `d ≤ tab.getD e 1` whenever `d` divides `n - e` coordinates of `v`. -/
theorem gcd_le_Dmax_of_table {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {tab : List ℕ} (htab : checkDmaxTable n tab = true) :
    ∀ e : ℕ, e < tab.length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ tab.getD e 1 := by
  intro e
  induction e with
  | zero =>
    intro _ C hC d hdiv
    have hC_univ : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hC)
    have hd_all : ∀ i : Fin n, d ∣ v i := fun i => hdiv i (hC_univ ▸ Finset.mem_univ i)
    have hd_gcd : d ∣ speedGcd v := Finset.dvd_gcd fun i _ => hd_all i
    rw [hprim] at hd_gcd
    have hd1 : d = 1 := Nat.dvd_one.mp hd_gcd
    rw [hd1, (checkDmaxTable_getD htab).1]
  | succ e' ih =>
    intro he C hC d hdiv
    have he1 : 1 ≤ e' + 1 := Nat.succ_pos e'
    have hstep : checkDmaxStep n (e' + 1) (tab.getD e' 1) (tab.getD (e' + 1) 1) = true := by
      simpa using (checkDmaxTable_getD htab).2 (e' + 1) he1 he
    have he'_lt : e' < tab.length := Nat.lt_of_succ_lt he
    exact gcd_le_Dmax_of_subset_dvd hprev hv hce hstep
      (fun C' hC' d' hdiv' => ih he'_lt C' hC' d' hdiv') C hC d hdiv

end DmaxTable

/-! ## §3  Certified `dmaxTable` for `n = 6..20` -/

section CertifiedTables

/-- Generalized GCD-shift upper bound table `Dmax(n, e)` for `n = 6..20`. -/
def dmaxTable (n : ℕ) : List ℕ :=
  match n with
  | 6  => [1, 1, 4, 72]
  | 7  => [1, 1, 2, 18]
  | 8  => [1, 1, 2, 12, 384]
  | 9  => [1, 1, 2, 12, 192]
  | 10 => [1, 1, 2, 12, 144, 7200]
  | 11 => [1, 1, 2, 6, 48, 1200]
  | 12 => [1, 1, 2, 6, 48, 960]
  | 13 => [1, 1, 2, 6, 48, 720]
  | 14 => [1, 1, 2, 6, 48, 480]
  | 15 => [1, 1, 2, 6, 24, 240]
  | 16 => [1, 1, 2, 6, 24, 240]
  | 17 => [1, 1, 2, 6, 24, 240]
  | 18 => [1, 1, 2, 6, 24, 240]
  | 19 => [1, 1, 2, 6, 24, 120]
  | 20 => [1, 1, 2, 6, 24, 120]
  | _  => [1]

theorem checkDmaxTable_6_ok  : checkDmaxTable 6  (dmaxTable 6)  = true := by decide +kernel
theorem checkDmaxTable_7_ok  : checkDmaxTable 7  (dmaxTable 7)  = true := by decide +kernel
theorem checkDmaxTable_8_ok  : checkDmaxTable 8  (dmaxTable 8)  = true := by decide +kernel
theorem checkDmaxTable_9_ok  : checkDmaxTable 9  (dmaxTable 9)  = true := by decide +kernel
theorem checkDmaxTable_10_ok : checkDmaxTable 10 (dmaxTable 10) = true := by decide +kernel
theorem checkDmaxTable_11_ok : checkDmaxTable 11 (dmaxTable 11) = true := by decide +kernel
theorem checkDmaxTable_12_ok : checkDmaxTable 12 (dmaxTable 12) = true := by decide +kernel
theorem checkDmaxTable_13_ok : checkDmaxTable 13 (dmaxTable 13) = true := by decide +kernel
theorem checkDmaxTable_14_ok : checkDmaxTable 14 (dmaxTable 14) = true := by decide +kernel
theorem checkDmaxTable_15_ok : checkDmaxTable 15 (dmaxTable 15) = true := by decide +kernel
theorem checkDmaxTable_16_ok : checkDmaxTable 16 (dmaxTable 16) = true := by decide +kernel
theorem checkDmaxTable_17_ok : checkDmaxTable 17 (dmaxTable 17) = true := by decide +kernel
theorem checkDmaxTable_18_ok : checkDmaxTable 18 (dmaxTable 18) = true := by decide +kernel
theorem checkDmaxTable_19_ok : checkDmaxTable 19 (dmaxTable 19) = true := by decide +kernel
theorem checkDmaxTable_20_ok : checkDmaxTable 20 (dmaxTable 20) = true := by decide +kernel

theorem checkDmaxTable_of_mem_Icc {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20) :
    checkDmaxTable n (dmaxTable n) = true := by
  interval_cases n
  · exact checkDmaxTable_6_ok
  · exact checkDmaxTable_7_ok
  · exact checkDmaxTable_8_ok
  · exact checkDmaxTable_9_ok
  · exact checkDmaxTable_10_ok
  · exact checkDmaxTable_11_ok
  · exact checkDmaxTable_12_ok
  · exact checkDmaxTable_13_ok
  · exact checkDmaxTable_14_ok
  · exact checkDmaxTable_15_ok
  · exact checkDmaxTable_16_ok
  · exact checkDmaxTable_17_ok
  · exact checkDmaxTable_18_ok
  · exact checkDmaxTable_19_ok
  · exact checkDmaxTable_20_ok

/-- Certified `Dmax` divisor upper bound for `6 ≤ n ≤ 20`:
any common divisor `d` of `n - e` speeds of a primitive counterexample `v : Fin n → ℕ`
satisfies `d ≤ (dmaxTable n).getD e 1`. -/
theorem gcd_le_Dmax_n {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {e : ℕ} (he : e < (dmaxTable n).length)
    {C : Finset (Fin n)} (hC : C.card = n - e)
    {d : ℕ} (hdiv : ∀ i ∈ C, d ∣ v i) :
    d ≤ (dmaxTable n).getD e 1 :=
  gcd_le_Dmax_of_table hprev hv hprim hce (checkDmaxTable_of_mem_Icc hn6 hn20)
    e he C hC d hdiv

end CertifiedTables

/-! ## §4  Prime-Free `Dmax` Heavy-Class Closure -/

section DmaxClosure

/-- **Monotonicity of `U_bound` in `d`:**
for `0 < k < n`, `0 < pref`, `0 < K_n`, `0 < th2`, and `0 < d₁ ≤ d₂` with `d₂ ^ 2 * th2 < 1`,
`Staged.U_bound n k pref K_n th2 d₁ ≤ Staged.U_bound n k pref K_n th2 d₂`. -/
theorem U_bound_mono {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {pref K_n th2 d₁ d₂ : ℝ}
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂_lt : d₂ ^ 2 * th2 < 1) :
    Staged.U_bound n k pref K_n th2 d₁ ≤ Staged.U_bound n k pref K_n th2 d₂ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hd_sq_le : d₁ ^ 2 ≤ d₂ ^ 2 := pow_le_pow_left₀ hd₁.le hd₁₂ 2
  have hρ₁_pos : 0 < d₁ ^ 2 * th2 := mul_pos (sq_pos_of_pos hd₁) hth2
  have hρ₁₂ : d₁ ^ 2 * th2 ≤ d₂ ^ 2 * th2 := mul_le_mul_of_nonneg_right hd_sq_le hth2.le
  have hfrac_le : d₁ ^ 2 * th2 / (1 - d₁ ^ 2 * th2) ≤ d₂ ^ 2 * th2 / (1 - d₂ ^ 2 * th2) :=
    Staged.div_one_sub_mono hρ₁_pos.le hρ₁₂ hd₂_lt
  have hρ₁_lt : d₁ ^ 2 * th2 < 1 := lt_of_le_of_lt hρ₁₂ hd₂_lt
  let base₁ : ℝ := ((n : ℝ) - (k : ℝ)) * (d₁ ^ 2 * th2) / ((k : ℝ) * (1 - d₁ ^ 2 * th2))
  let base₂ : ℝ := ((n : ℝ) - (k : ℝ)) * (d₂ ^ 2 * th2) / ((k : ℝ) * (1 - d₂ ^ 2 * th2))
  have hbase₁_pos : 0 < base₁ := by
    dsimp only [base₁]
    exact div_pos (mul_pos hnk_pos hρ₁_pos) (mul_pos hk_pos (sub_pos.mpr hρ₁_lt))
  have hbase_le : base₁ ≤ base₂ := by
    have hnk_k_pos : 0 < ((n : ℝ) - (k : ℝ)) / (k : ℝ) := div_pos hnk_pos hk_pos
    have h1 : base₁ = (((n : ℝ) - (k : ℝ)) / (k : ℝ)) * (d₁ ^ 2 * th2 / (1 - d₁ ^ 2 * th2)) :=
      (div_mul_div_comm _ _ _ _).symm
    have h2 : base₂ = (((n : ℝ) - (k : ℝ)) / (k : ℝ)) * (d₂ ^ 2 * th2 / (1 - d₂ ^ 2 * th2)) :=
      (div_mul_div_comm _ _ _ _).symm
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hfrac_le hnk_k_pos.le
  have hrpow_le : base₁ ^ ((k : ℝ) / (n : ℝ)) ≤ base₂ ^ ((k : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow hbase₁_pos.le hbase_le (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * K_n := by positivity
  let arg₁ : ℝ := pref * (base₁ ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n)
  let arg₂ : ℝ := pref * (base₂ ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n)
  have harg₁_pos : 0 < arg₁ :=
    div_pos (mul_pos hpref (Real.rpow_pos_of_pos hbase₁_pos _)) hden_pos
  have harg_le : arg₁ ≤ arg₂ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hpref.le) hden_pos.le
  have hlog_le : Real.log arg₁ ≤ Real.log arg₂ := Real.log_le_log harg₁_pos harg_le
  unfold Staged.U_bound
  exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- **Prime-Free `Dmax` Closure (`heavy_class_closed_Dmax`):**
if `1 ≤ d ≤ Dmax`, `Dmax ^ 2 * th2 < 1`, `U_bound n k pref K_n th2 Dmax < B_tgt`,
`B_tgt ≤ log (speedProd v)`, and `log (speedProd v) ≤ U_bound n k pref K_n th2 d` whenever
`d ^ 2 * th2 < 1`, then `False`. -/
theorem heavy_class_closed_Dmax {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (v : Fin n → ℕ)
    (d Dmax : ℕ) (hd : 1 ≤ d) (hd_le : d ≤ Dmax)
    {B_tgt pref K_n th2 : ℝ}
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2)
    (hDmax_th2 : (Dmax : ℝ) ^ 2 * th2 < 1)
    (hDmax_U : Staged.U_bound n k pref K_n th2 (Dmax : ℝ) < B_tgt)
    (hprior : B_tgt ≤ Real.log (speedProd v : ℝ))
    (hU_le : (d : ℝ) ^ 2 * th2 < 1 →
      Real.log (speedProd v : ℝ) ≤ Staged.U_bound n k pref K_n th2 (d : ℝ)) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_le_R : (d : ℝ) ≤ (Dmax : ℝ) := Nat.cast_le.mpr hd_le
  have hd_sq_le : (d : ℝ) ^ 2 ≤ (Dmax : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_le_R 2
  have hd_th2 : (d : ℝ) ^ 2 * th2 < 1 :=
    (mul_le_mul_of_nonneg_right hd_sq_le hth2.le).trans_lt hDmax_th2
  have hv_le := hU_le hd_th2
  have hmono := U_bound_mono hk hkn hpref hKn hth2 hd_pos hd_le_R hDmax_th2
  linarith

/-- Witness data for prime-free `Dmax` heavy-class closure on `(j, k)` with shift `a`. -/
structure DmaxWitness where
  j : ℕ
  k : ℕ
  a : ℕ
  Dmax : ℕ
  F : ℚ
  etaSq : ℚ
  uCert : Staged.RatLogCert
  deriving DecidableEq, Repr

/-- Unified sharp/AM-GM `H₀`-free `W`-cancelled verifier for prime-free `Dmax` closure:
checks `Dmax ^ 2 * th2 < 1` and `U_bound n k pref K_n th2 Dmax < B_tgt` via `Staged.RatLogCert`,
dispatching to the sharp `Cᶜ` factor `Mn ^ (n - k - 1) / (2 ^ k * (n - k) ^ k)` when
`Dmax ^ 2 * th2 < 1 / n` and falling back to AM-GM `1 / (2 ^ (n - 1) * (n - k) ^ n)` otherwise. -/
def checkDmaxWitnessH0FreeSharp (n j k Dmax : ℕ) (Mn F etaSq invGammaKnPowN B_tgt : ℚ)
    (uCert : Staged.RatLogCert) : Bool :=
  let th2 := (2 : ℚ) ^ j * (F / (j : ℚ)) ^ j / etaSq
  let d2th2 := (Dmax : ℚ) ^ 2 * th2
  let inner := ((n - k : ℕ) : ℚ) * d2th2 / ((k : ℚ) * (1 - d2th2))
  let prefPowN :=
    if d2th2 < 1 / (n : ℚ) then
      invGammaKnPowN * Mn ^ (n - k - 1) / ((2 : ℚ) ^ k * ((n - k : ℕ) : ℚ) ^ k)
    else
      invGammaKnPowN / ((2 : ℚ) ^ (n - 1) * ((n - k : ℕ) : ℚ) ^ n)
  let Xu := prefPowN * inner ^ k
  decide (1 ≤ Dmax ∧ 0 < invGammaKnPowN ∧ 0 < Mn ∧ 0 < F ∧ 0 < etaSq ∧
    1 ≤ j ∧ 1 ≤ k ∧ k < n ∧ d2th2 < 1 ∧ 0 < inner) &&
  Staged.checkRatLogCert 1 Xu B_tgt uCert

/-- Convenience wrapper for checking a `DmaxWitness` record. -/
def checkDmaxWitness (n : ℕ) (Mn invGammaKnPowN B_tgt : ℚ) (w : DmaxWitness) : Bool :=
  checkDmaxWitnessH0FreeSharp n w.j w.k w.Dmax Mn w.F w.etaSq invGammaKnPowN B_tgt w.uCert

private theorem flagK_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (Staged.flagK n : ℝ) := by
  have hKn := Staged.flagK_eq_prod_flagC_mul_flagTau (n := n) (m := n - 1) (r := 0) hn (by omega)
  have hτ : Staged.flagTau n 0 = 1 := by
    unfold Staged.flagTau
    have he : Finset.Icc (n - 0) (n - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Nat.sub_zero, Finset.notMem_empty, iff_false]; omega
    rw [he, Finset.prod_empty]
  rw [hτ, mul_one] at hKn
  have hKnR : (Staged.flagK n : ℝ) = ∏ j : Fin (n - 1), (Staged.flagC n (j.val + 1) : ℝ) := by
    exact_mod_cast hKn
  rw [hKnR]
  exact Finset.prod_pos fun j _ => Staged.flagC_pos (Nat.succ_pos _) (by omega)

private theorem gammaFromPool_pos_of_checkPool {n : ℕ} (hn : 1 ≤ n)
    {Fs ds : Fin (n - 1) → ℚ} (hpool : Staged.checkPool Fs ds = true) :
    (0 : ℝ) < (Staged.gammaFromPool n (n - 1) ds : ℝ) := by
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, _, _⟩
  unfold Staged.gammaFromPool
  push_cast
  refine Finset.prod_pos fun j _ =>
    div_pos (hds_pos j) (Staged.flagC_pos (Nat.succ_pos _) (by omega))

theorem checkDmaxWitnessH0FreeSharp_sound {n j k Dmax : ℕ}
    {Mn F etaSq invGammaKnPowN gammaPrev B_tgt : ℚ} {uCert : Staged.RatLogCert}
    (hγ : 0 < (gammaPrev : ℝ))
    (hinv : (invGammaKnPowN : ℝ) = (1 / ((gammaPrev : ℝ) * (Staged.flagK n : ℝ))) ^ n)
    (hw : checkDmaxWitnessH0FreeSharp n j k Dmax Mn F etaSq invGammaKnPowN B_tgt uCert = true) :
    let K_n : ℝ := (Staged.flagK n : ℝ)
    let th2 : ℝ := (2 : ℝ) ^ j * ((F : ℝ) / (j : ℝ)) ^ j / (etaSq : ℝ)
    let pref : ℝ :=
      if (Dmax : ℝ) ^ 2 * th2 < 1 / (n : ℝ) then
        4 * (n : ℝ) ^ 2 * (Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) /
          ((gammaPrev : ℝ) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) *
            ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)))
      else
        4 * (n : ℝ) ^ 2 /
          ((gammaPrev : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (k : ℝ)))
    1 ≤ j ∧ 1 ≤ k ∧ k < n ∧ 1 ≤ Dmax ∧ 0 < (F : ℝ) ∧ 0 < (etaSq : ℝ) ∧
    0 < pref ∧ 0 < K_n ∧ 0 < th2 ∧
    (Dmax : ℝ) ^ 2 * th2 < 1 ∧
    Staged.U_bound n k pref K_n th2 (Dmax : ℝ) < (B_tgt : ℝ) := by
  unfold checkDmaxWitnessH0FreeSharp at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hDmax, _hinv_pos, hMn, hF, heta, hj1, hk1, hkn, hd2th2, hinner⟩, hu⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hKn_pos : (0 : ℝ) < (Staged.flagK n : ℝ) := flagK_pos_of_pos hn1
  set th2Q : ℚ := (2 : ℚ) ^ j * (F / (j : ℚ)) ^ j / etaSq
  set d2th2Q : ℚ := (Dmax : ℚ) ^ 2 * th2Q
  set innerQ : ℚ := ((n - k : ℕ) : ℚ) * d2th2Q / ((k : ℚ) * (1 - d2th2Q))
  set prefPowNQ : ℚ :=
    if d2th2Q < 1 / (n : ℚ) then
      invGammaKnPowN * Mn ^ (n - k - 1) / ((2 : ℚ) ^ k * ((n - k : ℕ) : ℚ) ^ k)
    else
      invGammaKnPowN / ((2 : ℚ) ^ (n - 1) * ((n - k : ℕ) : ℚ) ^ n)
  set XuQ : ℚ := prefPowNQ * innerQ ^ k
  set th2R : ℝ := (2 : ℝ) ^ j * ((F : ℝ) / (j : ℝ)) ^ j / (etaSq : ℝ)
  have hth2_eq : (th2Q : ℝ) = th2R := by
    simp only [th2Q, th2R]; push_cast; rfl
  have hMnR : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn
  have hFR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have hetaR : (0 : ℝ) < (etaSq : ℝ) := by exact_mod_cast heta
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hth2_pos : 0 < th2R := by positivity
  have hd2_eq : (d2th2Q : ℝ) = (Dmax : ℝ) ^ 2 * th2R := by
    simp only [d2th2Q]; push_cast [hth2_eq]; rfl
  have hd2_lt : (Dmax : ℝ) ^ 2 * th2R < 1 := by
    rw [← hd2_eq]; exact_mod_cast hd2th2
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hinner_eq : (innerQ : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((Dmax : ℝ) ^ 2 * th2R) /
        ((k : ℝ) * (1 - (Dmax : ℝ) ^ 2 * th2R)) := by
    simp only [innerQ]; push_cast [hnk_cast, hd2_eq]; rfl
  have hinner_pos : (0 : ℝ) < (innerQ : ℝ) := by exact_mod_cast hinner
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  let prefR : ℝ :=
    if (Dmax : ℝ) ^ 2 * th2R < 1 / (n : ℝ) then
      4 * (n : ℝ) ^ 2 * (Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) /
        ((gammaPrev : ℝ) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) *
          ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)))
    else
      4 * (n : ℝ) ^ 2 /
        ((gammaPrev : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (k : ℝ)))
  have hsharp_iff : ((Dmax : ℝ) ^ 2 * th2R < 1 / (n : ℝ)) ↔ d2th2Q < 1 / (n : ℚ) := by
    have hinvn : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
    rw [← hd2_eq, ← hinvn]
    exact Rat.cast_lt (K := ℝ)
  have hpref_pos : 0 < prefR := by
    dsimp only [prefR]
    split_ifs
    · have hM_rp : 0 < (Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) :=
        Real.rpow_pos_of_pos hMnR _
      have h2_rp : 0 < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have hnk_rp : 0 < ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)) :=
        Real.rpow_pos_of_pos hnk_pos _
      exact div_pos (by positivity) (mul_pos (mul_pos hγ h2_rp) hnk_rp)
    · have h2_rp : 0 < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      exact div_pos (by positivity) (mul_pos (mul_pos hγ h2_rp) hnk_pos)
  let ratioPref : ℝ := prefR / (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))
  have hratioPref_pos : 0 < ratioPref := by
    dsimp only [ratioPref]
    exact div_pos hpref_pos (by positivity)
  have hratioPref_pow : ratioPref ^ n = (prefPowNQ : ℝ) := by
    by_cases hsh : d2th2Q < 1 / (n : ℚ)
    · have hshR : (Dmax : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := hsharp_iff.mpr hsh
      have hMn_pow : ((Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ))) ^ n =
          (Mn : ℝ) ^ (n - k - 1) := by
        rw [← Real.rpow_natCast ((Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ))) n,
          ← Real.rpow_mul hMnR.le, div_mul_cancel₀ _ hn_posR.ne', Real.rpow_natCast]
      have h2k_pow : ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ n = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) n,
          ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_posR.ne', Real.rpow_natCast]
      have hnk_pow : (((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ))) ^ n =
          ((n - k : ℕ) : ℝ) ^ k := by
        rw [← Real.rpow_natCast (((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ))) n,
          ← Real.rpow_mul hnk_pos.le, div_mul_cancel₀ _ hn_posR.ne', Real.rpow_natCast, hnk_cast]
      have h2_rp_ne : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hnk_rp_ne : ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hnk_pos _).ne'
      have hratio_simp : ratioPref =
          ((Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) /
            ((gammaPrev : ℝ) * (Staged.flagK n : ℝ) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) *
              ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)))) := by
        dsimp only [ratioPref, prefR]
        split_ifs
        field_simp [hn_posR.ne', hγ.ne', hKn_pos.ne', h2_rp_ne, hnk_rp_ne]
      have hpp_R : (prefPowNQ : ℝ) =
          (invGammaKnPowN : ℝ) * (Mn : ℝ) ^ (n - k - 1) /
            ((2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k) := by
        dsimp only [prefPowNQ]
        split_ifs
        push_cast
        rfl
      rw [hpp_R, hinv, hratio_simp, div_pow, hMn_pow, mul_pow, mul_pow, mul_pow,
        h2k_pow, hnk_pow]
      ring
    · have hshR : ¬ ((Dmax : ℝ) ^ 2 * th2R < 1 / (n : ℝ)) := by
        intro hc; exact hsh (hsharp_iff.mp hc)
      have h2r_pos : 0 < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have h2r_pow : ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = (2 : ℝ) ^ (n - 1) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) n,
          ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_posR.ne',
          ← Real.rpow_natCast (2 : ℝ) (n - 1), Nat.cast_sub hn1]
        simp
      have hratio_simp : ratioPref =
          (1 / ((gammaPrev : ℝ) * (Staged.flagK n : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
            ((n : ℝ) - (k : ℝ)))) := by
        dsimp only [ratioPref, prefR]
        split_ifs
        field_simp [hn_posR.ne', hγ.ne', hKn_pos.ne', h2r_pos.ne', hnk_pos.ne']
      have hpp_R : (prefPowNQ : ℝ) =
          (invGammaKnPowN : ℝ) / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n) := by
        dsimp only [prefPowNQ]
        split_ifs
        push_cast
        rfl
      rw [hpp_R, hinv, hratio_simp, div_pow, one_pow, mul_pow, mul_pow, mul_pow, h2r_pow,
        ← hnk_cast]
      ring
  have hXu_log := Staged.half_mul_log_lt_of_checkRatLogCert hu
  have hXu_eq : ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) =
      Staged.U_bound n k prefR (Staged.flagK n : ℝ) th2R (Dmax : ℝ) := by
    have hXuR : (XuQ : ℝ) = ratioPref ^ n * (innerQ : ℝ) ^ k := by
      have h1 : (XuQ : ℝ) = (prefPowNQ : ℝ) * (innerQ : ℝ) ^ k := by
        simp only [XuQ]; push_cast; rfl
      rw [h1, hratioPref_pow]
    have hrpow : (ratioPref * (innerQ : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n : ℝ) = (XuQ : ℝ) := by
      rw [hXuR, Real.mul_rpow hratioPref_pos.le (Real.rpow_nonneg hinner_pos.le _),
        ← Real.rpow_mul hinner_pos.le, div_mul_cancel₀ _ hn_posR.ne',
        Real.rpow_natCast, Real.rpow_natCast]
    have hlhs_pos : 0 < ratioPref * (innerQ : ℝ) ^ ((k : ℝ) / (n : ℝ)) :=
      mul_pos hratioPref_pos (Real.rpow_pos_of_pos hinner_pos _)
    have harg_eq : ratioPref * (innerQ : ℝ) ^ ((k : ℝ) / (n : ℝ)) =
        prefR * (((n : ℝ) - (k : ℝ)) * ((Dmax : ℝ) ^ 2 * th2R) /
          ((k : ℝ) * (1 - (Dmax : ℝ) ^ 2 * th2R))) ^ ((k : ℝ) / (n : ℝ)) /
          (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
      dsimp only [ratioPref]
      rw [← hinner_eq]
      ring
    unfold Staged.U_bound
    calc ((1 : ℝ) / 2) * Real.log (XuQ : ℝ)
        = ((1 : ℝ) / 2) * Real.log
            ((ratioPref * (innerQ : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n : ℝ)) := by rw [hrpow]
      _ = ((1 : ℝ) / 2) *
            ((n : ℝ) * Real.log (ratioPref * (innerQ : ℝ) ^ ((k : ℝ) / (n : ℝ)))) := by
            rw [Real.log_rpow hlhs_pos]
      _ = ((n : ℝ) / 2) * Real.log (ratioPref * (innerQ : ℝ) ^ ((k : ℝ) / (n : ℝ))) := by ring
      _ = ((n : ℝ) / 2) * _ := by rw [harg_eq]
  have hU_lt : Staged.U_bound n k prefR (Staged.flagK n : ℝ) th2R (Dmax : ℝ) < (B_tgt : ℝ) := by
    rw [← hXu_eq]
    simpa using hXu_log
  exact ⟨hj1, hk1, hkn, hDmax, hFR, hetaR, hpref_pos, hKn_pos, hth2_pos, hd2_lt, hU_lt⟩

/-- **Unconditional Prime-Free `Dmax` Closure (`heavy_class_closed_Dmax_of_witness_H0Free`):**
given a certified `checkDmaxWitnessH0FreeSharp` witness at `Dmax` and a parallel class `C`
of size `k` with common divisor `1 ≤ d_div ≤ Dmax`, closes `B_tgt ≤ log (speedProd v)`
unconditionally without prime factors via `FlagGeometry.log_prod_le_U_bound_of_projected_covol_sharp`
(when `Dmax ^ 2 * th2 < 1 / n`) or `FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm`. -/
theorem heavy_class_closed_Dmax_of_witness_H0Free {n : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i m => (z i m : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      WeightedRounding.wInner
        (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      WeightedRounding.wProjOff
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
          (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          WeightedRounding.wProjOff
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * WeightedRounding.wNormSq
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * WeightedRounding.wNormSq
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1 + 1, h⟩))
    (Fs ds : Fin (n - 1) → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ r : Fin (n - 1),
      (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
        WeightedRounding.wNormSq
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
    {j k Dmax : ℕ} {Mn F etaSq invGammaKnPowN B_tgt : ℚ} {uCert : Staged.RatLogCert}
    (hinv : invGammaKnPowN = (1 / (Staged.gammaFromPool n (n - 1) ds * Staged.flagK n)) ^ n)
    (hMn_pos : 0 < (Mn : ℝ))
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    (hw : checkDmaxWitnessH0FreeSharp n j k Dmax Mn F etaSq invGammaKnPowN B_tgt uCert = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hd_le : d_div ≤ Dmax)
    (hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (F : ℝ))
    (hprod_sub : (etaSq : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False := by
  have hn_pos : 0 < n := by
    unfold checkDmaxWitnessH0FreeSharp at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    omega
  have hγ_pos : (0 : ℝ) < (Staged.gammaFromPool n (n - 1) ds : ℝ) :=
    gammaFromPool_pos_of_checkPool hn_pos hpool
  have hinvR : (invGammaKnPowN : ℝ) =
      (1 / ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (Staged.flagK n : ℝ))) ^ n := by
    exact_mod_cast hinv
  rcases checkDmaxWitnessH0FreeSharp_sound hγ_pos hinvR hw with
    ⟨hj1, hk1, hkn, _, hF_pos, heta_pos, hpref_pos, hKn_pos, hth2_pos, hDmax_lt, hU_Dmax⟩
  set th2 : ℝ := (2 : ℝ) ^ j * ((F : ℝ) / (j : ℝ)) ^ j / (etaSq : ℝ)
  have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
  by_cases hsharp : (Dmax : ℝ) ^ 2 * th2 < 1 / (n : ℝ)
  · split_ifs at hpref_pos hU_Dmax
    have hd_le_R : (d_div : ℝ) ≤ (Dmax : ℝ) := Nat.cast_le.mpr hd_le
    have hd_sq_le : (d_div : ℝ) ^ 2 ≤ (Dmax : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_le_R 2
    have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2 < 1 / (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hd_sq_le hth2_pos.le).trans_lt hsharp
    have hU_le :
        (d_div : ℝ) ^ 2 * th2 < 1 →
          Real.log (speedProd v : ℝ) ≤
            Staged.U_bound n k
              (4 * (n : ℝ) ^ 2 * (Mn : ℝ) ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) /
                ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) *
                  ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ))))
              (Staged.flagK n : ℝ) th2 (d_div : ℝ) := by
      intro _
      exact (FlagGeometry.log_prod_le_U_bound_of_projected_covol_sharp hn_pos
        hk1 hkn hj1 v hv k₀ hmax z hdet bStar horth hgs ht_kz
        Fs ds hpool hsat C hk_eq t_sub ht_sub hMn_pos hMn_bound hF_pos heta_pos hd_pos
        rfl hd_lt_inv_n hsum_sub hprod_sub).2
    exact heavy_class_closed_Dmax hk1 hkn v d_div Dmax hd hd_le
      hpref_pos hKn_pos hth2_pos hDmax_lt hU_Dmax hprior hU_le
  · split_ifs at hpref_pos hU_Dmax
    have hU_le :
        (d_div : ℝ) ^ 2 * th2 < 1 →
          Real.log (speedProd v : ℝ) ≤
            Staged.U_bound n k
              (4 * (n : ℝ) ^ 2 /
                ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
                  ((n : ℝ) - (k : ℝ))))
              (Staged.flagK n : ℝ) th2 (d_div : ℝ) := by
      intro hd_lt
      exact (FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm hn_pos
        hk1 hkn hj1 v hv k₀ hmax z hdet bStar horth hgs ht_kz
        Fs ds hpool hsat C hk_eq t_sub ht_sub hF_pos heta_pos hd_pos
        rfl hd_lt hsum_sub hprod_sub).2
    exact heavy_class_closed_Dmax hk1 hkn v d_div Dmax hd hd_le
      hpref_pos hKn_pos hth2_pos hDmax_lt hU_Dmax hprior hU_le

/-- End-to-end prime-free `Dmax` closure combining `gcd_le_Dmax_of_table` and
`heavy_class_closed_Dmax_of_witness_H0Free`. -/
theorem heavy_class_closed_Dmax_of_table {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i m => (z i m : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      WeightedRounding.wInner
        (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      WeightedRounding.wProjOff
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
          (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          WeightedRounding.wProjOff
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * WeightedRounding.wNormSq
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * WeightedRounding.wNormSq
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1 + 1, h⟩))
    (Fs ds : Fin (n - 1) → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ r : Fin (n - 1),
      (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
        WeightedRounding.wNormSq
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
    {tab : List ℕ} (htab : checkDmaxTable n tab = true)
    {j k : ℕ} (he : n - k < tab.length)
    {Mn F etaSq invGammaKnPowN B_tgt : ℚ} {uCert : Staged.RatLogCert}
    (hinv : invGammaKnPowN = (1 / (Staged.gammaFromPool n (n - 1) ds * Staged.flagK n)) ^ n)
    (hMn_pos : 0 < (Mn : ℝ))
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    (hw : checkDmaxWitnessH0FreeSharp n j k (tab.getD (n - k) 1)
      Mn F etaSq invGammaKnPowN B_tgt uCert = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (F : ℝ))
    (hprod_sub : (etaSq : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False := by
  have hk_le : k ≤ n := hk_eq ▸ (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
  have hd_le : d_div ≤ tab.getD (n - k) 1 :=
    gcd_le_Dmax_of_table hprev hv hprim hce htab (n - k) he C (by omega : C.card = n - (n - k)) d_div hdiv
  exact heavy_class_closed_Dmax_of_witness_H0Free v hv k₀ hmax z hdet bStar horth hgs ht_kz
    Fs ds hpool hsat hinv hMn_pos hMn_bound hw C hk_eq d_div hd hd_le hprior
    t_sub ht_sub hsum_sub hprod_sub

/-- Look up the rank-`r` covolume-over-`ds` bound `λ_r` in an association list `lamList`. -/
def lookupLambda (lamList : List (ℕ × ℚ)) (r : ℕ) : ℚ :=
  match lamList.find? (fun p => p.1 == r) with
  | some (_, lam) => lam
  | none => 0

/-- Exact rank-`r` prefactor power `(pref)^n` in `ℚ` for cell-coupled `U_bound`:
for `r = 0`, uses the sharp `k₀ ∈ Cᶜ \ J` factor `λ₀^n * M_n^(e - 1) / (2^k * e^k)` (or AM-GM);
for `r ≥ 1`, uses the cell-coupled cancellation `λ_r^n * 2^(e + r - min r e) * M_n^(e - min r e) / e^k`
(or AM-GM `λ_r^n * 2^r / e^n`). -/
def rankPrefPowN (n k : ℕ) (Mn : ℚ) (isSharp : Bool) (r : ℕ) (lam : ℚ) : ℚ :=
  let e := n - k
  if r = 0 then
    let am := lam ^ n / ((2 : ℚ) ^ (n - 1) * (e : ℚ) ^ n)
    if isSharp then min (lam ^ n * Mn ^ (e - 1) / ((2 : ℚ) ^ k * (e : ℚ) ^ k)) am
    else am
  else
    let am := lam ^ n * (2 : ℚ) ^ r / ((e : ℚ) ^ n)
    if isSharp then
      let a := min r e
      min (lam ^ n * (2 : ℚ) ^ (e + r - a) * Mn ^ (e - a) / ((e : ℚ) ^ k)) am
    else am

/-- Maximum `rankPrefPowN` across all `(r, λ_r)` entries of `lamList` (floored at `0`). -/
def maxCellPrefPowN (n k : ℕ) (Mn : ℚ) (isSharp : Bool) (lamList : List (ℕ × ℚ)) : ℚ :=
  lamList.foldl (fun acc p => max acc (rankPrefPowN n k Mn isSharp p.1 p.2)) 0

private theorem foldl_max_ge_init {α : Type*} (f : α → ℚ) :
    ∀ (xs : List α) (init : ℚ),
      init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
        ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  intro xs
  induction xs with
  | nil =>
    intro init
    exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    intro init
    have hrest := ih (max init (f a))
    refine ⟨(le_max_left init (f a)).trans hrest.1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx_rest
    · exact (le_max_right init (f x)).trans hrest.1
    · exact hrest.2 x hx_rest

theorem rankPrefPowN_le_maxCellPrefPowN {n k : ℕ} {Mn : ℚ} {isSharp : Bool}
    {lamList : List (ℕ × ℚ)} {r : ℕ} {lam : ℚ} (hmem : (r, lam) ∈ lamList) :
    rankPrefPowN n k Mn isSharp r lam ≤ maxCellPrefPowN n k Mn isSharp lamList := by
  unfold maxCellPrefPowN
  exact (foldl_max_ge_init (fun p : ℕ × ℚ => rankPrefPowN n k Mn isSharp p.1 p.2) lamList 0).2
    (r, lam) hmem

/-- **Cell-Coupled Sharp/AM-GM `Dmax` Witness Verifier (`checkDmaxWitnessCellSharp`):**
Checks `Dmax^2 * th2 < 1`, dispatches `isSharp := (Dmax^2 * th2 < 1 / n)`, computes
`prefPowN := maxCellPrefPowN n k Mn isSharp lamList`, and verifies `1/2 * log(prefPowN * inner^k) < B_tgt`. -/
def checkDmaxWitnessCellSharp (n j k Dmax : ℕ) (Mn F etaSq B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (uCert : Staged.RatLogCert) : Bool :=
  let th2 := (2 : ℚ) ^ j * (F / (j : ℚ)) ^ j / etaSq
  let d2th2 := (Dmax : ℚ) ^ 2 * th2
  let isSharp := decide (d2th2 < 1 / (n : ℚ))
  let inner := ((n - k : ℕ) : ℚ) * d2th2 / ((k : ℚ) * (1 - d2th2))
  let prefPowN := maxCellPrefPowN n k Mn isSharp lamList
  let Xu := prefPowN * inner ^ k
  decide (1 ≤ j ∧ 1 ≤ k ∧ k < n ∧ 1 ≤ Dmax ∧ 0 < F ∧ 0 < etaSq ∧
    0 < Mn ∧ 2 * Mn ≤ 1 ∧ 0 < prefPowN ∧ d2th2 < 1 ∧ 0 < inner) &&
  Staged.checkRatLogCert 1 Xu B_tgt uCert

private theorem inner_mono_of_le {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx12 : x₁ ≤ x₂) (hx₂_lt : x₂ < 1) :
    ((n - k : ℕ) : ℝ) * x₁ / ((k : ℝ) * (1 - x₁)) ≤
      ((n - k : ℕ) : ℝ) * x₂ / ((k : ℝ) * (1 - x₂)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1x₁ : 0 < 1 - x₁ := by linarith
  have h1x₂ : 0 < 1 - x₂ := sub_pos.mpr hx₂_lt
  have hfrac : x₁ / (1 - x₁) ≤ x₂ / (1 - x₂) := by
    rw [div_le_div_iff₀ h1x₁ h1x₂]
    nlinarith
  have hnk_k_pos : 0 < ((n - k : ℕ) : ℝ) / (k : ℝ) := div_pos hnk_pos hk_pos
  have h1 : ((n - k : ℕ) : ℝ) * x₁ / ((k : ℝ) * (1 - x₁)) =
      (((n - k : ℕ) : ℝ) / (k : ℝ)) * (x₁ / (1 - x₁)) := by
    field_simp [hk_pos.ne', h1x₁.ne']
  have h2 : ((n - k : ℕ) : ℝ) * x₂ / ((k : ℝ) * (1 - x₂)) =
      (((n - k : ℕ) : ℝ) / (k : ℝ)) * (x₂ / (1 - x₂)) := by
    field_simp [hk_pos.ne', h1x₂.ne']
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hfrac hnk_k_pos.le

/-- **Cell-Coupled End-to-End Prime-Free `Dmax` Closure (`heavy_class_closed_Dmax_of_cell_table`):**
Given ANY rank-`r` cell `(r, m, Dcell, Fs, ds)` with `m + r = n - 1`, `(r, lam) ∈ lamList`,
and `Dcell / (∏ ds) ≤ lam`, plus a certified `checkDmaxWitnessCellSharp` witness against `tab` and
`B_tgt ≤ log(speedProd v)`, derives `False` unconditionally without prime factors. -/
theorem heavy_class_closed_Dmax_of_cell_table {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
      (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      WeightedRounding.wInner
        (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      WeightedRounding.wProjOff
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          WeightedRounding.wProjOff
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    {r m : ℕ} (hmr : m + r = n - 1)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩) ≤
        4 * WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        WeightedRounding.wNormSq
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {Dcell : ℕ} (hD_pos : 0 < Dcell) (hD_zero : r = 0 → Dcell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ))
    {tab : List ℕ} (htab : checkDmaxTable n tab = true)
    {j k : ℕ} (he : n - k < tab.length)
    {Mn F etaSq B_tgt : ℚ} {lamList : List (ℕ × ℚ)} {lam : ℚ} {uCert : Staged.RatLogCert}
    (hlam_mem : (r, lam) ∈ lamList)
    (hlam_le : (Dcell : ℚ) / (∏ i : Fin m, ds i) ≤ lam)
    (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
    (hw : checkDmaxWitnessCellSharp n j k (tab.getD (n - k) 1) Mn F etaSq B_tgt lamList uCert = true)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
    (hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ (F : ℝ))
    (hprod_sub : (etaSq : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    False := by
  set Dmax : ℕ := tab.getD (n - k) 1
  unfold checkDmaxWitnessCellSharp at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hj1, hk1, hkn, hDmax, hFQ, hetaQ, hMnQ, hMn2Q, hpref_posQ, hd2th2Q, hinnerQ⟩, huCert⟩
  have hn_pos : 0 < n := by omega
  have hd_le_Dmax : d_div ≤ Dmax :=
    gcd_le_Dmax_of_table hprev hv hprim hce htab (n - k) he C (by omega : C.card = n - (n - k)) d_div hdiv
  have hd_posR : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
  have hd_leR : (d_div : ℝ) ≤ (Dmax : ℝ) := Nat.cast_le.mpr hd_le_Dmax
  have hFR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hFQ
  have hetaR : (0 : ℝ) < (etaSq : ℝ) := by exact_mod_cast hetaQ
  have hMn_pos : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMnQ
  have hMn_2le : 2 * (Mn : ℝ) ≤ 1 := by exact_mod_cast hMn2Q
  set th2Q : ℚ := (2 : ℚ) ^ j * (F / (j : ℚ)) ^ j / etaSq
  set d2th2Q : ℚ := (Dmax : ℚ) ^ 2 * th2Q
  set th2R : ℝ := (2 : ℝ) ^ j * ((F : ℝ) / (j : ℝ)) ^ j / (etaSq : ℝ)
  have hth2_eq : (th2Q : ℝ) = th2R := by simp only [th2Q, th2R]; push_cast; rfl
  have hth2_pos : 0 < th2R := by positivity
  have hd2_eq : (d2th2Q : ℝ) = (Dmax : ℝ) ^ 2 * th2R := by simp only [d2th2Q]; push_cast [hth2_eq]; rfl
  have hDmax_lt1 : (Dmax : ℝ) ^ 2 * th2R < 1 := by rw [← hd2_eq]; exact_mod_cast hd2th2Q
  have hd_sq_le : (d_div : ℝ) ^ 2 ≤ (Dmax : ℝ) ^ 2 := pow_le_pow_left₀ hd_posR.le hd_leR 2
  have hd_lt1 : (d_div : ℝ) ^ 2 * th2R < 1 :=
    (mul_le_mul_of_nonneg_right hd_sq_le hth2_pos.le).trans_lt hDmax_lt1
  have hd_pos2 : 0 < (d_div : ℝ) ^ 2 * th2R := mul_pos (sq_pos_of_pos hd_posR) hth2_pos
  have hlam_geR : (Dcell : ℝ) / (∏ i : Fin m, (ds i : ℝ)) ≤ (lam : ℝ) := by
    have h1 : (((Dcell : ℚ) / (∏ i : Fin m, ds i) : ℚ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_le
    simpa using h1
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, _, _⟩
  have hds_prod_pos : (0 : ℝ) < ∏ i : Fin m, (ds i : ℝ) := Finset.prod_pos fun i _ => hds_pos i
  have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_geR
  have hlamQ_pos : (0 : ℚ) < lam := by exact_mod_cast hlam_pos
  set isSharp : Bool := decide (d2th2Q < 1 / (n : ℚ))
  let innerD : ℝ := ((n - k : ℕ) : ℝ) * ((d_div : ℝ) ^ 2 * th2R) / ((k : ℝ) * (1 - (d_div : ℝ) ^ 2 * th2R))
  let innerM : ℝ := ((n - k : ℕ) : ℝ) * ((Dmax : ℝ) ^ 2 * th2R) / ((k : ℝ) * (1 - (Dmax : ℝ) ^ 2 * th2R))
  have hinner_mono : innerD ≤ innerM :=
    inner_mono_of_le hk1 hkn hd_pos2 (mul_le_mul_of_nonneg_right hd_sq_le hth2_pos.le) hDmax_lt1
  have hinnerD_pos : 0 < innerD := by
    have : 0 < 1 - (d_div : ℝ) ^ 2 * th2R := sub_pos.mpr hd_lt1
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    positivity
  let prefQ : ℚ := rankPrefPowN n k Mn isSharp r lam
  have hpref_posQ : 0 < prefQ := by
    dsimp [prefQ, rankPrefPowN]
    have he_posQ : (0 : ℚ) < ((n - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hk_posQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    split_ifs <;> positivity
  have hpref_leQ : prefQ ≤ maxCellPrefPowN n k Mn isSharp lamList :=
    rankPrefPowN_le_maxCellPrefPowN hlam_mem
  have hXu_log := Staged.half_mul_log_lt_of_checkRatLogCert huCert
  set innerMQ : ℚ := ((n - k : ℕ) : ℚ) * d2th2Q / ((k : ℚ) * (1 - d2th2Q))
  set XuQ : ℚ := maxCellPrefPowN n k Mn isSharp lamList * innerMQ ^ k
  have hinnerM_eq : (innerMQ : ℝ) = innerM := by
    simp only [innerMQ, innerM]; push_cast [hd2_eq]; rfl
  have hlog_speed : Real.log (speedProd v : ℝ) ≤ ((1 : ℝ) / 2) * Real.log ((prefQ : ℝ) * innerD ^ k) := by
    by_cases hsh : d2th2Q < 1 / (n : ℚ)
    · have hsh_true : isSharp = true := decide_eq_true hsh
      have hd2_lt_inv_n : (Dmax : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := by
        have h1 : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
        rw [← hd2_eq, ← h1]
        exact_mod_cast hsh
      have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2R < 1 / (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hd_sq_le hth2_pos.le).trans_lt hd2_lt_inv_n
      have hbound_sh := FlagGeometry.log_prod_le_cell_sharp hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
        hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
        hlam_geR C hk_eq t_sub ht_sub hMn_pos hMn_2le hMn_bound hFR hetaR hd_posR rfl hd_lt_inv_n
        hsum_sub hprod_sub
      have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
        hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
        hlam_geR C hk_eq t_sub ht_sub hFR hetaR hd_posR rfl hd_lt1 hsum_sub hprod_sub
      by_cases hr0 : r = 0
      · set shR : ℝ := (lam : ℝ) ^ n * (Mn : ℝ) ^ ((n - k) - 1) / ((2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k)
        set amR : ℝ := (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)
        have hpref_min : (prefQ : ℝ) = min shR amR := by
          dsimp only [prefQ, rankPrefPowN]
          simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
          push_cast [shR, amR]; rfl
        rw [hpref_min]
        rcases min_choice shR amR with hmin | hmin
        · rw [hmin]; simpa [shR, hr0] using hbound_sh
        · rw [hmin]; simpa [amR, hr0] using hbound_am
      · set shR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ ((n - k) + r - min r (n - k)) *
            (Mn : ℝ) ^ ((n - k) - min r (n - k)) / ((n - k : ℕ) : ℝ) ^ k
        set amR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ r / ((n - k : ℕ) : ℝ) ^ n
        have hpref_min : (prefQ : ℝ) = min shR amR := by
          dsimp only [prefQ, rankPrefPowN]
          simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
          push_cast [shR, amR]; rfl
        rw [hpref_min]
        rcases min_choice shR amR with hmin | hmin
        · rw [hmin]; simpa [shR, hr0] using hbound_sh
        · rw [hmin]; simpa [amR, hr0] using hbound_am
    · have hsh_false : isSharp = false := decide_eq_false hsh
      have hbound := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
        hdet bStar horth hgs ht_kz Fs ds hpool hsat h hh_li hh_v hh_z hD_pos hD_zero hD_le
        hlam_geR C hk_eq t_sub ht_sub hFR hetaR hd_posR rfl hd_lt1 hsum_sub hprod_sub
      have hpref_eqR : (prefQ : ℝ) =
          if r = 0 then (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)
          else (lam : ℝ) ^ n * (2 : ℝ) ^ r / ((n - k : ℕ) : ℝ) ^ n := by
        dsimp only [prefQ, rankPrefPowN]
        by_cases hr0 : r = 0
        · simp [hr0, hsh_false]
        · simp [hr0, hsh_false]
      rw [hpref_eqR]
      exact hbound
  have harg_le : (prefQ : ℝ) * innerD ^ k ≤ (XuQ : ℝ) := by
    have hpref_leR : (prefQ : ℝ) ≤ (maxCellPrefPowN n k Mn isSharp lamList : ℝ) := by exact_mod_cast hpref_leQ
    have hpref_posR : (0 : ℝ) < (prefQ : ℝ) := by exact_mod_cast hpref_posQ
    have hpow_mono : innerD ^ k ≤ innerM ^ k := pow_le_pow_left₀ hinnerD_pos.le hinner_mono k
    have hmul_le := mul_le_mul hpref_leR hpow_mono (pow_nonneg hinnerD_pos.le k) (hpref_posR.le.trans hpref_leR)
    refine hmul_le.trans_eq ?_
    simp only [XuQ]; push_cast [hinnerM_eq]; rfl
  have hlhs_pos : 0 < (prefQ : ℝ) * innerD ^ k :=
    mul_pos (by exact_mod_cast hpref_posQ) (pow_pos hinnerD_pos k)
  have hlog_mono : ((1 : ℝ) / 2) * Real.log ((prefQ : ℝ) * innerD ^ k) ≤ ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hlhs_pos harg_le) (by norm_num)
  linarith

end DmaxClosure

end LonelyRunner.GcdShiftGen
