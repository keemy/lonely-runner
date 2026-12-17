import LonelyRunner.Sieve.PrimeGate
import LonelyRunner.Sieve.DyadicDoublingCerts

/-!
# Two-Step, Odd-Modulus, and Uniform Dyadic Tight-Lift Doubling

Pure-kernel (`decide +kernel`) extension of `LonelyRunner.Sieve.DyadicDoubling`:
- **Two-step refinement (`.next sub`)**: refines a fully determined exceptional base
  `base + q * bits` on the `2 * q` grid, allowing only `.time` leaves below it.
- **Guarded parity leaf (`.thin i`)**: discharges all-but-one-even exceptions under an
  explicit `∀ i, ¬ 2 ∣ gcdExcept v i` guard (used by `gate19`).
- **Odd-modulus doubling (`upgradeOdd`, `standardOdd`, `upgradeOddGuard`, `standardOddGuard`)**:
  normalizes inverse pairs via `z ↦ z + q * (1 - z)` and rules out odd diagonal shifts
  using primitivity `speedGcd v = 1`.
- **Uniform odd-time grid (`universalS21`, `universalS20`, `universalU20`)**: proves
  unconditional tight-lift closure for all integer moduli `Q ≥ 457` (`k = 21` standard)
  and `Q ≥ 651` (`k = 20` standard and `u19Base`), replacing the conditional `2311`
  fallback for `k = 21` standard.
- **Concrete two-step & odd-modulus closures**: `closeU20_254`, `closeS20_274`,
  `closeS21_274`, `closeS21_326`, `closeS21_232`, `closeS21_248`, `closeS21_1334`,
  `closeS20_529`, `closeU20_529`, `closeS21_667`, `closeS20_137`, `closeS20_173`,
  `closeU20_173`, `closeS21_167`, `closeS19_127`, `closeS19_254`, `closeS19_278`,
  `closeS19_314`, and `gate19` (covering `139, 157, 173, 179, 229, 233`).
-/

namespace LonelyRunner.DyadicDoublingTwoStep
open CompositeTight DyadicDoubling

inductive Tree (n : ℕ) where
  | split (i : Fin n) (l r : Tree n)
  | time (t : ℕ)
  | thin (i : Fin n)
  | next (sub : Tree n)
  | diag (j : ℕ)

variable {n : ℕ}

def check (permit allow : Bool) (q : ℕ) (base : Fin n → ℕ) (a : Fin n → ℕ) : Tree n → Bool
  | .split i l r => check permit allow q base (put a i 0) l && check permit allow q base (put a i 1) r
  | .time t => allFin n fun i =>
      (a i == 1 || passes n q t (base i)) && (a i == 0 || passes n q t (base i + q))
  | .thin i => permit && allFin n fun j =>
      (i.val == j.val) || (decide (a j < 2) && decide (2 ∣ base j + q * a j))
  | .next sub => (allFin n fun i => decide (a i < 2)) &&
      check false false (2 * q) (fun i => base i + q * a i) (fun _ => 2) sub
  | .diag j => allow && allFin n fun i =>
      (a i < 2) && ((base i + q * a i) % (2 * q) == ((1 + q * j) * base i) % (2 * q))


theorem restart {q : ℕ} {x : Fin n → ℤ} {base : Fin n → ℕ}
    (h : ∀ i, x i ≡ (base i : ℤ) [ZMOD (q : ℤ)]) :
    Matches q base (fun _ => 2) x := by
  intro i
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (h i).symm
  refine ⟨(z % 2).toNat, by omega, Or.inl rfl, Int.modEq_iff_dvd.mpr ⟨-(z / 2), ?_⟩⟩
  push_cast
  rw [show x i = (base i : ℤ) + q * z by linarith,
    show (↑(z % 2).toNat : ℤ) = z - 2 * (z / 2) by omega]
  ring

theorem sound {permit allow : Bool} {q : ℕ} (hq : 0 < q) (base : Fin n → ℕ) (x : Fin n → ℤ)
    (tr : Tree n) (a : Fin n → ℕ) (m : Matches q base a x)
    (ok : check permit allow q base a tr = true)
    (hg : permit = true → ∀ i, ¬∀ j, j ≠ i → (2 : ℤ) ∣ x j) :
    (∃ Q : ℕ, Grid n Q x) ∨ allow = true ∧ ∃ j : ℕ, ∀ i, x i ≡ (↑(1 + q * j : ℕ) : ℤ) * (base i : ℤ)
        [ZMOD (↑(2 * q : ℕ) : ℤ)] := by
  induction tr generalizing a q base allow permit with
  | split i l r il ir =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨b, hb, _, he⟩ := m i
    have mm : Matches q base (put a i b) x := by
      intro u
      by_cases h : u = i
      · subst u
        exact ⟨b, hb, Or.inr (by simp [put]), he⟩
      · have h' : u.val ≠ i.val := fun e => h (Fin.ext e)
        simpa [put, h'] using m u
    interval_cases b
    · exact il hq base _ mm ok.1 hg
    · exact ir hq base _ mm ok.2 hg
  | thin i =>
    rw [check, Bool.and_eq_true, allFin_eq_true] at ok
    exfalso
    apply hg ok.1 i
    intro j hji
    have hi := ok.2 j
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    have h := hi.resolve_left (fun e => hji (Fin.ext e.symm))
    obtain ⟨b, hb, ha, he⟩ := m j
    have hh : (2 : ℤ) ∣ ↑(base j + q * b) := by
      rw [show b = a j by omega]
      exact_mod_cast h.2
    have he' := dvd_trans (show (2 : ℤ) ∣ (↑(2*q : ℕ) : ℤ) by simp) (Int.modEq_iff_dvd.mp he)
    omega
  | next sub ih =>
    rw [check, Bool.and_eq_true, allFin_eq_true] at ok
    have h : ∀ i, x i ≡ (↑(base i + q * a i) : ℤ) [ZMOD (↑(2 * q : ℕ) : ℤ)] := by
      intro i
      obtain ⟨b, hb, ha, he⟩ := m i
      have hi := of_decide_eq_true (ok.1 i)
      rw [show a i = b by omega]
      exact he
    rcases ih (by omega : 0 < 2 * q) _ _ (restart h) ok.2 (by simp) with g | ⟨e, _⟩
    · exact .inl g
    · cases e
  | diag j =>
    rw [check, Bool.and_eq_true, allFin_eq_true] at ok
    refine .inr ⟨ok.1, ?_⟩
    refine ⟨j, fun i => ?_⟩
    obtain ⟨b, hb, ha, he⟩ := m i
    have hi := ok.2 i
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    have : a i = b := by omega
    subst b
    have h : (base i + q * a i) ≡ (1 + q * j) * base i [MOD 2 * q] := hi.2
    have hh := Int.natCast_modEq_iff.mpr h
    rw [Nat.cast_mul (1 + q * j)] at hh
    exact he.trans hh
  | time t =>
    left
    refine ⟨q, t, fun i => ?_⟩
    obtain ⟨b, hb, ha, he⟩ := m i
    rw [check, allFin_eq_true] at ok
    have hi := ok i
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, passes, decide_eq_true_eq] at hi
    have hp : 2 * q ≤ (n + 1) * distToIntNat (t * (base i + q * b)) (2 * q) := by
      interval_cases b
      · simpa using hi.1.resolve_left (by omega)
      · simpa using hi.2.resolve_left (by omega)
    have hpos : 0 < 2 * q := by omega
    have htest := (le_distToInt_nat_div_iff n t (base i + q * b) (2 * q) hpos).mpr hp
    have hcon := badAt_congr (K := n) (w := fun _ => x i)
      (w' := fun _ => (↑(base i + q * b) : ℤ)) hpos (fun _ => he) (↑t) i
    by_contra h
    have hbad := hcon.mp (lt_of_not_ge h)
    unfold BadAt at hbad
    push_cast at hbad htest
    exact not_lt_of_ge htest hbad

/-- General tight-lift doubling theorem: for any positive even `q`, a verified decision tree
for `base` upgrades `IsTightLiftBase n q base v` to `HasLR v ∨ IsTightLiftBase n (2 * q) base v`. -/
theorem upgrade {q : ℕ} (hq : 0 < q) (he : 2 ∣ q) {base : Fin n → ℕ}
    (tr : Tree n) (ok : check false true q base (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (ht : IsTightLiftBase n q base (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLiftBase n (2 * q) base (fun i => (v i : ℤ)) := by
  obtain ⟨b, c, ε, σ, hbc, hε, hv⟩ := ht
  let x : Fin n → ℤ := fun i => ε (σ.symm i) * (c * (v (σ.symm i) : ℤ))
  have hx (i) : x (σ i) = ε i * (c * (v i : ℤ)) := by simp [x]
  have sq (i) (z : ℤ) : ε i * (ε i * z) = z := by
    rcases hε i with h | h <;> rw [h] <;> ring
  have m : Matches q base (fun _ => 2) x := by
    intro i
    obtain ⟨u, rfl⟩ := σ.surjective i
    have hc := ((hv u).mul_left c).mul_left (ε u)
    rw [show ε u * (c * (b * (ε u * (base (σ u) : ℤ)))) =
        b * c * (ε u * (ε u * (base (σ u) : ℤ))) by ring, sq] at hc
    have h := hc.trans (hbc.mul_right (base (σ u) : ℤ))
    rw [one_mul, ← hx] at h
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨(z % 2).toNat, by omega, Or.inl rfl, Int.modEq_iff_dvd.mpr ⟨-(z / 2), ?_⟩⟩
    push_cast
    rw [show x (σ u) = (base (σ u) : ℤ) + q * z by linarith,
      show (↑(z % 2).toNat : ℤ) = z - 2 * (z / 2) by omega]
    ring
  rcases sound hq base x tr _ m ok (by simp) with ⟨Q, t, h⟩ | ⟨_, j, h⟩
  · left
    refine exists_pos_time_of_exists (one_div_pos.mpr (by positivity))
      ⟨(t : ℝ) * c / (↑(2 * Q : ℕ) : ℝ), fun i => ?_⟩
    have hi := h (σ i)
    rw [hx] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      push_cast at hi ⊢
      convert hi using 2
      ring
    · rw [h1] at hi
      push_cast at hi ⊢
      rw [← distToInt_neg]
      convert hi using 2
      ring
  · right
    let M : ℤ := (↑(2 * q : ℕ) : ℤ)
    have hs : M ∣ (q : ℤ) ^ 2 := by
      obtain ⟨a, ha⟩ := he
      refine ⟨a, ?_⟩
      simp only [M, ha, Nat.cast_mul, Nat.cast_ofNat]
      ring
    let B := b * (2 - b * c)
    have iB : B * c ≡ 1 [ZMOD M] := by
      obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hbc
      apply Int.modEq_iff_dvd.mpr
      rw [show 1 - B * c = (1 - b * c) ^ 2 by unfold B; ring, hz, mul_pow]
      exact dvd_mul_of_dvd_left hs _
    let J := (↑(1 + q * j : ℕ) : ℤ)
    have iJ : J * (2 - J) ≡ 1 [ZMOD M] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show 1 - J * (2 - J) = (q : ℤ) ^ 2 * j ^ 2 by unfold J; push_cast; ring]
      exact dvd_mul_of_dvd_left hs _
    refine ⟨B * J, c * (2 - J), ε, σ, ?_, hε, fun i => ?_⟩
    · rw [show B * J * (c * (2 - J)) = (B * c) * (J * (2 - J)) by ring]
      simpa only [one_mul] using iB.mul iJ
    · have h1 := ((h (σ i)).mul_left (ε i)).mul_left B
      rw [hx, sq, ← mul_assoc] at h1
      have h2 := iB.symm.mul_right (v i : ℤ)
      rw [one_mul] at h2
      refine (h2.trans h1).trans ?_
      unfold Int.ModEq J
      congr 1
      ring

theorem standard {q : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    (tr : Tree n) (ok : check false true q (stdBase n) (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (ht : IsTightLift n q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift n (2 * q) (fun i => (v i : ℤ)) := by
  simp only [IsTightLift] at ht ⊢
  have hh : IsTightLiftBase n q (stdBase n) (fun i => (v i : ℤ)) := by
    simpa only [IsTightLiftBase, stdBase, Nat.cast_add, Nat.cast_one] using ht
  simpa only [IsTightLiftBase, stdBase, Nat.cast_add, Nat.cast_one] using upgrade hq he tr ok hh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def trU20_254 : Tree 19 := (.split 0 (.split 17 (.split 1 (.split 6 (.split 13 (.split 12 (.split 7 (.split 15 (.split 4 (.split 10 (.split 8 (.split 18 (.split 16 (.split 2 (.split 5 (.split 3 (.split 9 (.split 14 (.split 11 (.diag 0) (.next (.split 5 (.time 83) (.split 2 (.time 175) (.time 333))))) (.time 67)) (.time 49)) (.time 123)) (.time 87)) (.time 165)) (.time 29)) (.time 141)) (.time 55)) (.time 47)) (.time 97)) (.time 95)) (.split 8 (.split 18 (.split 10 (.split 4 (.split 9 (.split 16 (.split 2 (.split 5 (.split 3 (.time 193) (.time 123)) (.time 87)) (.time 165)) (.time 179)) (.split 14 (.time 51) (.split 15 (.time 49) (.split 3 (.time 67) (.split 5 (.time 123) (.split 2 (.time 87) (.time 173))))))) (.time 199)) (.time 139)) (.time 141)) (.split 18 (.split 4 (.time 55) (.split 15 (.time 111) (.split 10 (.time 115) (.split 9 (.time 227) (.time 201))))) (.time 113)))) (.time 235)) (.time 37)) (.split 13 (.split 11 (.time 147) (.split 12 (.split 7 (.split 15 (.split 4 (.split 10 (.split 8 (.time 143) (.time 55)) (.time 47)) (.time 97)) (.time 95)) (.split 8 (.split 18 (.split 10 (.split 15 (.time 143) (.split 4 (.split 9 (.split 16 (.time 75) (.split 3 (.time 61) (.time 121))) (.split 14 (.time 51) (.split 3 (.time 67) (.split 5 (.time 123) (.split 2 (.time 87) (.time 173)))))) (.time 199))) (.time 139)) (.time 141)) (.split 18 (.split 4 (.time 55) (.split 10 (.time 115) (.split 9 (.time 227) (.time 201)))) (.time 113)))) (.time 235))) (.time 73))) (.time 243)) (.time 241)) (.split 1 (.split 17 (.time 13) (.split 6 (.split 13 (.split 12 (.time 19) (.split 11 (.time 107) (.split 7 (.split 15 (.split 16 (.time 15) (.split 8 (.time 29) (.time 111))) (.time 95)) (.split 8 (.split 18 (.split 9 (.time 27) (.split 10 (.split 4 (.time 53) (.time 199)) (.time 139))) (.time 141)) (.split 18 (.split 4 (.time 55) (.split 15 (.time 111) (.split 10 (.time 115) (.split 5 (.split 16 (.time 45) (.split 3 (.time 61) (.time 123))) (.split 2 (.time 81) (.time 167)))))) (.time 113)))))) (.time 37)) (.split 13 (.split 12 (.time 19) (.split 7 (.split 15 (.split 16 (.time 15) (.split 8 (.time 29) (.split 18 (.split 4 (.time 55) (.split 2 (.time 89) (.split 10 (.time 115) (.split 5 (.split 3 (.split 14 (.time 17) (.split 9 (.split 11 (.diag 1) (.next (.split 5 (.split 2 (.time 429) (.time 79)) (.time 171)))) (.time 101))) (.time 123)) (.time 167))))) (.time 113)))) (.time 95)) (.split 8 (.split 18 (.split 9 (.time 27) (.split 10 (.split 15 (.time 143) (.split 4 (.time 53) (.time 199))) (.time 139))) (.time 141)) (.split 18 (.split 4 (.time 55) (.split 10 (.time 115) (.split 15 (.split 16 (.time 15) (.split 3 (.time 61) (.split 2 (.time 89) (.split 5 (.time 123) (.time 167))))) (.split 5 (.split 16 (.time 45) (.split 3 (.time 61) (.time 123))) (.split 2 (.time 81) (.time 167)))))) (.time 113))))) (.time 73)))) (.time 9)))
private theorem okU20_254 : check false true 254 u19Base (fun _ => 2) trU20_254 = true := by decide +kernel
theorem closeU20_254 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLiftBase 19 254 u19Base (fun i => (v i : ℤ))) : HasLR v := by
  rcases upgrade (by decide : 0 < 254) (by decide) trU20_254 okU20_254 h with good | nxt
  · exact good
  · exact closeU20_508 hg nxt

private def trS20_274 : Tree 19 := (.split 0 (.split 1 (.split 6 (.split 13 (.split 8 (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 4 (.split 12 (.split 3 (.split 7 (.split 15 (.split 14 (.split 9 (.split 18 (.diag 0) (.time 173)) (.time 55)) (.time 37)) (.time 103)) (.split 18 (.time 71) (.time 203))) (.time 133)) (.time 125)) (.time 113)) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.time 199)) (.time 133)) (.time 45)) (.time 179))) (.time 213)) (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 4 (.split 12 (.split 3 (.split 18 (.split 7 (.split 15 (.split 14 (.split 9 (.next (.split 17 (.split 0 (.split 1 (.split 10 (.time 247) (.time 301)) (.time 525)) (.split 1 (.split 10 (.time 247) (.time 301)) (.time 19))) (.time 61))) (.time 55)) (.time 37)) (.time 103)) (.time 71)) (.time 59)) (.time 133)) (.time 125)) (.time 113)) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.time 199)) (.time 133)) (.time 45)) (.time 179))) (.time 61))) (.time 39)) (.split 13 (.split 8 (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 9 (.time 81) (.split 4 (.split 14 (.time 55) (.split 12 (.split 3 (.time 75) (.time 133)) (.time 125))) (.time 113))) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.split 16 (.time 49) (.split 12 (.time 65) (.time 251)))) (.time 133)) (.time 45)) (.time 179))) (.time 213)) (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 9 (.time 81) (.split 4 (.split 14 (.time 55) (.split 12 (.split 3 (.time 75) (.time 133)) (.time 125))) (.time 113))) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.split 16 (.time 49) (.split 12 (.time 65) (.time 251)))) (.time 133)) (.time 45)) (.time 179))) (.time 61))) (.time 157))) (.time 263)) (.split 1 (.split 6 (.split 13 (.split 8 (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 9 (.time 27) (.split 4 (.split 14 (.time 55) (.split 7 (.time 37) (.split 12 (.time 21) (.time 125)))) (.time 113))) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.time 199)) (.time 133)) (.time 45)) (.time 179))) (.time 213)) (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 9 (.time 27) (.split 4 (.split 14 (.time 55) (.split 7 (.time 37) (.split 12 (.time 21) (.time 125)))) (.time 113))) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.time 199)) (.time 133)) (.time 45)) (.time 179))) (.time 61))) (.time 39)) (.split 13 (.split 8 (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 9 (.time 27) (.split 4 (.split 14 (.time 55) (.split 12 (.time 21) (.time 125))) (.time 113))) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.split 16 (.time 49) (.split 12 (.time 65) (.split 4 (.time 161) (.split 18 (.time 215) (.split 7 (.split 15 (.split 14 (.time 237) (.split 9 (.next (.split 17 (.time 213) (.split 1 (.split 0 (.time 253) (.time 251)) (.split 3 (.split 10 (.time 521) (.time 27)) (.time 11))))) (.time 109))) (.time 103)) (.time 203))))))) (.time 133)) (.time 45)) (.time 179))) (.time 213)) (.split 17 (.split 2 (.split 5 (.split 11 (.split 16 (.split 10 (.split 9 (.time 27) (.split 4 (.split 14 (.time 55) (.split 12 (.time 21) (.time 125))) (.time 113))) (.time 49)) (.time 97)) (.time 45)) (.time 95)) (.split 5 (.split 11 (.split 3 (.split 10 (.time 175) (.split 16 (.time 49) (.split 12 (.time 65) (.split 4 (.time 161) (.split 7 (.split 15 (.split 18 (.time 101) (.split 14 (.time 237) (.split 9 (.diag 1) (.time 109)))) (.time 103)) (.split 18 (.time 71) (.time 203))))))) (.time 133)) (.time 45)) (.time 179))) (.time 61))) (.time 157))) (.time 11)))
private theorem okS20_274 : check false true 274 (stdBase 19) (fun _ => 2) trS20_274 = true := by decide +kernel
theorem closeS20_274 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 19 274 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 274) (by decide) trS20_274 okS20_274 h with good | nxt
  · exact good
  · exact closeS20_548 hg nxt

private def trS21_274 : Tree 20 := (.split 0 (.split 1 (.split 6 (.split 13 (.split 14 (.split 12 (.split 10 (.split 2 (.split 8 (.split 17 (.split 5 (.split 11 (.split 18 (.split 3 (.split 16 (.split 7 (.split 15 (.split 4 (.split 9 (.split 19 (.diag 0) (.time 27)) (.time 53)) (.time 105)) (.time 103)) (.time 71)) (.time 65)) (.time 131)) (.time 115)) (.time 45)) (.time 89)) (.time 213)) (.split 17 (.split 7 (.split 15 (.split 4 (.split 9 (.split 19 (.split 5 (.split 11 (.split 18 (.split 3 (.split 16 (.next (.split 17 (.split 0 (.split 1 (.split 3 (.split 12 (.time 125) (.time 423)) (.time 263)) (.time 525)) (.split 1 (.split 3 (.split 12 (.time 125) (.time 423)) (.time 263)) (.time 19))) (.time 61))) (.time 65)) (.time 131)) (.time 115)) (.time 45)) (.time 95)) (.time 27)) (.time 53)) (.time 105)) (.time 103)) (.split 9 (.split 19 (.split 5 (.split 11 (.split 18 (.split 3 (.time 71) (.time 131)) (.time 115)) (.time 45)) (.time 95)) (.time 27)) (.split 4 (.time 163) (.time 107)))) (.time 61))) (.time 175)) (.time 149)) (.time 127)) (.time 255)) (.time 39)) (.split 13 (.split 14 (.split 12 (.split 10 (.split 2 (.split 7 (.time 237) (.split 8 (.split 17 (.split 5 (.split 11 (.split 3 (.time 75) (.time 133)) (.time 45)) (.time 89)) (.time 213)) (.split 17 (.split 3 (.time 75) (.split 18 (.time 131) (.time 143))) (.time 61)))) (.time 175)) (.time 149)) (.time 127)) (.time 255)) (.time 79))) (.time 263)) (.split 1 (.split 6 (.split 13 (.split 14 (.time 19) (.split 7 (.time 37) (.split 12 (.time 147) (.split 10 (.time 125) (.split 2 (.time 99) (.split 8 (.split 17 (.split 3 (.time 199) (.split 18 (.time 131) (.time 143))) (.time 213)) (.split 17 (.split 5 (.split 18 (.time 43) (.split 11 (.time 115) (.time 45))) (.time 185)) (.time 61)))))))) (.time 39)) (.split 13 (.split 14 (.time 19) (.split 12 (.time 147) (.split 10 (.time 125) (.split 2 (.time 99) (.split 8 (.split 17 (.split 7 (.split 15 (.split 4 (.time 51) (.split 18 (.time 101) (.split 9 (.split 3 (.split 16 (.time 209) (.split 19 (.split 5 (.split 11 (.next (.split 17 (.time 213) (.split 1 (.split 0 (.time 253) (.time 251)) (.split 3 (.split 12 (.time 399) (.time 149)) (.time 9))))) (.time 45)) (.time 179)) (.time 247))) (.time 143)) (.time 111)))) (.time 103)) (.split 5 (.split 18 (.time 43) (.split 11 (.split 16 (.time 49) (.split 3 (.time 203) (.time 133))) (.time 45))) (.split 19 (.time 179) (.split 9 (.time 247) (.split 4 (.time 167) (.time 111)))))) (.time 213)) (.split 17 (.split 5 (.split 18 (.time 43) (.split 11 (.split 16 (.time 49) (.split 3 (.split 4 (.time 161) (.split 9 (.split 7 (.split 15 (.split 19 (.diag 1) (.time 247)) (.time 103)) (.time 203)) (.time 111))) (.time 133))) (.time 45))) (.time 185)) (.time 61))))))) (.time 79))) (.time 9)))
private theorem okS21_274 : check false true 274 (stdBase 20) (fun _ => 2) trS21_274 = true := by decide +kernel
theorem closeS21_274 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 274 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 274) (by decide) trS21_274 okS21_274 h with good | nxt
  · exact good
  · exact closeS21_548 hg nxt

private def trS21_326 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 8 (.split 17 (.split 16 (.split 18 (.split 2 (.split 5 (.split 11 (.split 10 (.split 12 (.split 4 (.split 9 (.split 19 (.diag 0) (.next (.split 9 (.time 65) (.split 0 (.split 1 (.split 3 (.split 8 (.split 17 (.split 10 (.split 14 (.split 4 (.time 127) (.split 12 (.time 253) (.time 297))) (.time 175)) (.time 357)) (.time 73)) (.split 17 (.split 10 (.time 295) (.split 12 (.time 353) (.split 14 (.time 303) (.split 18 (.time 171) (.time 619))))) (.time 579))) (.time 313)) (.time 621)) (.split 1 (.split 3 (.split 8 (.split 17 (.split 18 (.time 33) (.split 4 (.time 135) (.split 12 (.time 253) (.split 14 (.time 303) (.time 259))))) (.time 73)) (.split 17 (.split 18 (.time 33) (.split 4 (.time 135) (.split 12 (.time 253) (.split 14 (.time 303) (.time 259))))) (.time 579))) (.time 313)) (.time 21)))))) (.time 63)) (.time 125)) (.time 101)) (.time 57)) (.time 55)) (.time 105)) (.time 223)) (.time 171)) (.time 307)) (.time 181)) (.time 143)) (.time 43)) (.time 47)) (.split 13 (.split 8 (.time 183) (.split 17 (.split 14 (.time 283) (.split 12 (.split 16 (.split 4 (.split 10 (.time 89) (.time 61)) (.time 125)) (.time 77)) (.time 303))) (.time 145))) (.time 93))) (.time 41)) (.split 11 (.time 79) (.split 6 (.split 13 (.split 2 (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 105)) (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 221))) (.time 47)) (.split 13 (.split 2 (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 105)) (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 221))) (.time 93))))) (.time 157)) (.time 313)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 8 (.split 17 (.split 16 (.time 19) (.split 12 (.time 77) (.split 19 (.time 49) (.split 2 (.time 101) (.split 5 (.split 11 (.split 10 (.time 29) (.time 237)) (.time 55)) (.time 221)))))) (.time 181)) (.time 143)) (.time 43)) (.time 47)) (.split 13 (.split 8 (.time 183) (.split 17 (.split 14 (.time 283) (.split 16 (.time 19) (.split 12 (.time 77) (.split 2 (.time 101) (.split 5 (.split 11 (.split 10 (.time 29) (.split 4 (.time 61) (.split 18 (.time 155) (.split 9 (.split 19 (.diag 1) (.next (.split 9 (.split 1 (.split 0 (.time 297) (.time 295)) (.split 3 (.split 6 (.split 13 (.time 45) (.split 2 (.split 5 (.time 101) (.split 16 (.time 97) (.split 4 (.time 61) (.split 14 (.time 63) (.split 12 (.time 171) (.time 23)))))) (.split 5 (.time 551) (.split 10 (.time 91) (.split 12 (.time 425) (.time 27)))))) (.split 13 (.time 141) (.split 2 (.split 5 (.time 101) (.split 16 (.time 97) (.split 4 (.time 61) (.split 14 (.time 63) (.split 12 (.time 171) (.time 23)))))) (.split 5 (.time 551) (.split 10 (.time 91) (.split 12 (.split 8 (.split 17 (.time 399) (.split 16 (.split 14 (.time 151) (.split 4 (.time 65) (.time 185))) (.time 95))) (.time 31)) (.time 27))))))) (.time 11))) (.time 261)))) (.time 263))))) (.time 55)) (.time 221)))))) (.time 145))) (.time 93))) (.time 41)) (.split 11 (.time 79) (.split 6 (.split 13 (.split 2 (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 105)) (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 221))) (.time 47)) (.split 13 (.split 2 (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 105)) (.split 5 (.split 17 (.time 55) (.split 8 (.time 181) (.time 145))) (.time 221))) (.time 93))))) (.time 157)) (.time 11)))
private theorem okS21_326 : check false true 326 (stdBase 20) (fun _ => 2) trS21_326 = true := by decide +kernel
theorem closeS21_326 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 326 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 326) (by decide) trS21_326 okS21_326 h with good | nxt
  · exact good
  · exact closeS21_652 hg nxt

private def trS21_1984 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 8 (.split 17 (.split 16 (.split 18 (.split 14 (.split 10 (.split 6 (.split 13 (.split 12 (.split 4 (.split 9 (.split 19 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 325)) (.time 637)) (.time 1265)) (.time 595)) (.time 379)) (.time 757)) (.time 903)) (.time 279)) (.time 545)) (.time 725)) (.time 521)) (.time 1041)) (.time 231)) (.time 219)) (.split 17 (.split 12 (.time 453) (.split 2 (.time 615) (.split 5 (.split 18 (.time 311) (.split 11 (.time 1821) (.time 325))) (.time 1301)))) (.time 439))) (.time 245)) (.time 479)) (.time 951)) (.time 1895)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 8 (.split 17 (.split 16 (.time 115) (.time 231)) (.time 219)) (.split 17 (.split 12 (.time 453) (.split 2 (.time 615) (.split 5 (.split 18 (.time 311) (.split 11 (.split 10 (.time 169) (.split 16 (.time 347) (.split 4 (.time 363) (.split 9 (.split 19 (.split 6 (.time 297) (.split 13 (.split 14 (.time 137) (.diag 1)) (.time 563))) (.time 595)) (.time 779))))) (.time 325))) (.time 1301)))) (.time 439))) (.time 245)) (.time 479)) (.time 951)) (.time 63)))
private theorem okS21_1984 : check false true 1984 (stdBase 20) (fun _ => 2) trS21_1984 = true := by decide +kernel
theorem closeS21_1984 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 1984 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 1984) (by decide) trS21_1984 okS21_1984 h with good | nxt
  · exact good
  · exact closeS21_3968 hg nxt

private def trS21_992 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 9 (.split 19 (.split 10 (.split 14 (.split 8 (.split 17 (.split 16 (.split 6 (.split 13 (.split 12 (.split 4 (.split 18 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 163)) (.time 319)) (.time 633)) (.time 209)) (.time 379)) (.time 149)) (.time 139)) (.time 273)) (.time 117)) (.time 111)) (.time 447)) (.time 267)) (.time 899)) (.time 99)) (.split 4 (.time 189) (.time 801))) (.time 123)) (.time 239)) (.time 475)) (.time 949)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 9 (.split 19 (.split 18 (.time 49) (.split 10 (.time 91) (.split 4 (.time 183) (.split 2 (.time 313) (.split 5 (.split 16 (.time 175) (.split 8 (.time 117) (.split 17 (.split 11 (.split 12 (.time 79) (.split 6 (.time 149) (.split 13 (.split 14 (.time 69) (.diag 1)) (.time 281)))) (.time 163)) (.time 221)))) (.time 673)))))) (.time 99)) (.split 4 (.time 189) (.time 801))) (.time 123)) (.time 239)) (.time 475)) (.time 33)))
private theorem okS21_992 : check false true 992 (stdBase 20) (fun _ => 2) trS21_992 = true := by decide +kernel
theorem closeS21_992 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 992 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 992) (by decide) trS21_992 okS21_992 h with good | nxt
  · exact good
  · exact closeS21_1984 hg nxt

private def trS21_496 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 8 (.split 17 (.split 12 (.split 16 (.split 4 (.split 18 (.split 7 (.split 15 (.split 10 (.split 9 (.split 19 (.split 6 (.split 13 (.split 14 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 81)) (.time 171)) (.time 317)) (.time 65)) (.time 71)) (.time 137)) (.time 49)) (.time 95)) (.time 91)) (.time 187)) (.time 129)) (.time 261)) (.time 193)) (.time 117)) (.time 383)) (.time 55)) (.split 17 (.split 12 (.time 113) (.split 10 (.time 227) (.split 4 (.time 303) (.split 9 (.time 449) (.time 195))))) (.time 441))) (.time 239)) (.time 475)) (.split 1 (.split 3 (.split 8 (.split 17 (.split 12 (.split 13 (.time 37) (.split 6 (.time 71) (.time 141))) (.time 383)) (.time 55)) (.split 17 (.split 12 (.time 113) (.split 10 (.time 227) (.split 4 (.time 303) (.split 9 (.split 19 (.split 6 (.time 359) (.split 13 (.split 2 (.time 179) (.split 5 (.split 11 (.split 16 (.time 87) (.split 7 (.split 15 (.split 18 (.time 183) (.split 14 (.time 429) (.diag 1))) (.time 187)) (.time 119))) (.time 81)) (.time 325))) (.time 141))) (.time 149)) (.time 195))))) (.time 441))) (.time 239)) (.time 17)))
private theorem okS21_496 : check false true 496 (stdBase 20) (fun _ => 2) trS21_496 = true := by decide +kernel
theorem closeS21_496 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 496 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 496) (by decide) trS21_496 okS21_496 h with good | nxt
  · exact good
  · exact closeS21_992 hg nxt

private def trS21_248 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 12 (.split 16 (.split 4 (.split 10 (.split 18 (.split 2 (.split 8 (.split 17 (.split 5 (.split 11 (.split 9 (.split 19 (.diag 0) (.next (.split 0 (.split 1 (.split 3 (.split 9 (.split 10 (.time 49) (.time 447)) (.split 8 (.split 17 (.split 4 (.time 301) (.time 195)) (.time 55)) (.split 17 (.split 4 (.time 301) (.time 195)) (.time 221)))) (.time 239)) (.time 473)) (.split 1 (.split 3 (.split 9 (.split 10 (.time 49) (.time 447)) (.split 8 (.split 17 (.split 18 (.time 25) (.split 4 (.time 301) (.time 195))) (.time 55)) (.split 17 (.split 18 (.time 25) (.split 4 (.time 301) (.time 195))) (.time 221)))) (.time 239)) (.time 17))))) (.split 19 (.next (.split 0 (.split 10 (.split 19 (.split 1 (.split 3 (.split 8 (.split 17 (.split 4 (.time 301) (.time 195)) (.time 55)) (.split 17 (.split 4 (.time 301) (.time 195)) (.time 441))) (.time 239)) (.time 477)) (.time 49)) (.time 449)) (.split 1 (.split 10 (.time 47) (.split 3 (.split 19 (.split 8 (.split 17 (.split 4 (.time 301) (.time 195)) (.time 55)) (.split 17 (.split 4 (.time 301) (.time 195)) (.time 441))) (.time 447)) (.time 239))) (.time 17)))) (.time 49))) (.time 41)) (.time 85)) (.time 193)) (.time 219)) (.time 159)) (.time 157)) (.time 47)) (.time 95)) (.time 59)) (.time 115)) (.time 33)) (.time 35)) (.split 13 (.split 14 (.time 215) (.time 231)) (.time 71))) (.time 31)) (.split 6 (.split 13 (.split 14 (.split 12 (.split 16 (.split 10 (.split 2 (.split 18 (.split 8 (.split 17 (.split 5 (.split 11 (.split 4 (.split 9 (.split 15 (.split 19 (.next (.split 15 (.split 0 (.split 1 (.split 3 (.split 16 (.time 377) (.time 119)) (.time 239)) (.time 475)) (.split 1 (.split 3 (.split 16 (.time 377) (.time 119)) (.time 239)) (.time 17))) (.time 187))) (.next (.split 0 (.split 1 (.split 3 (.split 16 (.time 377) (.time 119)) (.time 239)) (.time 473)) (.split 1 (.split 3 (.split 16 (.time 377) (.time 119)) (.time 239)) (.time 17))))) (.split 19 (.time 61) (.next (.split 19 (.time 187) (.split 14 (.time 433) (.time 63)))))) (.split 19 (.split 15 (.next (.split 15 (.split 0 (.split 10 (.split 19 (.split 18 (.split 3 (.time 129) (.split 1 (.time 239) (.time 477))) (.time 313)) (.time 49)) (.time 449)) (.split 1 (.split 10 (.time 47) (.split 18 (.time 183) (.split 3 (.time 367) (.time 239)))) (.time 17))) (.time 187))) (.time 61)) (.time 49))) (.time 103)) (.time 41)) (.time 85)) (.time 193)) (.split 17 (.split 5 (.split 11 (.split 4 (.split 9 (.split 19 (.split 15 (.next (.split 17 (.split 16 (.time 437) (.time 59)) (.time 55))) (.time 61)) (.time 223)) (.split 19 (.split 15 (.next (.split 17 (.split 16 (.time 437) (.time 59)) (.time 55))) (.time 61)) (.time 49))) (.time 103)) (.time 41)) (.split 4 (.split 9 (.split 19 (.split 11 (.split 15 (.next (.split 17 (.split 16 (.time 437) (.time 59)) (.time 55))) (.time 61)) (.split 15 (.next (.split 17 (.split 2 (.time 161) (.time 325)) (.time 55))) (.next (.split 17 (.split 2 (.time 161) (.time 335)) (.time 55))))) (.time 223)) (.split 19 (.split 11 (.split 15 (.next (.split 17 (.split 16 (.time 437) (.time 59)) (.time 55))) (.time 61)) (.split 15 (.next (.split 17 (.split 2 (.time 161) (.time 335)) (.time 55))) (.next (.split 17 (.split 2 (.time 161) (.time 335)) (.time 55))))) (.time 49))) (.split 9 (.split 15 (.time 201) (.split 11 (.time 103) (.split 19 (.next (.split 2 (.time 161) (.time 335))) (.time 223)))) (.time 101)))) (.time 55))) (.time 183)) (.time 159)) (.time 135)) (.time 59)) (.time 115)) (.time 231)) (.time 35)) (.split 13 (.split 14 (.split 12 (.split 16 (.split 9 (.time 73) (.split 4 (.split 10 (.split 17 (.time 69) (.split 8 (.time 193) (.time 55))) (.time 135)) (.time 101))) (.time 59)) (.time 115)) (.time 231)) (.time 71)))) (.time 119)) (.time 237)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.time 17) (.time 33)) (.time 35)) (.split 13 (.split 14 (.time 17) (.split 18 (.time 65) (.split 10 (.time 67) (.split 4 (.time 47) (.split 2 (.time 89) (.split 12 (.time 95) (.split 16 (.time 189) (.split 8 (.time 29) (.split 17 (.split 5 (.split 11 (.split 9 (.split 19 (.diag 1) (.next (.split 1 (.split 0 (.time 225) (.time 227)) (.split 3 (.split 8 (.split 17 (.time 303) (.split 10 (.time 473) (.split 9 (.split 4 (.time 53) (.time 443)) (.time 199)))) (.split 17 (.time 27) (.split 10 (.split 9 (.split 12 (.time 21) (.split 4 (.time 53) (.time 443))) (.time 297)) (.time 23)))) (.time 9))))) (.split 19 (.next (.split 1 (.split 0 (.time 229) (.time 231)) (.split 3 (.split 6 (.split 13 (.time 107) (.split 4 (.split 17 (.split 8 (.time 303) (.time 193)) (.time 53)) (.split 14 (.time 47) (.split 15 (.time 153) (.split 7 (.time 61) (.split 17 (.split 8 (.time 303) (.time 193)) (.time 443))))))) (.split 13 (.time 35) (.split 4 (.split 17 (.split 8 (.time 303) (.time 193)) (.time 53)) (.split 14 (.time 47) (.split 15 (.time 153) (.split 7 (.time 61) (.split 17 (.split 8 (.time 303) (.time 193)) (.time 443)))))))) (.time 9)))) (.time 99))) (.time 41)) (.time 163)) (.time 55)))))))))) (.time 71))) (.time 31)) (.split 6 (.split 13 (.split 14 (.time 17) (.split 18 (.time 65) (.split 10 (.time 67) (.split 2 (.time 89) (.split 12 (.time 133) (.split 17 (.time 179) (.split 8 (.time 193) (.time 55)))))))) (.time 35)) (.split 13 (.split 14 (.time 17) (.split 18 (.time 65) (.split 10 (.time 67) (.split 2 (.time 89) (.split 12 (.time 133) (.split 16 (.time 189) (.split 8 (.split 17 (.split 5 (.split 11 (.split 4 (.time 145) (.split 9 (.split 19 (.split 15 (.next (.split 15 (.split 16 (.time 189) (.time 307)) (.time 61))) (.time 61)) (.time 25)) (.split 19 (.split 15 (.next (.split 15 (.split 16 (.time 189) (.time 307)) (.time 61))) (.time 61)) (.time 99)))) (.time 41)) (.split 4 (.split 15 (.time 47) (.split 9 (.split 19 (.split 11 (.time 145) (.next (.split 11 (.split 2 (.time 409) (.time 87)) (.time 61)))) (.time 25)) (.time 147))) (.split 9 (.split 19 (.split 11 (.split 15 (.next (.split 15 (.split 2 (.time 77) (.time 87)) (.time 61))) (.time 61)) (.split 15 (.next (.split 2 (.time 77) (.time 79))) (.next (.split 11 (.split 2 (.time 409) (.time 87)) (.time 61))))) (.time 25)) (.split 19 (.split 11 (.split 15 (.next (.split 15 (.split 2 (.time 409) (.time 87)) (.time 61))) (.time 61)) (.split 15 (.next (.split 2 (.time 409) (.time 87))) (.next (.split 11 (.split 2 (.time 409) (.time 87)) (.time 61))))) (.time 99))))) (.time 193)) (.split 17 (.split 5 (.split 11 (.split 4 (.time 53) (.split 9 (.split 15 (.split 19 (.next (.split 15 (.split 1 (.split 0 (.time 229) (.time 227)) (.split 3 (.split 18 (.time 377) (.time 119)) (.time 9))) (.time 61))) (.next (.split 1 (.split 0 (.time 225) (.time 227)) (.split 3 (.split 18 (.time 377) (.time 119)) (.time 9))))) (.split 19 (.time 61) (.next (.split 19 (.time 61) (.split 18 (.time 433) (.time 63)))))) (.split 19 (.split 15 (.next (.split 15 (.split 1 (.split 0 (.time 229) (.time 231)) (.split 3 (.split 18 (.time 377) (.time 119)) (.time 9))) (.time 61))) (.time 61)) (.time 99)))) (.time 41)) (.time 163)) (.time 55))))))))) (.time 71)))) (.time 119)) (.time 9)))
private theorem okS21_248 : check false true 248 (stdBase 20) (fun _ => 2) trS21_248 = true := by decide +kernel
theorem closeS21_248 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 248 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 248) (by decide) trS21_248 okS21_248 h with good | nxt
  · exact good
  · exact closeS21_496 hg nxt

private def trS21_1856 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 9 (.split 19 (.split 10 (.split 14 (.split 8 (.split 17 (.split 18 (.split 16 (.split 6 (.split 13 (.split 12 (.split 4 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 303)) (.time 597)) (.time 1183)) (.time 709)) (.time 279)) (.time 261)) (.time 509)) (.time 217)) (.time 195)) (.time 205)) (.time 835)) (.time 499)) (.time 1681)) (.time 185)) (.split 4 (.time 355) (.time 1497))) (.time 229)) (.time 449)) (.time 889)) (.time 1773)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 9 (.split 19 (.split 18 (.time 89) (.split 10 (.time 171) (.split 8 (.time 195) (.split 17 (.split 4 (.time 339) (.split 12 (.time 423) (.split 6 (.time 279) (.split 13 (.split 14 (.time 129) (.split 16 (.time 543) (.split 2 (.time 567) (.split 5 (.split 11 (.diag 1) (.time 303)) (.time 1217))))) (.time 527))))) (.time 411))))) (.time 185)) (.split 4 (.time 355) (.time 1497))) (.time 229)) (.time 449)) (.time 889)) (.time 59)))
private theorem okS21_1856 : check false true 1856 (stdBase 20) (fun _ => 2) trS21_1856 = true := by decide +kernel
theorem closeS21_1856 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 1856 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 1856) (by decide) trS21_1856 okS21_1856 h with good | nxt
  · exact good
  · exact closeS21_3712 hg nxt

private def trS21_928 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 9 (.split 19 (.split 10 (.split 14 (.split 8 (.split 17 (.split 6 (.split 13 (.split 12 (.split 16 (.split 4 (.split 18 (.split 7 (.split 15 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 153)) (.time 299)) (.time 593)) (.time 115)) (.time 241)) (.time 195)) (.time 361)) (.time 217)) (.time 139)) (.time 131)) (.time 255)) (.time 103)) (.time 419)) (.time 249)) (.time 841)) (.time 93)) (.split 8 (.split 17 (.split 4 (.time 563) (.time 365)) (.time 103)) (.split 17 (.split 12 (.time 213) (.split 4 (.time 563) (.time 365))) (.time 207)))) (.time 445)) (.time 887)) (.split 1 (.split 3 (.split 9 (.split 19 (.split 18 (.time 45) (.split 10 (.time 85) (.split 16 (.time 487) (.split 12 (.time 217) (.split 6 (.time 139) (.split 13 (.split 4 (.time 195) (.split 7 (.split 15 (.split 8 (.time 109) (.split 17 (.split 2 (.time 283) (.split 5 (.split 11 (.split 14 (.time 431) (.diag 1)) (.time 153)) (.time 629))) (.time 207))) (.time 115)) (.time 221))) (.time 263))))))) (.time 93)) (.split 8 (.split 17 (.split 4 (.time 563) (.time 365)) (.time 103)) (.split 17 (.split 12 (.time 213) (.split 4 (.time 563) (.time 365))) (.time 207)))) (.time 445)) (.time 31)))
private theorem okS21_928 : check false true 928 (stdBase 20) (fun _ => 2) trS21_928 = true := by decide +kernel
theorem closeS21_928 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 928 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 928) (by decide) trS21_928 okS21_928 h with good | nxt
  · exact good
  · exact closeS21_1856 hg nxt

private def trS21_464 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 8 (.split 17 (.split 10 (.split 14 (.split 12 (.split 16 (.split 4 (.split 9 (.split 19 (.split 18 (.split 2 (.split 5 (.split 11 (.split 7 (.split 15 (.diag 0) (.time 175)) (.time 113)) (.time 77)) (.time 149)) (.time 297)) (.time 49)) (.time 45)) (.time 281)) (.time 181)) (.time 109)) (.time 213)) (.time 125)) (.time 335)) (.time 361)) (.split 17 (.split 15 (.time 203) (.split 7 (.time 175) (.split 16 (.time 353) (.time 111)))) (.time 103))) (.time 65)) (.split 13 (.split 8 (.split 17 (.split 10 (.time 129) (.split 2 (.time 167) (.split 5 (.split 11 (.time 423) (.time 77)) (.time 315)))) (.time 361)) (.split 17 (.split 10 (.time 129) (.split 2 (.time 167) (.split 5 (.split 11 (.time 423) (.time 77)) (.time 315)))) (.time 103))) (.time 133))) (.time 223)) (.time 445)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 8 (.split 17 (.split 10 (.split 11 (.time 41) (.split 9 (.time 43) (.split 5 (.time 77) (.split 2 (.time 149) (.time 315))))) (.time 335)) (.time 361)) (.split 17 (.split 15 (.time 203) (.split 7 (.time 175) (.split 16 (.time 353) (.time 111)))) (.time 103))) (.time 65)) (.split 13 (.split 8 (.split 17 (.split 10 (.time 129) (.split 2 (.time 167) (.split 5 (.split 11 (.split 12 (.time 37) (.split 18 (.time 73) (.split 9 (.time 49) (.split 16 (.time 83) (.split 7 (.time 55) (.time 111)))))) (.time 77)) (.time 315)))) (.time 361)) (.split 17 (.split 10 (.time 129) (.split 2 (.time 167) (.split 5 (.split 11 (.split 12 (.time 37) (.split 18 (.time 73) (.split 16 (.time 83) (.split 7 (.split 15 (.split 4 (.time 85) (.split 14 (.time 215) (.split 9 (.split 19 (.diag 1) (.time 325)) (.time 183)))) (.time 175)) (.time 111))))) (.time 77)) (.time 315)))) (.time 103))) (.time 133))) (.time 223)) (.time 15)))
private theorem okS21_464 : check false true 464 (stdBase 20) (fun _ => 2) trS21_464 = true := by decide +kernel
theorem closeS21_464 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 464 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 464) (by decide) trS21_464 okS21_464 h with good | nxt
  · exact good
  · exact closeS21_928 hg nxt

private def trS21_232 : Tree 20 := (.split 0 (.split 1 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 12 (.split 8 (.split 17 (.split 4 (.split 10 (.split 9 (.split 19 (.split 18 (.split 3 (.split 16 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 39)) (.time 75)) (.time 161)) (.time 55)) (.time 111)) (.time 49)) (.time 23)) (.time 45)) (.time 43)) (.time 89)) (.time 129)) (.split 17 (.split 3 (.time 53) (.split 18 (.time 111) (.time 121))) (.time 103))) (.time 215)) (.time 31)) (.time 33)) (.split 13 (.split 14 (.time 201) (.time 217)) (.time 133))) (.time 29)) (.split 6 (.split 13 (.split 12 (.split 8 (.split 17 (.split 5 (.split 11 (.split 3 (.split 16 (.split 10 (.split 14 (.split 18 (.split 4 (.split 9 (.split 19 (.split 2 (.split 15 (.next (.split 15 (.split 0 (.split 1 (.split 3 (.split 16 (.time 353) (.time 111)) (.time 223)) (.time 445)) (.split 1 (.split 3 (.split 16 (.time 353) (.time 111)) (.time 223)) (.time 15))) (.time 175))) (.time 57)) (.time 161)) (.time 23)) (.time 45)) (.time 183)) (.time 171)) (.time 63)) (.time 41)) (.time 55)) (.time 113)) (.time 39)) (.split 2 (.time 75) (.split 9 (.time 161) (.split 4 (.time 141) (.time 91))))) (.time 129)) (.split 17 (.split 3 (.time 53) (.split 18 (.time 111) (.time 121))) (.time 103))) (.time 215)) (.time 33)) (.split 13 (.split 12 (.split 8 (.split 17 (.split 5 (.split 11 (.split 3 (.split 16 (.split 10 (.split 14 (.split 18 (.split 4 (.time 135) (.time 183)) (.time 171)) (.time 63)) (.time 41)) (.time 55)) (.time 113)) (.time 39)) (.split 2 (.time 75) (.split 9 (.time 161) (.split 4 (.time 141) (.time 91))))) (.time 129)) (.split 17 (.split 3 (.time 53) (.split 18 (.time 111) (.time 121))) (.time 103))) (.time 215)) (.time 133)))) (.time 223)) (.split 1 (.split 7 (.split 15 (.split 6 (.split 13 (.split 12 (.time 17) (.split 14 (.time 15) (.time 31))) (.time 33)) (.split 13 (.split 12 (.time 17) (.split 14 (.time 201) (.split 8 (.split 17 (.split 3 (.time 179) (.split 18 (.time 111) (.time 121))) (.time 129)) (.split 17 (.split 4 (.time 143) (.split 9 (.split 2 (.time 71) (.split 5 (.split 11 (.split 3 (.split 18 (.time 61) (.split 10 (.time 63) (.split 16 (.time 41) (.split 19 (.diag 1) (.time 209))))) (.time 113)) (.time 39)) (.time 157))) (.time 91))) (.time 103))))) (.time 133))) (.time 29)) (.split 6 (.split 13 (.split 12 (.time 17) (.split 8 (.split 17 (.split 3 (.time 179) (.split 18 (.time 111) (.time 121))) (.time 129)) (.split 17 (.split 5 (.split 11 (.split 3 (.split 16 (.time 177) (.split 10 (.time 191) (.split 14 (.time 169) (.split 18 (.time 61) (.split 4 (.time 49) (.time 97)))))) (.time 113)) (.time 39)) (.split 2 (.split 9 (.time 71) (.split 4 (.time 141) (.time 91))) (.time 157))) (.time 103)))) (.time 33)) (.split 13 (.split 12 (.time 17) (.split 8 (.split 17 (.split 3 (.time 179) (.split 18 (.time 111) (.time 121))) (.time 129)) (.split 17 (.split 5 (.split 11 (.split 3 (.split 16 (.time 177) (.split 10 (.time 191) (.split 14 (.time 169) (.split 18 (.time 61) (.split 4 (.time 49) (.split 9 (.split 2 (.time 71) (.split 19 (.split 15 (.next (.split 15 (.split 1 (.split 0 (.time 213) (.time 215)) (.split 3 (.split 11 (.time 113) (.split 16 (.time 121) (.time 343))) (.time 9))) (.time 57))) (.time 57)) (.time 209))) (.time 91))))))) (.time 113)) (.time 39)) (.split 2 (.split 9 (.time 71) (.split 4 (.time 141) (.time 91))) (.time 157))) (.time 103)))) (.time 133)))) (.time 9)))
private theorem okS21_232 : check false true 232 (stdBase 20) (fun _ => 2) trS21_232 = true := by decide +kernel
theorem closeS21_232 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 232 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 232) (by decide) trS21_232 okS21_232 h with good | nxt
  · exact good
  · exact closeS21_464 hg nxt

private def trS21_1334 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 9 (.split 19 (.split 10 (.split 14 (.split 8 (.split 17 (.split 18 (.split 7 (.split 15 (.split 16 (.split 6 (.split 13 (.split 12 (.split 4 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 219)) (.time 429)) (.time 851)) (.time 509)) (.time 201)) (.time 187)) (.time 367)) (.time 157)) (.time 165)) (.time 345)) (.time 141)) (.time 149)) (.time 601)) (.time 359)) (.time 1207)) (.time 133)) (.split 8 (.split 17 (.split 4 (.time 809) (.time 523)) (.time 149)) (.split 17 (.split 12 (.time 305) (.split 4 (.time 809) (.time 523))) (.time 295)))) (.time 639)) (.time 1275)) (.split 1 (.split 3 (.split 9 (.split 19 (.split 18 (.time 65) (.split 10 (.time 123) (.split 8 (.time 141) (.split 17 (.split 12 (.time 305) (.split 6 (.time 201) (.split 13 (.split 4 (.time 281) (.split 16 (.time 391) (.split 7 (.split 15 (.split 2 (.time 407) (.split 5 (.split 11 (.split 14 (.time 619) (.diag 1)) (.time 219)) (.time 875))) (.time 165)) (.time 319)))) (.time 379)))) (.time 295))))) (.time 133)) (.split 8 (.split 17 (.split 4 (.time 809) (.time 523)) (.time 149)) (.split 17 (.split 12 (.time 305) (.split 4 (.time 809) (.time 523))) (.time 295)))) (.time 639)) (.time 43)))
private theorem okS21_1334 : check false true 1334 (stdBase 20) (fun _ => 2) trS21_1334 = true := by decide +kernel
theorem closeS21_1334 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 1334 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 1334) (by decide) trS21_1334 okS21_1334 h with good | nxt
  · exact good
  · exact closeS21_2668 hg nxt
-- Odd moduli
theorem upgradeOddGuard {permit : Bool} {q : ℕ} (hq : 0 < q) (ho : Odd q) {base : Fin n → ℕ}
    (tr : Tree n) (ok : check permit true q base (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (hg : speedGcd v = 1)
    (guard : permit = true → ∀ i, ¬ 2 ∣ gcdExcept v i) (ht : IsTightLiftBase n q base (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLiftBase n (2 * q) base (fun i => (v i : ℤ)) := by
  obtain ⟨b, c₀, ε, σ, hbc₀, hε, hv⟩ := ht
  let c : ℤ := c₀ + q * (1 - c₀)
  let B : ℤ := b + q * (1 - b)
  have hbc : b * c ≡ 1 [ZMOD (q : ℤ)] := by
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hbc₀
    refine Int.modEq_iff_dvd.mpr ⟨z - b * (1 - c₀), ?_⟩
    unfold c
    linear_combination hz
  let x : Fin n → ℤ := fun i => ε (σ.symm i) * (c * (v (σ.symm i) : ℤ))
  have hx (i) : x (σ i) = ε i * (c * (v i : ℤ)) := by simp [x]
  have sq (i) (z : ℤ) : ε i * (ε i * z) = z := by
    rcases hε i with h | h <;> rw [h] <;> ring
  have m : Matches q base (fun _ => 2) x := by
    intro i
    obtain ⟨u, rfl⟩ := σ.surjective i
    have hc := ((hv u).mul_left c).mul_left (ε u)
    rw [show ε u * (c * (b * (ε u * (base (σ u) : ℤ)))) =
        b * c * (ε u * (ε u * (base (σ u) : ℤ))) by ring, sq] at hc
    have h := hc.trans (hbc.mul_right (base (σ u) : ℤ))
    rw [one_mul, ← hx] at h
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨(z % 2).toNat, by omega, Or.inl rfl, Int.modEq_iff_dvd.mpr ⟨-(z / 2), ?_⟩⟩
    push_cast
    rw [show x (σ u) = (base (σ u) : ℤ) + q * z by linarith,
      show (↑(z % 2).toNat : ℤ) = z - 2 * (z / 2) by omega]
    ring
  have hxg : permit = true → ∀ i, ¬∀ j, j ≠ i → (2 : ℤ) ∣ x j := by
    intro hperm i hi
    apply guard hperm (σ.symm i)
    apply Finset.dvd_gcd
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    have h1 := hi (σ j) (fun h => hne (by rw [← h]; simp))
    rw [hx] at h1
    have h2 := dvd_mul_of_dvd_right h1 (ε j)
    rw [sq] at h2
    obtain ⟨r, hr⟩ := ho
    have hq' : (q : ℤ) = 2 * r + 1 := by exact_mod_cast hr
    rw [show c * (v j : ℤ) = v j + 2 * (r * (1-c₀) * (v j : ℤ)) by unfold c; rw [hq']; ring] at h2
    have h3 : (2 : ℤ) ∣ (v j : ℤ) := by omega
    exact_mod_cast h3
  rcases sound hq base x tr _ m ok hxg with ⟨Q, t, h⟩ | ⟨_, j, h⟩
  · left
    refine exists_pos_time_of_exists (one_div_pos.mpr (by positivity))
      ⟨(t : ℝ) * c / (↑(2 * Q : ℕ) : ℝ), fun i => ?_⟩
    have hi := h (σ i)
    rw [hx] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      push_cast at hi ⊢
      convert hi using 2
      ring
    · rw [h1] at hi
      push_cast at hi ⊢
      rw [← distToInt_neg]
      convert hi using 2
      ring
  · right
    let M : ℤ := (↑(2 * q : ℕ) : ℤ)

    obtain ⟨r, hr⟩ := ho
    have hq' : (q : ℤ) = 2 * r + 1 := by exact_mod_cast hr
    have iB : B * c ≡ 1 [ZMOD M] := by
      obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hbc
      refine Int.modEq_iff_dvd.mpr ⟨-r * z - r * (1 - c₀), ?_⟩
      rw [show 1 - B * c = (1 - (q : ℤ)) * (1 - b * c) + q * (1 - c) by unfold B; ring, hz]
      unfold M c
      push_cast
      rw [hq']
      ring
    let J := (↑(1 + q * j : ℕ) : ℤ)
    have get (i) : (v i : ℤ) ≡ B * J * (ε i * (base (σ i) : ℤ)) [ZMOD M] := by
      have h1 := ((h (σ i)).mul_left (ε i)).mul_left B
      rw [hx, sq, ← mul_assoc] at h1
      have h2 := iB.symm.mul_right (v i : ℤ)
      rw [one_mul] at h2
      refine (h2.trans h1).trans ?_
      unfold Int.ModEq J
      congr 1
      ring
    by_cases hj : (2 : ℤ) ∣ (j : ℤ)
    · obtain ⟨t,ht⟩ := hj
      have hJ : J ≡ 1 [ZMOD M] := by
        refine Int.modEq_iff_dvd.mpr ⟨-t, ?_⟩
        unfold J M
        push_cast
        rw [ht]
        ring
      refine ⟨B * J, c, ε, σ, ?_, hε, get⟩
      simpa only [mul_one] using (((hJ.mul_left B).mul_right c).trans (by simpa only [mul_one] using iB : B * 1 * c ≡ 1 [ZMOD M]))
    · have hj' : (j : ℤ) = 2 * ((j : ℤ) / 2) + 1 := by omega
      have hJ : (2 : ℤ) ∣ J := by
        refine ⟨(r : ℤ) * j + ((j : ℤ) / 2) + 1, ?_⟩
        unfold J
        push_cast
        rw [hq']
        linear_combination hj'
      have hall : ∀ i, 2 ∣ v i := by
        intro i
        have h₁ := Int.modEq_iff_dvd.mp (get i)
        have h₂ : (2 : ℤ) ∣ M := by simp [M]
        have h₃ := dvd_trans h₂ h₁
        have h₄ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hJ B) (ε i * (base (σ i) : ℤ))
        have h₅ : (2 : ℤ) ∣ (v i : ℤ) := by omega
        exact_mod_cast h₅
      have hg' : 2 ∣ speedGcd v := Finset.dvd_gcd fun i _ => hall i
      rw [hg] at hg'
      omega

theorem standardOddGuard {permit : Bool} {q : ℕ} (hq : 0 < q) (ho : Odd q)
    (tr : Tree n) (ok : check permit true q (stdBase n) (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (hg : speedGcd v = 1)
    (guard : permit = true → ∀ i, ¬ 2 ∣ gcdExcept v i) (ht : IsTightLift n q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift n (2 * q) (fun i => (v i : ℤ)) := by
  simp only [IsTightLift] at ht ⊢
  have hh : IsTightLiftBase n q (stdBase n) (fun i => (v i : ℤ)) := by
    simpa only [IsTightLiftBase, stdBase, Nat.cast_add, Nat.cast_one] using ht
  simpa only [IsTightLiftBase, stdBase, Nat.cast_add, Nat.cast_one] using upgradeOddGuard hq ho tr ok hg guard hh


theorem upgradeOdd {q : ℕ} (hq : 0 < q) (ho : Odd q) {base : Fin n → ℕ}
    (tr : Tree n) (ok : check false true q base (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (hg : speedGcd v = 1) (ht : IsTightLiftBase n q base (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLiftBase n (2 * q) base (fun i => (v i : ℤ)) := by
  exact upgradeOddGuard hq ho tr ok hg (by simp) ht

theorem standardOdd {q : ℕ} (hq : 0 < q) (ho : Odd q)
    (tr : Tree n) (ok : check false true q (stdBase n) (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (hg : speedGcd v = 1) (ht : IsTightLift n q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift n (2 * q) (fun i => (v i : ℤ)) := by
  exact standardOddGuard hq ho tr ok hg (by simp) ht

private def trS20_1058 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 8 (.split 17 (.split 10 (.split 14 (.split 6 (.split 13 (.split 12 (.split 16 (.split 4 (.split 9 (.split 18 (.split 7 (.split 15 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 173)) (.time 365)) (.time 675)) (.time 131)) (.time 275)) (.time 107)) (.time 205)) (.time 411)) (.time 247)) (.time 483)) (.time 149)) (.time 291)) (.time 285)) (.time 579)) (.time 117)) (.split 17 (.split 12 (.time 241) (.split 10 (.time 477) (.split 14 (.time 491) (.split 4 (.time 647) (.split 9 (.time 953) (.time 419)))))) (.time 235))) (.time 507)) (.time 1009)) (.split 1 (.split 3 (.split 8 (.split 17 (.split 18 (.time 53) (.split 9 (.time 107) (.split 4 (.time 219) (.split 12 (.time 411) (.time 817))))) (.time 117)) (.split 17 (.split 18 (.time 53) (.split 12 (.time 241) (.split 10 (.time 477) (.split 14 (.time 491) (.split 16 (.time 557) (.split 7 (.split 15 (.split 6 (.time 139) (.split 13 (.split 4 (.time 195) (.split 2 (.time 335) (.split 5 (.split 11 (.split 9 (.diag 1) (.time 419)) (.time 173)) (.time 691)))) (.time 301))) (.time 131)) (.time 253))))))) (.time 235))) (.time 507)) (.time 37)))
private theorem okS20_1058 : check false true 1058 (stdBase 19) (fun _ => 2) trS20_1058 = true := by decide +kernel
theorem closeS20_1058 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 19 1058 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 1058) (by decide) trS20_1058 okS20_1058 h with good | nxt
  · exact good
  · exact hasLR_tightLift19_ge1901 (by decide : 1901 ≤ 2116) hg nxt

private def trU20_1058 : Tree 19 := (.split 0 (.split 17 (.split 1 (.split 3 (.split 7 (.split 15 (.split 10 (.split 8 (.split 18 (.split 16 (.split 14 (.split 12 (.split 4 (.split 9 (.split 6 (.split 13 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 173)) (.time 365)) (.time 683)) (.time 151)) (.time 311)) (.time 209)) (.time 405)) (.time 483)) (.time 285)) (.time 121)) (.time 117)) (.time 475)) (.time 389)) (.time 131)) (.time 275)) (.time 507)) (.time 1009)) (.time 1003)) (.split 1 (.split 17 (.time 53) (.split 3 (.split 7 (.split 15 (.split 16 (.time 63) (.split 8 (.time 121) (.split 18 (.split 10 (.time 475) (.split 4 (.time 195) (.split 12 (.time 239) (.split 2 (.time 335) (.split 5 (.split 11 (.split 6 (.time 159) (.split 13 (.split 14 (.time 73) (.split 9 (.diag 1) (.time 417))) (.time 299))) (.time 173)) (.time 691)))))) (.time 235)))) (.time 131)) (.time 783)) (.time 507))) (.time 37)))
private theorem okU20_1058 : check false true 1058 u19Base (fun _ => 2) trU20_1058 = true := by decide +kernel
theorem closeU20_1058 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLiftBase 19 1058 u19Base (fun i => (v i : ℤ))) : HasLR v := by
  rcases upgrade (by decide : 0 < 1058) (by decide) trU20_1058 okU20_1058 h with good | nxt
  · exact good
  · exact hasLR_u19Lift_ge2081 (by decide : 2081 ≤ 2116) hg nxt

private def trS20_529 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 8 (.split 17 (.split 10 (.split 14 (.split 6 (.split 13 (.split 12 (.split 16 (.split 4 (.split 9 (.split 18 (.split 7 (.split 15 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 87)) (.time 183)) (.time 339)) (.time 67)) (.time 137)) (.time 53)) (.time 103)) (.time 205)) (.time 125)) (.time 241)) (.time 75)) (.time 147)) (.time 143)) (.time 289)) (.time 59)) (.split 17 (.split 12 (.time 121) (.split 10 (.time 239) (.split 4 (.time 323) (.split 6 (.time 383) (.split 13 (.split 2 (.time 191) (.split 5 (.split 11 (.time 483) (.time 87)) (.time 359))) (.time 151)))))) (.time 235))) (.time 255)) (.time 505)) (.split 1 (.split 3 (.split 8 (.split 17 (.split 18 (.time 27) (.split 9 (.time 53) (.split 10 (.split 11 (.time 45) (.split 5 (.time 87) (.split 2 (.time 183) (.time 359)))) (.time 289)))) (.time 59)) (.split 17 (.split 18 (.time 27) (.split 12 (.time 121) (.split 10 (.time 239) (.split 4 (.time 323) (.split 6 (.time 383) (.split 13 (.split 2 (.time 191) (.split 5 (.split 11 (.split 16 (.time 93) (.split 7 (.split 15 (.split 14 (.time 387) (.split 9 (.diag 1) (.time 209))) (.time 67)) (.time 127))) (.time 87)) (.time 359))) (.time 151))))))) (.time 235))) (.time 255)) (.time 19)))
private theorem okS20_529 : check false true 529 (stdBase 19) (fun _ => 2) trS20_529 = true := by decide +kernel
theorem closeS20_529 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 19 529 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOdd (by decide : 0 < 529) (by exact ⟨264, rfl⟩) trS20_529 okS20_529 hg h with good | nxt
  · exact good
  · exact closeS20_1058 hg nxt

private def trU20_529 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 8 (.split 18 (.split 10 (.split 14 (.split 6 (.split 13 (.split 12 (.split 16 (.split 2 (.split 5 (.split 11 (.split 4 (.split 9 (.split 17 (.split 7 (.split 15 (.diag 0) (.time 67)) (.time 137)) (.time 53)) (.time 321)) (.time 217)) (.time 439)) (.time 183)) (.time 343)) (.time 125)) (.time 241)) (.time 75)) (.time 145)) (.time 143)) (.time 291)) (.time 59)) (.split 18 (.split 10 (.time 237) (.split 12 (.time 121) (.split 14 (.time 387) (.split 17 (.time 139) (.split 16 (.time 405) (.split 7 (.split 15 (.time 495) (.time 67)) (.time 127))))))) (.time 235))) (.time 255)) (.time 505)) (.split 1 (.split 17 (.time 27) (.split 3 (.split 8 (.split 18 (.split 10 (.split 11 (.time 47) (.split 5 (.time 439) (.split 2 (.time 183) (.time 359)))) (.time 291)) (.time 59)) (.split 18 (.split 10 (.time 237) (.split 12 (.time 121) (.split 14 (.time 387) (.split 16 (.time 405) (.split 7 (.split 15 (.split 6 (.time 71) (.split 13 (.split 4 (.time 97) (.split 2 (.time 167) (.split 5 (.split 11 (.split 9 (.diag 1) (.time 209)) (.time 439)) (.time 359)))) (.time 151))) (.time 67)) (.time 127)))))) (.time 235))) (.time 255))) (.time 19)))
private theorem okU20_529 : check false true 529 u19Base (fun _ => 2) trU20_529 = true := by decide +kernel
theorem closeU20_529 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLiftBase 19 529 u19Base (fun i => (v i : ℤ))) : HasLR v := by
  rcases upgradeOdd (by decide : 0 < 529) (by exact ⟨264, rfl⟩) trU20_529 okU20_529 hg h with good | nxt
  · exact good
  · exact closeU20_1058 hg nxt

private def trS21_667 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 8 (.split 17 (.split 16 (.split 12 (.split 4 (.split 10 (.split 9 (.split 19 (.split 18 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 109)) (.time 215)) (.time 425)) (.time 141)) (.time 467)) (.time 129)) (.time 123)) (.time 255)) (.time 309)) (.time 79)) (.time 371)) (.time 291)) (.time 89)) (.time 95)) (.split 13 (.split 8 (.time 375) (.split 17 (.split 12 (.time 153) (.time 617)) (.time 149))) (.time 189))) (.time 83)) (.time 161)) (.time 321)) (.time 637)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 14 (.time 43) (.split 6 (.time 89) (.split 13 (.split 12 (.time 49) (.split 18 (.time 175) (.split 4 (.time 141) (.split 10 (.time 179) (.split 2 (.time 207) (.split 5 (.split 16 (.time 117) (.split 8 (.time 79) (.split 17 (.split 11 (.split 9 (.split 19 (.diag 1) (.time 467)) (.time 263)) (.time 109)) (.time 149)))) (.time 437))))))) (.time 189)))) (.time 83)) (.time 161)) (.time 321)) (.time 23)))
private theorem okS21_667 : check false true 667 (stdBase 20) (fun _ => 2) trS21_667 = true := by decide +kernel
theorem closeS21_667 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 667 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOdd (by decide : 0 < 667) (by exact ⟨333, rfl⟩) trS21_667 okS21_667 hg h with good | nxt
  · exact good
  · exact closeS21_1334 hg nxt

private def trS20_137 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 8 (.split 10 (.split 14 (.split 12 (.split 18 (.split 16 (.split 2 (.split 5 (.split 4 (.split 9 (.split 11 (.split 17 (.diag 0) (.next (.split 8 (.time 213) (.time 61)))) (.split 17 (.time 23) (.next (.split 5 (.time 45) (.split 8 (.time 213) (.time 61)))))) (.time 27)) (.time 111)) (.time 47)) (.time 89)) (.time 65)) (.time 101)) (.time 63)) (.time 37)) (.time 75)) (.split 17 (.split 10 (.split 14 (.split 12 (.split 18 (.split 16 (.time 121) (.time 65)) (.time 101)) (.time 63)) (.time 37)) (.time 99)) (.time 61))) (.time 59)) (.split 13 (.split 8 (.time 77) (.split 17 (.split 14 (.time 119) (.split 10 (.time 37) (.split 16 (.time 121) (.time 129)))) (.time 61))) (.time 39))) (.time 17)) (.split 16 (.split 12 (.split 14 (.split 18 (.split 6 (.split 13 (.split 2 (.split 8 (.split 5 (.split 10 (.split 11 (.split 15 (.split 4 (.split 9 (.split 17 (.next (.split 15 (.split 0 (.split 1 (.split 6 (.split 14 (.split 13 (.split 8 (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 213)) (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 61))) (.time 39)) (.time 37)) (.split 13 (.split 14 (.time 237) (.split 8 (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 213)) (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 61)))) (.time 235))) (.time 263)) (.split 1 (.split 6 (.split 14 (.split 13 (.split 8 (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 213)) (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 61))) (.time 39)) (.time 37)) (.split 13 (.split 14 (.time 237) (.split 8 (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 213)) (.split 17 (.split 3 (.split 18 (.time 71) (.time 203)) (.split 18 (.time 131) (.time 143))) (.time 61)))) (.time 235))) (.time 11))) (.time 103))) (.next (.split 8 (.time 213) (.time 61)))) (.time 27)) (.time 111)) (.time 35)) (.split 17 (.time 23) (.split 4 (.split 9 (.split 15 (.next (.split 5 (.time 45) (.split 8 (.time 213) (.time 61)))) (.next (.split 5 (.time 45) (.split 11 (.time 171) (.time 103))))) (.time 27)) (.time 107)))) (.time 75)) (.time 47)) (.split 17 (.split 10 (.split 9 (.time 123) (.split 4 (.time 27) (.split 15 (.time 111) (.split 11 (.time 35) (.split 5 (.time 23) (.next (.split 11 (.time 171) (.time 103)))))))) (.time 99)) (.time 61))) (.time 89)) (.time 59)) (.split 13 (.split 9 (.time 41) (.split 4 (.time 27) (.split 2 (.split 8 (.split 5 (.split 10 (.split 15 (.time 77) (.split 11 (.time 35) (.split 17 (.time 23) (.time 107)))) (.time 75)) (.time 47)) (.split 17 (.split 5 (.split 11 (.split 10 (.split 15 (.time 111) (.time 35)) (.time 125)) (.time 23)) (.split 10 (.split 15 (.time 111) (.split 11 (.time 35) (.next (.split 14 (.time 237) (.time 37))))) (.split 11 (.time 125) (.split 15 (.next (.split 10 (.split 8 (.split 7 (.split 15 (.time 51) (.split 11 (.time 171) (.time 103))) (.split 16 (.time 49) (.split 15 (.time 223) (.split 11 (.time 171) (.time 103))))) (.split 17 (.time 45) (.split 14 (.time 165) (.time 109)))) (.split 14 (.time 237) (.time 37)))) (.next (.split 7 (.time 51) (.time 223))))))) (.time 61))) (.time 89)))) (.time 39))) (.time 101)) (.time 73)) (.time 105)) (.time 33))) (.time 71)) (.time 131)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.time 9) (.split 10 (.time 37) (.split 8 (.time 75) (.split 17 (.time 99) (.time 61))))) (.time 59)) (.split 13 (.split 8 (.time 77) (.split 17 (.split 18 (.time 7) (.split 14 (.time 101) (.split 10 (.time 37) (.split 16 (.time 121) (.split 4 (.time 29) (.split 9 (.split 2 (.time 49) (.split 5 (.split 11 (.split 12 (.time 11) (.diag 1)) (.time 23)) (.time 93))) (.time 55))))))) (.time 61))) (.time 39))) (.time 17)) (.split 16 (.split 12 (.split 11 (.time 11) (.split 14 (.split 18 (.split 17 (.time 7) (.split 8 (.split 10 (.split 9 (.time 13) (.split 4 (.time 27) (.split 15 (.time 111) (.split 13 (.time 107) (.split 6 (.time 59) (.time 39)))))) (.time 75)) (.time 61))) (.time 101)) (.time 73))) (.time 105)) (.time 33))) (.time 71)) (.time 5)))
private theorem okS20_137 : check false true 137 (stdBase 19) (fun _ => 2) trS20_137 = true := by decide +kernel
theorem closeS20_137 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 19 137 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOdd (by decide : 0 < 137) (by exact ⟨68, rfl⟩) trS20_137 okS20_137 hg h with good | nxt
  · exact good
  · exact closeS20_274 hg nxt

private def trS20_173 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 8 (.split 10 (.split 12 (.split 16 (.split 18 (.split 4 (.split 9 (.split 2 (.split 5 (.split 11 (.split 17 (.diag 0) (.next (.split 8 (.time 269) (.time 77)))) (.split 17 (.time 29) (.next (.split 5 (.time 57) (.split 8 (.time 269) (.time 77)))))) (.split 11 (.split 17 (.next (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 8 (.split 2 (.time 119) (.split 16 (.time 225) (.time 41))) (.time 151)) (.time 49)) (.split 13 (.split 8 (.time 195) (.split 17 (.split 11 (.split 2 (.split 18 (.split 16 (.time 305) (.time 121)) (.time 111)) (.time 227)) (.time 57)) (.time 77))) (.time 99))) (.time 43)) (.split 6 (.split 13 (.split 11 (.split 5 (.time 257) (.time 89)) (.split 17 (.time 57) (.split 8 (.time 269) (.time 77)))) (.time 49)) (.split 13 (.split 11 (.split 5 (.time 257) (.time 89)) (.split 17 (.time 57) (.split 8 (.time 269) (.time 77)))) (.time 99)))) (.time 167)) (.time 331)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 8 (.split 2 (.time 119) (.split 16 (.time 225) (.time 41))) (.time 151)) (.time 49)) (.split 13 (.split 8 (.time 195) (.split 17 (.split 11 (.split 2 (.split 18 (.split 16 (.time 305) (.time 121)) (.time 111)) (.time 227)) (.time 57)) (.time 77))) (.time 99))) (.time 43)) (.split 6 (.split 13 (.split 11 (.split 5 (.time 257) (.time 89)) (.split 17 (.time 57) (.split 8 (.time 269) (.time 77)))) (.time 49)) (.split 13 (.split 11 (.split 5 (.time 257) (.time 89)) (.split 17 (.time 57) (.split 8 (.time 269) (.time 77)))) (.time 99)))) (.time 167)) (.time 13)))) (.next (.split 11 (.split 8 (.time 269) (.time 77)) (.time 57)))) (.time 59))) (.time 121)) (.time 35)) (.time 141)) (.time 91)) (.time 41)) (.time 79)) (.time 95)) (.split 17 (.split 10 (.split 12 (.split 16 (.split 18 (.split 4 (.split 9 (.time 155) (.time 35)) (.time 141)) (.time 91)) (.time 41)) (.time 79)) (.time 125)) (.time 77))) (.time 23)) (.time 65)) (.split 11 (.time 131) (.split 8 (.split 10 (.split 12 (.split 16 (.split 18 (.split 14 (.split 2 (.split 5 (.split 17 (.time 29) (.split 4 (.split 9 (.split 15 (.next (.split 5 (.time 57) (.split 8 (.time 269) (.time 77)))) (.next (.split 11 (.time 43) (.time 303)))) (.time 35)) (.time 135))) (.time 59)) (.time 111)) (.time 45)) (.time 91)) (.time 41)) (.time 79)) (.time 95)) (.split 17 (.split 5 (.time 29) (.split 2 (.split 16 (.split 18 (.split 10 (.split 12 (.split 9 (.time 155) (.split 4 (.time 105) (.time 137))) (.time 79)) (.time 125)) (.time 91)) (.time 61)) (.time 113))) (.time 77))))) (.time 25)) (.split 13 (.split 7 (.split 15 (.split 8 (.split 10 (.split 12 (.split 16 (.split 9 (.time 51) (.split 18 (.split 4 (.split 14 (.time 35) (.time 47)) (.time 141)) (.time 91))) (.time 41)) (.time 79)) (.time 95)) (.split 17 (.split 2 (.split 16 (.split 9 (.time 51) (.split 18 (.split 4 (.time 105) (.time 137)) (.time 91))) (.time 61)) (.split 5 (.split 11 (.split 12 (.time 147) (.time 159)) (.time 29)) (.time 113))) (.time 77))) (.time 65)) (.split 11 (.time 131) (.split 8 (.split 10 (.split 12 (.split 16 (.split 9 (.time 51) (.split 18 (.split 5 (.time 147) (.split 2 (.time 59) (.time 113))) (.time 91))) (.time 41)) (.time 79)) (.time 95)) (.split 17 (.split 5 (.time 29) (.split 2 (.split 16 (.split 9 (.time 51) (.split 18 (.split 4 (.time 105) (.time 137)) (.time 91))) (.time 61)) (.time 113))) (.time 77))))) (.time 99))) (.time 83)) (.time 165)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 16 (.time 11) (.split 12 (.time 41) (.time 81))) (.time 23)) (.time 65)) (.split 11 (.time 131) (.split 8 (.split 10 (.split 9 (.time 17) (.split 12 (.split 16 (.split 18 (.split 17 (.time 9) (.split 14 (.split 4 (.time 35) (.time 135)) (.time 45))) (.time 91)) (.time 41)) (.time 79))) (.time 95)) (.split 17 (.split 18 (.time 9) (.split 5 (.time 29) (.split 2 (.split 16 (.time 91) (.time 61)) (.time 113)))) (.time 77))))) (.time 25)) (.split 13 (.split 7 (.split 15 (.split 8 (.split 10 (.split 11 (.time 15) (.split 9 (.time 17) (.split 12 (.split 16 (.split 18 (.split 17 (.time 9) (.time 97)) (.time 91)) (.time 41)) (.time 79)))) (.time 95)) (.split 17 (.split 18 (.time 9) (.split 16 (.time 91) (.split 12 (.time 41) (.split 2 (.time 61) (.split 5 (.split 11 (.split 10 (.time 15) (.split 4 (.time 107) (.split 14 (.time 81) (.split 9 (.diag 1) (.time 69))))) (.time 29)) (.time 113)))))) (.time 77))) (.time 65)) (.split 11 (.time 131) (.split 8 (.split 10 (.split 9 (.time 17) (.split 12 (.split 16 (.split 18 (.split 17 (.time 9) (.split 5 (.time 147) (.split 2 (.time 59) (.time 113)))) (.time 91)) (.time 41)) (.time 79))) (.time 95)) (.split 17 (.split 18 (.time 9) (.split 5 (.time 29) (.split 2 (.split 16 (.time 91) (.time 61)) (.time 113)))) (.time 77))))) (.time 99))) (.time 83)) (.time 7)))
private theorem okS20_173 : check false true 173 (stdBase 19) (fun _ => 2) trS20_173 = true := by decide +kernel
theorem closeS20_173 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 19 173 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOdd (by decide : 0 < 173) (by exact ⟨86, rfl⟩) trS20_173 okS20_173 hg h with good | nxt
  · exact good
  · exact closeS20_346 hg nxt

private def trU20_173 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 8 (.split 10 (.split 12 (.split 16 (.split 4 (.split 9 (.split 2 (.split 17 (.split 5 (.split 11 (.split 18 (.diag 0) (.next (.split 8 (.time 269) (.time 77)))) (.split 18 (.next (.split 5 (.time 59) (.split 0 (.split 10 (.split 8 (.split 18 (.split 2 (.time 113) (.split 16 (.time 225) (.split 4 (.time 203) (.split 17 (.time 235) (.split 9 (.time 35) (.split 14 (.split 3 (.time 255) (.split 1 (.time 167) (.split 13 (.time 271) (.split 6 (.time 149) (.time 197))))) (.time 137))))))) (.time 269)) (.time 155)) (.time 315)) (.split 10 (.time 31) (.split 8 (.time 191) (.split 18 (.split 2 (.split 17 (.split 16 (.split 4 (.split 15 (.time 65) (.split 13 (.time 75) (.split 6 (.time 149) (.time 197)))) (.time 143)) (.time 121)) (.time 111)) (.time 227)) (.time 77))))))) (.time 29))) (.split 11 (.split 18 (.next (.split 11 (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 10 (.split 8 (.split 2 (.time 119) (.split 16 (.time 225) (.time 285))) (.time 155)) (.split 16 (.time 61) (.split 2 (.time 121) (.split 8 (.time 191) (.time 227))))) (.time 43)) (.split 5 (.time 257) (.time 89))) (.time 167)) (.time 331)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 10 (.split 8 (.split 2 (.time 119) (.split 16 (.time 225) (.time 285))) (.time 155)) (.split 16 (.time 61) (.split 2 (.time 121) (.split 8 (.time 191) (.time 227))))) (.time 43)) (.split 5 (.time 257) (.time 89))) (.time 167)) (.time 13))) (.time 59))) (.next (.split 11 (.split 8 (.time 269) (.time 77)) (.time 57)))) (.time 59))) (.split 18 (.time 91) (.time 19))) (.time 121)) (.time 105)) (.time 141)) (.time 41)) (.time 79)) (.time 95)) (.split 18 (.split 12 (.time 39) (.split 10 (.time 79) (.split 4 (.time 107) (.split 16 (.time 153) (.time 81))))) (.time 77))) (.time 23)) (.time 65)) (.split 11 (.time 131) (.split 8 (.split 10 (.split 12 (.split 16 (.split 4 (.split 9 (.split 2 (.split 5 (.split 18 (.split 17 (.split 14 (.split 15 (.next (.split 5 (.time 59) (.split 3 (.time 89) (.split 1 (.time 167) (.split 0 (.split 10 (.split 11 (.time 331) (.time 333)) (.time 315)) (.split 10 (.time 31) (.split 2 (.split 11 (.time 13) (.time 15)) (.time 11)))))))) (.next (.split 11 (.time 43) (.time 303)))) (.time 45)) (.time 145)) (.time 29)) (.time 59)) (.time 121)) (.time 105)) (.split 15 (.time 141) (.split 18 (.split 17 (.split 14 (.split 9 (.split 2 (.split 5 (.next (.split 11 (.time 43) (.time 303))) (.time 59)) (.time 121)) (.time 137)) (.time 45)) (.time 91)) (.time 135)))) (.time 41)) (.time 79)) (.time 95)) (.split 18 (.split 12 (.time 39) (.split 10 (.time 79) (.split 9 (.time 157) (.split 4 (.time 105) (.split 14 (.split 16 (.split 5 (.time 31) (.split 2 (.split 17 (.time 137) (.time 91)) (.time 113))) (.time 81)) (.time 69)))))) (.time 77))))) (.time 25)) (.split 13 (.split 7 (.split 15 (.split 8 (.time 97) (.split 18 (.split 12 (.time 39) (.split 10 (.time 79) (.split 4 (.time 107) (.split 16 (.time 153) (.split 2 (.time 61) (.split 5 (.split 9 (.time 157) (.split 14 (.time 81) (.time 69))) (.time 113))))))) (.time 77))) (.time 65)) (.split 11 (.time 131) (.split 8 (.split 10 (.split 12 (.split 16 (.split 9 (.time 51) (.split 4 (.time 105) (.split 14 (.split 15 (.time 97) (.split 5 (.time 147) (.split 2 (.time 59) (.time 113)))) (.time 69)))) (.time 41)) (.time 79)) (.time 95)) (.split 18 (.split 12 (.time 39) (.split 10 (.time 79) (.split 9 (.time 157) (.split 4 (.time 105) (.split 14 (.split 16 (.split 5 (.time 31) (.split 2 (.split 17 (.time 137) (.time 91)) (.time 113))) (.time 81)) (.time 69)))))) (.time 77))))) (.time 49))) (.time 83)) (.time 165)) (.split 1 (.split 17 (.time 9) (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 16 (.time 11) (.split 12 (.time 41) (.time 81))) (.time 23)) (.time 65)) (.split 11 (.time 131) (.split 5 (.time 145) (.split 2 (.split 16 (.split 15 (.time 55) (.split 8 (.time 59) (.split 18 (.time 91) (.time 77)))) (.time 61)) (.time 113))))) (.time 25)) (.split 13 (.split 7 (.split 15 (.split 8 (.time 97) (.split 18 (.split 12 (.time 39) (.split 10 (.time 79) (.split 4 (.time 107) (.split 16 (.time 153) (.split 2 (.time 61) (.split 5 (.split 11 (.split 14 (.time 81) (.split 9 (.diag 1) (.time 69))) (.time 145)) (.time 113))))))) (.time 77))) (.time 65)) (.split 11 (.time 131) (.split 5 (.time 145) (.split 2 (.split 16 (.split 9 (.time 51) (.split 4 (.time 105) (.split 14 (.split 15 (.time 11) (.split 8 (.time 59) (.split 18 (.time 91) (.time 77)))) (.time 69)))) (.time 61)) (.time 113))))) (.time 49))) (.time 83))) (.time 7)))
private theorem okU20_173 : check false true 173 u19Base (fun _ => 2) trU20_173 = true := by decide +kernel
theorem closeU20_173 {v : Fin 19 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLiftBase 19 173 u19Base (fun i => (v i : ℤ))) : HasLR v := by
  rcases upgradeOdd (by decide : 0 < 173) (by exact ⟨86, rfl⟩) trU20_173 okU20_173 hg h with good | nxt
  · exact good
  · exact closeU20_346 hg nxt

private def trS21_167 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 8 (.split 17 (.split 12 (.split 16 (.split 4 (.split 10 (.split 14 (.split 9 (.split 6 (.split 13 (.split 18 (.split 2 (.split 5 (.split 11 (.split 19 (.diag 0) (.next (.split 0 (.split 1 (.split 3 (.split 9 (.split 10 (.time 33) (.time 301)) (.split 8 (.split 17 (.split 10 (.split 4 (.time 203) (.time 131)) (.time 183)) (.time 37)) (.split 10 (.time 151) (.split 17 (.split 4 (.time 203) (.time 131)) (.time 297))))) (.time 161)) (.time 319)) (.split 1 (.split 3 (.split 9 (.split 10 (.time 33) (.time 301)) (.split 8 (.split 17 (.split 10 (.split 18 (.time 17) (.split 11 (.time 29) (.split 5 (.time 55) (.split 2 (.time 115) (.time 219))))) (.time 183)) (.time 37)) (.split 10 (.time 151) (.split 17 (.split 18 (.time 17) (.split 4 (.time 69) (.time 131))) (.time 297))))) (.time 161)) (.time 11))))) (.time 139)) (.time 57)) (.time 107)) (.time 35)) (.time 119)) (.time 49)) (.time 101)) (.time 45)) (.time 31)) (.time 65)) (.time 39)) (.time 129)) (.time 93)) (.split 17 (.split 6 (.time 73) (.split 13 (.split 14 (.time 145) (.split 10 (.time 45) (.split 4 (.time 31) (.split 18 (.time 61) (.split 2 (.time 53) (.split 12 (.time 65) (.time 155))))))) (.time 95))) (.time 37))) (.time 21)) (.split 11 (.time 43) (.split 16 (.time 127) (.split 12 (.time 39) (.split 18 (.time 79) (.split 14 (.time 123) (.split 10 (.time 45) (.split 8 (.time 129) (.split 17 (.split 6 (.time 121) (.split 13 (.time 155) (.time 95))) (.time 37)))))))))) (.time 87)) (.time 161)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 8 (.split 17 (.split 12 (.split 16 (.split 4 (.split 10 (.split 11 (.time 15) (.split 14 (.split 9 (.split 6 (.split 13 (.time 11) (.time 119)) (.time 49)) (.time 101)) (.time 45))) (.time 31)) (.time 65)) (.time 39)) (.time 129)) (.time 93)) (.split 17 (.split 6 (.time 73) (.split 13 (.split 14 (.time 145) (.split 10 (.time 45) (.split 4 (.time 31) (.split 18 (.time 61) (.split 2 (.time 53) (.split 12 (.time 65) (.split 5 (.split 9 (.split 16 (.time 49) (.split 19 (.split 11 (.diag 1) (.time 139)) (.time 117))) (.time 135)) (.time 113)))))))) (.time 95))) (.time 37))) (.time 21)) (.split 11 (.time 43) (.split 16 (.time 127) (.split 12 (.time 39) (.split 18 (.time 79) (.split 14 (.time 123) (.split 10 (.time 45) (.split 8 (.time 129) (.split 17 (.split 6 (.time 121) (.split 13 (.split 4 (.time 35) (.split 5 (.time 139) (.split 2 (.split 9 (.time 51) (.split 15 (.time 53) (.split 19 (.time 59) (.time 67)))) (.time 113)))) (.time 95))) (.time 37)))))))))) (.time 87)) (.time 7)))
private theorem okS21_167 : check false true 167 (stdBase 20) (fun _ => 2) trS21_167 = true := by decide +kernel
theorem closeS21_167 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 167 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOdd (by decide : 0 < 167) (by exact ⟨83, rfl⟩) trS21_167 okS21_167 hg h with good | nxt
  · exact good
  · exact closeS21_334 hg nxt

private def trS19_254 : Tree 18 := (.split 0 (.split 1 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 17 (.split 10 (.split 2 (.split 12 (.split 5 (.split 11 (.split 4 (.split 9 (.split 3 (.split 14 (.split 16 (.diag 0) (.time 149)) (.time 67)) (.time 123)) (.time 49)) (.time 97)) (.time 43)) (.time 81)) (.time 79)) (.time 161)) (.time 139)) (.time 141)) (.time 111)) (.time 95)) (.split 8 (.split 17 (.split 10 (.split 5 (.split 12 (.split 11 (.split 3 (.split 16 (.time 193) (.time 61)) (.time 123)) (.time 43)) (.time 39)) (.split 2 (.time 87) (.split 15 (.time 173) (.split 16 (.time 163) (.split 3 (.time 61) (.time 121)))))) (.time 139)) (.time 141)) (.split 17 (.split 15 (.time 111) (.split 10 (.time 115) (.split 9 (.time 229) (.split 4 (.time 53) (.time 201))))) (.time 113)))) (.time 37)) (.split 13 (.split 7 (.split 15 (.split 8 (.time 143) (.split 17 (.split 10 (.time 115) (.split 4 (.time 47) (.split 2 (.time 93) (.split 12 (.time 97) (.split 5 (.split 11 (.time 233) (.time 43)) (.time 167)))))) (.time 113))) (.time 95)) (.split 8 (.split 17 (.split 10 (.split 15 (.time 143) (.split 5 (.split 11 (.split 3 (.time 63) (.time 123)) (.time 43)) (.split 2 (.time 87) (.split 16 (.time 163) (.split 3 (.time 61) (.time 121)))))) (.time 139)) (.time 141)) (.split 17 (.split 10 (.time 115) (.split 9 (.time 229) (.split 4 (.time 53) (.time 201)))) (.time 113)))) (.time 73))) (.time 243)) (.split 1 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 17 (.split 10 (.split 9 (.time 25) (.split 4 (.time 49) (.time 201))) (.time 139)) (.time 141)) (.time 111)) (.time 95)) (.split 8 (.split 17 (.split 10 (.split 9 (.time 25) (.split 4 (.time 53) (.time 201))) (.time 139)) (.time 141)) (.split 17 (.split 15 (.time 111) (.split 10 (.time 115) (.split 5 (.split 12 (.split 11 (.time 19) (.time 43)) (.time 39)) (.split 2 (.split 16 (.split 3 (.time 193) (.time 133)) (.time 89)) (.time 167))))) (.time 113)))) (.time 37)) (.split 13 (.split 7 (.split 15 (.split 8 (.time 143) (.split 17 (.split 10 (.time 115) (.split 4 (.time 47) (.split 2 (.time 93) (.split 12 (.time 97) (.split 5 (.split 11 (.split 16 (.time 45) (.split 3 (.split 14 (.time 187) (.split 9 (.diag 1) (.time 101))) (.time 121))) (.time 43)) (.time 167)))))) (.time 113))) (.time 95)) (.split 8 (.split 17 (.split 10 (.split 9 (.time 25) (.split 4 (.time 53) (.time 201))) (.time 139)) (.time 141)) (.split 17 (.split 10 (.time 115) (.split 5 (.split 11 (.split 16 (.time 45) (.split 3 (.time 61) (.time 121))) (.time 43)) (.split 2 (.split 15 (.time 81) (.split 16 (.split 9 (.time 75) (.split 4 (.time 53) (.time 201))) (.time 89))) (.time 167)))) (.time 113)))) (.time 73))) (.time 9)))
private theorem okS19_254 : check false true 254 (stdBase 18) (fun _ => 2) trS19_254 = true := by decide +kernel
theorem closeS19_254 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 18 254 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 254) (by decide) trS19_254 okS19_254 h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 508) hg nxt

private def trS19_127 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 2 (.split 6 (.split 7 (.split 15 (.split 14 (.split 10 (.split 4 (.split 9 (.split 12 (.split 8 (.split 16 (.split 5 (.split 11 (.split 13 (.split 17 (.diag 0) (.next (.split 8 (.time 141) (.time 113)))) (.split 17 (.time 91) (.next (.split 6 (.time 37) (.time 73))))) (.split 17 (.time 21) (.split 13 (.next (.split 5 (.time 43) (.split 8 (.time 141) (.time 113)))) (.next (.split 6 (.time 37) (.time 145)))))) (.time 41)) (.time 15)) (.time 29)) (.time 39)) (.time 25)) (.time 103)) (.time 93)) (.time 17)) (.time 111)) (.split 14 (.split 10 (.split 4 (.split 9 (.split 8 (.split 5 (.split 11 (.split 15 (.split 12 (.split 13 (.split 16 (.split 17 (.next (.split 15 (.split 0 (.split 1 (.split 6 (.split 13 (.split 3 (.split 16 (.time 193) (.time 61)) (.split 16 (.time 133) (.time 121))) (.time 37)) (.split 13 (.split 3 (.split 16 (.time 193) (.time 61)) (.split 16 (.time 133) (.time 121))) (.time 73))) (.time 243)) (.split 1 (.split 6 (.split 13 (.split 3 (.split 16 (.time 193) (.time 61)) (.split 16 (.time 133) (.time 121))) (.time 37)) (.split 13 (.split 3 (.split 16 (.time 193) (.time 61)) (.split 16 (.time 133) (.time 121))) (.time 73))) (.time 9))) (.time 95))) (.next (.split 15 (.split 0 (.split 1 (.split 8 (.split 9 (.time 27) (.split 16 (.split 7 (.time 141) (.split 3 (.time 193) (.split 5 (.time 123) (.split 2 (.time 87) (.time 173))))) (.time 29))) (.split 7 (.split 16 (.time 225) (.time 239)) (.time 113))) (.time 243)) (.split 1 (.split 8 (.split 9 (.time 27) (.split 16 (.split 7 (.time 141) (.time 15)) (.time 29))) (.split 7 (.split 16 (.time 225) (.split 3 (.time 61) (.split 9 (.time 227) (.split 10 (.time 115) (.split 5 (.time 123) (.split 2 (.time 81) (.time 167))))))) (.time 113))) (.time 9))) (.time 95)))) (.split 17 (.next (.split 3 (.time 61) (.split 15 (.split 1 (.time 121) (.split 0 (.time 243) (.time 11))) (.time 95)))) (.next (.split 8 (.time 29) (.time 225))))) (.split 17 (.time 91) (.split 16 (.next (.split 6 (.time 37) (.time 73))) (.next (.split 3 (.time 61) (.split 6 (.time 181) (.time 73))))))) (.time 39)) (.time 31)) (.split 17 (.time 21) (.split 16 (.split 12 (.split 13 (.split 15 (.next (.split 5 (.time 43) (.split 8 (.split 9 (.time 27) (.split 16 (.split 7 (.time 141) (.split 3 (.time 193) (.split 2 (.time 87) (.split 13 (.time 165) (.split 6 (.time 37) (.time 217)))))) (.time 29))) (.split 7 (.split 16 (.time 225) (.split 3 (.time 61) (.split 9 (.time 227) (.split 2 (.split 15 (.time 81) (.split 11 (.time 159) (.time 95))) (.time 167))))) (.time 113))))) (.next (.split 5 (.time 43) (.split 3 (.time 65) (.split 11 (.time 159) (.time 95)))))) (.split 15 (.next (.split 6 (.time 37) (.time 217))) (.next (.split 6 (.time 37) (.time 217))))) (.time 97)) (.time 105)))) (.time 41)) (.split 13 (.time 27) (.split 12 (.time 29) (.split 17 (.time 91) (.time 113))))) (.time 25)) (.split 15 (.time 103) (.split 11 (.time 31) (.split 5 (.split 17 (.time 21) (.split 8 (.split 13 (.time 99) (.split 12 (.split 16 (.split 9 (.next (.split 6 (.time 37) (.time 217))) (.next (.split 5 (.time 43) (.split 11 (.time 53) (.time 95))))) (.time 105)) (.time 19))) (.time 57))) (.split 8 (.time 41) (.split 12 (.time 29) (.split 16 (.time 97) (.time 59)))))))) (.time 93)) (.time 33))) (.split 13 (.split 7 (.split 15 (.split 8 (.split 16 (.split 5 (.split 14 (.split 10 (.split 12 (.time 107) (.time 97)) (.time 93)) (.time 67)) (.time 41)) (.time 15)) (.split 4 (.time 27) (.split 12 (.time 29) (.split 16 (.time 97) (.split 10 (.time 103) (.time 45)))))) (.time 111)) (.split 14 (.split 10 (.split 17 (.time 35) (.split 8 (.split 5 (.split 12 (.time 107) (.split 16 (.time 97) (.time 59))) (.time 41)) (.time 57))) (.time 93)) (.time 33))) (.time 109))) (.split 5 (.split 6 (.split 7 (.split 15 (.split 14 (.split 12 (.time 87) (.split 10 (.split 16 (.time 97) (.time 59)) (.time 93))) (.time 17)) (.time 111)) (.split 14 (.split 10 (.split 11 (.split 15 (.split 12 (.time 87) (.split 16 (.time 97) (.time 59))) (.time 31)) (.split 17 (.time 21) (.split 8 (.split 16 (.split 12 (.split 15 (.time 87) (.split 4 (.split 9 (.split 13 (.next (.split 3 (.time 65) (.split 11 (.time 159) (.time 95)))) (.next (.split 11 (.time 159) (.time 95)))) (.time 25)) (.split 13 (.time 99) (.split 9 (.next (.split 11 (.time 159) (.time 95))) (.next (.split 11 (.time 53) (.time 95))))))) (.time 97)) (.time 105)) (.time 57)))) (.time 93)) (.time 33))) (.split 13 (.split 12 (.time 107) (.split 16 (.time 97) (.split 14 (.time 59) (.split 7 (.split 15 (.time 119) (.time 111)) (.time 33))))) (.time 109))) (.time 83))) (.time 61)) (.time 121)) (.split 1 (.split 3 (.split 2 (.split 6 (.split 7 (.split 15 (.split 14 (.split 10 (.split 11 (.time 11) (.split 4 (.split 9 (.split 8 (.time 13) (.split 13 (.time 27) (.time 55))) (.time 25)) (.time 103))) (.time 93)) (.time 17)) (.time 111)) (.split 14 (.split 10 (.split 11 (.time 11) (.split 16 (.split 17 (.time 7) (.split 12 (.split 8 (.split 9 (.time 13) (.split 4 (.time 25) (.split 5 (.split 15 (.time 103) (.split 13 (.time 9) (.next (.split 5 (.time 43) (.split 11 (.time 53) (.time 95)))))) (.time 41)))) (.time 29)) (.time 97))) (.split 12 (.split 8 (.split 9 (.time 13) (.split 4 (.time 25) (.split 5 (.time 105) (.time 41)))) (.time 29)) (.time 59)))) (.time 93)) (.time 33))) (.split 13 (.split 7 (.split 15 (.split 16 (.split 17 (.time 7) (.split 14 (.split 10 (.split 11 (.time 11) (.split 12 (.time 9) (.time 97))) (.time 93)) (.time 67))) (.split 8 (.time 15) (.split 4 (.time 27) (.split 12 (.time 29) (.split 10 (.time 103) (.time 45)))))) (.time 111)) (.split 14 (.split 10 (.split 11 (.time 11) (.split 12 (.time 9) (.split 16 (.time 97) (.time 59)))) (.time 93)) (.time 33))) (.time 109))) (.split 5 (.split 6 (.split 7 (.split 15 (.split 14 (.split 12 (.time 87) (.split 10 (.split 11 (.time 11) (.split 17 (.time 21) (.split 16 (.time 97) (.time 59)))) (.time 93))) (.time 17)) (.time 111)) (.split 14 (.split 10 (.split 11 (.time 11) (.split 17 (.time 21) (.split 8 (.split 9 (.time 13) (.split 4 (.time 25) (.split 15 (.time 103) (.split 13 (.time 99) (.split 12 (.split 16 (.next (.split 11 (.time 53) (.time 95))) (.time 105)) (.time 19)))))) (.time 57)))) (.time 93)) (.time 33))) (.split 13 (.split 12 (.time 107) (.split 16 (.time 97) (.split 14 (.time 59) (.split 7 (.split 15 (.split 8 (.time 15) (.split 4 (.time 27) (.split 9 (.split 10 (.time 103) (.split 17 (.split 11 (.diag 1) (.time 21)) (.time 113))) (.time 51)))) (.time 111)) (.time 33))))) (.time 109))) (.time 83))) (.time 61)) (.time 5)))
private theorem okS19_127 : check false true 127 (stdBase 18) (fun _ => 2) trS19_127 = true := by decide +kernel
theorem closeS19_127 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 18 127 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOdd (by decide : 0 < 127) (by exact ⟨63, rfl⟩) trS19_127 okS19_127 hg h with good | nxt
  · exact good
  · exact closeS19_254 hg nxt
-- Uniform odd-time grid. The supplied tree uses times t / D.
private def safe (n L D t x b : ℕ) : Bool :=
  decide (2*D*L + (n+1)*x*D ≤ (n+1)*L*distToIntNat (2*t*x+D*b) (2*D))

private theorem grow {A B C L q : ℕ} (hl : 0 < L) (hq : L ≤ q)
    (h : A*L + C ≤ B*L) : A*q + C ≤ B*q := by
  have hab : A ≤ B := Nat.le_of_mul_le_mul_right (by omega : A*L ≤ B*L) hl
  have h' := Nat.mul_le_mul_right (q-L) hab
  rw [Nat.mul_sub, Nat.mul_sub] at h'
  have ha := Nat.mul_le_mul_left A hq
  have hb := Nat.mul_le_mul_left B hq
  omega

private theorem round_pass {n L D q t x b : ℕ} (hl : 0 < L) (hd : 0 < D) (hq : L ≤ q)
    (h : safe n L D t x b = true) :
    passes n q (2*(t*q/D)+1) (x+q*b) = true := by
  let k := n+1
  let r := (2*t*x+D*b) % (2*D)
  let d := (2*t*x+D*b) / (2*D)
  let a := t*q/D
  let c := t*q%D
  let y := (2*a+1)*(x+q*b)
  let u := d+a*b
  have hc : c < D := Nat.mod_lt _ hd
  have hr : r < 2*D := Nat.mod_lt _ (by omega)
  have e1 : r+2*D*d = 2*t*x+D*b := Nat.mod_add_div _ _
  have e2 : c+D*a = t*q := Nat.mod_add_div _ _
  have he : D*y+2*x*c = D*(2*q)*u+q*r+D*x := by
    unfold y u
    linear_combination (2*x)*e2 - q*e1
  have hs : 2*D*L+k*x*D ≤ k*min r (2*D-r)*L := by
    unfold safe at h
    have H := of_decide_eq_true h
    simpa only [k, r, distToIntNat, mul_assoc, mul_comm, mul_left_comm] using H
  have g := grow hl hq hs
  have g₁ : 2*D*q+k*x*D ≤ k*r*q := g.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left _ _)))
  have g₂ : 2*D*q+k*x*D ≤ k*(2*D-r)*q :=
    g.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_right _ _)))
  have g₃ : 2*D*q+k*x*D+k*r*q ≤ k*(2*D)*q := by
    have hg := Nat.add_le_add_right g₂ (k*r*q)
    rw [← Nat.add_mul, ← Nat.mul_add, Nat.sub_add_cancel hr.le] at hg
    exact hg
  have cx : k*x*c ≤ k*x*D := Nat.mul_le_mul_left _ hc.le
  have h₁ : 2*q+k*(2*q)*u ≤ k*y := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linear_combination g₁ + 2*cx - k*he
  have h₂ : k*y+2*q ≤ k*(2*q)*u+k*(2*q) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linear_combination k*he + g₃ + 2*(Nat.zero_le (k*x*c))
  have hk : 0 < k := Nat.succ_pos _
  have hy : 2*q*u ≤ y := Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_assoc]; omega : k*(2*q*u) ≤ k*y) hk
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hy
  rw [hw, Nat.mul_add k (2*q*u) w, ← Nat.mul_assoc k (2*q) u] at h₁ h₂
  have hww : k*w < k*(2*q) := by omega
  have hw' : w < 2*q := Nat.lt_of_mul_lt_mul_left hww
  have hm : y % (2*q) = w := by
    rw [hw, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw']
  have hh : 2*q ≤ k*(2*q-w) := by
    rw [Nat.mul_sub]
    omega
  apply decide_eq_true
  change 2*q ≤ k * min (y % (2*q)) (2*q - y % (2*q))
  rw [hm]
  rcases le_total w (2*q-w) with h' | h'
  · rw [min_eq_left h']
    omega
  · rwa [min_eq_right h']

private def uniform (L D : ℕ) (base a : Fin n → ℕ) : Tree n → Bool
  | .thin _ => false
  | .next _ => false
  | .diag j => allFin n fun i => (a i < 2) && (a i == (j * base i) % 2)
  | .time t => allFin n fun i =>
      (a i == 1 || safe n L D t (base i) 0) && (a i == 0 || safe n L D t (base i) 1)
  | .split i l r => uniform L D base (put a i 0) l && uniform L D base (put a i 1) r

private def atGrid (D q : ℕ) : Tree n → Tree n
  | .thin _ => .time 0
  | .next _ => .time 0
  | .diag j => .diag j
  | .time t => .time (2*(t*q/D)+1)
  | .split i l r => .split i (atGrid D q l) (atGrid D q r)

private theorem uniform_sound {L D q : ℕ} (hl : 0 < L) (hd : 0 < D) (hq : L ≤ q)
    {base a : Fin n → ℕ} {tr : Tree n} (ok : uniform L D base a tr = true) :
    check false true q base a (atGrid D q tr) = true := by
  induction tr generalizing a with
  | thin _ => simp [uniform] at ok
  | next _ _ => simp [uniform] at ok
  | split i l r il ir =>
    rw [uniform, Bool.and_eq_true] at ok
    rw [atGrid, check, Bool.and_eq_true]
    exact ⟨il ok.1, ir ok.2⟩
  | diag j =>
    rw [uniform, allFin_eq_true] at ok
    simp only [atGrid, check, Bool.true_and, allFin_eq_true]
    intro i
    have h := ok i
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    have hm : base i + q * a i ≡ (1+q*j)*base i [MOD 2*q] := by
      rw [h.2, show (1+q*j)*base i = base i + q*(j*base i % 2) + (2*q)*(j*base i/2) by
        linear_combination q * (Nat.mod_add_div (j*base i) 2).symm]
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_left]
    exact hm
  | time t =>
    rw [uniform, allFin_eq_true] at ok
    rw [atGrid, check, allFin_eq_true]
    intro i
    have h := ok i
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    constructor
    · exact h.1.imp_right fun hh => by simpa using round_pass hl hd hq hh
    · exact h.2.imp_right fun hh => by simpa using round_pass hl hd hq hh

-- Generated universal trees

private def treeS21 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 2 (.split 10 (.split 12 (.split 16 (.split 14 (.split 4 (.split 5 (.split 11 (.split 7 (.split 15 (.split 9 (.split 19 (.split 8 (.split 17 (.split 18 (.diag 0) (.time 47449)) (.time 38938)) (.time 22597)) (.time 4872)) (.time 9634)) (.time 18782)) (.time 37908)) (.split 17 (.time 8255) (.split 8 (.time 38938) (.time 11164)))) (.split 8 (.time 16150) (.split 17 (.split 19 (.time 22597) (.split 9 (.time 4872) (.time 9783))) (.time 11164)))) (.split 15 (.time 40586) (.split 11 (.time 20586) (.split 7 (.time 18782) (.split 18 (.split 8 (.time 39263) (.split 17 (.split 5 (.time 8255) (.split 19 (.time 22597) (.split 9 (.time 4872) (.time 19455)))) (.time 11164))) (.time 36906)))))) (.time 26676)) (.time 11750)) (.time 22861)) (.time 18037)) (.split 10 (.time 31955) (.split 11 (.time 45586) (.split 12 (.time 27094) (.split 17 (.time 36164) (.split 16 (.time 38205) (.split 8 (.time 38938) (.time 11062)))))))) (.time 7094)) (.split 13 (.split 2 (.split 10 (.split 17 (.time 13800) (.split 12 (.split 16 (.split 8 (.time 38938) (.time 11164)) (.time 11750)) (.time 22861))) (.time 18037)) (.split 10 (.time 31955) (.split 11 (.time 45586) (.split 12 (.time 27094) (.split 16 (.time 38205) (.split 14 (.time 23270) (.time 46340))))))) (.time 14263))) (.time 24045)) (.time 47848)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 10 (.split 11 (.time 4322) (.split 2 (.split 12 (.split 16 (.split 14 (.time 3533) (.time 26676)) (.time 11750)) (.time 22861)) (.time 31955))) (.split 12 (.time 27094) (.split 2 (.time 18037) (.split 17 (.time 36164) (.split 16 (.time 38205) (.split 8 (.time 38938) (.time 11062))))))) (.time 7094)) (.split 13 (.split 10 (.split 11 (.time 4322) (.split 2 (.split 17 (.time 13800) (.split 12 (.split 16 (.split 8 (.time 38938) (.time 11164)) (.time 11750)) (.time 22861))) (.time 31955))) (.split 12 (.time 27094) (.split 2 (.time 18037) (.split 16 (.time 38205) (.split 14 (.time 23270) (.split 5 (.split 4 (.split 15 (.time 9237) (.split 7 (.time 31062) (.split 11 (.time 29362) (.split 17 (.time 8255) (.split 8 (.time 38938) (.time 11062)))))) (.split 11 (.split 7 (.split 15 (.split 9 (.split 19 (.split 8 (.time 27399) (.split 17 (.split 18 (.time 2491) (.diag 1)) (.time 11062))) (.time 45097)) (.time 40348)) (.time 31062)) (.time 12015)) (.split 17 (.time 8255) (.split 8 (.time 38938) (.time 11062))))) (.split 8 (.split 17 (.split 19 (.time 27399) (.split 9 (.time 45097) (.split 4 (.time 30427) (.time 19819)))) (.time 38938)) (.time 33840)))))))) (.time 14263))) (.time 24045)) (.time 1697)))
private theorem testS21 : uniform 457 100000 (stdBase 20) (fun _ => 2) treeS21 = true := by decide +kernel
private theorem stepS21 {Q : ℕ} (hQ : 457 ≤ Q) {v : Fin 20 → ℕ}
    (hg : speedGcd v = 1) (h : IsTightLift 20 Q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift 20 (2 * Q) (fun i => (v i : ℤ)) := by
  have ok := uniform_sound (by decide : 0 < 457) (by decide : 0 < 100000) hQ testS21
  rcases Nat.even_or_odd Q with he | ho
  · exact standard (by omega) (even_iff_two_dvd.mp he) _ ok h
  · exact standardOdd (by omega) ho _ ok hg h

theorem universalS21 {Q : ℕ} (hQ : 457 ≤ Q) {v : Fin 20 → ℕ}
    (hg : speedGcd v = 1) (h : IsTightLift 20 Q (fun i => (v i : ℤ))) : HasLR v := by
  rcases stepS21 hQ hg h with g | h
  · exact g
  rcases stepS21 (by omega) hg h with g | h
  · exact g
  rcases stepS21 (by omega) hg h with g | h
  · exact g
  rcases stepS21 (by omega) hg h with g | h
  · exact g
  exact hasLR_tightLift20_ge7141 (by omega) hg h

private def treeS20 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 10 (.split 2 (.split 4 (.split 5 (.split 12 (.split 14 (.split 9 (.split 16 (.split 17 (.split 11 (.split 18 (.diag 0) (.time 5077)) (.time 8235)) (.time 38923)) (.time 35077)) (.time 9765)) (.time 6640)) (.time 22855)) (.time 16130)) (.time 40577)) (.time 31952)) (.time 27385)) (.time 21863)) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 7077)) (.split 13 (.split 7 (.split 15 (.split 14 (.time 43292) (.time 46616)) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 14244))) (.time 24025)) (.time 47709)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 10 (.split 9 (.time 4661) (.split 11 (.time 4308) (.split 2 (.split 4 (.split 5 (.split 14 (.time 9765) (.time 6640)) (.time 16130)) (.time 40577)) (.time 31952)))) (.time 27385)) (.time 21863)) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 7077)) (.split 13 (.split 7 (.split 15 (.split 14 (.time 43292) (.split 8 (.time 28133) (.split 10 (.time 22577) (.split 12 (.time 27077) (.split 2 (.time 18018) (.split 16 (.time 32350) (.split 5 (.split 4 (.time 9244) (.split 9 (.split 18 (.time 44800) (.split 17 (.split 11 (.diag 1) (.time 8235)) (.time 11077))) (.time 19800))) (.time 32724)))))))) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 14244))) (.time 24025)) (.time 1744)))
private theorem testS20 : uniform 651 100000 (stdBase 19) (fun _ => 2) treeS20 = true := by decide +kernel
private theorem stepS20 {Q : ℕ} (hQ : 651 ≤ Q) {v : Fin 19 → ℕ}
    (hg : speedGcd v = 1) (h : IsTightLift 19 Q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift 19 (2 * Q) (fun i => (v i : ℤ)) := by
  have ok := uniform_sound (by decide : 0 < 651) (by decide : 0 < 100000) hQ testS20
  rcases Nat.even_or_odd Q with he | ho
  · exact standard (by omega) (even_iff_two_dvd.mp he) _ ok h
  · exact standardOdd (by omega) ho _ ok hg h

theorem universalS20 {Q : ℕ} (hQ : 651 ≤ Q) {v : Fin 19 → ℕ}
    (hg : speedGcd v = 1) (h : IsTightLift 19 Q (fun i => (v i : ℤ))) : HasLR v := by
  rcases stepS20 hQ hg h with g | h
  · exact g
  rcases stepS20 (by omega) hg h with g | h
  · exact g
  exact hasLR_tightLift19_ge1901 (by omega) hg h

private def treeU20 : Tree 19 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 4 (.split 10 (.split 12 (.split 14 (.split 9 (.split 16 (.split 2 (.split 5 (.split 11 (.split 17 (.split 18 (.diag 0) (.time 38923)) (.time 5077)) (.time 8550)) (.time 16130)) (.time 32350)) (.time 5772)) (.time 9938)) (.time 6640)) (.time 30772)) (.time 27385)) (.time 39105)) (.time 21863)) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 7161)) (.split 13 (.split 7 (.split 15 (.split 14 (.time 43292) (.time 46616)) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 14168))) (.time 24025)) (.time 47709)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 4 (.split 10 (.split 9 (.time 4661) (.split 11 (.time 4383) (.split 14 (.time 9938) (.time 6640)))) (.time 27385)) (.time 39105)) (.time 21863)) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 7161)) (.split 13 (.split 7 (.split 15 (.split 14 (.time 43292) (.split 8 (.time 27994) (.split 10 (.time 22438) (.split 12 (.time 11327) (.split 4 (.time 10867) (.split 16 (.time 44140) (.split 9 (.split 17 (.time 44661) (.split 2 (.time 17577) (.split 5 (.split 11 (.split 18 (.diag 1) (.time 11077)) (.time 41441)) (.time 32724)))) (.time 19693)))))))) (.time 6254)) (.split 16 (.time 37994) (.time 12000))) (.time 14168))) (.time 24025)) (.time 1744)))
private theorem testU20 : uniform 651 100000 u19Base (fun _ => 2) treeU20 = true := by decide +kernel
private theorem stepU20 {Q : ℕ} (hQ : 651 ≤ Q) {v : Fin 19 → ℕ}
    (hg : speedGcd v = 1) (h : IsTightLiftBase 19 Q u19Base (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLiftBase 19 (2 * Q) u19Base (fun i => (v i : ℤ)) := by
  have ok := uniform_sound (by decide : 0 < 651) (by decide : 0 < 100000) hQ testU20
  rcases Nat.even_or_odd Q with he | ho
  · exact upgrade (by omega) (even_iff_two_dvd.mp he) _ ok h
  · exact upgradeOdd (by omega) ho _ ok hg h

theorem universalU20 {Q : ℕ} (hQ : 651 ≤ Q) {v : Fin 19 → ℕ}
    (hg : speedGcd v = 1) (h : IsTightLiftBase 19 Q u19Base (fun i => (v i : ℤ))) : HasLR v := by
  rcases stepU20 hQ hg h with g | h
  · exact g
  rcases stepU20 (by omega) hg h with g | h
  · exact g
  exact hasLR_u19Lift_ge2081 (by omega) hg h

private def trS19_278 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 16 (.split 10 (.split 12 (.split 2 (.split 5 (.split 4 (.split 9 (.split 8 (.split 11 (.split 17 (.diag 0) (.next (.split 8 (.time 309) (.time 247)))) (.split 17 (.time 47) (.next (.split 5 (.time 91) (.split 8 (.time 309) (.time 247)))))) (.time 59)) (.time 55)) (.time 227)) (.time 89)) (.time 191)) (.time 127)) (.time 203)) (.time 131)) (.time 37)) (.time 119)) (.split 13 (.split 14 (.time 241) (.time 259)) (.time 79))) (.time 35)) (.split 16 (.time 211) (.time 67))) (.time 133)) (.time 265)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.time 19) (.time 37)) (.time 119)) (.split 13 (.split 14 (.time 241) (.split 10 (.time 75) (.split 16 (.time 147) (.split 12 (.time 151) (.split 2 (.time 87) (.split 5 (.split 4 (.time 51) (.split 9 (.split 8 (.time 29) (.split 11 (.split 17 (.diag 1) (.next (.split 8 (.time 525) (.time 31)))) (.split 17 (.time 47) (.next (.split 8 (.time 525) (.time 31)))))) (.time 111))) (.time 189))))))) (.time 79))) (.time 35)) (.split 16 (.time 211) (.time 67))) (.time 133)) (.time 11)))
private theorem okS19_278 : check false true 278 (stdBase 18) (fun _ => 2) trS19_278 = true := by decide +kernel
theorem closeS19_278 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 18 278 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 278) (by decide) trS19_278 okS19_278 h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 556) hg nxt

private def trS19_314 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 8 (.split 16 (.split 2 (.split 12 (.split 5 (.split 10 (.split 14 (.split 4 (.split 9 (.split 11 (.split 17 (.diag 0) (.next (.split 8 (.time 349) (.time 279)))) (.split 17 (.time 51) (.next (.split 5 (.time 103) (.split 8 (.time 349) (.time 279)))))) (.time 61)) (.time 247)) (.time 83)) (.time 113)) (.time 101)) (.time 99)) (.time 203)) (.time 37)) (.time 137)) (.time 45)) (.split 13 (.split 8 (.time 177) (.split 4 (.time 67) (.split 10 (.time 255) (.split 2 (.time 113) (.split 16 (.time 203) (.split 5 (.split 12 (.time 215) (.split 14 (.time 231) (.time 291))) (.time 213))))))) (.time 179))) (.time 39)) (.split 11 (.time 81) (.split 6 (.split 13 (.split 5 (.split 12 (.split 17 (.time 51) (.split 8 (.split 16 (.split 2 (.split 10 (.split 14 (.split 4 (.split 9 (.split 15 (.next (.split 5 (.time 103) (.split 3 (.time 163) (.split 2 (.time 217) (.time 411))))) (.next (.split 11 (.time 79) (.time 235)))) (.time 61)) (.time 247)) (.time 83)) (.time 113)) (.time 203)) (.time 35)) (.time 71))) (.time 49)) (.split 4 (.split 8 (.split 2 (.time 101) (.split 10 (.time 201) (.split 15 (.time 59) (.split 16 (.time 203) (.split 17 (.time 227) (.time 35)))))) (.time 67)) (.split 8 (.time 247) (.split 15 (.time 137) (.split 2 (.split 16 (.split 10 (.split 14 (.split 17 (.split 9 (.time 281) (.split 12 (.time 123) (.time 143))) (.time 279)) (.time 83)) (.time 113)) (.time 109)) (.time 213)))))) (.time 45)) (.split 13 (.split 5 (.split 17 (.time 51) (.split 12 (.time 265) (.split 16 (.time 239) (.split 8 (.time 35) (.split 4 (.time 67) (.split 2 (.time 111) (.split 10 (.time 201) (.split 14 (.time 231) (.time 291))))))))) (.split 4 (.split 8 (.split 2 (.time 101) (.split 15 (.time 177) (.split 10 (.time 201) (.split 16 (.time 203) (.split 17 (.time 297) (.time 35)))))) (.time 67)) (.split 8 (.time 247) (.split 2 (.split 16 (.split 9 (.time 93) (.split 10 (.split 14 (.split 17 (.time 87) (.time 279)) (.time 83)) (.time 113))) (.time 109)) (.time 213))))) (.time 179))))) (.time 151)) (.time 299)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 8 (.split 9 (.time 33) (.split 16 (.split 17 (.time 17) (.split 2 (.split 12 (.split 11 (.time 25) (.split 5 (.split 10 (.split 14 (.time 21) (.time 83)) (.time 113)) (.time 101))) (.time 99)) (.time 203))) (.time 37))) (.time 137)) (.time 45)) (.split 13 (.split 8 (.time 177) (.split 4 (.time 67) (.split 10 (.time 255) (.split 2 (.time 113) (.split 16 (.time 203) (.split 5 (.split 12 (.time 215) (.split 14 (.time 231) (.split 9 (.split 11 (.split 17 (.diag 1) (.next (.split 8 (.time 593) (.time 35)))) (.split 17 (.time 51) (.next (.split 8 (.time 593) (.time 35))))) (.time 125)))) (.time 213))))))) (.time 179))) (.time 39)) (.split 11 (.time 81) (.split 6 (.split 13 (.split 16 (.split 17 (.time 17) (.split 2 (.split 10 (.split 9 (.time 29) (.split 14 (.split 4 (.time 61) (.split 8 (.time 247) (.time 279))) (.time 83))) (.time 113)) (.time 203))) (.split 2 (.time 111) (.split 10 (.time 201) (.split 9 (.time 221) (.split 17 (.time 227) (.split 8 (.time 35) (.split 4 (.time 67) (.split 14 (.time 231) (.time 125))))))))) (.time 45)) (.split 13 (.split 16 (.split 17 (.time 17) (.split 9 (.time 93) (.split 2 (.split 10 (.split 14 (.split 4 (.time 61) (.split 8 (.time 247) (.time 279))) (.time 83)) (.time 113)) (.time 203)))) (.split 2 (.time 111) (.split 10 (.time 201) (.split 14 (.time 231) (.split 12 (.time 75) (.split 8 (.split 9 (.time 33) (.split 17 (.split 5 (.time 51) (.split 4 (.time 191) (.time 125))) (.time 35))) (.split 4 (.time 67) (.split 9 (.split 5 (.split 17 (.time 51) (.split 15 (.next (.split 3 (.time 151) (.split 5 (.split 1 (.split 2 (.time 97) (.time 531)) (.time 13)) (.time 209)))) (.next (.split 11 (.time 79) (.time 235))))) (.time 213)) (.time 125))))))))) (.time 179))))) (.time 151)) (.time 13)))
private theorem okS19_314 : check false true 314 (stdBase 18) (fun _ => 2) trS19_314 = true := by decide +kernel
theorem closeS19_314 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 18 314 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 314) (by decide) trS19_314 okS19_314 h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 628) hg nxt

private def trR19_139 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 2 (.split 10 (.split 14 (.split 8 (.split 5 (.split 4 (.split 9 (.split 17 (.split 11 (.split 12 (.split 16 (.split 6 (.split 13 (.diag 0) (.time 99)) (.time 41)) (.time 131)) (.time 85)) (.time 23)) (.time 15)) (.time 27)) (.time 113)) (.time 45)) (.time 63)) (.time 37)) (.time 51)) (.split 5 (.split 6 (.split 13 (.split 12 (.split 10 (.time 89) (.split 9 (.time 97) (.split 4 (.time 29) (.split 14 (.split 8 (.time 109) (.split 17 (.time 101) (.time 31))) (.time 55))))) (.time 21)) (.time 99)) (.split 13 (.split 10 (.time 89) (.split 11 (.time 127) (.split 17 (.time 23) (.split 8 (.time 77) (.split 12 (.time 31) (.split 9 (.time 125) (.split 4 (.time 29) (.split 14 (.split 16 (.time 123) (.time 65)) (.time 55))))))))) (.time 119))) (.time 91))) (.time 87)) (.time 103)) (.time 67)) (.time 133)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 2 (.split 10 (.split 9 (.time 13) (.split 14 (.split 4 (.time 27) (.time 113)) (.time 37))) (.time 51)) (.split 5 (.split 6 (.split 13 (.split 12 (.split 11 (.time 11) (.time 117)) (.time 21)) (.time 99)) (.split 13 (.split 10 (.time 89) (.split 11 (.split 12 (.time 11) (.split 4 (.split 9 (.split 16 (.time 41) (.time 81)) (.time 29)) (.split 8 (.time 109) (.split 9 (.split 16 (.time 41) (.split 14 (.time 65) (.split 17 (.diag 1) (.thin 17)))) (.split 14 (.split 16 (.time 57) (.time 65)) (.time 55)))))) (.split 17 (.time 23) (.split 8 (.time 77) (.split 12 (.time 31) (.split 16 (.time 123) (.split 14 (.time 65) (.split 4 (.split 9 (.next (.split 12 (.time 31) (.split 5 (.split 2 (.split 8 (.time 77) (.time 49)) (.time 43)) (.time 93)))) (.time 29)) (.split 9 (.next (.split 5 (.split 2 (.split 8 (.split 12 (.split 4 (.split 1 (.split 6 (.split 13 (.time 21) (.split 15 (.time 17) (.split 16 (.time 41) (.split 9 (.time 25) (.split 7 (.time 107) (.split 3 (.time 67) (.split 0 (.split 10 (.time 113) (.split 11 (.time 149) (.time 125))) (.time 111)))))))) (.split 3 (.split 7 (.split 16 (.split 13 (.split 15 (.time 19) (.split 11 (.time 35) (.time 243))) (.time 41)) (.time 107)) (.time 67)) (.split 13 (.split 15 (.time 19) (.split 10 (.time 61) (.split 17 (.time 179) (.time 99)))) (.split 16 (.time 41) (.split 9 (.time 25) (.split 7 (.time 107) (.split 0 (.split 10 (.time 113) (.split 11 (.time 149) (.time 125))) (.time 111)))))))) (.split 3 (.split 7 (.split 16 (.split 13 (.split 6 (.time 21) (.split 15 (.time 19) (.split 11 (.time 35) (.time 243)))) (.time 41)) (.time 107)) (.time 67)) (.time 5))) (.time 31)) (.time 77)) (.time 49)) (.time 43)) (.time 93))) (.time 55)))))))))) (.time 119))) (.time 91))) (.time 87)) (.time 103)) (.time 67)) (.time 5)))
private theorem okR19_139 : check true true 139 (stdBase 18) (fun _ => 2) trR19_139 = true := by decide +kernel
theorem closeR19_139 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (guard : ∀ i, ¬ 2 ∣ gcdExcept v i) (h : IsTightLift 18 139 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOddGuard (by decide : 0 < 139) (by exact ⟨69, rfl⟩) trR19_139 okR19_139 hg (fun _ => guard) h with good | nxt
  · exact good
  · exact closeS19_278 hg nxt

private def trR19_157 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 10 (.split 8 (.split 9 (.split 17 (.split 12 (.split 16 (.split 4 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 131)) (.split 11 (.next (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 12 (.split 8 (.split 2 (.time 101) (.time 215)) (.time 137)) (.time 49)) (.time 45)) (.split 12 (.time 265) (.split 13 (.split 2 (.time 99) (.split 16 (.time 205) (.split 8 (.time 37) (.time 213)))) (.time 269)))) (.time 39)) (.split 6 (.split 13 (.split 12 (.split 11 (.split 5 (.time 233) (.time 81)) (.split 17 (.time 51) (.split 8 (.split 2 (.time 101) (.split 16 (.time 205) (.time 35))) (.time 71)))) (.time 49)) (.time 45)) (.split 12 (.time 265) (.split 13 (.split 11 (.split 5 (.time 233) (.time 81)) (.split 17 (.time 51) (.split 8 (.time 243) (.split 2 (.split 16 (.time 279) (.time 109)) (.time 213))))) (.time 269))))) (.time 151)) (.time 299)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 12 (.split 8 (.split 2 (.time 101) (.time 215)) (.time 137)) (.time 49)) (.time 45)) (.split 12 (.time 265) (.split 13 (.split 2 (.time 99) (.split 16 (.time 205) (.split 8 (.time 37) (.time 213)))) (.time 269)))) (.time 39)) (.split 6 (.split 13 (.split 12 (.split 11 (.split 5 (.time 25) (.time 81)) (.split 17 (.time 51) (.split 8 (.split 2 (.time 101) (.split 16 (.time 205) (.time 35))) (.time 71)))) (.time 49)) (.time 45)) (.split 12 (.time 265) (.split 13 (.split 11 (.split 5 (.time 233) (.time 81)) (.split 17 (.time 51) (.split 8 (.time 243) (.split 2 (.split 16 (.time 279) (.time 109)) (.time 213))))) (.time 269))))) (.time 151)) (.time 13)))) (.time 51))) (.time 109)) (.time 61)) (.time 37)) (.split 2 (.time 49) (.split 4 (.time 97) (.split 5 (.split 11 (.time 145) (.time 25)) (.time 107))))) (.time 17)) (.split 4 (.time 31) (.time 127))) (.time 71)) (.time 115)) (.time 21)) (.time 59)) (.split 14 (.split 10 (.split 8 (.split 11 (.time 119) (.split 9 (.split 17 (.split 5 (.time 131) (.split 2 (.time 51) (.split 15 (.time 107) (.split 12 (.time 109) (.split 16 (.time 101) (.time 73)))))) (.time 17)) (.split 4 (.time 31) (.split 17 (.split 12 (.time 61) (.split 5 (.time 25) (.split 2 (.time 51) (.split 15 (.time 107) (.split 16 (.time 101) (.time 73)))))) (.time 123))))) (.time 71)) (.time 115)) (.time 41))) (.time 67)) (.split 13 (.split 7 (.split 15 (.split 4 (.split 10 (.split 9 (.split 8 (.split 17 (.time 43) (.time 17)) (.time 71)) (.time 33)) (.time 29)) (.split 12 (.split 16 (.split 17 (.time 61) (.split 8 (.time 123) (.time 35))) (.time 37)) (.split 2 (.time 49) (.split 5 (.split 11 (.time 145) (.time 25)) (.time 107))))) (.time 59)) (.split 14 (.split 10 (.split 8 (.split 11 (.time 119) (.split 17 (.time 43) (.split 9 (.time 17) (.split 4 (.time 31) (.time 123))))) (.time 71)) (.time 115)) (.time 41))) (.time 45))) (.time 75)) (.time 151)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 10 (.split 9 (.time 15) (.split 4 (.time 31) (.time 127))) (.time 115)) (.time 21)) (.time 59)) (.split 14 (.split 10 (.split 9 (.time 15) (.split 4 (.time 31) (.split 8 (.split 11 (.time 119) (.split 12 (.time 11) (.split 5 (.time 25) (.split 2 (.time 51) (.split 15 (.time 107) (.split 16 (.time 101) (.time 73))))))) (.time 71)))) (.time 115)) (.time 41))) (.time 67)) (.split 13 (.split 7 (.split 15 (.split 9 (.split 10 (.time 15) (.split 4 (.time 29) (.split 12 (.time 85) (.split 2 (.time 49) (.split 5 (.split 11 (.split 14 (.time 115) (.split 16 (.time 83) (.split 8 (.split 17 (.thin 8) (.time 17)) (.split 17 (.diag 1) (.thin 17))))) (.time 25)) (.time 107)))))) (.split 4 (.time 33) (.split 14 (.split 10 (.time 127) (.time 115)) (.time 63)))) (.time 59)) (.split 14 (.split 10 (.split 9 (.time 15) (.split 4 (.time 31) (.split 8 (.split 11 (.time 119) (.split 12 (.time 11) (.split 5 (.time 25) (.split 17 (.time 43) (.time 123))))) (.time 71)))) (.time 115)) (.time 41))) (.time 45))) (.time 75)) (.time 7)))
private theorem okR19_157 : check true true 157 (stdBase 18) (fun _ => 2) trR19_157 = true := by decide +kernel
theorem closeR19_157 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (guard : ∀ i, ¬ 2 ∣ gcdExcept v i) (h : IsTightLift 18 157 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOddGuard (by decide : 0 < 157) (by exact ⟨78, rfl⟩) trR19_157 okR19_157 hg (fun _ => guard) h with good | nxt
  · exact good
  · exact closeS19_314 hg nxt

private def trR19_173 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 10 (.split 12 (.split 2 (.split 5 (.split 16 (.split 4 (.split 9 (.split 8 (.split 17 (.split 11 (.diag 0) (.time 29)) (.time 19)) (.time 37)) (.time 35)) (.time 141)) (.time 61)) (.time 55)) (.time 119)) (.time 79)) (.time 127)) (.time 23)) (.time 65)) (.split 14 (.split 10 (.split 12 (.split 11 (.time 131) (.split 16 (.split 2 (.split 5 (.split 17 (.time 29) (.split 8 (.split 9 (.time 19) (.split 4 (.time 35) (.time 137))) (.time 77))) (.split 15 (.time 55) (.split 8 (.time 59) (.split 4 (.time 37) (.split 17 (.split 9 (.time 155) (.time 137)) (.time 77)))))) (.time 111)) (.time 41))) (.time 79)) (.time 127)) (.time 45))) (.time 25)) (.split 13 (.split 7 (.split 15 (.split 4 (.split 8 (.split 10 (.split 12 (.split 2 (.split 5 (.split 16 (.split 9 (.time 51) (.split 14 (.time 35) (.time 47))) (.time 61)) (.time 55)) (.time 119)) (.time 79)) (.time 95)) (.time 37)) (.split 9 (.split 16 (.time 51) (.split 2 (.time 61) (.split 12 (.time 119) (.split 10 (.time 79) (.time 157))))) (.time 137))) (.time 65)) (.split 14 (.split 10 (.split 12 (.split 11 (.time 131) (.split 16 (.split 9 (.time 51) (.split 4 (.time 35) (.time 137))) (.time 41))) (.time 79)) (.time 127)) (.time 45))) (.time 99))) (.time 83)) (.time 165)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 10 (.split 11 (.time 15) (.split 9 (.time 17) (.split 4 (.time 35) (.time 137)))) (.time 127)) (.time 23)) (.time 65)) (.split 14 (.split 10 (.split 11 (.time 15) (.split 9 (.time 17) (.split 4 (.time 35) (.time 137)))) (.time 127)) (.time 45))) (.time 25)) (.split 13 (.split 7 (.split 15 (.split 10 (.split 11 (.time 15) (.split 9 (.time 17) (.split 12 (.split 2 (.split 5 (.split 17 (.time 29) (.split 16 (.split 8 (.time 97) (.time 77)) (.time 61))) (.time 55)) (.time 119)) (.time 79)))) (.split 8 (.time 95) (.split 4 (.time 37) (.split 14 (.time 127) (.split 9 (.split 16 (.time 51) (.split 2 (.time 61) (.split 5 (.split 12 (.time 119) (.split 11 (.split 17 (.diag 1) (.thin 17)) (.split 17 (.time 29) (.next (.split 5 (.split 1 (.split 0 (.split 11 (.time 189) (.time 157)) (.time 155)) (.split 3 (.split 7 (.split 8 (.split 9 (.split 2 (.split 16 (.time 53) (.split 6 (.split 13 (.time 25) (.split 15 (.time 21) (.split 11 (.time 43) (.time 303)))) (.split 10 (.time 77) (.split 13 (.split 17 (.time 27) (.time 123)) (.split 4 (.split 14 (.split 11 (.time 219) (.time 127)) (.time 33)) (.time 97)))))) (.time 55)) (.time 135)) (.split 10 (.split 6 (.split 13 (.time 25) (.split 2 (.time 61) (.split 16 (.time 133) (.time 51)))) (.time 77)) (.time 19))) (.time 89)) (.time 7))) (.time 115)))))) (.time 117)))) (.time 69)))))) (.time 65)) (.split 14 (.split 10 (.split 11 (.time 15) (.split 9 (.time 17) (.split 4 (.time 35) (.time 137)))) (.time 127)) (.time 45))) (.time 99))) (.time 83)) (.time 7)))
private theorem okR19_173 : check true true 173 (stdBase 18) (fun _ => 2) trR19_173 = true := by decide +kernel
theorem closeR19_173 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (guard : ∀ i, ¬ 2 ∣ gcdExcept v i) (h : IsTightLift 18 173 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOddGuard (by decide : 0 < 173) (by exact ⟨86, rfl⟩) trR19_173 okR19_173 hg (fun _ => guard) h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 346) hg nxt

private def trR19_179 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 14 (.split 10 (.split 8 (.split 16 (.split 12 (.split 2 (.split 5 (.split 4 (.split 9 (.split 17 (.split 11 (.diag 0) (.time 29)) (.time 19)) (.time 35)) (.time 141)) (.time 57)) (.time 123)) (.time 137)) (.time 21)) (.time 81)) (.time 131)) (.time 167)) (.time 67)) (.split 16 (.split 14 (.split 10 (.split 8 (.split 11 (.time 133) (.split 12 (.split 4 (.split 9 (.split 17 (.split 5 (.time 29) (.split 2 (.time 61) (.time 117))) (.time 19)) (.time 35)) (.time 141)) (.time 137))) (.time 81)) (.time 131)) (.time 47)) (.time 43))) (.time 77)) (.split 13 (.split 7 (.split 15 (.split 14 (.time 155) (.time 167)) (.time 67)) (.split 16 (.split 14 (.split 9 (.time 53) (.split 4 (.time 35) (.time 73))) (.time 47)) (.time 43))) (.time 51))) (.time 93)) (.time 171)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 2 (.split 5 (.split 12 (.split 8 (.split 16 (.split 10 (.split 9 (.time 17) (.split 4 (.split 14 (.time 35) (.time 95)) (.time 73))) (.time 97)) (.time 21)) (.time 41)) (.time 27)) (.time 57)) (.split 5 (.split 12 (.time 123) (.time 27)) (.time 117))) (.time 67)) (.split 16 (.split 14 (.split 10 (.split 9 (.time 17) (.split 4 (.time 35) (.time 73))) (.time 131)) (.time 47)) (.time 43))) (.time 77)) (.split 13 (.split 7 (.split 15 (.split 14 (.time 155) (.split 2 (.split 5 (.split 16 (.split 9 (.time 53) (.split 4 (.split 10 (.split 8 (.split 12 (.time 151) (.time 137)) (.time 81)) (.time 33)) (.time 71))) (.time 63)) (.time 57)) (.split 5 (.split 12 (.time 123) (.split 16 (.time 137) (.split 8 (.time 21) (.split 10 (.time 81) (.split 4 (.time 33) (.split 9 (.split 11 (.split 17 (.diag 1) (.thin 17)) (.split 17 (.time 29) (.next (.split 5 (.split 2 (.split 8 (.split 16 (.split 0 (.split 13 (.split 6 (.time 25) (.time 27)) (.time 53)) (.time 159)) (.time 139)) (.time 57)) (.time 55)) (.time 119))))) (.time 71))))))) (.time 117)))) (.time 67)) (.split 16 (.split 14 (.split 9 (.time 53) (.split 4 (.time 35) (.time 73))) (.time 47)) (.time 43))) (.time 51))) (.time 93)) (.time 7)))
private theorem okR19_179 : check true true 179 (stdBase 18) (fun _ => 2) trR19_179 = true := by decide +kernel
theorem closeR19_179 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (guard : ∀ i, ¬ 2 ∣ gcdExcept v i) (h : IsTightLift 18 179 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOddGuard (by decide : 0 < 179) (by exact ⟨89, rfl⟩) trR19_179 okR19_179 hg (fun _ => guard) h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 358) hg nxt

private def trR19_229 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 6 (.split 13 (.split 7 (.split 15 (.split 8 (.split 16 (.split 14 (.split 12 (.split 2 (.split 5 (.split 10 (.split 4 (.split 9 (.split 17 (.split 11 (.diag 0) (.time 191)) (.time 25)) (.time 45)) (.time 187)) (.time 83)) (.time 73)) (.time 157)) (.time 175)) (.time 121)) (.time 27)) (.split 4 (.time 49) (.split 9 (.time 205) (.time 181)))) (.time 143)) (.split 16 (.split 11 (.time 59) (.split 14 (.time 169) (.time 121))) (.time 55))) (.time 33)) (.split 13 (.split 7 (.split 15 (.split 8 (.time 129) (.split 4 (.time 49) (.split 9 (.time 205) (.time 181)))) (.time 143)) (.split 16 (.split 11 (.time 59) (.split 14 (.time 169) (.time 121))) (.time 55))) (.time 65))) (.time 119)) (.time 219)) (.split 1 (.split 3 (.split 6 (.split 13 (.split 12 (.time 17) (.split 5 (.time 35) (.split 10 (.time 105) (.split 16 (.time 175) (.split 7 (.split 15 (.split 8 (.time 27) (.split 4 (.time 43) (.split 2 (.time 73) (.time 155)))) (.time 143)) (.time 55)))))) (.time 33)) (.split 13 (.split 12 (.time 17) (.split 10 (.time 105) (.split 16 (.time 175) (.split 7 (.split 15 (.split 8 (.time 27) (.split 4 (.time 43) (.split 2 (.time 81) (.split 5 (.split 9 (.split 14 (.time 15) (.split 11 (.split 17 (.diag 1) (.thin 17)) (.split 17 (.time 191) (.next (.split 5 (.split 1 (.split 0 (.time 205) (.split 11 (.time 207) (.time 247))) (.split 3 (.split 7 (.split 8 (.split 10 (.time 25) (.split 9 (.split 2 (.split 16 (.time 69) (.split 4 (.time 41) (.split 12 (.time 51) (.time 125)))) (.time 71)) (.time 179))) (.split 12 (.time 127) (.split 4 (.time 53) (.split 2 (.time 73) (.split 15 (.time 83) (.split 11 (.time 401) (.time 57))))))) (.time 111)) (.time 9))) (.time 153)))))) (.time 181)) (.time 155))))) (.time 143)) (.time 55))))) (.time 65))) (.time 119)) (.time 9)))
private theorem okR19_229 : check true true 229 (stdBase 18) (fun _ => 2) trR19_229 = true := by decide +kernel
theorem closeR19_229 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (guard : ∀ i, ¬ 2 ∣ gcdExcept v i) (h : IsTightLift 18 229 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOddGuard (by decide : 0 < 229) (by exact ⟨114, rfl⟩) trR19_229 okR19_229 hg (fun _ => guard) h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 458) hg nxt

private def trR19_233 : Tree 18 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 10 (.split 8 (.split 12 (.split 16 (.split 4 (.split 9 (.split 17 (.split 2 (.split 5 (.split 11 (.diag 0) (.time 39)) (.time 75)) (.time 149)) (.time 25)) (.time 47)) (.time 89)) (.time 55)) (.time 107)) (.time 105)) (.time 171)) (.time 31)) (.time 33)) (.split 13 (.split 8 (.time 131) (.split 10 (.time 105) (.split 4 (.time 43) (.split 2 (.time 85) (.split 12 (.time 89) (.split 16 (.time 151) (.split 5 (.split 11 (.time 213) (.time 37)) (.time 153)))))))) (.time 67))) (.time 29)) (.split 14 (.split 10 (.split 8 (.split 12 (.split 16 (.time 177) (.time 55)) (.time 107)) (.time 105)) (.time 171)) (.time 61))) (.time 121)) (.time 223)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 6 (.split 13 (.split 14 (.split 10 (.split 9 (.time 23) (.split 4 (.time 47) (.time 189))) (.time 171)) (.time 31)) (.time 33)) (.split 13 (.split 8 (.time 131) (.split 10 (.time 105) (.split 4 (.time 43) (.split 2 (.time 85) (.split 12 (.time 89) (.split 16 (.time 151) (.split 5 (.split 11 (.split 14 (.time 171) (.split 9 (.split 17 (.diag 1) (.thin 17)) (.time 93))) (.time 37)) (.time 153)))))))) (.time 67))) (.time 29)) (.split 14 (.split 10 (.split 9 (.time 23) (.split 4 (.time 47) (.split 16 (.time 95) (.split 12 (.time 55) (.time 107))))) (.time 171)) (.time 61))) (.time 121)) (.time 9)))
private theorem okR19_233 : check true true 233 (stdBase 18) (fun _ => 2) trR19_233 = true := by decide +kernel
theorem closeR19_233 {v : Fin 18 → ℕ} (hg : speedGcd v = 1)
    (guard : ∀ i, ¬ 2 ∣ gcdExcept v i) (h : IsTightLift 18 233 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standardOddGuard (by decide : 0 < 233) (by exact ⟨116, rfl⟩) trR19_233 okR19_233 hg (fun _ => guard) h with good | nxt
  · exact good
  · exact CompositeTightQ0.hasLR_tightLift18_ge325 (by decide : 325 ≤ 466) hg nxt

/-- Use in the prime gate after the preceding dimension has been established. -/
theorem gate19 {Q : ℕ} (hQ : Q = 139 ∨ Q = 157 ∨ Q = 173 ∨ Q = 179 ∨ Q = 229 ∨ Q = 233)
    (H : LonelyRunnerPosInt 17 ((1 : ℝ) / 18)) {v : Fin 18 → ℕ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hprim : speedGcd v = 1)
    (ht : IsTightLift 18 Q (fun i => (v i : ℤ))) : HasLR v := by
  by_cases guard : ∀ i, ¬ 2 ∣ gcdExcept v i
  · rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closeR19_139 hprim guard ht
    · exact closeR19_157 hprim guard ht
    · exact closeR19_173 hprim guard ht
    · exact closeR19_179 hprim guard ht
    · exact closeR19_229 hprim guard ht
    · exact closeR19_233 hprim guard ht
  · push Not at guard
    obtain ⟨i,hi⟩ := guard
    exact hasLR_of_gcdExcept_moving (by decide : 3 ≤ 18) (by simpa using H) hinj hpos hprim
      (Nat.le_of_dvd (gcdExcept_pos hpos (by decide)) hi)

end LonelyRunner.DyadicDoublingTwoStep
