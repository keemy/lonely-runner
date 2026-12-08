module

public import LonelyRunner.Sieve.CompositeTightOrbit

@[expose] public section

/-!
# Sharp Exact-Minimal-`Q₀` Pure-Kernel `k = 18` (`K = 17, N = 18`) Tight-Orbit Closure

Sharpens `k = 18` (`K = 17, N = 18 = 2 · 3²`) from `Q₀ = 5000` (`CompositeTightOrbit.lean`) down
to the **exact minimal threshold `Q₀ = 1621`** (`3.08×` reduction; both `d = 2` and `d = 3` are
satisfiable at `Q₀ = 1620`), while preserving `hypTightH_17_ge5000` and `hasLR_tightLift17_ge5000`
intact.

## Prime-Power Interval-Model Collapse

Using `intervalModelBad_diag_shift`, we prove `diagLift_pow_of_intervalModel_prime`: for any
prime power `p ^ e ∣ K + 1`, if `IntervalModelBad K Q₀ p ⊆ DiagLift K p` then
`IntervalModelBad K Q₀ (p ^ e) ⊆ DiagLift K (p ^ e)` by induction on `e`.
This eliminates the entire `3 → 9` step-tree tower (`7,458` nodes at `Q₀ = 1621` / `3,184` at
`Q₀ = 2500`): a single **`321`-node `×3`-normalized `TightMaskTree`** for `d = 3` closes both
`d = 3` and `d = 9` at exact minimal `Q₀ = 1621` (zero `sorry`, zero `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.CompositeTight

/-! ### §1  Prime-Power Interval-Model Collapse -/

/-- `IntervalModelBad` is monotone under divisors `d₁ ∣ d₁ * d₂ ∣ K + 1`. -/
theorem intervalModelBad_of_mul_right {K Q0 d₁ d₂ : ℕ} (hd : d₁ * d₂ ∣ K + 1)
    {m : Fin K → ℤ} (hm : IntervalModelBad K Q0 (d₁ * d₂) m) :
    IntervalModelBad K Q0 d₁ m := by
  have hdiv : (K + 1) / d₁ = d₂ * ((K + 1) / (d₁ * d₂)) := by
    obtain ⟨q, hq⟩ := hd
    have hpos : 0 < d₁ * d₂ := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (Nat.succ_pos K)
    have hd1 : 0 < d₁ := Nat.pos_of_mul_pos_right hpos
    have h1 : (K + 1) / d₁ = d₂ * q := by
      rw [hq, mul_assoc]; exact Nat.mul_div_cancel_left _ hd1
    have h2 : (K + 1) / (d₁ * d₂) = q := by
      rw [hq]; exact Nat.mul_div_cancel_left _ hpos
    rw [h1, h2]
  intro α β A s hlen hA
  obtain ⟨i, hi⟩ := hm α β A (s * (d₂ : ℤ)) hlen hA
  refine ⟨i, ?_⟩
  have hcast : (((K + 1) / d₁ : ℕ) : ℤ) = (d₂ : ℤ) * (((K + 1) / (d₁ * d₂) : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  have heq : A i + s * (((K + 1) / d₁ : ℕ) : ℤ) * m i =
      A i + (s * (d₂ : ℤ)) * (((K + 1) / (d₁ * d₂) : ℕ) : ℤ) * m i := by
    rw [hcast]; ring
  rwa [heq]

/-- Quotient scaling on `IntervalModelBad`: multiplying the lift vector by `d₁` collapses
level `d₁ * d₂` directly to level `d₂`. -/
theorem intervalModelBad_of_mul_vec {K Q0 d₁ d₂ : ℕ} (hd : d₁ * d₂ ∣ K + 1)
    {k : Fin K → ℤ} (hm : IntervalModelBad K Q0 (d₁ * d₂) (fun i => (d₁ : ℤ) * k i)) :
    IntervalModelBad K Q0 d₂ k := by
  have hdiv : (K + 1) / d₂ = d₁ * ((K + 1) / (d₁ * d₂)) := by
    obtain ⟨q, hq⟩ := hd
    have hpos : 0 < d₁ * d₂ := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (Nat.succ_pos K)
    have hd2 : 0 < d₂ := Nat.pos_of_mul_pos_left hpos
    have h1 : (K + 1) / d₂ = d₁ * q := by
      have : K + 1 = d₂ * (d₁ * q) := by rw [hq]; ring
      rw [this]; exact Nat.mul_div_cancel_left _ hd2
    have h2 : (K + 1) / (d₁ * d₂) = q := by
      rw [hq]; exact Nat.mul_div_cancel_left _ hpos
    rw [h1, h2]
  intro α β A s hlen hA
  obtain ⟨i, hi⟩ := hm α β A s hlen hA
  refine ⟨i, ?_⟩
  have hcast : (((K + 1) / d₂ : ℕ) : ℤ) = (d₁ : ℤ) * (((K + 1) / (d₁ * d₂) : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  have heq : A i + s * (((K + 1) / d₂ : ℕ) : ℤ) * k i =
      A i + s * (((K + 1) / (d₁ * d₂) : ℕ) : ℤ) * ((d₁ : ℤ) * k i) := by
    rw [hcast]; ring
  rwa [heq]

/-- **Prime-Power Interval-Model Collapse Theorem:** if every interval-model-bad vector at prime
level `p` is diagonal modulo `p`, then for every power `p ^ e ∣ K + 1`, every interval-model-bad
vector at level `p ^ e` is diagonal modulo `p ^ e` (no `p → p² → … → p^e` step trees needed). -/
theorem diagLift_pow_of_intervalModel_prime {K Q0 p : ℕ}
    (hbase : ∀ k : Fin K → ℤ, IntervalModelBad K Q0 p k → DiagLift K p k) :
    ∀ e : ℕ, p ^ e ∣ K + 1 → ∀ m : Fin K → ℤ,
      IntervalModelBad K Q0 (p ^ e) m → DiagLift K (p ^ e) m
  | 0, _, _, _ => ⟨0, fun _ => by simp [Int.ModEq]⟩
  | e + 1, hd, m, hm => by
    have hd_mul : p ^ e * p ∣ K + 1 := by simpa [pow_succ] using hd
    have hm_mul : IntervalModelBad K Q0 (p ^ e * p) m := by simpa [pow_succ] using hm
    have hm_prev : IntervalModelBad K Q0 (p ^ e) m := intervalModelBad_of_mul_right hd_mul hm_mul
    have hd_prev : p ^ e ∣ K + 1 := (dvd_mul_right (p ^ e) p).trans hd_mul
    obtain ⟨j, hj⟩ := diagLift_pow_of_intervalModel_prime hbase e hd_prev m hm_prev
    let m' : Fin K → ℤ := fun i => m i + (-j) * (((i : ℕ) : ℤ) + 1)
    have hm'_bad : IntervalModelBad K Q0 (p ^ e * p) m' :=
      (intervalModelBad_diag_shift hd_mul (-j)).mpr hm_mul
    have hk_ex : ∀ i : Fin K, ∃ ki : ℤ, m' i = ((p ^ e : ℕ) : ℤ) * ki := by
      intro i
      obtain ⟨ki, hki⟩ := Int.modEq_iff_dvd.mp (hj i).symm
      exact ⟨ki, by dsimp only [m']; linear_combination hki⟩
    choose k hk using hk_ex
    have hk_eq : m' = fun i => ((p ^ e : ℕ) : ℤ) * k i := funext hk
    rw [hk_eq] at hm'_bad
    have hk_bad : IntervalModelBad K Q0 p k := intervalModelBad_of_mul_vec hd_mul hm'_bad
    obtain ⟨j₁, hj₁⟩ := hbase k hk_bad
    refine ⟨j + ((p ^ e : ℕ) : ℤ) * j₁, fun i => ?_⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj₁ i)
    refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
    have hmi : m i = j * (((i : ℕ) : ℤ) + 1) + ((p ^ e : ℕ) : ℤ) * k i := by
      have := hk i
      dsimp only [m'] at this
      linarith
    rw [hmi, pow_succ]
    push_cast
    linear_combination ((p : ℤ) ^ e) * hq

private theorem diagLift_of_checkTightMaskTreeAux_im {K d Q0 : ℕ}
    {m₀ : Fin K → Fin d}
    (hm₀_bad : 0 < Q0 → IntervalModelBad K Q0 d (fun i => ((m₀ i).1 : ℤ))) :
    ∀ (t : TightMaskTree K) (allowed : Fin K → ℕ),
      (∀ i : Fin K, (allowed i).testBit (m₀ i).1 = true) →
      checkTightMaskTreeAux K d Q0 allowed t = true →
      ∃ j : Fin d, ∀ i : Fin K, (m₀ i).1 = (j.1 * (i.1 + 1)) % d
  | .diag j, allowed, hm, ht => by
    unfold checkTightMaskTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, Bool.or_eq_true,
      beq_iff_eq] at ht
    refine ⟨⟨j, ht.1⟩, fun i => ?_⟩
    have hbit := hm i
    rcases ht.2 i with h0 | hpow
    · rw [h0] at hbit; simp at hbit
    · rw [hpow, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hbit
      simp only [decide_eq_true_eq] at hbit
      exact hbit.symm
  | .witness α β s, allowed, hm, ht => by
    exfalso
    unfold checkTightMaskTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hQ0, _⟩, hlen⟩, hall⟩ := ht
    refine not_intervalModelBad_of_int_check hQ0 (hm₀_bad hQ0) (s := s) hlen
      (fun i => (hall i).1) (fun i => ?_)
    have hall_mi := (hall i).2 (m₀ i)
    have hbit := hm i
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hall_mi
    rcases hall_mi with hf | hr
    · rw [hbit] at hf; cases hf
    · rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hr
      exact hr
  | .splitMask coord mask inMask outMask, allowed, hm, ht => by
    unfold checkTightMaskTreeAux at ht
    rw [Bool.and_eq_true] at ht
    by_cases hmask : mask.testBit (m₀ coord).1 = true
    · refine diagLift_of_checkTightMaskTreeAux_im hm₀_bad inMask
        (fun i => if i = coord then allowed coord &&& mask else allowed i) ?_ ht.1
      intro i
      by_cases hic : i = coord
      · subst hic; simp only [↓reduceIte, Nat.testBit_and, hm i, hmask, Bool.and_self]
      · simp only [hic, ↓reduceIte, hm i]
    · have hfalse : mask.testBit (m₀ coord).1 = false := by
        cases h : mask.testBit (m₀ coord).1 <;> simp_all
      refine diagLift_of_checkTightMaskTreeAux_im hm₀_bad outMask
        (fun i => if i = coord then allowed coord ^^^ (allowed coord &&& mask) else allowed i)
        ?_ ht.2
      intro i
      by_cases hic : i = coord
      · subst hic
        simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_and, hm i, hfalse,
          Bool.and_false, Bool.xor_false]
      · simp only [hic, ↓reduceIte, hm i]

/-- Soundness of `checkZero0MaskTree` directly on `IntervalModelBad K Q0 d`. -/
theorem diagLift_of_intervalModel_checkZero0MaskTree {K d Q0 : ℕ} (hK : 0 < K) (hd : d ∣ K + 1)
    {t : TightMaskTree K} (ht : checkZero0MaskTree K d Q0 t = true)
    {m : Fin K → ℤ} (hm : IntervalModelBad K Q0 d m) :
    DiagLift K d m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  let j_s : ℤ := - m ⟨0, hK⟩
  let m₁ : Fin K → ℤ := fun i => m i + j_s * (((i : ℕ) : ℤ) + 1)
  have hm₁_bad : IntervalModelBad K Q0 d m₁ := (intervalModelBad_diag_shift hd j_s).mpr hm
  let m₀ : Fin K → Fin d := fun i =>
    ⟨(m₁ i % (d : ℤ)).toNat, by
      have h0 : 0 ≤ m₁ i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m₁ i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩
  have hm₀_mod : ∀ i : Fin K, ((m₀ i).1 : ℤ) ≡ m₁ i [ZMOD (d : ℤ)] := by
    intro i
    have h0 : 0 ≤ m₁ i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
    show ((m₀ i).1 : ℤ) % (d : ℤ) = m₁ i % (d : ℤ)
    simp only [m₀]
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  have hm₀_bad : IntervalModelBad K Q0 d (fun i => ((m₀ i).1 : ℤ)) :=
    (intervalModelBad_congr hd hm₀_mod).mpr hm₁_bad
  have hm₀_0 : (m₀ ⟨0, hK⟩).1 = 0 := by
    have h10 : m₁ ⟨0, hK⟩ = 0 := by dsimp only [m₁, j_s]; ring
    simp [m₀, h10]
  have hall : ∀ i : Fin K, (if i.1 == 0 then 1 else 2 ^ d - 1).testBit (m₀ i).1 = true := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, hK⟩ := Fin.ext h0
      subst hi0
      simp [hm₀_0]
    · simp [h0, Nat.testBit_two_pow_sub_one, (m₀ i).2]
  obtain ⟨j, hj⟩ := diagLift_of_checkTightMaskTreeAux_im (fun _ => hm₀_bad) t _ hall ht
  have hm₁_diag : DiagLift K d m₁ := by
    refine ⟨(j.1 : ℤ), fun i => ?_⟩
    have hi : ((m₀ i).1 : ℤ) = (((j.1 * (i.1 + 1)) % d : ℕ) : ℤ) := by exact_mod_cast hj i
    have hmod_j : (((j.1 * (i.1 + 1)) % d : ℕ) : ℤ) ≡ (j.1 : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] := by
      show (((j.1 * (i.1 + 1)) % d : ℕ) : ℤ) % (d : ℤ) = ((j.1 : ℤ) * (((i : ℕ) : ℤ) + 1)) % (d : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
    exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)
  exact (diagLift_diag_shift j_s).mp hm₁_diag

/-! ### §2  `k = 18` (`K = 17, N = 18 = 2 · 3²`) Exact-Minimal-`Q₀ = 1621` Closure -/

/-- `×3`-normalized `TightMaskTree` for `K = 17, d = 3, Q₀ = 1621` (321 nodes). -/
def zero0MaskTree_K17_d3_1621 : TightMaskTree 17 :=
.splitMask 1 5
  (.splitMask 2 6
    (.witness (mkRat 43 135) (mkRat 23 72) 1)
    (.splitMask 4 3
      (.splitMask 9 5
        (.splitMask 14 6
          (.witness (mkRat 31 234) (mkRat 2 15) 2)
          (.splitMask 8 3
            (.splitMask 10 6
              (.witness (mkRat 11 30) (mkRat 43 117) 1)
              (.splitMask 9 4
                (.witness (mkRat 35 117) (mkRat 3 10) 2)
                (.splitMask 12 6
                  (.splitMask 1 1
                    (.witness (mkRat 19 126) (mkRat 5 33) 1)
                    (.splitMask 8 1
                      (.witness (mkRat 19 126) (mkRat 5 33) 2)
                      (.splitMask 12 2
                        (.witness (mkRat 61 126) (mkRat 16 33) 1)
                        (.splitMask 7 5
                          (.witness (mkRat 133 288) (mkRat 25 54) 1)
                          (.splitMask 4 1
                            (.witness (mkRat 37 288) (mkRat 7 54) 1)
                            (.splitMask 16 3
                              (.witness (mkRat 10 27) (mkRat 107 288) 1)
                              (.splitMask 15 5
                                (.witness (mkRat 19 54) (mkRat 6 17) 1)
                                (.splitMask 6 5
                                  (.witness (mkRat 7 30) (mkRat 59 252) 1)
                                  (.witness (mkRat 7 30) (mkRat 59 252) 2)))))))))
                  (.splitMask 1 4
                    (.witness (mkRat 61 126) (mkRat 16 33) 1)
                    (.splitMask 7 6
                      (.witness (mkRat 37 288) (mkRat 7 54) 2)
                      (.splitMask 3 6
                        (.splitMask 6 5
                          (.witness (mkRat 8 33) (mkRat 35 144) 1)
                          (.witness (mkRat 8 33) (mkRat 35 144) 2))
                        (.splitMask 6 6
                          (.witness (mkRat 61 144) (mkRat 14 33) 1)
                          (.splitMask 5 6
                            (.witness (mkRat 13 81) (mkRat 29 180) 1)
                            (.splitMask 16 6
                              (.witness (mkRat 37 90) (mkRat 7 17) 2)
                              (.splitMask 15 6
                                (.witness (mkRat 16 51) (mkRat 17 54) 1)
                                (.splitMask 11 6
                                  (.witness (mkRat 25 306) (mkRat 1 12) 1)
                                  (.splitMask 8 2
                                    (.witness (mkRat 11 102) (mkRat 1 9) 1)
                                    (.splitMask 4 2
                                      (.witness (mkRat 7 18) (mkRat 20 51) 1)
                                      (.splitMask 13 6
                                        (.witness (mkRat 7 99) (mkRat 1 14) 1)
                                        (.diag 0)))))))))))))))
            (.splitMask 10 3
              (.splitMask 9 4
                (.witness (mkRat 35 117) (mkRat 3 10) 1)
                (.splitMask 10 2
                  (.witness (mkRat 11 30) (mkRat 43 117) 2)
                  (.splitMask 12 6
                    (.witness (mkRat 19 126) (mkRat 5 33) 2)
                    (.splitMask 1 4
                      (.witness (mkRat 61 126) (mkRat 16 33) 2)
                      (.splitMask 7 6
                        (.witness (mkRat 37 288) (mkRat 7 54) 2)
                        (.splitMask 3 6
                          (.splitMask 6 5
                            (.witness (mkRat 8 33) (mkRat 35 144) 1)
                            (.witness (mkRat 8 33) (mkRat 35 144) 2))
                          (.splitMask 6 6
                            (.witness (mkRat 61 144) (mkRat 14 33) 1)
                            (.splitMask 5 6
                              (.witness (mkRat 13 81) (mkRat 29 180) 1)
                              (.splitMask 11 3
                                (.witness (mkRat 11 102) (mkRat 1 9) 1)
                                (.witness (mkRat 11 102) (mkRat 1 9) 2))))))))))
              (.splitMask 9 1
                (.witness (mkRat 11 30) (mkRat 43 117) 2)
                (.splitMask 12 3
                  (.splitMask 1 1
                    (.witness (mkRat 2 11) (mkRat 23 126) 1)
                    (.splitMask 12 1
                      (.witness (mkRat 61 126) (mkRat 16 33) 2)
                      (.splitMask 11 3
                        (.witness (mkRat 31 102) (mkRat 11 36) 2)
                        (.splitMask 5 3
                          (.witness (mkRat 11 102) (mkRat 1 9) 2)
                          (.splitMask 7 6
                            (.witness (mkRat 37 288) (mkRat 7 54) 2)
                            (.witness (mkRat 133 288) (mkRat 25 54) 1))))))
                  (.splitMask 1 4
                    (.witness (mkRat 61 126) (mkRat 16 33) 2)
                    (.splitMask 11 3
                      (.witness (mkRat 31 102) (mkRat 11 36) 2)
                      (.splitMask 5 3
                        (.witness (mkRat 11 102) (mkRat 1 9) 2)
                        (.splitMask 7 5
                          (.witness (mkRat 133 288) (mkRat 25 54) 1)
                          (.splitMask 3 5
                            (.witness (mkRat 13 81) (mkRat 29 180) 1)
                            (.splitMask 15 6
                              (.witness (mkRat 38 153) (mkRat 1 4) 1)
                              (.witness (mkRat 41 180) (mkRat 37 162) 2))))))))))))
        (.splitMask 14 6
          (.splitMask 4 1
            (.witness (mkRat 31 234) (mkRat 2 15) 1)
            (.witness (mkRat 1 5) (mkRat 47 234) 1))
          (.splitMask 8 5
            (.splitMask 10 3
              (.witness (mkRat 35 117) (mkRat 3 10) 1)
              (.witness (mkRat 11 30) (mkRat 43 117) 2))
            (.splitMask 10 5
              (.witness (mkRat 35 117) (mkRat 3 10) 2)
              (.splitMask 12 5
                (.witness (mkRat 2 11) (mkRat 23 126) 2)
                (.splitMask 1 4
                  (.witness (mkRat 61 126) (mkRat 16 33) 1)
                  (.splitMask 11 5
                    (.witness (mkRat 31 102) (mkRat 11 36) 1)
                    (.splitMask 5 5
                      (.witness (mkRat 11 102) (mkRat 1 9) 1)
                      (.splitMask 15 5
                        (.witness (mkRat 41 180) (mkRat 37 162) 1)
                        (.splitMask 6 5
                          (.witness (mkRat 53 288) (mkRat 5 27) 2)
                          (.splitMask 3 5
                            (.witness (mkRat 13 144) (mkRat 1 11) 2)
                            (.witness (mkRat 8 33) (mkRat 35 144) 2))))))))))))
      (.splitMask 9 3
        (.splitMask 14 6
          (.witness (mkRat 31 234) (mkRat 2 15) 1)
          (.splitMask 8 5
            (.splitMask 10 6
              (.witness (mkRat 11 30) (mkRat 43 117) 2)
              (.splitMask 9 2
                (.witness (mkRat 35 117) (mkRat 3 10) 1)
                (.splitMask 12 6
                  (.witness (mkRat 19 126) (mkRat 5 33) 2)
                  (.splitMask 1 4
                    (.witness (mkRat 61 126) (mkRat 16 33) 2)
                    (.splitMask 7 6
                      (.witness (mkRat 37 288) (mkRat 7 54) 1)
                      (.splitMask 15 3
                        (.witness (mkRat 13 63) (mkRat 41 198) 1)
                        (.witness (mkRat 13 63) (mkRat 41 198) 2)))))))
            (.splitMask 10 5
              (.splitMask 9 2
                (.witness (mkRat 35 117) (mkRat 3 10) 2)
                (.splitMask 10 4
                  (.witness (mkRat 11 30) (mkRat 43 117) 1)
                  (.splitMask 12 6
                    (.splitMask 1 1
                      (.witness (mkRat 19 126) (mkRat 5 33) 1)
                      (.splitMask 12 2
                        (.witness (mkRat 61 126) (mkRat 16 33) 1)
                        (.splitMask 7 6
                          (.witness (mkRat 37 288) (mkRat 7 54) 1)
                          (.witness (mkRat 133 288) (mkRat 25 54) 2))))
                    (.splitMask 1 4
                      (.witness (mkRat 61 126) (mkRat 16 33) 1)
                      (.splitMask 7 6
                        (.witness (mkRat 37 288) (mkRat 7 54) 1)
                        (.splitMask 15 3
                          (.witness (mkRat 13 63) (mkRat 41 198) 1)
                          (.witness (mkRat 13 63) (mkRat 41 198) 2)))))))
              (.splitMask 9 1
                (.witness (mkRat 11 30) (mkRat 43 117) 1)
                (.splitMask 12 5
                  (.witness (mkRat 2 11) (mkRat 23 126) 2)
                  (.splitMask 1 4
                    (.witness (mkRat 61 126) (mkRat 16 33) 1)
                    (.splitMask 11 5
                      (.witness (mkRat 31 102) (mkRat 11 36) 1)
                      (.splitMask 5 5
                        (.witness (mkRat 11 102) (mkRat 1 9) 1)
                        (.splitMask 7 3
                          (.witness (mkRat 11 54) (mkRat 59 288) 2)
                          (.splitMask 3 3
                            (.witness (mkRat 13 81) (mkRat 29 180) 2)
                            (.splitMask 15 6
                              (.witness (mkRat 38 153) (mkRat 1 4) 1)
                              (.witness (mkRat 41 180) (mkRat 37 162) 1))))))))))))
        (.splitMask 14 6
          (.witness (mkRat 1 5) (mkRat 47 234) 1)
          (.splitMask 8 5
            (.splitMask 10 3
              (.witness (mkRat 35 117) (mkRat 3 10) 1)
              (.splitMask 8 1
                (.witness (mkRat 35 117) (mkRat 3 10) 2)
                (.splitMask 12 3
                  (.splitMask 1 1
                    (.witness (mkRat 2 11) (mkRat 23 126) 1)
                    (.splitMask 12 1
                      (.witness (mkRat 61 126) (mkRat 16 33) 2)
                      (.splitMask 11 3
                        (.witness (mkRat 31 102) (mkRat 11 36) 2)
                        (.splitMask 5 3
                          (.witness (mkRat 11 102) (mkRat 1 9) 2)
                          (.splitMask 7 3
                            (.witness (mkRat 11 54) (mkRat 59 288) 2)
                            (.splitMask 3 3
                              (.witness (mkRat 13 81) (mkRat 29 180) 2)
                              (.witness (mkRat 40 81) (mkRat 89 180) 1)))))))
                  (.splitMask 1 4
                    (.witness (mkRat 61 126) (mkRat 16 33) 2)
                    (.splitMask 11 3
                      (.witness (mkRat 31 102) (mkRat 11 36) 2)
                      (.splitMask 5 3
                        (.witness (mkRat 11 102) (mkRat 1 9) 2)
                        (.splitMask 7 5
                          (.witness (mkRat 11 54) (mkRat 59 288) 1)
                          (.splitMask 3 5
                            (.witness (mkRat 13 81) (mkRat 29 180) 1)
                            (.splitMask 15 6
                              (.witness (mkRat 38 153) (mkRat 1 4) 1)
                              (.witness (mkRat 91 198) (mkRat 29 63) 2))))))))))
            (.splitMask 10 5
              (.witness (mkRat 35 117) (mkRat 3 10) 2)
              (.witness (mkRat 11 30) (mkRat 43 117) 1)))))))
  (.splitMask 2 6
    (.witness (mkRat 43 135) (mkRat 23 72) 2)
    (.splitMask 4 3
      (.splitMask 9 5
        (.splitMask 14 6
          (.witness (mkRat 31 234) (mkRat 2 15) 2)
          (.splitMask 8 3
            (.splitMask 10 6
              (.witness (mkRat 11 30) (mkRat 43 117) 1)
              (.splitMask 9 4
                (.witness (mkRat 35 117) (mkRat 3 10) 2)
                (.splitMask 12 6
                  (.witness (mkRat 19 126) (mkRat 5 33) 1)
                  (.witness (mkRat 61 126) (mkRat 16 33) 1))))
            (.splitMask 10 3
              (.splitMask 9 4
                (.witness (mkRat 35 117) (mkRat 3 10) 1)
                (.splitMask 10 2
                  (.witness (mkRat 11 30) (mkRat 43 117) 2)
                  (.splitMask 12 5
                    (.witness (mkRat 61 126) (mkRat 16 33) 2)
                    (.splitMask 7 6
                      (.witness (mkRat 37 288) (mkRat 7 54) 2)
                      (.witness (mkRat 133 288) (mkRat 25 54) 1)))))
              (.splitMask 9 1
                (.witness (mkRat 11 30) (mkRat 43 117) 2)
                (.splitMask 12 3
                  (.witness (mkRat 2 11) (mkRat 23 126) 1)
                  (.witness (mkRat 61 126) (mkRat 16 33) 2))))))
        (.splitMask 14 6
          (.splitMask 4 1
            (.witness (mkRat 31 234) (mkRat 2 15) 1)
            (.witness (mkRat 1 5) (mkRat 47 234) 1))
          (.splitMask 8 5
            (.splitMask 10 3
              (.witness (mkRat 35 117) (mkRat 3 10) 1)
              (.witness (mkRat 11 30) (mkRat 43 117) 2))
            (.splitMask 10 5
              (.witness (mkRat 35 117) (mkRat 3 10) 2)
              (.splitMask 12 3
                (.witness (mkRat 61 126) (mkRat 16 33) 1)
                (.splitMask 11 5
                  (.witness (mkRat 31 102) (mkRat 11 36) 1)
                  (.splitMask 5 5
                    (.witness (mkRat 11 102) (mkRat 1 9) 1)
                    (.splitMask 15 3
                      (.witness (mkRat 17 162) (mkRat 19 180) 2)
                      (.witness (mkRat 41 180) (mkRat 37 162) 1)))))))))
      (.splitMask 9 3
        (.splitMask 14 6
          (.witness (mkRat 31 234) (mkRat 2 15) 1)
          (.splitMask 8 5
            (.splitMask 10 6
              (.witness (mkRat 11 30) (mkRat 43 117) 2)
              (.splitMask 9 2
                (.witness (mkRat 35 117) (mkRat 3 10) 1)
                (.splitMask 12 5
                  (.witness (mkRat 61 126) (mkRat 16 33) 2)
                  (.splitMask 8 1
                    (.witness (mkRat 19 126) (mkRat 5 33) 1)
                    (.splitMask 7 3
                      (.witness (mkRat 133 288) (mkRat 25 54) 2)
                      (.splitMask 16 5
                        (.witness (mkRat 10 27) (mkRat 107 288) 2)
                        (.splitMask 15 3
                          (.witness (mkRat 19 54) (mkRat 6 17) 2)
                          (.splitMask 6 5
                            (.witness (mkRat 7 30) (mkRat 59 252) 1)
                            (.witness (mkRat 7 30) (mkRat 59 252) 2)))))))))
            (.splitMask 10 5
              (.splitMask 9 2
                (.witness (mkRat 35 117) (mkRat 3 10) 2)
                (.splitMask 10 4
                  (.witness (mkRat 11 30) (mkRat 43 117) 1)
                  (.splitMask 12 6
                    (.witness (mkRat 19 126) (mkRat 5 33) 1)
                    (.witness (mkRat 61 126) (mkRat 16 33) 1))))
              (.splitMask 9 1
                (.witness (mkRat 11 30) (mkRat 43 117) 1)
                (.splitMask 12 3
                  (.witness (mkRat 61 126) (mkRat 16 33) 1)
                  (.splitMask 11 5
                    (.witness (mkRat 31 102) (mkRat 11 36) 1)
                    (.splitMask 5 5
                      (.witness (mkRat 11 102) (mkRat 1 9) 1)
                      (.splitMask 7 6
                        (.witness (mkRat 37 288) (mkRat 7 54) 1)
                        (.witness (mkRat 11 54) (mkRat 59 288) 1)))))))))
        (.splitMask 14 6
          (.witness (mkRat 1 5) (mkRat 47 234) 1)
          (.splitMask 8 5
            (.splitMask 10 3
              (.witness (mkRat 35 117) (mkRat 3 10) 1)
              (.splitMask 8 1
                (.witness (mkRat 35 117) (mkRat 3 10) 2)
                (.splitMask 12 3
                  (.witness (mkRat 2 11) (mkRat 23 126) 1)
                  (.witness (mkRat 61 126) (mkRat 16 33) 2))))
            (.splitMask 10 5
              (.witness (mkRat 35 117) (mkRat 3 10) 2)
              (.witness (mkRat 11 30) (mkRat 43 117) 1)))))))

theorem zero0MaskTree_K17_d3_1621_valid :
    checkZero0MaskTree 17 3 1621 zero0MaskTree_K17_d3_1621 = true := by
  decide +kernel

private theorem factor_18 {p : ℕ} (hp : p.Prime) (hp18 : p ∣ 18) :
    (p = 2 ∧ (18 : ℕ).factorization p = 1) ∨ (p = 3 ∧ (18 : ℕ).factorization p = 2) := by
  have h18 : 2 ^ 1 * 3 ^ 2 = 18 := by decide
  have hp_mul : p ∣ 2 ^ 1 * 3 ^ 2 := h18.symm ▸ hp18
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hEq : p = 2 := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hEq
    left
    refine ⟨rfl, ?_⟩
    have h0 : (3 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h18, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self, h0]
  · have hEq : p = 3 := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h2) |>.symm
    subst hEq
    right
    refine ⟨rfl, ?_⟩
    have h0 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h18, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self, h0]

/-- Exact minimal-`Q₀` `d = 3` diagonal-lift theorem for `k = 18` (`K = 17, N = 18, Q₀ = 1621`). -/
theorem diagLift_17_3_ge1621 {Q : ℕ} (hQ : 1621 ≤ Q) {m : Fin 17 → ℤ}
    (hm : WitnessFreeLift 17 Q 3 m) : DiagLift 17 3 m :=
  diagLift_of_checkZero0MaskTree (by decide) (by decide : 3 ∣ 18) (by decide)
    zero0MaskTree_K17_d3_1621_valid hQ hm

/-- Exact minimal-`Q₀` `d = 9` diagonal-lift theorem for `k = 18` (`K = 17, N = 18, Q₀ = 1621`),
proved with ZERO `3 → 9` step trees via `diagLift_pow_of_intervalModel_prime`! -/
theorem diagLift_17_9_ge1621 {Q : ℕ} (hQ : 1621 ≤ Q) {m : Fin 17 → ℤ}
    (hm : WitnessFreeLift 17 Q 9 m) : DiagLift 17 9 m := by
  have hbase : ∀ k : Fin 17 → ℤ, IntervalModelBad 17 1621 3 k → DiagLift 17 3 k :=
    fun _ hk => diagLift_of_intervalModel_checkZero0MaskTree (by decide) (by decide : 3 ∣ 18)
      zero0MaskTree_K17_d3_1621_valid hk
  have him : IntervalModelBad 17 1621 (3 ^ 2) m :=
    intervalModelBad_of_witnessFreeLift (by decide : 3 ^ 2 ∣ 18) (by decide) hQ hm
  exact diagLift_pow_of_intervalModel_prime hbase 2 (by decide : 3 ^ 2 ∣ 18) m him

/-- Full unconditional `k = 18` (`K = 17, N = 18 = 2 · 3²`) tight-orbit theorem sharpened to the
**exact minimal `Q₀ = 1621`** (down from `5000`, `3.08×` reduction) via pure kernel `decide +kernel`. -/
theorem hypTightH_17_ge1621 : ∀ Q ≥ 1621, HypTightH 17 Q := by
  intro Q hQ p hp hp18 m hm
  rcases factor_18 hp hp18 with ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · rw [h2] at hm ⊢
    exact diagLift_17_2_ge1621 hQ hm
  · rw [h3] at hm ⊢
    exact diagLift_17_9_ge1621 hQ hm

/-- Every primitive tight lift of `k = 18` (`K = 17, N = 18`) modulo any `Q ≥ 1621`
(coprime to `18` or not) satisfies `LonelyRunner.HasLR v`. -/
theorem hasLR_tightLift17_ge1621 {Q : ℕ} (hQ : 1621 ≤ Q) {v : Fin 17 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 17 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_17_ge1621 Q hQ) hgcd hlift

end LonelyRunner.CompositeTight
