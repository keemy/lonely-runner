module

public import FastGenum
public import LonelyRunner.Sieve.FastGenumSOS
public import LonelyRunner.Sieve.RelationCapsCore
public import LonelyRunner.Sieve.FlagDispatch

@[expose] public section

/-!
# Core Bitwise, Canonicalization, Bareiss Gram-Schmidt & Hadamard Soundness (`FastGenumCore`)

Provides the self-contained foundational theorems for `LonelyRunner/Sieve/FastGenumSound.lean`:
- **§1.** Exact `UInt32` bitwise primitives (`popcount32`, `lsbIdx32`, `msbIdx32`, `clearLsb`,
  `isolateLsb`), `Int64` overflow-free arithmetic helpers, and `BitRow` semantics (`ValidBitRow`,
  `BitRow.vec`, `BitRow.gt`, `sortedDescOnMask`, `dotInt64`, `pairOk`, `ternarySumSigned`,
  `pairOkOddMin`, `buildPairs23`, `buildNewPairs23`, `generateRows`, `CandTable`,
  `findLexStart`, `blocksOk`, `refineBlocks`).
- **§2.** Simultaneous canonicalization (`exists_canonical_basis_for_dfs`): signed column
  permutation + row sign flips + sequential lex-maximization over `kNew = 0` equal-weight runs.
- **§3.** Exact Bareiss integer Gram-Schmidt (`computeR`, `pushOrthRow`, `searchEqTail` `rNew`)
  and exact integer Hadamard/Fischer suffix bounds (`insertTopK`, `prodTopNat`, `powNat`).

All theorems in this file use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.FastGenumCore

open scoped BigOperators Matrix
open LonelyRunner LonelyRunner.FastGenum LonelyRunner.GenumCaps LonelyRunner.FastGenumSOS

/-! ## §1A. Exact `UInt32` Bitwise Primitives & `Int64` Arithmetic Helpers -/

/-- Convenience bit test on `UInt32` at bit index `c : Nat`. -/
@[inline] def bitAt32 (x : UInt32) (c : Nat) : Bool :=
  x.toBitVec.getLsbD c

lemma bitAt32_ge32 (x : UInt32) {c : Nat} (hc : 32 ≤ c) : bitAt32 x c = false := by
  unfold bitAt32
  exact BitVec.getLsbD_of_ge x.toBitVec c hc

lemma bitAt32_eq_testBit (x : UInt32) (c : Nat) : bitAt32 x c = x.toNat.testBit c := by
  unfold bitAt32
  simp [BitVec.getLsbD]

lemma bitAt32_and (x y : UInt32) (c : Nat) :
    bitAt32 (x &&& y) c = (bitAt32 x c && bitAt32 y c) := by
  simp [bitAt32]

lemma bitAt32_or (x y : UInt32) (c : Nat) :
    bitAt32 (x ||| y) c = (bitAt32 x c || bitAt32 y c) := by
  simp [bitAt32]

lemma bitAt32_xor (x y : UInt32) (c : Nat) :
    bitAt32 (x ^^^ y) c = (bitAt32 x c != bitAt32 y c) := by
  simp [bitAt32]

lemma bitAt32_compl (x : UInt32) {c : Nat} (hc : c < 32) :
    bitAt32 (~~~x) c = !bitAt32 x c := by
  simp [bitAt32, hc]

lemma bitAt32_zero (c : Nat) : bitAt32 (0 : UInt32) c = false := by
  simp [bitAt32]

lemma uint32_toNat_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt hn

lemma uint32_toNat_shr (x y : UInt32) (hy : y.toNat < 32) :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hy, Nat.shiftRight_eq_div_pow]

lemma bitAt32_shr (x y : UInt32) (hy : y.toNat < 32) (c : Nat) :
    bitAt32 (x >>> y) c = bitAt32 x (c + y.toNat) := by
  rw [bitAt32_eq_testBit, bitAt32_eq_testBit, uint32_toNat_shr x y hy]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add, Nat.mul_comm]

lemma uint32_toNat_shl (x y : UInt32) (hy : y.toNat < 32) :
    (x <<< y).toNat = (x.toNat * 2 ^ y.toNat) % 2 ^ 32 := by
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hy, Nat.shiftLeft_eq]

lemma bitAt32_shl (x y : UInt32) (hy : y.toNat < 32) (k : Nat) :
    bitAt32 (x <<< y) k = (decide (k < 32) && !decide (k < y.toNat) && bitAt32 x (k - y.toNat)) := by
  rw [bitAt32_eq_testBit, bitAt32_eq_testBit, uint32_toNat_shl x y hy, Nat.testBit_mod_two_pow]
  by_cases hk : k < 32
  · simp only [hk, decide_true, Bool.true_and]
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hlt : k < y.toNat
    · have hge : ¬(y.toNat ≤ k) := by omega
      simp [hlt, hge]
    · have hge : y.toNat ≤ k := by omega
      simp [hlt, hge]
  · simp [hk]

lemma bitAt32_one_shl {c k : Nat} (hc : c < 32) :
    bitAt32 ((1 : UInt32) <<< UInt32.ofNat c) k = decide (k = c) := by
  have hy : (UInt32.ofNat c).toNat = c := uint32_toNat_ofNat_lt (by omega)
  rw [bitAt32_shl (1 : UInt32) (UInt32.ofNat c) (by omega) k, hy]
  by_cases hk : k < 32
  · by_cases hlt : k < c
    · have hne : k ≠ c := by omega
      simp [hk, hlt, hne]
    · simp only [hk, hlt, decide_true, decide_false, Bool.not_false, Bool.and_self, Bool.true_and]
      rw [bitAt32_eq_testBit]
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [h1]
      by_cases hkc : k = c
      · subst hkc; simp
      · have hpos : 1 < 2 ^ (k - c) := by
          have : 2 ^ 1 ≤ 2 ^ (k - c) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [Nat.testBit_lt_two_pow hpos, hkc]
  · have hne : k ≠ c := by omega
    simp [hk, hne]

lemma bitAt32_mask_lt {w k : Nat} (hw : w < 32) :
    bitAt32 (((1 : UInt32) <<< UInt32.ofNat w) - 1) k = decide (k < w) := by
  have hy : (UInt32.ofNat w).toNat = w := uint32_toNat_ofNat_lt (by omega)
  have hlt : 2 ^ w < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hw
  have hsh : ((1 : UInt32) <<< UInt32.ofNat w).toNat = 2 ^ w := by
    rw [uint32_toNat_shl _ _ (by omega), hy]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  have hsub : (((1 : UInt32) <<< UInt32.ofNat w) - 1).toNat = 2 ^ w - 1 := by
    have hge : (1 : UInt32).toNat ≤ ((1 : UInt32) <<< UInt32.ofNat w).toNat := by
      rw [hsh]; exact Nat.one_le_two_pow
    rw [UInt32.toNat_sub_of_le _ _ hge, hsh]; rfl
  rw [bitAt32_eq_testBit, hsub, Nat.testBit_two_pow_sub_one]

lemma bitAt32_shl_mask {u w k : Nat} (hw : w < 32) (huw : u + w ≤ 32) (hu : u < 32) :
    bitAt32 ((((1 : UInt32) <<< UInt32.ofNat w) - 1) <<< UInt32.ofNat u) k =
      decide (u ≤ k ∧ k < u + w) := by
  have hy : (UInt32.ofNat u).toNat = u := uint32_toNat_ofNat_lt (by omega)
  rw [bitAt32_shl _ _ (by omega) k, hy, bitAt32_mask_lt hw]
  by_cases hk : k < 32
  · by_cases hku : k < u
    · have : ¬(u ≤ k ∧ k < u + w) := by omega
      simp [hk, hku, this]
    · by_cases hlt : k < u + w
      · have h1 : k - u < w := by omega
        have h2 : u ≤ k ∧ k < u + w := ⟨by omega, hlt⟩
        simp [hk, hku, h1, h2]
      · have h1 : ¬(k - u < w) := by omega
        have h2 : ¬(u ≤ k ∧ k < u + w) := by omega
        simp [hk, hku, h1, h2]
  · have : ¬(u ≤ k ∧ k < u + w) := by omega
    simp [hk, this]

lemma uint32_eq_iff_bitAt32 (x y : UInt32) :
    x = y ↔ ∀ c < 32, bitAt32 x c = bitAt32 y c := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; exact h i hi

lemma uint32_eq_zero_iff_bitAt32 (x : UInt32) :
    x = 0 ↔ ∀ c < 32, bitAt32 x c = false := by
  simpa [bitAt32_zero] using uint32_eq_iff_bitAt32 x 0

lemma uint32_and_one_shl_ne_zero {x : UInt32} {c : Nat} (hc : c < 32) :
    ((x &&& ((1 : UInt32) <<< UInt32.ofNat c)) != 0) = bitAt32 x c := by
  by_cases hb : bitAt32 x c = true
  · rw [hb]
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have hbit := congrArg (fun z => bitAt32 z c) h0
    rw [bitAt32_and, bitAt32_one_shl hc, bitAt32_zero, hb] at hbit
    simp at hbit
  · have hbf : bitAt32 x c = false := Bool.eq_false_iff.mpr hb
    rw [hbf]
    simp only [bne_eq_false_iff_eq]
    rw [uint32_eq_zero_iff_bitAt32]
    intro i _
    rw [bitAt32_and, bitAt32_one_shl hc]
    by_cases hic : i = c
    · subst hic; simp [hbf]
    · simp [hic]

private lemma testBit_add_mul_two_pow (u v s i : Nat) (hu : u < 2 ^ s) :
    (u + 2 ^ s * v).testBit i = if i < s then u.testBit i else v.testBit (i - s) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < s
  · simp only [hi, ↓reduceIte]
    have h2 : 2 ^ i ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    have hmul : 2 ^ s * v = 2 ^ i * (q * v) := by rw [hq, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hq_even : 2 ∣ q := by
      have : 2 ^ (i + 1) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
      rw [hq, pow_succ] at this
      exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos i)).mp this
    rcases hq_even with ⟨r, rfl⟩
    have hmul2 : 2 * r * v = 2 * (r * v) := by ring
    have hmod : (u / 2 ^ i + 2 * (r * v)) % 2 = (u / 2 ^ i) % 2 := Nat.add_mul_mod_self_left _ _ _
    have hand : ∀ t : Nat, (1 &&& t) = t % 2 := fun t => by
      rw [Nat.and_comm]; exact Nat.and_one_is_mod t
    rw [hmul2, hand, hand, hmod]
  · simp only [hi, ↓reduceIte]
    have h2 : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← pow_add]; congr 1; omega
    rw [h2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt hu, Nat.zero_add]

private lemma testBit_pack4 (c0 c1 c2 c3 i : Nat)
    (h0 : c0 < 256) (h1 : c1 < 256) (h2 : c2 < 256) (h3 : c3 < 256) :
    (c0 + 256 * (c1 + 256 * (c2 + 256 * c3))).testBit i =
      if i < 8 then c0.testBit i
      else if i < 16 then c1.testBit (i - 8)
      else if i < 24 then c2.testBit (i - 16)
      else if i < 32 then c3.testBit (i - 24)
      else false := by
  have e8 : (256 : Nat) = 2 ^ 8 := by decide
  rw [e8, testBit_add_mul_two_pow _ _ 8 i (by omega)]
  by_cases hi8 : i < 8
  · simp [hi8]
  · simp only [hi8, ↓reduceIte]
    rw [testBit_add_mul_two_pow _ _ 8 (i - 8) (by omega)]
    by_cases hi16 : i < 16
    · have : i - 8 < 8 := by omega
      simp [hi16, this]
    · have hni : ¬(i - 8 < 8) := by omega
      simp only [hi16, hni, ↓reduceIte]
      rw [testBit_add_mul_two_pow _ _ 8 (i - 8 - 8) (by omega)]
      by_cases hi24 : i < 24
      · have hlt : i - 16 < 8 := by omega
        have heq : i - 8 - 8 = i - 16 := by omega
        simp only [hi24, heq, hlt, ↓reduceIte]
      · have hni2 : ¬(i - 8 - 8 < 8) := by omega
        simp only [hi24, hni2, ↓reduceIte]
        by_cases hi32 : i < 32
        · have heq : i - 8 - 8 - 8 = i - 24 := by omega
          simp [hi32, heq]
        · simp only [hi32, ↓reduceIte]
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 8 ≤ 2 ^ (i - 8 - 8 - 8) := Nat.pow_le_pow_right (by omega) (by omega)
          omega

/-- 4-bit nibble SWAR popcount helpers (16 cases total -> instant pure-kernel `decide`!). -/
private def popcount4S1 (n : Nat) : Nat := n - ((n >>> 1) &&& 0x5)
private def popcount4S2 (n1 : Nat) : Nat := (n1 &&& 0x3) + ((n1 >>> 2) &&& 0x3)
private def popcount4Spec (n : Nat) : Nat := (List.range 4).countP (fun i => n.testBit i)

private lemma popcount4_all :
    ∀ n : Fin 16,
      ((n.1 >>> 1) &&& 0x5) ≤ n.1 ∧
      popcount4S1 n.1 < 16 ∧
      popcount4S2 (popcount4S1 n.1) = popcount4Spec n.1 ∧
      popcount4Spec n.1 ≤ 4 := by
  decide

private lemma nat_testBit_shr_nibble8 (n : Fin 8 → Nat) (hn : ∀ j, n j < 16)
    (s i m : Nat) (hm : m < 16) (hclean : ∀ j < 4, m.testBit j = true → j + s < 4) :
    let pack (f : Fin 8 → Nat) : Nat :=
      f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 + 16 * f 7))))))
    (((pack n) >>> s) &&& pack (fun _ => m)).testBit i =
      (pack (fun j => (n j >>> s) &&& m)).testBit i := by
  intro pack
  have hpack_bit : ∀ (f : Fin 8 → Nat), (∀ j, f j < 16) → ∀ k,
      (pack f).testBit k = if hk : k < 32 then (f ⟨k / 4, by omega⟩).testBit (k % 4) else false := by
    intro f hf k
    have e4 : (16 : Nat) = 2 ^ 4 := by decide
    dsimp only [pack]
    rw [e4]
    by_cases h4 : k < 4
    · rw [testBit_add_mul_two_pow _ _ 4 k (by have := hf 0; omega)]
      have hdiv : k / 4 = 0 := Nat.div_eq_of_lt h4
      have hmod : k % 4 = k := Nat.mod_eq_of_lt h4
      have h32 : k < 32 := by omega
      simp [h4, h32, hdiv, hmod]
    · rw [testBit_add_mul_two_pow _ _ 4 k (by have := hf 0; omega)]
      simp only [h4, ↓reduceIte]
      by_cases h8 : k < 8
      · rw [testBit_add_mul_two_pow _ _ 4 (k - 4) (by have := hf 1; omega)]
        have hlt : k - 4 < 4 := by omega
        have hdiv : k / 4 = 1 := by omega
        have hmod : k % 4 = k - 4 := by omega
        have h32 : k < 32 := by omega
        simp [hlt, h32, hdiv, hmod]
      · rw [testBit_add_mul_two_pow _ _ 4 (k - 4) (by have := hf 1; omega)]
        have hni1 : ¬(k - 4 < 4) := by omega
        simp only [hni1, ↓reduceIte]
        by_cases h12 : k < 12
        · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4) (by have := hf 2; omega)]
          have hlt : k - 4 - 4 < 4 := by omega
          have hdiv : k / 4 = 2 := by omega
          have hmod : k % 4 = k - 4 - 4 := by omega
          have h32 : k < 32 := by omega
          simp [hlt, h32, hdiv, hmod]
        · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4) (by have := hf 2; omega)]
          have hni2 : ¬(k - 4 - 4 < 4) := by omega
          simp only [hni2, ↓reduceIte]
          by_cases h16 : k < 16
          · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4) (by have := hf 3; omega)]
            have hlt : k - 4 - 4 - 4 < 4 := by omega
            have hdiv : k / 4 = 3 := by omega
            have hmod : k % 4 = k - 4 - 4 - 4 := by omega
            have h32 : k < 32 := by omega
            simp [hlt, h32, hdiv, hmod]
          · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4) (by have := hf 3; omega)]
            have hni3 : ¬(k - 4 - 4 - 4 < 4) := by omega
            simp only [hni3, ↓reduceIte]
            by_cases h20 : k < 20
            · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4 - 4) (by have := hf 4; omega)]
              have hlt : k - 4 - 4 - 4 - 4 < 4 := by omega
              have hdiv : k / 4 = 4 := by omega
              have hmod : k % 4 = k - 4 - 4 - 4 - 4 := by omega
              have h32 : k < 32 := by omega
              simp [hlt, h32, hdiv, hmod]
            · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4 - 4) (by have := hf 4; omega)]
              have hni4 : ¬(k - 4 - 4 - 4 - 4 < 4) := by omega
              simp only [hni4, ↓reduceIte]
              by_cases h24 : k < 24
              · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4 - 4 - 4) (by have := hf 5; omega)]
                have hlt : k - 4 - 4 - 4 - 4 - 4 < 4 := by omega
                have hdiv : k / 4 = 5 := by omega
                have hmod : k % 4 = k - 4 - 4 - 4 - 4 - 4 := by omega
                have h32 : k < 32 := by omega
                simp [hlt, h32, hdiv, hmod]
              · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4 - 4 - 4) (by have := hf 5; omega)]
                have hni5 : ¬(k - 4 - 4 - 4 - 4 - 4 < 4) := by omega
                simp only [hni5, ↓reduceIte]
                by_cases h28 : k < 28
                · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4 - 4 - 4 - 4) (by have := hf 6; omega)]
                  have hlt : k - 4 - 4 - 4 - 4 - 4 - 4 < 4 := by omega
                  have hdiv : k / 4 = 6 := by omega
                  have hmod : k % 4 = k - 4 - 4 - 4 - 4 - 4 - 4 := by omega
                  have h32 : k < 32 := by omega
                  simp [hlt, h32, hdiv, hmod]
                · rw [testBit_add_mul_two_pow _ _ 4 (k - 4 - 4 - 4 - 4 - 4 - 4) (by have := hf 6; omega)]
                  have hni6 : ¬(k - 4 - 4 - 4 - 4 - 4 - 4 < 4) := by omega
                  simp only [hni6, ↓reduceIte]
                  by_cases h32 : k < 32
                  · have hdiv : k / 4 = 7 := by omega
                    have hmod : k % 4 = k - 4 - 4 - 4 - 4 - 4 - 4 - 4 := by omega
                    simp [h32, hdiv, hmod]
                  · simp only [h32, ↓reduceDIte]
                    apply Nat.testBit_lt_two_pow
                    have : 2 ^ 4 ≤ 2 ^ (k - 4 - 4 - 4 - 4 - 4 - 4 - 4) :=
                      Nat.pow_le_pow_right (by omega) (by omega)
                    have := hf 7; omega
  have hlt : ∀ j, ((n j >>> s) &&& m) < 16 := fun j => Nat.lt_of_le_of_lt Nat.and_le_right hm
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    hpack_bit n hn (s + i), hpack_bit (fun _ => m) (fun _ => hm) i,
    hpack_bit (fun j => (n j >>> s) &&& m) hlt i]
  by_cases hi : i < 32
  · simp only [hi, ↓reduceDIte, Nat.testBit_and, Nat.testBit_shiftRight]
    cases hmi : m.testBit (i % 4)
    · simp
    · have hcl : i % 4 + s < 4 := hclean (i % 4) (Nat.mod_lt _ (by omega)) hmi
      have hsi32 : s + i < 32 := by omega
      have hdiv : (s + i) / 4 = i / 4 := by omega
      have hmod : (s + i) % 4 = s + i % 4 := by omega
      simp [hsi32, hdiv, hmod]
  · simp [hi]

/-- Exact specification of `popcount32`: equals the count of set bits in `0..31`. -/
theorem popcount32_toNat (x : UInt32) :
    (popcount32 x).toNat = (List.range 32).countP (bitAt32 x) := by
  let pack (f : Fin 8 → Nat) : Nat :=
    f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 + 16 * f 7))))))
  let a : Fin 8 → Nat := fun j => (x.toNat / 16 ^ j.1) % 16
  have ha : ∀ j, a j < 16 := fun j => Nat.mod_lt _ (by omega)
  have hx_lt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hx_pack : x.toNat = pack a := by
    dsimp only [pack, a]
    change x.toNat = x.toNat / 1 % 16 + 16 * (x.toNat / 16 % 16 + 16 * (x.toNat / 256 % 16 +
      16 * (x.toNat / 4096 % 16 + 16 * (x.toNat / 65536 % 16 + 16 * (x.toNat / 1048576 % 16 +
      16 * (x.toNat / 16777216 % 16 + 16 * (x.toNat / 268435456 % 16)))))))
    omega
  -- Step 1: x1 = x - ((x >>> 1) &&& 0x55555555)
  let x1 : UInt32 := x - ((x >>> (1 : UInt32)) &&& (0x55555555 : UInt32))
  let b : Fin 8 → Nat := fun j => popcount4S1 (a j)
  have h55 : (0x55555555 : UInt32).toNat = pack (fun _ => 0x5) := by decide
  have hm1 : ((x >>> (1 : UInt32)) &&& (0x55555555 : UInt32)).toNat =
      pack (fun j => (a j >>> 1) &&& 0x5) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, uint32_toNat_shr x (1 : UInt32) (by decide), h55]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, show x.toNat / 2 ^ 1 = x.toNat >>> 1 by simp [Nat.shiftRight_eq_div_pow], hx_pack]
    exact nat_testBit_shr_nibble8 a ha 1 i 0x5 (by omega) (by decide)
  have hb_all : ∀ j, ((a j >>> 1) &&& 0x5) ≤ a j ∧ b j < 16 ∧
      popcount4S2 (b j) = popcount4Spec (a j) ∧ popcount4Spec (a j) ≤ 4 :=
    fun j => popcount4_all ⟨a j, ha j⟩
  have hx1_pack : x1.toNat = pack b := by
    have hle : ((x >>> (1 : UInt32)) &&& (0x55555555 : UInt32)).toNat ≤ x.toNat := by
      rw [hm1, hx_pack]; dsimp only [pack]
      have h0 := (hb_all 0).1; have h1 := (hb_all 1).1; have h2 := (hb_all 2).1; have h3 := (hb_all 3).1
      have h4 := (hb_all 4).1; have h5 := (hb_all 5).1; have h6 := (hb_all 6).1; have h7 := (hb_all 7).1
      omega
    rw [UInt32.toNat_sub_of_le _ _ hle, hx_pack, hm1]
    dsimp only [pack, b, popcount4S1]
    have h0 := (hb_all 0).1; have h1 := (hb_all 1).1; have h2 := (hb_all 2).1; have h3 := (hb_all 3).1
    have h4 := (hb_all 4).1; have h5 := (hb_all 5).1; have h6 := (hb_all 6).1; have h7 := (hb_all 7).1
    omega
  -- Step 2: x2 = (x1 &&& 0x33333333) + ((x1 >>> 2) &&& 0x33333333)
  let x2 : UInt32 := (x1 &&& (0x33333333 : UInt32)) + ((x1 >>> (2 : UInt32)) &&& (0x33333333 : UInt32))
  let c : Fin 8 → Nat := fun j => popcount4Spec (a j)
  have h33 : (0x33333333 : UInt32).toNat = pack (fun _ => 0x3) := by decide
  have hm2a : (x1 &&& (0x33333333 : UInt32)).toNat = pack (fun j => b j &&& 0x3) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, hx1_pack, h33]
    have h0 := nat_testBit_shr_nibble8 b (fun j => (hb_all j).2.1) 0 i 0x3 (by omega) (by decide)
    simpa only [Nat.shiftRight_zero] using h0
  have hm2b : ((x1 >>> (2 : UInt32)) &&& (0x33333333 : UInt32)).toNat =
      pack (fun j => (b j >>> 2) &&& 0x3) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, uint32_toNat_shr x1 (2 : UInt32) (by decide), h33]
    have h2 : (2 : UInt32).toNat = 2 := rfl
    rw [h2, show x1.toNat / 2 ^ 2 = x1.toNat >>> 2 by simp [Nat.shiftRight_eq_div_pow], hx1_pack]
    exact nat_testBit_shr_nibble8 b (fun j => (hb_all j).2.1) 2 i 0x3 (by omega) (by decide)
  have hx2_pack : x2.toNat = pack c := by
    have hc_eq : ∀ j, (b j &&& 0x3) + ((b j >>> 2) &&& 0x3) = c j := fun j => (hb_all j).2.2.1
    have hsum : (x1 &&& (0x33333333 : UInt32)).toNat +
        ((x1 >>> (2 : UInt32)) &&& (0x33333333 : UInt32)).toNat = pack c := by
      rw [hm2a, hm2b]; dsimp only [pack]
      rw [← hc_eq 0, ← hc_eq 1, ← hc_eq 2, ← hc_eq 3, ← hc_eq 4, ← hc_eq 5, ← hc_eq 6, ← hc_eq 7]
      ring
    rw [UInt32.toNat_add, hsum]
    have h0 : c 0 ≤ 4 := (hb_all 0).2.2.2; have h1 : c 1 ≤ 4 := (hb_all 1).2.2.2
    have h2 : c 2 ≤ 4 := (hb_all 2).2.2.2; have h3 : c 3 ≤ 4 := (hb_all 3).2.2.2
    have h4 : c 4 ≤ 4 := (hb_all 4).2.2.2; have h5 : c 5 ≤ 4 := (hb_all 5).2.2.2
    have h6 : c 6 ≤ 4 := (hb_all 6).2.2.2; have h7 : c 7 ≤ 4 := (hb_all 7).2.2.2
    exact Nat.mod_eq_of_lt (by dsimp only [pack]; omega)
  -- Step 3: x3 = (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F
  let x3 : UInt32 := (x2 + (x2 >>> (4 : UInt32))) &&& (0x0F0F0F0F : UInt32)
  set d0 := c 0 + c 1; set d1 := c 2 + c 3; set d2 := c 4 + c 5; set d3 := c 6 + c 7
  have hc0 : c 0 ≤ 4 := (hb_all 0).2.2.2; have hc1 : c 1 ≤ 4 := (hb_all 1).2.2.2
  have hc2 : c 2 ≤ 4 := (hb_all 2).2.2.2; have hc3 : c 3 ≤ 4 := (hb_all 3).2.2.2
  have hc4 : c 4 ≤ 4 := (hb_all 4).2.2.2; have hc5 : c 5 ≤ 4 := (hb_all 5).2.2.2
  have hc6 : c 6 ≤ 4 := (hb_all 6).2.2.2; have hc7 : c 7 ≤ 4 := (hb_all 7).2.2.2
  have hx3_val : x3.toNat = d0 + 256 * (d1 + 256 * (d2 + 256 * d3)) := by
    have hshr4 : (x2 >>> (4 : UInt32)).toNat = x2.toNat / 16 := by
      have := uint32_toNat_shr x2 (4 : UInt32) (by decide)
      simpa using this
    have hadd : (x2 + (x2 >>> (4 : UInt32))).toNat =
        (d0 + 16 * (c 1 + c 2)) + 256 * ((d1 + 16 * (c 3 + c 4)) +
        256 * ((d2 + 16 * (c 5 + c 6)) + 256 * (d3 + 16 * c 7))) := by
      rw [UInt32.toNat_add, hshr4, hx2_pack]
      dsimp only [pack, d0, d1, d2, d3]
      have hlt : (c 0 + 16 * (c 1 + 16 * (c 2 + 16 * (c 3 + 16 * (c 4 + 16 * (c 5 + 16 * (c 6 + 16 * c 7))))))) +
          (c 0 + 16 * (c 1 + 16 * (c 2 + 16 * (c 3 + 16 * (c 4 + 16 * (c 5 + 16 * (c 6 + 16 * c 7))))))) / 16 < 2 ^ 32 := by
        omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have h0F_byte : (0x0F0F0F0F : UInt32).toNat =
        0x0F + 256 * (0x0F + 256 * (0x0F + 256 * 0x0F)) := by decide
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, hadd, h0F_byte, Nat.testBit_and]
    have hlt_b : ∀ u v : Nat, u ≤ 8 → v ≤ 8 → u + 16 * v < 256 := by omega
    rw [testBit_pack4 _ _ _ _ i (hlt_b _ _ (by omega) (by omega)) (hlt_b _ _ (by omega) (by omega))
          (hlt_b _ _ (by omega) (by omega)) (hlt_b _ _ (by omega) (by omega)),
        testBit_pack4 0x0F 0x0F 0x0F 0x0F i (by omega) (by omega) (by omega) (by omega),
        testBit_pack4 d0 d1 d2 d3 i (by omega) (by omega) (by omega) (by omega)]
    have hmask_low : ∀ (u v k : Nat), u < 16 → k < 8 →
        ((u + 16 * v).testBit k && (0x0F : Nat).testBit k) = u.testBit k := by
      intro u v k hu hk
      rw [← Nat.testBit_and, show (0x0F : Nat) = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 4 : Nat) = 16 by decide,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte]; exact hmask_low _ _ i (by omega) h8
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte]; exact hmask_low _ _ (i - 8) (by omega) (by omega)
      · by_cases h24 : i < 24
        · simp only [h8, h16, h24, ↓reduceIte]; exact hmask_low _ _ (i - 16) (by omega) (by omega)
        · by_cases h32 : i < 32
          · simp only [h8, h16, h24, h32, ↓reduceIte]; exact hmask_low _ _ (i - 24) (by omega) (by omega)
          · simp [h8, h16, h24, h32]
  -- Step 4: (x3 * 0x01010101) >>> 24 = d0 + d1 + d2 + d3
  have hstep4 : (popcount32 x).toNat = d0 + d1 + d2 + d3 := by
    change ((x3 * (0x01010101 : UInt32)) >>> (24 : UInt32)).toNat = d0 + d1 + d2 + d3
    rw [uint32_toNat_shr _ (24 : UInt32) (by decide), UInt32.toNat_mul, hx3_val]
    have h24 : (24 : UInt32).toNat = 24 := rfl
    have h01 : (0x01010101 : UInt32).toNat = 0x01010101 := rfl
    rw [h24, h01]
    have hexp :
        (d0 + 256 * (d1 + 256 * (d2 + 256 * d3))) * 0x01010101 % 2 ^ 32 =
          d0 + 256 * (d0 + d1) + 65536 * (d0 + d1 + d2) + 16777216 * (d0 + d1 + d2 + d3) := by
      have hmul : (d0 + 256 * (d1 + 256 * (d2 + 256 * d3))) * 0x01010101 =
          (d0 + 256 * (d0 + d1) + 65536 * (d0 + d1 + d2) + 16777216 * (d0 + d1 + d2 + d3)) +
          2 ^ 32 * ((d1 + d2 + d3) + 256 * (d2 + d3) + 65536 * d3) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hexp]; omega
  -- Step 5: sum of 8 nibble popcounts = (List.range 32).countP (bitAt32 x)
  rw [hstep4]
  have hbit_nibble : ∀ (j : Fin 8) (k : Nat), k < 4 →
      bitAt32 x (k + 4 * j.1) = (a j).testBit k := by
    intro j k hk
    rw [bitAt32_eq_testBit]
    dsimp only [a]
    have h16 : (16 : Nat) ^ j.1 = 2 ^ (4 * j.1) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_mul]
    rw [h16, show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
    simp only [hk, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm (4 * j.1) k]
  have hcount_nib : ∀ j : Fin 8,
      ((List.range 4).map (· + 4 * j.1)).countP (bitAt32 x) = c j := by
    intro j
    rw [List.countP_map]
    dsimp only [c, popcount4Spec]
    apply List.countP_congr
    intro k hk; rw [List.mem_range] at hk
    simp only [Function.comp_apply, hbit_nibble j k hk]
  have hrange32 : List.range 32 =
      (List.range 4).map (· + 4 * (0 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (1 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (2 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (3 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (4 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (5 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (6 : Fin 8).1) ++
      (List.range 4).map (· + 4 * (7 : Fin 8).1) := by decide
  rw [hrange32]
  simp only [List.countP_append, hcount_nib]
  dsimp only [d0, d1, d2, d3]; omega

private lemma countP_range_eq_card_filter_fin (p : Nat → Bool) (a : Nat) :
    (List.range a).countP p = (Finset.univ.filter fun c : Fin a => p c.1).card := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih]
    have hsplit : (Finset.univ.filter fun c : Fin (k + 1) => p c.1) =
        (if p k then {Fin.last k} else ∅) ∪
        ((Finset.univ.filter fun c : Fin k => p c.1).map Fin.castSuccEmb) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      by_cases hlast : c = Fin.last k
      · subst hlast
        have hno : ¬ ∃ a : Fin k, a.castSucc = Fin.last k := by
          rintro ⟨a, ha⟩; exact Nat.ne_of_lt a.2 (congrArg Fin.val ha)
        cases hp : p k <;> simp [hp]
      · have hlt : c.1 < k := by have := c.2; have : c.1 ≠ k := fun h => hlast (Fin.ext h); omega
        have hex : (∃ a : Fin k, p a.1 = true ∧ a.castSucc = c) ↔ p c.1 = true := by
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hp; exact ⟨⟨c.1, hlt⟩, hp, Fin.ext rfl⟩
        cases hp : p k <;> simp [hlast, hex]
    have hdisj : Disjoint (if p k then ({Fin.last k} : Finset (Fin (k + 1))) else ∅)
        ((Finset.univ.filter fun c : Fin k => p c.1).map Fin.castSuccEmb) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_map] at hx2
      rcases hx2 with ⟨a, _, rfl⟩
      split_ifs at hx1 with hp
      · rw [Finset.mem_singleton] at hx1
        exact Nat.ne_of_lt a.2 (congrArg Fin.val hx1)
      · exact (Finset.notMem_empty _ hx1).elim
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    cases hp : p k <;> simp [hp, Nat.add_comm]

private lemma list_range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
      ih, List.append_assoc, Nat.add_comm k a]

lemma popcount32_toNat_fin (x : UInt32) {a : Nat} (ha : a ≤ 32)
    (hhi : ∀ c ≥ a, bitAt32 x c = false) :
    (popcount32 x).toNat = (Finset.univ.filter fun c : Fin a => bitAt32 x c.1).card := by
  rw [popcount32_toNat]
  have hsplit : List.range 32 = List.range a ++ (List.range (32 - a)).map (· + a) := by
    conv_lhs => rw [show (32 : Nat) = a + (32 - a) by omega]
    exact list_range_add a (32 - a)
  rw [hsplit, List.countP_append]
  have hzero : ((List.range (32 - a)).map (· + a)).countP (bitAt32 x) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨j, _, rfl⟩
    simp [hhi (j + a) (by omega)]
  rw [hzero, Nat.add_zero]
  exact countP_range_eq_card_filter_fin (bitAt32 x) a

private lemma uint32_and_low_mask_eq_zero_iff (x : UInt32) {w : Nat} (hw : w < 32) :
    (x &&& (((1 : UInt32) <<< UInt32.ofNat w) - 1)) = 0 ↔ ∀ c < w, bitAt32 x c = false := by
  rw [uint32_eq_zero_iff_bitAt32]
  constructor
  · intro h c hc
    have h1 := h c (by omega)
    rw [bitAt32_and, bitAt32_mask_lt hw] at h1
    simpa [hc] using h1
  · intro h c hc
    rw [bitAt32_and, bitAt32_mask_lt hw]
    by_cases hcw : c < w
    · simp [hcw, h c hcw]
    · simp [hcw]

/-- Exact specification of `lsbIdx32`: for `x ≠ 0`, returns the smallest set bit `< 32`. -/
theorem lsbIdx32_spec {x : UInt32} (hx : x ≠ 0) :
    lsbIdx32 x < 32 ∧ bitAt32 x (lsbIdx32 x) = true ∧ ∀ c < lsbIdx32 x, bitAt32 x c = false := by
  unfold lsbIdx32
  have hne : (x == 0) = false := by simp [hx]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hstep : ∀ (y : UInt32) (n : Nat) (wU m : UInt32),
      wU.toNat < 32 → m = ((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1 →
      n + 2 * wU.toNat ≤ 32 →
      (∃ c < 2 * wU.toNat, bitAt32 y c = true) →
      (∀ c < 2 * wU.toNat, bitAt32 y c = bitAt32 x (n + c)) →
      (∀ c < n, bitAt32 x c = false) →
      let p := if (y &&& m) == 0 then (y >>> wU, n + wU.toNat) else (y, n)
      p.2 + wU.toNat ≤ 32 ∧
      (∃ c < wU.toNat, bitAt32 p.1 c = true) ∧
      (∀ c < wU.toNat, bitAt32 p.1 c = bitAt32 x (p.2 + c)) ∧
      (∀ c < p.2, bitAt32 x c = false) := by
    intro y n wU m hw hm h2w hex hshift hbelow
    subst hm
    by_cases h0 : (y &&& (((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1)) = 0
    · have hbeq : ((y &&& (((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1)) == 0) = true := beq_iff_eq.mpr h0
      simp only [hbeq, ↓reduceIte]
      have hlow : ∀ c < wU.toNat, bitAt32 y c = false :=
        (uint32_and_low_mask_eq_zero_iff y hw).mp h0
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rcases hex with ⟨c, hc, hct⟩
        have hge : wU.toNat ≤ c := by
          by_contra hlt; exact Bool.false_ne_true ((hlow c (by omega)).symm.trans hct)
        refine ⟨c - wU.toNat, by omega, ?_⟩
        rw [bitAt32_shr y wU hw]
        have heq : c - wU.toNat + wU.toNat = c := by omega
        rwa [heq]
      · intro c hc
        rw [bitAt32_shr y wU hw, hshift (c + wU.toNat) (by omega)]
        congr 1; omega
      · intro c hc
        by_cases hcn : c < n
        · exact hbelow c hcn
        · have := hshift (c - n) (by omega)
          have heq : n + (c - n) = c := by omega
          rw [heq] at this; rw [← this]
          exact hlow (c - n) (by omega)
    · have hbeq : ((y &&& (((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1)) == 0) = false :=
        beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_, fun c hc => hshift c (by omega), hbelow⟩
      by_contra hno
      apply h0
      rw [uint32_and_low_mask_eq_zero_iff y hw]
      intro c hc
      cases hbc : bitAt32 y c
      · rfl
      · exact (hno ⟨c, hc, hbc⟩).elim
  have hex0 : ∃ c < 32, bitAt32 x c = true := by
    by_contra hno
    apply hx
    rw [uint32_eq_zero_iff_bitAt32]
    intro c hc
    cases hbc : bitAt32 x c
    · rfl
    · exact (hno ⟨c, hc, hbc⟩).elim
  have h1 := hstep x 0 (16 : UInt32) (0x0000FFFF : UInt32) (by decide) (by decide) (by decide)
    hex0 (fun c _ => by simp) (fun _ hc => by omega)
  set p1 := if (x &&& (0x0000FFFF : UInt32)) == 0 then (x >>> (16 : UInt32), 0 + 16) else (x, 0)
  have h2 := hstep p1.1 p1.2 (8 : UInt32) (0x000000FF : UInt32) (by decide) (by decide) h1.1
    h1.2.1 h1.2.2.1 h1.2.2.2
  set p2 := if (p1.1 &&& (0x000000FF : UInt32)) == 0 then (p1.1 >>> (8 : UInt32), p1.2 + 8) else (p1.1, p1.2)
  have h3 := hstep p2.1 p2.2 (4 : UInt32) (0x0000000F : UInt32) (by decide) (by decide) h2.1
    h2.2.1 h2.2.2.1 h2.2.2.2
  set p3 := if (p2.1 &&& (0x0000000F : UInt32)) == 0 then (p2.1 >>> (4 : UInt32), p2.2 + 4) else (p2.1, p2.2)
  have h4 := hstep p3.1 p3.2 (2 : UInt32) (0x00000003 : UInt32) (by decide) (by decide) h3.1
    h3.2.1 h3.2.2.1 h3.2.2.2
  set p4 := if (p3.1 &&& (0x00000003 : UInt32)) == 0 then (p3.1 >>> (2 : UInt32), p3.2 + 2) else (p3.1, p3.2)
  have h5 := hstep p4.1 p4.2 (1 : UInt32) (0x00000001 : UInt32) (by decide) (by decide) h4.1
    h4.2.1 h4.2.2.1 h4.2.2.2
  set p5 := if (p4.1 &&& (0x00000001 : UInt32)) == 0 then (p4.1 >>> (1 : UInt32), p4.2 + 1) else (p4.1, p4.2)
  have hres_eq : (if (p4.1 &&& (0x00000001 : UInt32)) == 0 then p4.2 + 1 else p4.2) = p5.2 := by
    dsimp only [p5]; split_ifs <;> rfl
  change (if (p4.1 &&& (0x00000001 : UInt32)) == 0 then p4.2 + 1 else p4.2) < 32 ∧ _ ∧ _
  rw [hres_eq]
  rcases h5.2.1 with ⟨c, hc1, hct⟩
  have hc0 : c = 0 := by
    have : (1 : UInt32).toNat = 1 := rfl
    omega
  subst hc0
  have hbit := (h5.2.2.1 0 (by decide)).symm.trans hct
  simp only [Nat.add_zero] at hbit
  have hle32 : p5.2 + 1 ≤ 32 := h5.1
  exact ⟨by omega, hbit, h5.2.2.2⟩

private lemma uint32_and_hi_mask_ne_zero_iff (x : UInt32) {w : Nat} (hw : w < 32) (h2w : 2 * w ≤ 32) :
    (x &&& ((((1 : UInt32) <<< UInt32.ofNat w) - 1) <<< UInt32.ofNat w)) ≠ 0 ↔
      ∃ c, w ≤ c ∧ c < 2 * w ∧ bitAt32 x c = true := by
  constructor
  · intro hne
    by_contra hno
    apply hne
    rw [uint32_eq_zero_iff_bitAt32]
    intro c _
    rw [bitAt32_and, bitAt32_shl_mask hw (by omega) hw]
    by_cases hcr : w ≤ c ∧ c < w + w
    · cases hbc : bitAt32 x c
      · simp
      · exact (hno ⟨c, hcr.1, by omega, hbc⟩).elim
    · simp [hcr]
  · rintro ⟨c, h1, h2, hct⟩ h0
    have hbit := congrArg (fun z => bitAt32 z c) h0
    rw [bitAt32_and, bitAt32_shl_mask hw (by omega) hw, bitAt32_zero, hct] at hbit
    have hcr : w ≤ c ∧ c < w + w := ⟨h1, by omega⟩
    simp [hcr] at hbit

/-- Exact specification of `msbIdx32`: for `x ≠ 0`, returns the largest set bit `< 32`. -/
theorem msbIdx32_spec {x : UInt32} (hx : x ≠ 0) :
    msbIdx32 x < 32 ∧ bitAt32 x (msbIdx32 x) = true ∧ ∀ c, msbIdx32 x < c → bitAt32 x c = false := by
  unfold msbIdx32
  have hne : (x == 0) = false := by simp [hx]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hstep : ∀ (y : UInt32) (n : Nat) (wU m : UInt32),
      wU.toNat < 32 → 2 * wU.toNat ≤ 32 →
      m = (((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1) <<< UInt32.ofNat wU.toNat →
      n + 2 * wU.toNat ≤ 32 →
      (∃ c < 2 * wU.toNat, bitAt32 y c = true) →
      (∀ c < 2 * wU.toNat, bitAt32 y c = bitAt32 x (n + c)) →
      (∀ c, n + 2 * wU.toNat ≤ c → bitAt32 x c = false) →
      let p := if (y &&& m) != 0 then (y >>> wU, n + wU.toNat) else (y, n)
      p.2 + wU.toNat ≤ 32 ∧
      (∃ c < wU.toNat, bitAt32 p.1 c = true) ∧
      (∀ c < wU.toNat, bitAt32 p.1 c = bitAt32 x (p.2 + c)) ∧
      (∀ c, p.2 + wU.toNat ≤ c → bitAt32 x c = false) := by
    intro y n wU m hw h2w_le hm h2w hex hshift habove
    subst hm
    by_cases h0 : (y &&& ((((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1) <<< UInt32.ofNat wU.toNat)) = 0
    · have hbne : ((y &&& ((((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1) <<< UInt32.ofNat wU.toNat)) != 0) = false := by
        simp only [bne_eq_false_iff_eq]; exact h0
      simp only [hbne, Bool.false_eq_true, ↓reduceIte]
      have hnohi : ∀ c, wU.toNat ≤ c → c < 2 * wU.toNat → bitAt32 y c = false := by
        intro c h1 h2
        cases hbc : bitAt32 y c
        · rfl
        · exact ((uint32_and_hi_mask_ne_zero_iff y hw h2w_le).mpr ⟨c, h1, h2, hbc⟩ h0).elim
      refine ⟨by omega, ?_, fun c hc => hshift c (by omega), ?_⟩
      · rcases hex with ⟨c, hc, hct⟩
        have hlt : c < wU.toNat := by
          by_contra hge; exact Bool.false_ne_true ((hnohi c (by omega) hc).symm.trans hct)
        exact ⟨c, hlt, hct⟩
      · intro c hc
        by_cases hhi : n + 2 * wU.toNat ≤ c
        · exact habove c hhi
        · have := hshift (c - n) (by omega)
          have heq : n + (c - n) = c := by omega
          rw [heq] at this; rw [← this]
          exact hnohi (c - n) (by omega) (by omega)
    · have hbne : ((y &&& ((((1 : UInt32) <<< UInt32.ofNat wU.toNat) - 1) <<< UInt32.ofNat wU.toNat)) != 0) = true := by
        simp only [bne_iff_ne, ne_eq]; exact h0
      simp only [hbne, ↓reduceIte]
      rcases (uint32_and_hi_mask_ne_zero_iff y hw h2w_le).mp h0 with ⟨c, h1, h2, hct⟩
      refine ⟨by omega, ?_, ?_, ?_⟩
      · refine ⟨c - wU.toNat, by omega, ?_⟩
        rw [bitAt32_shr y wU hw]
        have heq : c - wU.toNat + wU.toNat = c := by omega
        rwa [heq]
      · intro c' hc'
        rw [bitAt32_shr y wU hw, hshift (c' + wU.toNat) (by omega)]
        congr 1; omega
      · intro c' hc'; exact habove c' (by omega)
  have hex0 : ∃ c < 32, bitAt32 x c = true := by
    by_contra hno
    apply hx
    rw [uint32_eq_zero_iff_bitAt32]
    intro c hc
    cases hbc : bitAt32 x c
    · rfl
    · exact (hno ⟨c, hc, hbc⟩).elim
  have h1 := hstep x 0 (16 : UInt32) (0xFFFF0000 : UInt32) (by decide) (by decide) (by decide) (by decide)
    hex0 (fun c _ => by simp) (fun c hc => bitAt32_ge32 x (by have : (16 : UInt32).toNat = 16 := rfl; omega))
  set p1 := if (x &&& (0xFFFF0000 : UInt32)) != 0 then (x >>> (16 : UInt32), 0 + 16) else (x, 0)
  have h2 := hstep p1.1 p1.2 (8 : UInt32) (0x0000FF00 : UInt32) (by decide) (by decide) (by decide) h1.1
    h1.2.1 h1.2.2.1 h1.2.2.2
  set p2 := if (p1.1 &&& (0x0000FF00 : UInt32)) != 0 then (p1.1 >>> (8 : UInt32), p1.2 + 8) else (p1.1, p1.2)
  have h3 := hstep p2.1 p2.2 (4 : UInt32) (0x000000F0 : UInt32) (by decide) (by decide) (by decide) h2.1
    h2.2.1 h2.2.2.1 h2.2.2.2
  set p3 := if (p2.1 &&& (0x000000F0 : UInt32)) != 0 then (p2.1 >>> (4 : UInt32), p2.2 + 4) else (p2.1, p2.2)
  have h4 := hstep p3.1 p3.2 (2 : UInt32) (0x0000000C : UInt32) (by decide) (by decide) (by decide) h3.1
    h3.2.1 h3.2.2.1 h3.2.2.2
  set p4 := if (p3.1 &&& (0x0000000C : UInt32)) != 0 then (p3.1 >>> (2 : UInt32), p3.2 + 2) else (p3.1, p3.2)
  have h5 := hstep p4.1 p4.2 (1 : UInt32) (0x00000002 : UInt32) (by decide) (by decide) (by decide) h4.1
    h4.2.1 h4.2.2.1 h4.2.2.2
  set p5 := if (p4.1 &&& (0x00000002 : UInt32)) != 0 then (p4.1 >>> (1 : UInt32), p4.2 + 1) else (p4.1, p4.2)
  have hres_eq : (if (p4.1 &&& (0x00000002 : UInt32)) != 0 then p4.2 + 1 else p4.2) = p5.2 := by
    dsimp only [p5]; split_ifs <;> rfl
  change (if (p4.1 &&& (0x00000002 : UInt32)) != 0 then p4.2 + 1 else p4.2) < 32 ∧ _ ∧ _
  rw [hres_eq]
  rcases h5.2.1 with ⟨c, hc1, hct⟩
  have h1nat : (1 : UInt32).toNat = 1 := rfl
  have hc0 : c = 0 := by omega
  subst hc0
  have hbit := (h5.2.2.1 0 (by decide)).symm.trans hct
  simp only [Nat.add_zero] at hbit
  have hle32 : p5.2 + 1 ≤ 32 := h5.1
  have habv : ∀ c, p5.2 + 1 ≤ c → bitAt32 x c = false := h5.2.2.2
  exact ⟨by omega, hbit, fun c hc => habv c (by omega)⟩

private lemma uint32_decomp_lsb {x : UInt32} (hx : x ≠ 0) :
    ∃ q : Nat, q < 2 ^ (31 - lsbIdx32 x) ∧
      x.toNat = 2 ^ lsbIdx32 x + 2 ^ (lsbIdx32 x + 1) * q := by
  have hk := lsbIdx32_spec hx
  generalize lsbIdx32 x = k at hk ⊢
  have hmod : x.toNat % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp only [hi, decide_true, Bool.true_and]
      rw [← bitAt32_eq_testBit]; exact hk.2.2 i hi
    · simp [hi]
  have hdvd : 2 ^ k ∣ x.toNat := Nat.dvd_of_mod_eq_zero hmod
  rcases hdvd with ⟨m, hm⟩
  have hm_odd : m % 2 = 1 := by
    have hbit := hk.2.1
    rw [bitAt32_eq_testBit, hm, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at hbit
    rw [Nat.and_comm, Nat.and_one_is_mod] at hbit
    simp only [bne_iff_ne, ne_eq] at hbit
    omega
  have hx_eq : x.toNat = 2 ^ k + 2 ^ (k + 1) * (m / 2) := by
    set q := m / 2
    have hm_eq : m = 1 + 2 * q := by omega
    calc x.toNat = 2 ^ k * m := hm
      _ = 2 ^ k * (1 + 2 * q) := by rw [hm_eq]
      _ = 2 ^ k + 2 ^ (k + 1) * q := by rw [pow_succ]; ring
  refine ⟨m / 2, ?_, hx_eq⟩
  have hx_lt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hpow : 2 ^ 32 = 2 ^ (k + 1) * 2 ^ (31 - k) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 2 ^ (k + 1) * (m / 2) < 2 ^ (k + 1) * 2 ^ (31 - k) := by omega
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- `x &&& (x - 1)` clears the least significant set bit `lsbIdx32 x` and leaves all other bits intact. -/
theorem clearLsb_spec {x : UInt32} (hx : x ≠ 0) (c : Nat) :
    bitAt32 (x &&& (x - 1)) c = (bitAt32 x c && decide (c ≠ lsbIdx32 x)) := by
  have hk := lsbIdx32_spec hx
  rcases uint32_decomp_lsb hx with ⟨q, _, hx_eq⟩
  generalize lsbIdx32 x = k at hk hx_eq ⊢
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsub : (x - 1).toNat = (2 ^ k - 1) + 2 ^ (k + 1) * q := by
    have hge : (1 : UInt32).toNat ≤ x.toNat := by
      change 1 ≤ x.toNat; omega
    rw [UInt32.toNat_sub_of_le _ _ hge, hx_eq]
    change (2 ^ k + 2 ^ (k + 1) * q) - 1 = (2 ^ k - 1) + 2 ^ (k + 1) * q
    omega
  have hlt1 : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hlt2 : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
  rw [bitAt32_and, bitAt32_eq_testBit x c, bitAt32_eq_testBit (x - 1) c, hx_eq, hsub]
  rw [testBit_add_mul_two_pow _ _ (k + 1) c hlt1, testBit_add_mul_two_pow _ _ (k + 1) c hlt2]
  by_cases hlt : c < k + 1
  · simp only [hlt, ↓reduceIte, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hck : c = k
    · subst hck; simp
    · have hck' : c < k := by omega
      simp [hck, hck']
  · have hne : c ≠ k := by omega
    simp [hlt, hne]

/-- `x &&& (0 - x)` isolates strictly the single bit `lsbIdx32 x`. -/
theorem isolateLsb_spec {x : UInt32} (hx : x ≠ 0) :
    (x &&& ((0 : UInt32) - x)) = ((1 : UInt32) <<< UInt32.ofNat (lsbIdx32 x)) := by
  have hk := lsbIdx32_spec hx
  rcases uint32_decomp_lsb hx with ⟨q, hq, hx_eq⟩
  generalize lsbIdx32 x = k at hk hq hx_eq ⊢
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hneg : ((0 : UInt32) - x).toNat = 2 ^ k + 2 ^ (k + 1) * (2 ^ (31 - k) - 1 - q) := by
    have hneg_nat : ((0 : UInt32) - x).toNat = 2 ^ 32 - x.toNat := by
      have hx_pos : 0 < x.toNat := by rw [hx_eq]; omega
      have hx_lt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
      change (0 - x.toBitVec).toNat = 2 ^ 32 - x.toNat
      rw [BitVec.toNat_sub]
      have h0 : (0 : BitVec 32).toNat = 0 := rfl
      rw [h0, Nat.add_zero]
      change (2 ^ 32 - x.toNat) % 2 ^ 32 = 2 ^ 32 - x.toNat
      exact Nat.mod_eq_of_lt (by omega)
    rw [hneg_nat, hx_eq]
    have hpow : 2 ^ 32 = 2 ^ (k + 1) * 2 ^ (31 - k) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    have hmul : 2 ^ (k + 1) * (2 ^ (31 - k) - 1 - q) + 2 ^ (k + 1) * (q + 1) = 2 ^ 32 := by
      rw [← Nat.mul_add, hpow]; congr 1; omega
    have hexp : 2 ^ (k + 1) * (q + 1) = 2 ^ (k + 1) * q + 2 ^ k + 2 ^ k := by
      rw [Nat.mul_add, Nat.mul_one, h1]; ring
    omega
  rw [uint32_eq_iff_bitAt32]
  intro c hc
  have hlt1 : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [bitAt32_and, bitAt32_one_shl hk.1, bitAt32_eq_testBit x c,
    bitAt32_eq_testBit ((0 : UInt32) - x) c, hx_eq, hneg]
  rw [testBit_add_mul_two_pow _ _ (k + 1) c hlt1, testBit_add_mul_two_pow _ _ (k + 1) c hlt1]
  by_cases hlt : c < k + 1
  · simp only [hlt, ↓reduceIte, Nat.testBit_two_pow]
    by_cases hck : c = k
    · subst hck; simp
    · simp [hck, Ne.symm hck]
  · have hne : c ≠ k := by omega
    simp only [hlt, ↓reduceIte]
    set j := c - (k + 1)
    have hj : j < 31 - k := by omega
    have hcompl : (2 ^ (31 - k) - 1 - q).testBit j = !(q.testBit j) := by
      have hbit_sum : ∀ (m a b idx : Nat), idx < m → a + b = 2 ^ m - 1 →
          b.testBit idx = !(a.testBit idx) := by
        intro m a b idx hidx hab
        have hpos := Nat.two_pow_pos idx
        have hpow : 2 ^ m = 2 ^ idx * 2 ^ (m - idx) := by rw [← pow_add]; congr 1; omega
        have hdiv : (a / 2 ^ idx) + (b / 2 ^ idx) = 2 ^ (m - idx) - 1 := by
          have hrem : a % 2 ^ idx + b % 2 ^ idx = 2 ^ idx - 1 := by
            have h1 : (a + b) % 2 ^ idx = 2 ^ idx - 1 := by
              rw [hab, hpow]
              have hpos2 : 0 < 2 ^ (m - idx) := Nat.two_pow_pos _
              have hdec : 2 ^ idx * 2 ^ (m - idx) - 1 =
                  (2 ^ idx - 1) + 2 ^ idx * (2 ^ (m - idx) - 1) := by
                cases hq' : 2 ^ (m - idx) with
                | zero => omega
                | succ r => simp [Nat.mul_succ]; omega
              rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have ha_lt := Nat.mod_lt a hpos
            have hb_lt := Nat.mod_lt b hpos
            have hadd : (a % 2 ^ idx + b % 2 ^ idx) % 2 ^ idx = 2 ^ idx - 1 := by
              rw [← Nat.add_mod, h1]
            have hlt2 : a % 2 ^ idx + b % 2 ^ idx < 2 * 2 ^ idx := by omega
            by_cases hsum : a % 2 ^ idx + b % 2 ^ idx < 2 ^ idx
            · rwa [Nat.mod_eq_of_lt hsum] at hadd
            · have hsub : a % 2 ^ idx + b % 2 ^ idx = (a % 2 ^ idx + b % 2 ^ idx - 2 ^ idx) + 2 ^ idx := by omega
              have hmod2 : (a % 2 ^ idx + b % 2 ^ idx) % 2 ^ idx = a % 2 ^ idx + b % 2 ^ idx - 2 ^ idx := by
                conv_lhs => rw [hsub]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          have ha_eq := (Nat.div_add_mod a (2 ^ idx)).symm
          have hb_eq := (Nat.div_add_mod b (2 ^ idx)).symm
          have hmul : 2 ^ idx * (a / 2 ^ idx + b / 2 ^ idx) + (2 ^ idx - 1) = 2 ^ m - 1 := by
            linarith
          have hmul2 : 2 ^ idx * (2 ^ (m - idx) - 1) + (2 ^ idx - 1) = 2 ^ m - 1 := by
            rw [hpow]
            cases hq' : 2 ^ (m - idx) with
            | zero => have := Nat.two_pow_pos (m - idx); omega
            | succ r => simp [Nat.mul_succ]; omega
          exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
        have hodd : (a / 2 ^ idx + b / 2 ^ idx) % 2 = 1 := by
          rw [hdiv]
          have h2 : 2 ∣ 2 ^ (m - idx) := by
            cases hq' : m - idx with
            | zero => omega
            | succ r => rw [pow_succ]; exact dvd_mul_left 2 _
          rcases h2 with ⟨t, ht⟩
          have hpos2 : 0 < 2 ^ (m - idx) := Nat.two_pow_pos _
          omega
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hand : ∀ t : Nat, (1 &&& t) = t % 2 := fun t => by
          rw [Nat.and_comm]; exact Nat.and_one_is_mod t
        rw [hand, hand]
        have hmod_sum : (a / 2 ^ idx % 2 + b / 2 ^ idx % 2) % 2 = 1 := by
          rw [← Nat.add_mod]; exact hodd
        have ha2 : a / 2 ^ idx % 2 = 0 ∨ a / 2 ^ idx % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        have hb2 : b / 2 ^ idx % 2 = 0 ∨ b / 2 ^ idx % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
      exact hbit_sum (31 - k) q (2 ^ (31 - k) - 1 - q) j hj (by omega)
    rw [hcompl]
    cases q.testBit j <;> simp [hne]

/-! ### Overflow-free `Int64` Arithmetic Helpers -/

lemma int64_toInt_ofNat {n : Nat} (hn : n < 2 ^ 63) : (Int64.ofNat n).toInt = (n : Int) := by
  change (BitVec.ofNat 64 n).toInt = (n : Int)
  rw [BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hlt : 2 * n < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte]

lemma int64_toInt_add {x y : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

lemma int64_toInt_sub {x y : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

lemma int64_toInt_mul {x y : Int64}
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt * y.toInt) (hhi : x.toInt * y.toInt < 2 ^ 63) :
    (x * y).toInt = x.toInt * y.toInt := by
  rw [Int64.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

lemma int64_toInt_div {x y : Int64} (hy : y.toInt ≠ 0)
    (hno_ovf : ¬(x.toInt = -(2 ^ 63 : Int) ∧ y.toInt = -1)) :
    (x / y).toInt = x.toInt.tdiv y.toInt := by
  rw [Int64.toInt_div]
  have hx_lo : -(2 ^ 63 : Int) ≤ x.toInt := x.le_toInt
  have hx_hi : x.toInt < 2 ^ 63 := x.toInt_lt
  have hbound : -(2 ^ 63 : Int) ≤ x.toInt.tdiv y.toInt ∧ x.toInt.tdiv y.toInt < 2 ^ 63 := by
    by_cases hy1 : y.toInt = 1
    · rw [hy1, Int.tdiv_one]; exact ⟨hx_lo, hx_hi⟩
    · by_cases hym1 : y.toInt = -1
      · rw [hym1, Int.tdiv_neg, Int.tdiv_one]
        have : x.toInt ≠ -(2 ^ 63 : Int) := fun h => hno_ovf ⟨h, hym1⟩
        omega
      · have hy2 : 2 ≤ y.toInt.natAbs := by omega
        have hxabs : x.toInt.natAbs ≤ 2 ^ 63 := by omega
        have hnat : (x.toInt.tdiv y.toInt).natAbs ≤ 2 ^ 62 := by
          rw [Int.natAbs_tdiv]
          calc x.toInt.natAbs / y.toInt.natAbs ≤ x.toInt.natAbs / 2 := Nat.div_le_div_left hy2 (by omega)
            _ ≤ 2 ^ 63 / 2 := Nat.div_le_div_right hxabs
            _ = 2 ^ 62 := by decide
        omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

lemma int64_toInt_div_exact {x y : Int64} {q : Int}
    (hy : 0 < y.toInt) (hxq : x.toInt = q * y.toInt) :
    (x / y).toInt = q := by
  rw [int64_toInt_div (by omega) (by omega), hxq, Int.mul_tdiv_cancel _ (by omega)]

/-! ## §1B. `BitRow` Semantics, Lex Order, Dot Product, Pair Filters, `generateRows` & Blocks -/

/-- Well-formedness predicate for a `BitRow` representing a ternary vector in `{-1, 0, 1}^a`. -/
structure ValidBitRow (a : Nat) (br : BitRow) : Prop where
  ha : a ≤ 20
  disj : (br.pos &&& br.neg) = 0
  hiZero : ∀ c ≥ a, bitAt32 br.pos c = false ∧ bitAt32 br.neg c = false
  wtEq : br.wt = popcount32 (br.pos ||| br.neg)

/-- Integer coordinate `c` of a `BitRow` (`+1`, `-1`, or `0`). -/
def _root_.LonelyRunner.FastGenum.BitRow.vec (br : BitRow) (c : Nat) : Int :=
  if bitAt32 br.pos c then 1 else if bitAt32 br.neg c then -1 else 0

/-- Vector in `Fin a → ℤ` represented by `br`. -/
def _root_.LonelyRunner.FastGenum.BitRow.vecFin (br : BitRow) (a : Nat) : Fin a → Int :=
  fun c => br.vec c.1

lemma BitRow.entry_toInt (br : BitRow) {c : Nat} (hc : c < 32) :
    (br.entry c).toInt = br.vec c := by
  dsimp only [BitRow.entry, BitRow.vec]
  rw [uint32_and_one_shl_ne_zero hc, uint32_and_one_shl_ne_zero hc]
  cases bitAt32 br.pos c <;> cases bitAt32 br.neg c <;> decide

lemma ValidBitRow.pos_neg_disj {a : Nat} {br : BitRow} (h : ValidBitRow a br) (c : Nat) :
    ¬(bitAt32 br.pos c = true ∧ bitAt32 br.neg c = true) := by
  rintro ⟨hp, hn⟩
  have hbit := congrArg (fun z => bitAt32 z c) h.disj
  rw [bitAt32_and, bitAt32_zero, hp, hn] at hbit
  simp at hbit

lemma ValidBitRow.vec_eq_one_iff {a : Nat} {br : BitRow} (_ : ValidBitRow a br) (c : Nat) :
    br.vec c = 1 ↔ bitAt32 br.pos c = true := by
  unfold BitRow.vec; cases bitAt32 br.pos c <;> cases bitAt32 br.neg c <;> simp

lemma ValidBitRow.vec_eq_neg_one_iff {a : Nat} {br : BitRow} (h : ValidBitRow a br) (c : Nat) :
    br.vec c = -1 ↔ bitAt32 br.neg c = true := by
  unfold BitRow.vec
  cases hp : bitAt32 br.pos c <;> cases hn : bitAt32 br.neg c
  · simp
  · simp
  · simp
  · exact (h.pos_neg_disj c ⟨hp, hn⟩).elim

lemma ValidBitRow.vec_eq_zero_iff {a : Nat} {br : BitRow} (_ : ValidBitRow a br) (c : Nat) :
    br.vec c = 0 ↔ bitAt32 br.pos c = false ∧ bitAt32 br.neg c = false := by
  unfold BitRow.vec; cases bitAt32 br.pos c <;> cases bitAt32 br.neg c <;> simp

lemma ValidBitRow.vec_ternary {a : Nat} {br : BitRow} (_ : ValidBitRow a br) (c : Nat) :
    br.vec c = 1 ∨ br.vec c = -1 ∨ br.vec c = 0 := by
  unfold BitRow.vec; cases bitAt32 br.pos c <;> cases bitAt32 br.neg c <;> simp

lemma ValidBitRow.vec_natAbs_le_one {a : Nat} {br : BitRow} (h : ValidBitRow a br) (c : Nat) :
    (br.vec c).natAbs ≤ 1 := by
  rcases h.vec_ternary c with h1 | h1 | h1 <;> simp [h1]

lemma ValidBitRow.vec_eq_zero_of_ge {a : Nat} {br : BitRow} (h : ValidBitRow a br) {c : Nat} (hc : a ≤ c) :
    br.vec c = 0 :=
  (h.vec_eq_zero_iff c).mpr (h.hiZero c hc)

lemma ValidBitRow.supp_hiZero {a : Nat} {br : BitRow} (h : ValidBitRow a br) {c : Nat} (hc : a ≤ c) :
    bitAt32 br.supp c = false := by
  unfold BitRow.supp; rw [bitAt32_or, (h.hiZero c hc).1, (h.hiZero c hc).2]; rfl

lemma ValidBitRow.vec_ne_zero_iff {a : Nat} {br : BitRow} (h : ValidBitRow a br) (c : Nat) :
    br.vec c ≠ 0 ↔ bitAt32 br.supp c = true := by
  unfold BitRow.supp
  rw [bitAt32_or, ne_eq, h.vec_eq_zero_iff]
  cases bitAt32 br.pos c <;> cases bitAt32 br.neg c <;> simp

lemma ValidBitRow.wt_eq_sum_natAbs {a : Nat} {br : BitRow} (h : ValidBitRow a br) :
    br.wt.toNat = ∑ c : Fin a, (br.vec c.1).natAbs := by
  rw [h.wtEq]
  have hpop := popcount32_toNat_fin (br.pos ||| br.neg) (a := a) (by have := h.ha; omega)
    (fun c hc => h.supp_hiZero hc)
  rw [hpop, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c _
  change (if bitAt32 br.supp c.1 = true then 1 else 0) = (br.vec c.1).natAbs
  unfold BitRow.supp BitRow.vec
  rw [bitAt32_or]
  cases hp : bitAt32 br.pos c.1 <;> cases hn : bitAt32 br.neg c.1 <;> simp

lemma ValidBitRow.wt_eq_l1Weight {a : Nat} {br : BitRow} (h : ValidBitRow a br) :
    br.wt.toNat = l1Weight (br.vecFin a) := by
  rw [h.wt_eq_sum_natAbs]; rfl

lemma ValidBitRow.wt_le_a {a : Nat} {br : BitRow} (h : ValidBitRow a br) :
    br.wt.toNat ≤ a := by
  rw [h.wt_eq_sum_natAbs]
  calc ∑ c : Fin a, (br.vec c.1).natAbs ≤ ∑ _c : Fin a, 1 :=
        Finset.sum_le_sum fun c _ => h.vec_natAbs_le_one c.1
    _ = a := by simp

lemma ValidBitRow.dot_self_eq_wt {a : Nat} {br : BitRow} (h : ValidBitRow a br) :
    ∑ c : Fin a, br.vec c.1 * br.vec c.1 = (br.wt.toNat : Int) := by
  rw [h.wt_eq_sum_natAbs, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  rcases h.vec_ternary c.1 with h1 | h1 | h1 <;> simp [h1]

lemma ValidBitRow.ext {a : Nat} {r1 r2 : BitRow} (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2)
    (hvec : ∀ c < a, r1.vec c = r2.vec c) : r1 = r2 := by
  have hpos : r1.pos = r2.pos := by
    rw [uint32_eq_iff_bitAt32]; intro c _
    by_cases hca : c < a
    · have hv := hvec c hca
      cases hp1 : bitAt32 r1.pos c <;> cases hp2 : bitAt32 r2.pos c
      · rfl
      · exfalso; have := (h2.vec_eq_one_iff c).mpr hp2; rw [← hv, h1.vec_eq_one_iff] at this; rw [hp1] at this; exact Bool.false_ne_true this
      · exfalso; have := (h1.vec_eq_one_iff c).mpr hp1; rw [hv, h2.vec_eq_one_iff] at this; rw [hp2] at this; exact Bool.false_ne_true this
      · rfl
    · rw [(h1.hiZero c (by omega)).1, (h2.hiZero c (by omega)).1]
  have hneg : r1.neg = r2.neg := by
    rw [uint32_eq_iff_bitAt32]; intro c _
    by_cases hca : c < a
    · have hv := hvec c hca
      cases hn1 : bitAt32 r1.neg c <;> cases hn2 : bitAt32 r2.neg c
      · rfl
      · exfalso; have := (h2.vec_eq_neg_one_iff c).mpr hn2; rw [← hv, h1.vec_eq_neg_one_iff] at this; rw [hn1] at this; exact Bool.false_ne_true this
      · exfalso; have := (h1.vec_eq_neg_one_iff c).mpr hn1; rw [hv, h2.vec_eq_neg_one_iff] at this; rw [hn2] at this; exact Bool.false_ne_true this
      · rfl
    · rw [(h1.hiZero c (by omega)).2, (h2.hiZero c (by omega)).2]
  have hwt : r1.wt = r2.wt := by rw [h1.wtEq, h2.wtEq, hpos, hneg]
  cases r1; cases r2; simp_all

/-- Construct a `BitRow` from any `Fin a → Int` vector (encodes `+1` in `pos`, `-1` in `neg`). -/
def mkBitRow (a : Nat) (v : Fin a → Int) : BitRow :=
  let rec go (i : Nat) (p n : UInt32) : UInt32 × UInt32 :=
    if h : i < a then
      let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat i
      let vi := v ⟨i, h⟩
      if vi == 1 then go (i + 1) (p ||| bit) n
      else if vi == -1 then go (i + 1) p (n ||| bit)
      else go (i + 1) p n
    else (p, n)
  termination_by a - i
  let (p, n) := go 0 0 0
  { pos := p, neg := n, wt := popcount32 (p ||| n) }

lemma mkBitRow_spec {a : Nat} (ha : a ≤ 20) (v : Fin a → Int)
    (htern : ∀ c : Fin a, v c = 1 ∨ v c = -1 ∨ v c = 0) :
    ValidBitRow a (mkBitRow a v) ∧ ∀ c : Fin a, (mkBitRow a v).vec c.1 = v c := by
  have hgo : ∀ (i : Nat) (p n : UInt32) (hi : i ≤ a),
      (∀ c, bitAt32 p c = if hc : c < i then decide (v ⟨c, by omega⟩ = 1) else false) →
      (∀ c, bitAt32 n c = if hc : c < i then decide (v ⟨c, by omega⟩ = -1) else false) →
      let res := mkBitRow.go a v i p n
      (∀ c, bitAt32 res.1 c = if hc : c < a then decide (v ⟨c, hc⟩ = 1) else false) ∧
      (∀ c, bitAt32 res.2 c = if hc : c < a then decide (v ⟨c, hc⟩ = -1) else false) := by
    intro i
    induction hrem : a - i generalizing i with
    | zero =>
      intro p n hi hp hn
      have hia : i = a := by omega
      subst hia
      unfold mkBitRow.go
      simp only [lt_irrefl, ↓reduceDIte]
      exact ⟨hp, hn⟩
    | succ k ih =>
      intro p n hi hp hn
      have hlt : i < a := by omega
      unfold mkBitRow.go
      simp only [hlt, ↓reduceDIte]
      have hi32 : i < 32 := by omega
      by_cases hv1 : v ⟨i, hlt⟩ = 1
      · simp only [hv1, beq_self_eq_true, ↓reduceIte]
        apply ih (i + 1) (by omega) _ _ (by omega)
        · intro c; rw [bitAt32_or, hp c, bitAt32_one_shl hi32]
          by_cases hci : c < i
          · have hlt1 : c < i + 1 := by omega
            have hne : c ≠ i := by omega
            simp [hci, hlt1, hne]
          · by_cases hceq : c = i
            · subst hceq; simp [hv1]
            · have hge : ¬(c < i + 1) := by omega
              simp [hci, hceq, hge]
        · intro c; rw [hn c]
          by_cases hci : c < i
          · have hlt1 : c < i + 1 := by omega
            simp [hci, hlt1]
          · by_cases hceq : c = i
            · subst hceq; simp [hv1]
            · have hge : ¬(c < i + 1) := by omega
              simp [hci, hge]
      · have hbeq1 : (v ⟨i, hlt⟩ == 1) = false := beq_false_of_ne hv1
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        by_cases hvm1 : v ⟨i, hlt⟩ = -1
        · simp only [hvm1, beq_self_eq_true, ↓reduceIte]
          apply ih (i + 1) (by omega) _ _ (by omega)
          · intro c; rw [hp c]
            by_cases hci : c < i
            · have hlt1 : c < i + 1 := by omega
              simp [hci, hlt1]
            · by_cases hceq : c = i
              · subst hceq; simp [hvm1]
              · have hge : ¬(c < i + 1) := by omega
                simp [hci, hge]
          · intro c; rw [bitAt32_or, hn c, bitAt32_one_shl hi32]
            by_cases hci : c < i
            · have hlt1 : c < i + 1 := by omega
              have hne : c ≠ i := by omega
              simp [hci, hlt1, hne]
            · by_cases hceq : c = i
              · subst hceq; simp [hvm1]
              · have hge : ¬(c < i + 1) := by omega
                simp [hci, hceq, hge]
        · have hbeqm1 : (v ⟨i, hlt⟩ == -1) = false := beq_false_of_ne hvm1
          simp only [hbeqm1, Bool.false_eq_true, ↓reduceIte]
          apply ih (i + 1) (by omega) _ _ (by omega)
          · intro c; rw [hp c]
            by_cases hci : c < i
            · have hlt1 : c < i + 1 := by omega
              simp [hci, hlt1]
            · by_cases hceq : c = i
              · subst hceq; simp [hv1]
              · have hge : ¬(c < i + 1) := by omega
                simp [hci, hge]
          · intro c; rw [hn c]
            by_cases hci : c < i
            · have hlt1 : c < i + 1 := by omega
              simp [hci, hlt1]
            · by_cases hceq : c = i
              · subst hceq; simp [hvm1]
              · have hge : ¬(c < i + 1) := by omega
                simp [hci, hge]
  have hres := hgo 0 0 0 (by omega) (fun c => by simp [bitAt32_zero]) (fun c => by simp [bitAt32_zero])
  have hp : ∀ c, bitAt32 (mkBitRow a v).pos c = if hc : c < a then decide (v ⟨c, hc⟩ = 1) else false := hres.1
  have hn : ∀ c, bitAt32 (mkBitRow a v).neg c = if hc : c < a then decide (v ⟨c, hc⟩ = -1) else false := hres.2
  refine ⟨⟨ha, ?_, ?_, rfl⟩, ?_⟩
  · rw [uint32_eq_zero_iff_bitAt32]
    intro c _
    rw [bitAt32_and, hp c, hn c]
    split_ifs with hc
    · by_cases h1 : v ⟨c, hc⟩ = 1 <;> simp [h1]
    · simp
  · intro c hc
    have hna : ¬(c < a) := by omega
    simp [hp c, hn c, hna]
  · intro c
    unfold BitRow.vec
    rw [hp c.1, hn c.1]
    simp only [c.2, ↓reduceDIte]
    rcases htern c with h1 | h1 | h1 <;> simp [h1]

/-- Exact characterization of `BitRow.gt`: strict descending lexicographic order (`r1 >_lex r2`). -/
theorem BitRow.gt_iff {a : Nat} {r1 r2 : BitRow}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2) :
    r1.gt r2 = true ↔ ∃ c < a, (∀ j < c, r1.vec j = r2.vec j) ∧ r2.vec c < r1.vec c := by
  unfold BitRow.gt
  set diff : UInt32 := (r1.pos ^^^ r2.pos) ||| (r1.neg ^^^ r2.neg)
  have hdiff_bit : ∀ c, bitAt32 diff c = decide (r1.vec c ≠ r2.vec c) := by
    intro c
    dsimp only [diff]
    rw [bitAt32_or, bitAt32_xor, bitAt32_xor]
    unfold BitRow.vec
    cases hp1 : bitAt32 r1.pos c <;> cases hn1 : bitAt32 r1.neg c <;>
    cases hp2 : bitAt32 r2.pos c <;> cases hn2 : bitAt32 r2.neg c
    all_goals first
      | rfl
      | exact (h1.pos_neg_disj c ⟨hp1, hn1⟩).elim
      | exact (h2.pos_neg_disj c ⟨hp2, hn2⟩).elim
  by_cases hd0 : diff = 0
  · have hbeq : (diff == 0) = true := beq_iff_eq.mpr hd0
    simp only [hbeq, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c hca _
    have hbit := congrArg (fun z => bitAt32 z c) hd0
    rw [hdiff_bit c, bitAt32_zero] at hbit
    have heq : r1.vec c = r2.vec c := by
      by_contra hne; simp [hne] at hbit
    omega
  · have hbeq : (diff == 0) = false := beq_false_of_ne hd0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hlsb := isolateLsb_spec hd0
    have hspec := lsbIdx32_spec hd0
    generalize hk : lsbIdx32 diff = k at hspec hlsb
    rw [hlsb, uint32_and_one_shl_ne_zero hspec.1, uint32_and_one_shl_ne_zero hspec.1]
    have hka : k < a := by
      by_contra hge
      have hbit := hspec.2.1
      rw [hdiff_bit k, h1.vec_eq_zero_of_ge (by omega), h2.vec_eq_zero_of_ge (by omega)] at hbit
      simp at hbit
    have hagree : ∀ j < k, r1.vec j = r2.vec j := by
      intro j hj
      have hbit := hspec.2.2 j hj
      rw [hdiff_bit j] at hbit
      by_contra hne; simp [hne] at hbit
    have hne_k : r1.vec k ≠ r2.vec k := by
      have hbit := hspec.2.1
      rw [hdiff_bit k] at hbit
      exact of_decide_eq_true hbit
    have hcmp : (bitAt32 r1.pos k || bitAt32 r2.neg k) = true ↔ r2.vec k < r1.vec k := by
      unfold BitRow.vec at hne_k ⊢
      cases hp1 : bitAt32 r1.pos k <;> cases hn1 : bitAt32 r1.neg k <;>
      cases hp2 : bitAt32 r2.pos k <;> cases hn2 : bitAt32 r2.neg k
      all_goals first
        | (simp [hp1, hn1, hp2, hn2] at hne_k; done)
        | decide
        | exact (h2.pos_neg_disj k ⟨hp2, hn2⟩).elim
    rw [hcmp]
    constructor
    · intro hlt; exact ⟨k, hka, hagree, hlt⟩
    · rintro ⟨c, _, hc_agree, hc_lt⟩
      have hck : c = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1' | h2'
        · exact ne_of_lt hc_lt (hagree c h1').symm
        · exact hne_k (hc_agree k h2')
      rwa [← hck]

lemma BitRow.gt_irrefl {a : Nat} {r : BitRow} (h : ValidBitRow a r) : r.gt r = false := by
  cases hgt : r.gt r
  · rfl
  · exfalso
    rcases (BitRow.gt_iff h h).mp hgt with ⟨c, _, _, hlt⟩
    omega

lemma BitRow.gt_trans {a : Nat} {r1 r2 r3 : BitRow}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2) (h3 : ValidBitRow a r3)
    (h12 : r1.gt r2 = true) (h23 : r2.gt r3 = true) : r1.gt r3 = true := by
  rw [BitRow.gt_iff h1 h3]
  rcases (BitRow.gt_iff h1 h2).mp h12 with ⟨c1, hc1a, ha1, hlt1⟩
  rcases (BitRow.gt_iff h2 h3).mp h23 with ⟨c2, hc2a, ha2, hlt2⟩
  rcases lt_trichotomy c1 c2 with hlt | heq | hgt
  · refine ⟨c1, hc1a, fun j hj => (ha1 j hj).trans (ha2 j (by omega)), ?_⟩
    rw [← ha2 c1 hlt]; exact hlt1
  · subst heq
    exact ⟨c1, hc1a, fun j hj => (ha1 j hj).trans (ha2 j hj), lt_trans hlt2 hlt1⟩
  · refine ⟨c2, hc2a, fun j hj => (ha1 j (by omega)).trans (ha2 j hj), ?_⟩
    rw [ha1 c2 hgt]; exact hlt2

/-- Exact characterization of `BitRow.sortedDescOnMask`: entries on `mask` are nonincreasing (`+1 ≥ 0 ≥ -1`). -/
theorem BitRow.sortedDescOnMask_iff {a : Nat} {br : BitRow} {mask : UInt32}
    (h : ValidBitRow a br) (hmask : ∀ c ≥ a, bitAt32 mask c = false) :
    br.sortedDescOnMask mask = true ↔
      ∀ i j, i < j → bitAt32 mask i = true → bitAt32 mask j = true → br.vec j ≤ br.vec i := by
  unfold BitRow.sortedDescOnMask
  set p := br.pos &&& mask
  set zn := mask &&& (~~~p)
  set n := br.neg &&& mask
  set z := zn &&& (~~~n)
  have hp_bit : ∀ c, bitAt32 p c = (bitAt32 mask c && decide (br.vec c = 1)) := by
    intro c; dsimp only [p]; rw [bitAt32_and]
    cases hm : bitAt32 mask c <;> cases hp : bitAt32 br.pos c <;> simp [h.vec_eq_one_iff, hp]
  have hzn_bit : ∀ c, bitAt32 zn c = (bitAt32 mask c && decide (br.vec c ≤ 0)) := by
    intro c
    by_cases hc32 : c < 32
    · dsimp only [zn]; rw [bitAt32_and, bitAt32_compl p hc32, hp_bit c]
      rcases h.vec_ternary c with hv | hv | hv <;> simp [hv]
    · rw [bitAt32_ge32 zn (by omega), bitAt32_ge32 mask (by omega)]; rfl
  have hn_bit : ∀ c, bitAt32 n c = (bitAt32 mask c && decide (br.vec c = -1)) := by
    intro c; dsimp only [n]; rw [bitAt32_and]
    cases hm : bitAt32 mask c <;> cases hn : bitAt32 br.neg c <;> simp [h.vec_eq_neg_one_iff, hn]
  have hz_bit : ∀ c, bitAt32 z c = (bitAt32 mask c && decide (br.vec c = 0)) := by
    intro c
    by_cases hc32 : c < 32
    · dsimp only [z]; rw [bitAt32_and, bitAt32_compl n hc32, hzn_bit c, hn_bit c]
      rcases h.vec_ternary c with hv | hv | hv <;> simp [hv]
    · rw [bitAt32_ge32 z (by omega), bitAt32_ge32 mask (by omega)]; rfl
  have hcond1 : (p != 0 && zn != 0 && decide (msbIdx32 p > lsbIdx32 zn)) = true ↔
      ∃ i j, i < j ∧ bitAt32 mask i = true ∧ bitAt32 mask j = true ∧ br.vec i ≤ 0 ∧ br.vec j = 1 := by
    constructor
    · intro h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h1
      rcases h1 with ⟨⟨hp0, hzn0⟩, hgt⟩
      have hmsb := msbIdx32_spec hp0
      have hlsb := lsbIdx32_spec hzn0
      have hpb := hmsb.2.1; rw [hp_bit] at hpb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpb
      have hzb := hlsb.2.1; rw [hzn_bit] at hzb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hzb
      exact ⟨lsbIdx32 zn, msbIdx32 p, hgt, hzb.1, hpb.1, hzb.2, hpb.2⟩
    · rintro ⟨i, j, hij, hmi, hmj, hvi, hvj⟩
      have hpj : bitAt32 p j = true := by rw [hp_bit]; simp [hmj, hvj]
      have hzni : bitAt32 zn i = true := by rw [hzn_bit]; simp [hmi, hvi]
      have hp0 : p ≠ 0 := fun h0 => by rw [h0, bitAt32_zero] at hpj; exact Bool.false_ne_true hpj
      have hzn0 : zn ≠ 0 := fun h0 => by rw [h0, bitAt32_zero] at hzni; exact Bool.false_ne_true hzni
      have hle_j : j ≤ msbIdx32 p := by
        by_contra hlt; have := (msbIdx32_spec hp0).2.2 j (by omega); rw [hpj] at this; exact Bool.false_ne_true this.symm
      have hge_i : lsbIdx32 zn ≤ i := by
        by_contra hlt; have := (lsbIdx32_spec hzn0).2.2 i (by omega); rw [hzni] at this; exact Bool.false_ne_true this.symm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨⟨hp0, hzn0⟩, by omega⟩
  have hcond2 : (z != 0 && n != 0 && decide (msbIdx32 z > lsbIdx32 n)) = true ↔
      ∃ i j, i < j ∧ bitAt32 mask i = true ∧ bitAt32 mask j = true ∧ br.vec i = -1 ∧ br.vec j = 0 := by
    constructor
    · intro h2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨hz0, hn0⟩, hgt⟩
      have hmsb := msbIdx32_spec hz0
      have hlsb := lsbIdx32_spec hn0
      have hzb := hmsb.2.1; rw [hz_bit] at hzb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hzb
      have hnb := hlsb.2.1; rw [hn_bit] at hnb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnb
      exact ⟨lsbIdx32 n, msbIdx32 z, hgt, hnb.1, hzb.1, hnb.2, hzb.2⟩
    · rintro ⟨i, j, hij, hmi, hmj, hvi, hvj⟩
      have hzj : bitAt32 z j = true := by rw [hz_bit]; simp [hmj, hvj]
      have hni : bitAt32 n i = true := by rw [hn_bit]; simp [hmi, hvi]
      have hz0 : z ≠ 0 := fun h0 => by rw [h0, bitAt32_zero] at hzj; exact Bool.false_ne_true hzj
      have hn0 : n ≠ 0 := fun h0 => by rw [h0, bitAt32_zero] at hni; exact Bool.false_ne_true hni
      have hle_j : j ≤ msbIdx32 z := by
        by_contra hlt; have := (msbIdx32_spec hz0).2.2 j (by omega); rw [hzj] at this; exact Bool.false_ne_true this.symm
      have hge_i : lsbIdx32 n ≤ i := by
        by_contra hlt; have := (lsbIdx32_spec hn0).2.2 i (by omega); rw [hni] at this; exact Bool.false_ne_true this.symm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨⟨hz0, hn0⟩, by omega⟩
  have _ := hmask
  change (if (p != 0 && zn != 0 && decide (msbIdx32 p > lsbIdx32 zn)) = true then false
    else if (z != 0 && n != 0 && decide (msbIdx32 z > lsbIdx32 n)) = true then false else true) = true ↔ _
  cases hc1 : (p != 0 && zn != 0 && decide (msbIdx32 p > lsbIdx32 zn))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc2 : (z != 0 && n != 0 && decide (msbIdx32 z > lsbIdx32 n))
    · simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
      intro i j hij hmi hmj
      by_contra hlt
      push Not at hlt
      rcases h.vec_ternary i with hvi | hvi | hvi <;> rcases h.vec_ternary j with hvj | hvj | hvj
      all_goals try omega
      · have := hcond1.mpr ⟨i, j, hij, hmi, hmj, by omega, hvj⟩; rw [hc1] at this; exact Bool.false_ne_true this
      · have := hcond2.mpr ⟨i, j, hij, hmi, hmj, hvi, hvj⟩; rw [hc2] at this; exact Bool.false_ne_true this
      · have := hcond1.mpr ⟨i, j, hij, hmi, hmj, by omega, hvj⟩; rw [hc1] at this; exact Bool.false_ne_true this
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_forall, not_le]
      rcases hcond2.mp hc2 with ⟨i, j, hij, hmi, hmj, hvi, hvj⟩
      exact ⟨i, j, hij, hmi, hmj, by omega⟩
  · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_forall, not_le]
    rcases hcond1.mp hc1 with ⟨i, j, hij, hmi, hmj, hvi, hvj⟩
    exact ⟨i, j, hij, hmi, hmj, by omega⟩

/-- Exact specification of `BitRow.dotInt64`: computes `∑ c : Fin a, br.vec c * u[base + c]`
without `Int64` overflow whenever `a * M < 2 ^ 62`. -/
theorem BitRow.dotInt64_spec {a : Nat} {br : BitRow} (h : ValidBitRow a br)
    {u : Array Int64} {base M : Nat} (hbase : base + a ≤ u.size)
    (hM : ∀ c < a, (u[base + c]!).toInt.natAbs ≤ M) (hbound : a * M < 2 ^ 62) :
    (br.dotInt64 u base).toInt = ∑ c : Fin a, br.vec c.1 * (u[base + c.1]!).toInt := by
  have ha20 : a ≤ 20 := h.ha
  have hloopPos : ∀ (fuel : Nat) (p : UInt32) (acc : Int64),
      (∀ c ≥ a, bitAt32 p c = false) →
      (popcount32 p).toNat ≤ fuel →
      acc.toInt.natAbs + (popcount32 p).toNat * M < 2 ^ 63 →
      (BitRow.dotInt64.loopPos u base p acc fuel).toInt =
        acc.toInt + ∑ c : Fin a, if bitAt32 p c.1 then (u[base + c.1]!).toInt else 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro p acc hhi hpc _
      have hp0 : p = 0 := by
        rw [uint32_eq_zero_iff_bitAt32]
        intro c hc
        by_cases hca : c < a
        · have hpop := popcount32_toNat_fin p (a := a) (by omega) hhi
          have hcard0 : (Finset.univ.filter fun j : Fin a => bitAt32 p j.1).card = 0 := by omega
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
          have hfalse := hcard0 (Finset.mem_univ ⟨c, hca⟩)
          exact Bool.eq_false_iff.mpr hfalse
        · exact hhi c (by omega)
      subst hp0
      unfold BitRow.dotInt64.loopPos
      simp [bitAt32_zero]
    | succ f ih =>
      intro p acc hhi hpc hlim
      unfold BitRow.dotInt64.loopPos
      by_cases hp0 : p = 0
      · subst hp0; simp [bitAt32_zero]
      · have hbeq : (p == 0) = false := beq_false_of_ne hp0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hspec := lsbIdx32_spec hp0
        generalize hk_eq : lsbIdx32 p = k at hspec ⊢
        have hka : k < a := by
          by_contra hge; have := hhi k (by omega); rw [hspec.2.1] at this; exact Bool.false_ne_true this.symm
        set p' := p &&& (p - 1)
        have hp'_hi : ∀ c ≥ a, bitAt32 p' c = false := by
          intro c hc; rw [clearLsb_spec hp0 c, hhi c hc]; rfl
        have hfilt_eq : (Finset.univ.filter fun c : Fin a => bitAt32 p' c.1) =
            (Finset.univ.filter fun c : Fin a => bitAt32 p c.1).erase ⟨k, hka⟩ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
          rw [clearLsb_spec hp0 c.1, hk_eq]
          constructor
          · intro hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact ⟨fun h => hb.2 (congrArg Fin.val h), hb.1⟩
          · rintro ⟨hne, hb⟩
            have hne' : c.1 ≠ k := fun h => hne (Fin.ext h)
            simp [hb, hne']
        have hmem_k : ⟨k, hka⟩ ∈ (Finset.univ.filter fun c : Fin a => bitAt32 p c.1) := by
          simp [hspec.2.1]
        have hpc' : (popcount32 p').toNat + 1 = (popcount32 p).toNat := by
          rw [popcount32_toNat_fin p' (a := a) (by omega) hp'_hi,
              popcount32_toNat_fin p (a := a) (by omega) hhi, hfilt_eq]
          exact Finset.card_erase_add_one hmem_k
        have huk : (u[base + k]!).toInt.natAbs ≤ M := hM k hka
        have hadd_ovf : -(2 ^ 63 : Int) ≤ acc.toInt + (u[base + k]!).toInt ∧
            acc.toInt + (u[base + k]!).toInt < 2 ^ 63 := by
          have : acc.toInt.natAbs + M < 2 ^ 63 := by
            have h1 : 1 * M ≤ (popcount32 p).toNat * M := Nat.mul_le_mul_right M (by omega)
            omega
          omega
        have hacc' : (acc + u[base + k]!).toInt = acc.toInt + (u[base + k]!).toInt :=
          int64_toInt_add hadd_ovf.1 hadd_ovf.2
        have hlim' : (acc + u[base + k]!).toInt.natAbs + (popcount32 p').toNat * M < 2 ^ 63 := by
          rw [hacc']
          have htri : (acc.toInt + (u[base + k]!).toInt).natAbs ≤ acc.toInt.natAbs + M := by omega
          have hmul : (popcount32 p).toNat * M = (popcount32 p').toNat * M + M := by
            rw [← hpc', Nat.add_mul, Nat.one_mul]
          omega
        rw [ih p' (acc + u[base + k]!) hp'_hi (by omega) hlim', hacc']
        have hsum_split :
            (∑ c : Fin a, if bitAt32 p c.1 then (u[base + c.1]!).toInt else 0) =
            (u[base + k]!).toInt + ∑ c : Fin a, if bitAt32 p' c.1 then (u[base + c.1]!).toInt else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt_eq,
            ← Finset.add_sum_erase _ _ hmem_k]
        rw [hsum_split]; ring
  have hloopNeg : ∀ (fuel : Nat) (n : UInt32) (acc : Int64),
      (∀ c ≥ a, bitAt32 n c = false) →
      (popcount32 n).toNat ≤ fuel →
      acc.toInt.natAbs + (popcount32 n).toNat * M < 2 ^ 63 →
      (BitRow.dotInt64.loopNeg u base n acc fuel).toInt =
        acc.toInt - ∑ c : Fin a, if bitAt32 n c.1 then (u[base + c.1]!).toInt else 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro n acc hhi hpc _
      have hn0 : n = 0 := by
        rw [uint32_eq_zero_iff_bitAt32]
        intro c hc
        by_cases hca : c < a
        · have hpop := popcount32_toNat_fin n (a := a) (by omega) hhi
          have hcard0 : (Finset.univ.filter fun j : Fin a => bitAt32 n j.1).card = 0 := by omega
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
          exact Bool.eq_false_iff.mpr (hcard0 (Finset.mem_univ ⟨c, hca⟩))
        · exact hhi c (by omega)
      subst hn0
      unfold BitRow.dotInt64.loopNeg
      simp [bitAt32_zero]
    | succ f ih =>
      intro n acc hhi hpc hlim
      unfold BitRow.dotInt64.loopNeg
      by_cases hn0 : n = 0
      · subst hn0; simp [bitAt32_zero]
      · have hbeq : (n == 0) = false := beq_false_of_ne hn0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hspec := lsbIdx32_spec hn0
        generalize hk_eq : lsbIdx32 n = k at hspec ⊢
        have hka : k < a := by
          by_contra hge; have := hhi k (by omega); rw [hspec.2.1] at this; exact Bool.false_ne_true this.symm
        set n' := n &&& (n - 1)
        have hn'_hi : ∀ c ≥ a, bitAt32 n' c = false := by
          intro c hc; rw [clearLsb_spec hn0 c, hhi c hc]; rfl
        have hfilt_eq : (Finset.univ.filter fun c : Fin a => bitAt32 n' c.1) =
            (Finset.univ.filter fun c : Fin a => bitAt32 n c.1).erase ⟨k, hka⟩ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
          rw [clearLsb_spec hn0 c.1, hk_eq]
          constructor
          · intro hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact ⟨fun h => hb.2 (congrArg Fin.val h), hb.1⟩
          · rintro ⟨hne, hb⟩
            have hne' : c.1 ≠ k := fun h => hne (Fin.ext h)
            simp [hb, hne']
        have hmem_k : ⟨k, hka⟩ ∈ (Finset.univ.filter fun c : Fin a => bitAt32 n c.1) := by
          simp [hspec.2.1]
        have hpc' : (popcount32 n').toNat + 1 = (popcount32 n).toNat := by
          rw [popcount32_toNat_fin n' (a := a) (by omega) hn'_hi,
              popcount32_toNat_fin n (a := a) (by omega) hhi, hfilt_eq]
          exact Finset.card_erase_add_one hmem_k
        have huk : (u[base + k]!).toInt.natAbs ≤ M := hM k hka
        have hsub_ovf : -(2 ^ 63 : Int) ≤ acc.toInt - (u[base + k]!).toInt ∧
            acc.toInt - (u[base + k]!).toInt < 2 ^ 63 := by
          have : acc.toInt.natAbs + M < 2 ^ 63 := by
            have h1 : 1 * M ≤ (popcount32 n).toNat * M := Nat.mul_le_mul_right M (by omega)
            omega
          omega
        have hacc' : (acc - u[base + k]!).toInt = acc.toInt - (u[base + k]!).toInt :=
          int64_toInt_sub hsub_ovf.1 hsub_ovf.2
        have hlim' : (acc - u[base + k]!).toInt.natAbs + (popcount32 n').toNat * M < 2 ^ 63 := by
          rw [hacc']
          have htri : (acc.toInt - (u[base + k]!).toInt).natAbs ≤ acc.toInt.natAbs + M := by omega
          have hmul : (popcount32 n).toNat * M = (popcount32 n').toNat * M + M := by
            rw [← hpc', Nat.add_mul, Nat.one_mul]
          omega
        rw [ih n' (acc - u[base + k]!) hn'_hi (by omega) hlim', hacc']
        have hsum_split :
            (∑ c : Fin a, if bitAt32 n c.1 then (u[base + c.1]!).toInt else 0) =
            (u[base + k]!).toInt + ∑ c : Fin a, if bitAt32 n' c.1 then (u[base + c.1]!).toInt else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt_eq,
            ← Finset.add_sum_erase _ _ hmem_k]
        rw [hsum_split]; ring
  have hpos_le : (popcount32 br.pos).toNat ≤ a := by
    rw [popcount32_toNat_fin br.pos (a := a) (by omega) (fun c hc => (h.hiZero c hc).1)]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hneg_le : (popcount32 br.neg).toNat ≤ a := by
    rw [popcount32_toNat_fin br.neg (a := a) (by omega) (fun c hc => (h.hiZero c hc).2)]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h0_zero : (0 : Int64).toInt = 0 := rfl
  have hs1 : (BitRow.dotInt64.loopPos u base br.pos 0 24).toInt =
      ∑ c : Fin a, if bitAt32 br.pos c.1 then (u[base + c.1]!).toInt else 0 := by
    have hp_mul : (popcount32 br.pos).toNat * M ≤ a * M := Nat.mul_le_mul_right M hpos_le
    rw [hloopPos 24 br.pos 0 (fun c hc => (h.hiZero c hc).1) (by omega) (by rw [h0_zero]; omega),
      h0_zero, zero_add]
  have hs1_abs : (BitRow.dotInt64.loopPos u base br.pos 0 24).toInt.natAbs ≤ a * M := by
    rw [hs1]
    have htri : (∑ c : Fin a, if bitAt32 br.pos c.1 then (u[base + c.1]!).toInt else 0).natAbs ≤
        ∑ c : Fin a, (if bitAt32 br.pos c.1 then (u[base + c.1]!).toInt else 0).natAbs := by
      have h1 : |(∑ c : Fin a, if bitAt32 br.pos c.1 then (u[base + c.1]!).toInt else 0)| ≤
          ∑ c : Fin a, |if bitAt32 br.pos c.1 then (u[base + c.1]!).toInt else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      zify; simpa using h1
    calc _ ≤ ∑ c : Fin a, (if bitAt32 br.pos c.1 then (u[base + c.1]!).toInt else 0).natAbs := htri
      _ ≤ ∑ _c : Fin a, M := Finset.sum_le_sum fun c _ => by
            split_ifs
            · exact hM c.1 c.2
            · simp
      _ = a * M := by simp
  have hn_mul : (popcount32 br.neg).toNat * M ≤ a * M := Nat.mul_le_mul_right M hneg_le
  have _ := hbase
  unfold BitRow.dotInt64
  rw [hloopNeg 24 br.neg _ (fun c hc => (h.hiZero c hc).2) (by omega) (by omega), hs1,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold BitRow.vec
  cases hp : bitAt32 br.pos c.1 <;> cases hn : bitAt32 br.neg c.1
  · simp
  · simp
  · simp
  · exact (h.pos_neg_disj c.1 ⟨hp, hn⟩).elim

/-! ### Pairwise Filters (`pairOk`, `ternarySumSigned`, `pairOkOddMin`, `buildPairs23`) -/

private lemma ternary_half_sum_exists {a : Nat} {r1 r2 : BitRow}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2)
    (hsupp : (r1.pos ||| r1.neg) = (r2.pos ||| r2.neg))
    (hodd : Odd r1.wt.toNat) (hne_pos : r1.vecFin a ≠ r2.vecFin a)
    (hne_neg : r1.vecFin a ≠ -r2.vecFin a) :
    ∃ x : Fin a → Int,
      (∀ c, x c = 1 ∨ x c = -1 ∨ x c = 0) ∧
      Odd (l1Weight x) ∧ 0 < l1Weight x ∧ l1Weight x < r1.wt.toNat ∧
      (∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1 ∨
            (∀ d, (2 : Int) * x d = r1.vec d.1 - r2.vec d.1)) := by
  -- Define `u = (r1 + r2)/2` and `v = (r1 - r2)/2` coordinatewise: since `supp(r1) = supp(r2)`,
  -- every nonzero coordinate has `r1 c = ± r2 c`, so `u` and `v` are disjoint ternary vectors
  -- summing to `r1` with `wt(u) + wt(v) = wt(r1)` (odd!), both nonzero (since `r1 ≠ ± r2`)!
  let u : Fin a → Int := fun c => if r1.vec c.1 = r2.vec c.1 then r1.vec c.1 else 0
  let v : Fin a → Int := fun c => if r1.vec c.1 = -r2.vec c.1 then r1.vec c.1 else 0
  have hsupp_eq : ∀ c : Fin a, r1.vec c.1 ≠ 0 ↔ r2.vec c.1 ≠ 0 := by
    intro c
    rw [h1.vec_ne_zero_iff, h2.vec_ne_zero_iff]
    change bitAt32 (r1.pos ||| r1.neg) c.1 = true ↔ bitAt32 (r2.pos ||| r2.neg) c.1 = true
    rw [hsupp]
  have hu2 : ∀ c : Fin a, (2 : Int) * u c = r1.vec c.1 + r2.vec c.1 := by
    intro c; dsimp only [u]
    have hs := hsupp_eq c
    rcases h1.vec_ternary c.1 with h1v | h1v | h1v <;> rcases h2.vec_ternary c.1 with h2v | h2v | h2v
    all_goals simp [h1v, h2v] at hs ⊢
  have hv2 : ∀ c : Fin a, (2 : Int) * v c = r1.vec c.1 - r2.vec c.1 := by
    intro c; dsimp only [v]
    have hs := hsupp_eq c
    rcases h1.vec_ternary c.1 with h1v | h1v | h1v <;> rcases h2.vec_ternary c.1 with h2v | h2v | h2v
    all_goals simp [h1v, h2v] at hs ⊢
  have hu_tern : ∀ c : Fin a, u c = 1 ∨ u c = -1 ∨ u c = 0 := by
    intro c; dsimp only [u]; split_ifs
    · exact h1.vec_ternary c.1
    · right; right; rfl
  have hv_tern : ∀ c : Fin a, v c = 1 ∨ v c = -1 ∨ v c = 0 := by
    intro c; dsimp only [v]; split_ifs
    · exact h1.vec_ternary c.1
    · right; right; rfl
  have hsum_wt : l1Weight u + l1Weight v = r1.wt.toNat := by
    rw [h1.wt_eq_sum_natAbs]
    unfold l1Weight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _; dsimp only [u, v]
    have hs := hsupp_eq c
    rcases h1.vec_ternary c.1 with h1v | h1v | h1v <;> rcases h2.vec_ternary c.1 with h2v | h2v | h2v
    all_goals simp [h1v, h2v] at hs ⊢
  have hu_pos : 0 < l1Weight u := by
    by_contra h0
    have hz : l1Weight u = 0 := by omega
    apply hne_neg; funext c
    have huc : (u c).natAbs = 0 := by
      have hle : (u c).natAbs ≤ ∑ d : Fin a, (u d).natAbs :=
        Finset.single_le_sum (f := fun d : Fin a => (u d).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      change ∑ d : Fin a, (u d).natAbs = 0 at hz; omega
    have hu0 : u c = 0 := Int.natAbs_eq_zero.mp huc
    have h2u := hu2 c; rw [hu0] at h2u
    change r1.vec c.1 = -r2.vec c.1; omega
  have hv_pos : 0 < l1Weight v := by
    by_contra h0
    have hz : l1Weight v = 0 := by omega
    apply hne_pos; funext c
    have hvc : (v c).natAbs = 0 := by
      have hle : (v c).natAbs ≤ ∑ d : Fin a, (v d).natAbs :=
        Finset.single_le_sum (f := fun d : Fin a => (v d).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      change ∑ d : Fin a, (v d).natAbs = 0 at hz; omega
    have hv0 : v c = 0 := Int.natAbs_eq_zero.mp hvc
    have h2v := hv2 c; rw [hv0] at h2v
    change r1.vec c.1 = r2.vec c.1; omega
  rcases Nat.even_or_odd (l1Weight u) with heu | hou
  · have hov : Odd (l1Weight v) := by
      rcases heu with ⟨k, hk⟩; rcases hodd with ⟨m, hm⟩
      exact ⟨m - k, by omega⟩
    exact ⟨v, hv_tern, hov, hv_pos, by omega, fun _ => Or.inr hv2⟩
  · exact ⟨u, hu_tern, hou, hu_pos, by omega, fun c => Or.inl (hu2 c)⟩

/-- Exact necessity of `BitRow.pairOk`: if `r1, r2` are linearly independent odd-weight rows
such that `span_ℚ(r1, r2)` has no nonzero ternary vector of weight `≤ 2` and no odd ternary
vector of weight `< r1.wt`, then `r1.pairOk r2 = true`. -/
theorem BitRow.pairOk_necessary {a : Nat} {r1 r2 : BitRow}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2)
    (hodd1 : Odd r1.wt.toNat)
    (hne_pos : r1.vecFin a ≠ r2.vecFin a) (hne_neg : r1.vecFin a ≠ -r2.vecFin a)
    (hno2 : ∀ (x : Fin a → Int), (∀ c, x c = 1 ∨ x c = -1 ∨ x c = 0) →
      (∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ c, x c = r1.vec c.1 + s * r2.vec c.1) →
      2 < l1Weight x)
    (hoddMin : ∀ (x : Fin a → Int), (∀ c, x c = 1 ∨ x c = -1 ∨ x c = 0) →
      Odd (l1Weight x) → 0 < l1Weight x →
      ((∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1) ∨
       (∀ c, (2 : Int) * x c = r1.vec c.1 - r2.vec c.1)) →
      r1.wt.toNat ≤ l1Weight x) :
    r1.pairOk r2 = true := by
  have ha20 : a ≤ 20 := h1.ha
  have hwt1_le : r1.wt.toNat ≤ a := h1.wt_le_a
  have hwt2_le : r2.wt.toNat ≤ a := h2.wt_le_a
  unfold BitRow.pairOk
  -- 1. Supports cannot coincide
  have hsupp_ne : (r1.pos ||| r1.neg) ≠ (r2.pos ||| r2.neg) := by
    intro hsupp
    rcases ternary_half_sum_exists h1 h2 hsupp hodd1 hne_pos hne_neg with
      ⟨x, hx_t, hx_odd, hx_pos, hx_lt, hx_eq⟩
    have h2x : (∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1) ∨
        (∀ c, (2 : Int) * x c = r1.vec c.1 - r2.vec c.1) := by
      by_cases hA : ∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1
      · exact Or.inl hA
      · right
        push Not at hA
        rcases hA with ⟨c0, hc0⟩
        rcases hx_eq c0 with h | h
        · exact (hc0 h).elim
        · exact h
    have hge := hoddMin x hx_t hx_odd hx_pos h2x
    omega
  rw [beq_false_of_ne hsupp_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Helper for `r1 - r2` (when `opp == 0`) and `r1 + r2` (when `same == 0`)
  have hcheck_diff : ∀ (s : Int), (s = -1 ∨ s = 1) →
      let badMask := if s = -1 then (r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)
                     else (r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)
      let cancelMask := if s = -1 then (r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)
                        else (r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)
      badMask = 0 →
      (r1.wt + r2.wt > (2 : UInt32) + (2 : UInt32) * popcount32 cancelMask) := by
    intro s hs badMask cancelMask hbad0
    have hcancel_hi : ∀ c ≥ a, bitAt32 cancelMask c = false := by
      intro c hc; dsimp only [cancelMask]; split_ifs <;>
      · rw [bitAt32_or, bitAt32_and, bitAt32_and, (h1.hiZero c hc).1, (h1.hiZero c hc).2]; rfl
    let x : Fin a → Int := fun c => r1.vec c.1 + s * r2.vec c.1
    have hbad_bit : ∀ c : Fin a, bitAt32 badMask c.1 = false := by
      intro c; rw [hbad0, bitAt32_zero]
    have hx_tern : ∀ c : Fin a, x c = 1 ∨ x c = -1 ∨ x c = 0 := by
      intro c; have hb := hbad_bit c; dsimp only [x, badMask] at hb ⊢
      rcases hs with rfl | rfl
      · simp only [eq_self, ↓reduceIte, bitAt32_or, bitAt32_and] at hb
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
      · have hne1 : (1 : Int) ≠ -1 := by decide
        simp only [hne1, ↓reduceIte, bitAt32_or, bitAt32_and] at hb
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
    have hwt_eq : l1Weight x + 2 * (popcount32 cancelMask).toNat = r1.wt.toNat + r2.wt.toNat := by
      rw [h1.wt_eq_sum_natAbs, h2.wt_eq_sum_natAbs,
          popcount32_toNat_fin cancelMask (a := a) (by omega) hcancel_hi, Finset.card_filter]
      unfold l1Weight
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      have hb := hbad_bit c; dsimp only [x, badMask, cancelMask] at hb ⊢
      rcases hs with rfl | rfl
      · simp only [eq_self, ↓reduceIte, bitAt32_or, bitAt32_and] at hb ⊢
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
      · have hne1 : (1 : Int) ≠ -1 := by decide
        simp only [hne1, ↓reduceIte, bitAt32_or, bitAt32_and] at hb ⊢
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
    have hgt2 : 2 < l1Weight x :=
      hno2 x hx_tern ⟨s, by rcases hs with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl, fun _ => rfl⟩
    have hc_le : (popcount32 cancelMask).toNat ≤ a := by
      rw [popcount32_toNat_fin cancelMask (a := a) (by omega) hcancel_hi]
      exact (Finset.card_filter_le _ _).trans (by simp)
    change ((2 : UInt32) + (2 : UInt32) * popcount32 cancelMask).toNat < (r1.wt + r2.wt).toNat
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_mul]
    have h2nat : (2 : UInt32).toNat = 2 := rfl
    rw [h2nat, Nat.mod_eq_of_lt (by omega : r1.wt.toNat + r2.wt.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 2 * (popcount32 cancelMask).toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 2 + 2 * (popcount32 cancelMask).toNat < 2 ^ 32)]
    omega
  have hok1 : (if ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) == 0 then
      r1.wt + r2.wt > (2 : UInt32) + (2 : UInt32) * popcount32 ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg))
      else True) := by
    by_cases hopp : ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) = 0
    · simp only [hopp, beq_self_eq_true, ↓reduceIte]
      have h1 := hcheck_diff (-1) (Or.inl rfl) hopp
      simpa only [eq_self, ↓reduceIte] using h1
    · simp [beq_false_of_ne hopp]
  have hok2 : (if ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)) == 0 then
      decide (r1.wt + r2.wt > (2 : UInt32) + (2 : UInt32) * popcount32 ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)))
      else true) = true := by
    by_cases hsame : ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)) = 0
    · simp only [hsame, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hne1 : (1 : Int) ≠ -1 := by decide
      simpa only [hne1, ↓reduceIte] using hcheck_diff 1 (Or.inr rfl) hsame
    · simp [beq_false_of_ne hsame]
  have hok1_dec : decide (if ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) == 0 then
      r1.wt + r2.wt > (2 : UInt32) + (2 : UInt32) * popcount32 ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg))
      else True) = true := decide_eq_true hok1
  rw [hok1_dec]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hok2

/-- Exact specification of `BitRow.ternarySumSigned`: whenever it returns `some s`, `s` is a valid
`BitRow` representing `r1 + (if negOther then -1 else 1) * r2`. -/
theorem BitRow.ternarySumSigned_spec {a : Nat} {r1 r2 s : BitRow} {negOther : Bool}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2)
    (hs : r1.ternarySumSigned r2 negOther = some s) :
    ValidBitRow a s ∧ ∀ c, s.vec c = r1.vec c + (if negOther then -1 else 1) * r2.vec c := by
  unfold BitRow.ternarySumSigned at hs
  set op := if negOther then r2.neg else r2.pos
  set on := if negOther then r2.pos else r2.neg
  by_cases hovf : ((r1.pos &&& op) ||| (r1.neg &&& on)) = 0
  · have hbne : (((r1.pos &&& op) ||| (r1.neg &&& on)) != 0) = false := by
      simp only [bne_eq_false_iff_eq]; exact hovf
    simp only [hbne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    have hbit0 : ∀ c, (bitAt32 r1.pos c && bitAt32 op c) = false ∧
        (bitAt32 r1.neg c && bitAt32 on c) = false := by
      intro c
      have hb := congrArg (fun z => bitAt32 z c) hovf
      rw [bitAt32_or, bitAt32_and, bitAt32_and, bitAt32_zero, Bool.or_eq_false_iff] at hb
      exact hb
    have hop_hi : ∀ c ≥ a, bitAt32 op c = false ∧ bitAt32 on c = false := by
      intro c hc; dsimp only [op, on]; cases negOther <;> simp [h2.hiZero c hc]
    have hpos_bit : ∀ c < 32, bitAt32 ((r1.pos &&& (~~~on)) ||| (op &&& (~~~r1.neg))) c =
        ((bitAt32 r1.pos c && !bitAt32 on c) || (bitAt32 op c && !bitAt32 r1.neg c)) := by
      intro c hc; rw [bitAt32_or, bitAt32_and, bitAt32_and, bitAt32_compl _ hc, bitAt32_compl _ hc]
    have hneg_bit : ∀ c < 32, bitAt32 ((r1.neg &&& (~~~op)) ||| (on &&& (~~~r1.pos))) c =
        ((bitAt32 r1.neg c && !bitAt32 op c) || (bitAt32 on c && !bitAt32 r1.pos c)) := by
      intro c hc; rw [bitAt32_or, bitAt32_and, bitAt32_and, bitAt32_compl _ hc, bitAt32_compl _ hc]
    refine ⟨⟨h1.ha, ?_, ?_, rfl⟩, ?_⟩
    · rw [uint32_eq_zero_iff_bitAt32]
      intro c hc
      rw [bitAt32_and, hpos_bit c hc, hneg_bit c hc]
      have h0 := hbit0 c
      cases hp1 : bitAt32 r1.pos c <;> cases hn1 : bitAt32 r1.neg c <;>
      cases hop : bitAt32 op c <;> cases hon : bitAt32 on c
      all_goals first
        | rfl
        | (simp [hp1, hn1, hop, hon] at h0; done)
        | exact (h1.pos_neg_disj c ⟨hp1, hn1⟩).elim
        | (exfalso; dsimp only [op, on] at hop hon; cases negOther <;> exact h2.pos_neg_disj c (by simp_all))
    · intro c hc
      by_cases hc32 : c < 32
      · rw [hpos_bit c hc32, hneg_bit c hc32, (h1.hiZero c hc).1, (h1.hiZero c hc).2,
          (hop_hi c hc).1, (hop_hi c hc).2]; simp
      · exact ⟨bitAt32_ge32 _ (by omega), bitAt32_ge32 _ (by omega)⟩
    · intro c
      by_cases hc32 : c < 32
      · unfold BitRow.vec
        rw [hpos_bit c hc32, hneg_bit c hc32]
        have h0 := hbit0 c
        cases negOther <;> dsimp only [op, on] at h0 ⊢
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          cases hp1 : bitAt32 r1.pos c <;> cases hn1 : bitAt32 r1.neg c <;>
          cases hp2 : bitAt32 r2.pos c <;> cases hn2 : bitAt32 r2.neg c
          all_goals first
            | decide
            | (simp [hp1, hn1, hp2, hn2] at h0)
        · simp only [↓reduceIte]
          cases hp1 : bitAt32 r1.pos c <;> cases hn1 : bitAt32 r1.neg c <;>
          cases hp2 : bitAt32 r2.pos c <;> cases hn2 : bitAt32 r2.neg c
          all_goals first
            | decide
            | (simp [hp1, hn1, hp2, hn2] at h0; done)
            | exact (h2.pos_neg_disj c ⟨hp2, hn2⟩).elim
      · have hge : a ≤ c := by have := h1.ha; omega
        rw [h1.vec_eq_zero_of_ge hge, h2.vec_eq_zero_of_ge hge]
        unfold BitRow.vec
        rw [bitAt32_ge32 _ (by omega), bitAt32_ge32 _ (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  · have hbne : (((r1.pos &&& op) ||| (r1.neg &&& on)) != 0) = true := by
      simp only [bne_iff_ne, ne_eq]; exact hovf
    simp [hbne] at hs

/-- Exact necessity of `BitRow.pairOkOddMin`: if `r1` has odd weight `wMin` and `r2` is nonzero
ternary such that `r1 ≠ ± r2`, no ternary `r1 ± r2` has weight `≤ 2`, and no odd ternary
`r1 ± r2` or `(r1 ± r2)/2` has weight `< wMin`, then `r1.pairOkOddMin r2 (UInt32.ofNat wMin) = true`. -/
theorem BitRow.pairOkOddMin_necessary {a wMin : Nat} {r1 r2 : BitRow}
    (h1 : ValidBitRow a r1) (h2 : ValidBitRow a r2)
    (hw : r1.wt.toNat = wMin) (hodd : Odd wMin)
    (hne_pos : r1.vecFin a ≠ r2.vecFin a) (hne_neg : r1.vecFin a ≠ -r2.vecFin a)
    (hno2 : ∀ (x : Fin a → Int), (∀ c, x c = 1 ∨ x c = -1 ∨ x c = 0) →
      (∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ c, x c = r1.vec c.1 + s * r2.vec c.1) →
      2 < l1Weight x ∧ (Odd (l1Weight x) → wMin ≤ l1Weight x))
    (hoddMin : ∀ (x : Fin a → Int), (∀ c, x c = 1 ∨ x c = -1 ∨ x c = 0) →
      Odd (l1Weight x) → 0 < l1Weight x →
      ((∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1) ∨
       (∀ c, (2 : Int) * x c = r1.vec c.1 - r2.vec c.1)) →
      wMin ≤ l1Weight x) :
    r1.pairOkOddMin r2 (UInt32.ofNat wMin) = true := by
  have ha20 : a ≤ 20 := h1.ha
  have hwt1_le : r1.wt.toNat ≤ a := h1.wt_le_a
  have hwt2_le : r2.wt.toNat ≤ a := h2.wt_le_a
  unfold BitRow.pairOkOddMin
  have hsupp_ne : (r1.pos ||| r1.neg) ≠ (r2.pos ||| r2.neg) := by
    intro hsupp
    rcases ternary_half_sum_exists h1 h2 hsupp (by rw [hw]; exact hodd) hne_pos hne_neg with
      ⟨x, hx_t, hx_odd, hx_pos, hx_lt, hx_eq⟩
    have h2x : (∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1) ∨
        (∀ c, (2 : Int) * x c = r1.vec c.1 - r2.vec c.1) := by
      by_cases hA : ∀ c, (2 : Int) * x c = r1.vec c.1 + r2.vec c.1
      · exact Or.inl hA
      · right
        push Not at hA
        rcases hA with ⟨c0, hc0⟩
        rcases hx_eq c0 with h | h
        · exact (hc0 h).elim
        · exact h
    have hge := hoddMin x hx_t hx_odd hx_pos h2x
    omega
  rw [beq_false_of_ne hsupp_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hbranch : ∀ (s : Int), (s = 1 ∨ s = -1) →
      let badMask := if s = 1 then (r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)
                     else (r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)
      let cancelMask := if s = 1 then (r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)
                        else (r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)
      badMask = 0 →
      let wt := r1.wt + r2.wt - (2 : UInt32) * popcount32 cancelMask
      (decide (wt > 2) && (((wt &&& 1) == 0) || decide (wt >= UInt32.ofNat wMin))) = true := by
    intro s hs badMask cancelMask hbad0
    have hcancel_hi : ∀ c ≥ a, bitAt32 cancelMask c = false := by
      intro c hc; dsimp only [cancelMask]; split_ifs <;>
      · rw [bitAt32_or, bitAt32_and, bitAt32_and, (h1.hiZero c hc).1, (h1.hiZero c hc).2]; rfl
    let x : Fin a → Int := fun c => r1.vec c.1 + s * r2.vec c.1
    have hbad_bit : ∀ c : Fin a, bitAt32 badMask c.1 = false := by
      intro c; rw [hbad0, bitAt32_zero]
    have hx_tern : ∀ c : Fin a, x c = 1 ∨ x c = -1 ∨ x c = 0 := by
      intro c; have hb := hbad_bit c; dsimp only [x, badMask] at hb ⊢
      rcases hs with rfl | rfl
      · simp only [eq_self, ↓reduceIte, bitAt32_or, bitAt32_and] at hb
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
      · have hne1 : (-1 : Int) ≠ 1 := by decide
        simp only [hne1, ↓reduceIte, bitAt32_or, bitAt32_and] at hb
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
    have hwt_eq : l1Weight x + 2 * (popcount32 cancelMask).toNat = r1.wt.toNat + r2.wt.toNat := by
      rw [h1.wt_eq_sum_natAbs, h2.wt_eq_sum_natAbs,
          popcount32_toNat_fin cancelMask (a := a) (by omega) hcancel_hi, Finset.card_filter]
      unfold l1Weight
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      have hb := hbad_bit c; dsimp only [x, badMask, cancelMask] at hb ⊢
      rcases hs with rfl | rfl
      · simp only [eq_self, ↓reduceIte, bitAt32_or, bitAt32_and] at hb ⊢
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
      · have hne1 : (-1 : Int) ≠ 1 := by decide
        simp only [hne1, ↓reduceIte, bitAt32_or, bitAt32_and] at hb ⊢
        unfold BitRow.vec
        cases hp1 : bitAt32 r1.pos c.1 <;> cases hn1 : bitAt32 r1.neg c.1 <;>
        cases hp2 : bitAt32 r2.pos c.1 <;> cases hn2 : bitAt32 r2.neg c.1
        all_goals first
          | decide
          | (simp [hp1, hn1, hp2, hn2] at hb)
    have hprop := hno2 x hx_tern ⟨s, hs, fun _ => rfl⟩
    have hc_le : (popcount32 cancelMask).toNat ≤ a := by
      rw [popcount32_toNat_fin cancelMask (a := a) (by omega) hcancel_hi]
      exact (Finset.card_filter_le _ _).trans (by simp)
    set wtU : UInt32 := r1.wt + r2.wt - (2 : UInt32) * popcount32 cancelMask
    have hwtU : wtU.toNat = l1Weight x := by
      have h2nat : (2 : UInt32).toNat = 2 := rfl
      have hmul : ((2 : UInt32) * popcount32 cancelMask).toNat = 2 * (popcount32 cancelMask).toNat := by
        rw [UInt32.toNat_mul, h2nat, Nat.mod_eq_of_lt (by omega)]
      have hadd : (r1.wt + r2.wt).toNat = r1.wt.toNat + r2.wt.toNat := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only [wtU]
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hmul, hadd]; omega)), hadd, hmul]
      omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    constructor
    · change (2 : UInt32).toNat < wtU.toNat; rw [hwtU]; exact hprop.1
    · rcases Nat.even_or_odd (l1Weight x) with ⟨k, hk⟩ | hodd_x
      · left
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, hwtU]
        have h1 : (1 : UInt32).toNat = 1 := rfl
        have h0 : (0 : UInt32).toNat = 0 := rfl
        rw [h1, h0, Nat.and_one_is_mod]; omega
      · right
        change (UInt32.ofNat wMin).toNat ≤ wtU.toNat
        rw [hwtU, uint32_toNat_ofNat_lt (by omega)]
        exact hprop.2 hodd_x
  have hok1 : (if ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)) == 0 then
      let wt := r1.wt + r2.wt - (2 : UInt32) * popcount32 ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos))
      decide (wt > 2) && (((wt &&& 1) == 0) || decide (wt >= UInt32.ofNat wMin))
      else true) = true := by
    by_cases hb : ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)) = 0
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      simpa using hbranch 1 (Or.inl rfl) hb
    · simp [beq_false_of_ne hb]
  have hok2 : (if ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) == 0 then
      let wt := r1.wt + r2.wt - (2 : UInt32) * popcount32 ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg))
      decide (wt > 2) && (((wt &&& 1) == 0) || decide (wt >= UInt32.ofNat wMin))
      else true) = true := by
    by_cases hb : ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) = 0
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      have hne1 : (-1 : Int) ≠ 1 := by decide
      simpa only [hne1, ↓reduceIte] using hbranch (-1) (Or.inr rfl) hb
    · simp [beq_false_of_ne hb]
  change (if !(if ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg)) == 0 then
      let wt := r1.wt + r2.wt - (2 : UInt32) * popcount32 ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos))
      decide (wt > 2) && (((wt &&& 1) == 0) || decide (wt >= UInt32.ofNat wMin))
      else true) then false
    else if ((r1.pos &&& r2.neg) ||| (r1.neg &&& r2.pos)) == 0 then
      let wt := r1.wt + r2.wt - (2 : UInt32) * popcount32 ((r1.pos &&& r2.pos) ||| (r1.neg &&& r2.neg))
      decide (wt > 2) && (((wt &&& 1) == 0) || decide (wt >= UInt32.ofNat wMin))
    else true) = true
  rw [hok1, hok2]; rfl

lemma allPairOk_iff (brows : Array BitRow) (ell : Nat) (br : BitRow) :
    allPairOk brows ell br = true ↔ ∀ j < ell, br.pairOk brows[j]! = true := by
  have hgo : ∀ k ≤ ell,
      allPairOk.go brows ell br k = true ↔ ∀ j, k ≤ j → j < ell → br.pairOk brows[j]! = true := by
    intro k
    induction hrem : ell - k generalizing k with
    | zero =>
      intro hk
      have hke : k = ell := by omega
      subst k
      unfold allPairOk.go; simp only [le_refl, ↓reduceIte, true_iff]; intro j h1 h2; omega
    | succ d ih =>
      intro hk
      have hlt : k < ell := by omega
      unfold allPairOk.go
      have hge : ¬(k ≥ ell) := by omega
      simp only [hge, ↓reduceIte]
      cases hpk : br.pairOk brows[k]!
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨k, le_rfl, hlt, by simp [hpk]⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih (k + 1) (by omega) (by omega)]
        constructor
        · intro hall j hkj hjl
          by_cases hjk : j = k
          · subst hjk; exact hpk
          · exact hall j (by omega) hjl
        · intro hall j hkj hjl; exact hall j (by omega) hjl
  unfold allPairOk
  simpa using hgo 0 (Nat.zero_le ell)

lemma allPairOkOddMin_iff (pairs : Array BitRow) (br : BitRow) (wMin : UInt32) :
    allPairOkOddMin pairs br wMin = true ↔ ∀ j < pairs.size, br.pairOkOddMin pairs[j]! wMin = true := by
  have hgo : ∀ k ≤ pairs.size,
      allPairOkOddMin.go pairs br wMin k = true ↔
        ∀ j, k ≤ j → j < pairs.size → br.pairOkOddMin pairs[j]! wMin = true := by
    intro k
    induction hrem : pairs.size - k generalizing k with
    | zero =>
      intro hk
      have hke : k = pairs.size := by omega
      subst k
      unfold allPairOkOddMin.go; simp only [le_refl, ↓reduceIte, true_iff]; intro j h1 h2; omega
    | succ d ih =>
      intro hk
      have hlt : k < pairs.size := by omega
      unfold allPairOkOddMin.go
      have hge : ¬(k ≥ pairs.size) := by omega
      simp only [hge, ↓reduceIte]
      cases hpk : br.pairOkOddMin pairs[k]! wMin
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨k, le_rfl, hlt, by simp [hpk]⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih (k + 1) (by omega) (by omega)]
        constructor
        · intro hall j hkj hjl
          by_cases hjk : j = k
          · subst hjk; exact hpk
          · exact hall j (by omega) hjl
        · intro hall j hkj hjl; exact hall j (by omega) hjl
  unfold allPairOkOddMin
  simpa using hgo 0 (Nat.zero_le _)

private lemma mem_span_Q_add_smul {a : Nat} {S : Set (Fin a → ℚ)} {x y : Fin a → Int}
    (hx : vecQ x ∈ Submodule.span ℚ S) (hy : vecQ y ∈ Submodule.span ℚ S) (negOther : Bool) :
    vecQ (fun c => x c + (if negOther then -1 else 1) * y c) ∈ Submodule.span ℚ S := by
  have heq : vecQ (fun c => x c + (if negOther then -1 else 1) * y c) =
      vecQ x + ((if negOther then (-1 : ℚ) else 1) • vecQ y) := by
    funext c; simp only [vecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases negOther <;> simp
  rw [heq]
  exact Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy)

lemma forIn_range_foldl {α : Type} (lo hi : Nat) (init : α) (step : Nat → α → α) :
    Id.run (forIn [lo : hi] init (fun i a => pure (ForInStep.yield (step i a)))) =
      ((List.range (hi - lo)).map (· + lo)).foldl (fun a i => step i a) init := by
  have h1 := FastGenumSOS.forIn_range_yield_foldl lo hi init (fun a i => step i a)
  change (forIn (m := Id) [lo : hi] init fun i a => pure (ForInStep.yield (step i a))).run = _
  rw [h1]
  have hr : ∀ d lo, List.range' lo d 1 = (List.range d).map (· + lo) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro lo
      rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map, ih (lo + 1)]
      simp only [Nat.zero_add, List.cons.injEq, true_and]
      apply List.map_congr_left; intro x _; simp [Nat.add_assoc, Nat.add_comm 1 lo]
  rw [hr]

lemma foldl_inv_range {α : Type} (lo hi : Nat) (init : α) (P : α → Prop)
    (step : Nat → α → α) (hinit : P init)
    (hstep : ∀ i a, lo ≤ i → i < hi → P a → P (step i a)) :
    P (Id.run (forIn [lo : hi] init (fun i a => pure (ForInStep.yield (step i a))))) := by
  rw [forIn_range_foldl]
  have hfold : ∀ (xs : List Nat) (acc : α), (∀ i ∈ xs, lo ≤ i ∧ i < hi) → P acc →
      P (xs.foldl (fun a i => step i a) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hP; exact hP
    | cons x xs ih =>
      intro acc hall hP
      rw [List.foldl_cons]
      have hx := hall x (List.mem_cons_self ..)
      exact ih (step x acc) (fun y hy => hall y (List.mem_cons_of_mem _ hy)) (hstep x acc hx.1 hx.2 hP)
  apply hfold _ init _ hinit
  intro i hi'
  rw [List.mem_map] at hi'; rcases hi' with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
  omega

lemma foldl_push_toList {α β : Type} (xs : List β) (acc : Array α) (f : β → α) :
    (xs.foldl (fun out x => out.push (f x)) acc).toList = acc.toList ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]

lemma forIn_array_foldl {α β : Type} (arr : Array β) (init : α) (step : β → α → α) :
    Id.run (forIn arr init (fun x a => pure (ForInStep.yield (step x a)))) =
      arr.toList.foldl (fun a x => step x a) init :=
  FastGenumSOS.forIn_array_yield_foldl arr init (fun a x => step x a)

/-- Every `BitRow` produced by `buildPairs23 brows ell` is a valid nonzero ternary vector
in `span_ℚ(brows[0..ell-1])`. -/
theorem buildPairs23_spec {a ell : Nat} {brows : Array BitRow}
    (hvalid : ∀ i < ell, ValidBitRow a brows[i]!) :
    ∀ p ∈ (buildPairs23 brows ell).toList,
      ValidBitRow a p ∧ 0 < p.wt.toNat ∧
      vecQ (p.vecFin a) ∈ Submodule.span ℚ (Set.range fun k : Fin ell => vecQ (brows[k.1]!.vecFin a)) := by
  let S : Set (Fin a → ℚ) := Set.range fun k : Fin ell => vecQ (brows[k.1]!.vecFin a)
  let P (arr : Array BitRow) : Prop :=
    ∀ p ∈ arr.toList, ValidBitRow a p ∧ 0 < p.wt.toNat ∧ vecQ (p.vecFin a) ∈ Submodule.span ℚ S
  have hpush : ∀ (arr : Array BitRow) (r1 r2 : BitRow) (neg : Bool),
      P arr → ValidBitRow a r1 → ValidBitRow a r2 →
      vecQ (r1.vecFin a) ∈ Submodule.span ℚ S → vecQ (r2.vecFin a) ∈ Submodule.span ℚ S →
      P (match r1.ternarySumSigned r2 neg with
         | some s => if s.wt > 0 then arr.push s else arr
         | none => arr) := by
    intro arr r1 r2 neg hP hr1 hr2 hs1 hs2
    cases hts : r1.ternarySumSigned r2 neg with
    | none => exact hP
    | some s =>
      dsimp only
      split_ifs with hgt
      · intro p hp
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | hp
        · exact hP p hp
        · subst p
          rcases BitRow.ternarySumSigned_spec hr1 hr2 hts with ⟨hs_v, hs_vec⟩
          refine ⟨hs_v, hgt, ?_⟩
          have heq : s.vecFin a = fun c => r1.vec c.1 + (if neg then -1 else 1) * r2.vec c.1 := by
            funext c; exact hs_vec c.1
          rw [heq]; exact mem_span_Q_add_smul hs1 hs2 neg
      · exact hP
  have hmemS : ∀ i (hi : i < ell), vecQ (brows[i]!.vecFin a) ∈ Submodule.span ℚ S := fun i hi =>
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hstep1 : ∀ (arr : Array BitRow), P arr →
      P (if ell >= 2 then
          Id.run (forIn [0 : ell] arr fun i out => pure (ForInStep.yield (
            Id.run (forIn [i + 1 : ell] out fun j out2 => pure (ForInStep.yield (
              let out3 := match brows[i]!.ternarySumSigned brows[j]! false with
                | some s => if s.wt > 0 then out2.push s else out2
                | none => out2
              match brows[i]!.ternarySumSigned brows[j]! true with
                | some s => if s.wt > 0 then out3.push s else out3
                | none => out3))))))
         else arr) := by
    intro arr hP
    split_ifs
    · apply foldl_inv_range 0 ell arr P _ hP
      intro i a1 _ hi hPa1
      apply foldl_inv_range (i + 1) ell a1 P _ hPa1
      intro j a2 _ hj hPa2
      have h1 := hpush a2 brows[i]! brows[j]! false hPa2 (hvalid i hi) (hvalid j hj) (hmemS i hi) (hmemS j hj)
      exact hpush _ brows[i]! brows[j]! true h1 (hvalid i hi) (hvalid j hj) (hmemS i hi) (hmemS j hj)
    · exact hP
  have hstep2 : ∀ (arr : Array BitRow), P arr →
      P (if ell >= 3 then
          Id.run (forIn [0 : ell] arr fun i out => pure (ForInStep.yield (
            Id.run (forIn [i + 1 : ell] out fun j out2 => pure (ForInStep.yield (
              Id.run (forIn #[false, true] out2 fun neg1 out3 => pure (ForInStep.yield (
                match brows[i]!.ternarySumSigned brows[j]! neg1 with
                | some s01 =>
                  Id.run (forIn [j + 1 : ell] out3 fun k out4 => pure (ForInStep.yield (
                    let out5 := match s01.ternarySumSigned brows[k]! false with
                      | some s3 => if s3.wt > 0 then out4.push s3 else out4
                      | none => out4
                    match s01.ternarySumSigned brows[k]! true with
                      | some s3 => if s3.wt > 0 then out5.push s3 else out5
                      | none => out5)))
                | none => out3)))))))))
         else arr) := by
    intro arr hP
    split_ifs
    · apply foldl_inv_range 0 ell arr P _ hP
      intro i a1 _ hi hPa1
      apply foldl_inv_range (i + 1) ell a1 P _ hPa1
      intro j a2 _ hj hPa2
      rw [forIn_array_foldl]
      have hneg : ∀ (neg1 : Bool) (a3 : Array BitRow), P a3 →
          P (match brows[i]!.ternarySumSigned brows[j]! neg1 with
            | some s01 =>
              Id.run (forIn [j + 1 : ell] a3 fun k out4 => pure (ForInStep.yield (
                let out5 := match s01.ternarySumSigned brows[k]! false with
                  | some s3 => if s3.wt > 0 then out4.push s3 else out4
                  | none => out4
                match s01.ternarySumSigned brows[k]! true with
                  | some s3 => if s3.wt > 0 then out5.push s3 else out5
                  | none => out5)))
            | none => a3) := by
        intro neg1 a3 hPa3
        cases hts : brows[i]!.ternarySumSigned brows[j]! neg1 with
        | none => exact hPa3
        | some s01 =>
          rcases BitRow.ternarySumSigned_spec (hvalid i hi) (hvalid j hj) hts with ⟨hs01_v, hs01_vec⟩
          have hs01_mem : vecQ (s01.vecFin a) ∈ Submodule.span ℚ S := by
            have heq : s01.vecFin a = fun c => brows[i]!.vec c.1 + (if neg1 then -1 else 1) * brows[j]!.vec c.1 := by
              funext c; exact hs01_vec c.1
            rw [heq]; exact mem_span_Q_add_smul (hmemS i hi) (hmemS j hj) neg1
          apply foldl_inv_range (j + 1) ell a3 P _ hPa3
          intro k a4 _ hk hPa4
          have hp1 := hpush a4 s01 brows[k]! false hPa4 hs01_v (hvalid k hk) hs01_mem (hmemS k hk)
          exact hpush _ s01 brows[k]! true hp1 hs01_v (hvalid k hk) hs01_mem (hmemS k hk)
      exact hneg true _ (hneg false a2 hPa2)
    · exact hP
  have hinit : P (Array.mkEmpty 64) := fun _ hp => by simp at hp
  let fPair (r1 r2 : BitRow) (arr : Array BitRow) : Array BitRow :=
    let arr1 := match r1.ternarySumSigned r2 false with
      | some s => if s.wt > 0 then arr.push s else arr
      | none => arr
    match r1.ternarySumSigned r2 true with
      | some s => if s.wt > 0 then arr1.push s else arr1
      | none => arr1
  have hpair_do : ∀ (r1 r2 : BitRow) (arr : Array BitRow),
      (do
        let mut out := arr
        match r1.ternarySumSigned r2 false with
        | some s => if s.wt > 0 then out := out.push s
        | none => pure ()
        match r1.ternarySumSigned r2 true with
        | some s => if s.wt > 0 then out := out.push s
        | none => pure ()
        return ForInStep.yield out : Id (ForInStep (Array BitRow))) =
      pure (ForInStep.yield (fPair r1 r2 arr)) := by
    intro r1 r2 arr
    dsimp only [Id.run, pure, bind, fPair]
    cases r1.ternarySumSigned r2 false with
    | none =>
      cases r1.ternarySumSigned r2 true with
      | none => rfl
      | some s => dsimp only; split_ifs <;> rfl
    | some s1 =>
      dsimp only; split_ifs <;>
      cases r1.ternarySumSigned r2 true with
      | none => rfl
      | some s2 => dsimp only; split_ifs <;> rfl
  let fLoop1 (i : Nat) (arr : Array BitRow) : Array BitRow :=
    Id.run (forIn [i + 1 : ell] arr fun j out2 => pure (ForInStep.yield (fPair brows[i]! brows[j]! out2)))
  let fLoop2 (i : Nat) (arr : Array BitRow) : Array BitRow :=
    Id.run (forIn [i + 1 : ell] arr fun j out2 => pure (ForInStep.yield (
      Id.run (forIn #[false, true] out2 fun neg1 out3 => pure (ForInStep.yield (
        match brows[i]!.ternarySumSigned brows[j]! neg1 with
        | some s01 => Id.run (forIn [j + 1 : ell] out3 fun k out4 => pure (ForInStep.yield (fPair s01 brows[k]! out4)))
        | none => out3))))))
  have hbody1 : ∀ (i : Nat) (arr : Array BitRow),
      (do
        let mut out := arr
        let bi := brows[i]!
        for j in [i + 1 : ell] do
          let bj := brows[j]!
          match bi.ternarySumSigned bj false with
          | some s => if s.wt > 0 then out := out.push s
          | none => pure ()
          match bi.ternarySumSigned bj true with
          | some s => if s.wt > 0 then out := out.push s
          | none => pure ()
        return ForInStep.yield out : Id (ForInStep (Array BitRow))) =
      pure (ForInStep.yield (fLoop1 i arr)) := by
    intro i arr
    dsimp only [Id.run, pure, bind, fLoop1]
    congr 1; congr 1; funext j out2; exact hpair_do brows[i]! brows[j]! out2
  have hbody2 : ∀ (i : Nat) (arr : Array BitRow),
      (do
        let mut out := arr
        let bi := brows[i]!
        for j in [i + 1 : ell] do
          let bj := brows[j]!
          for neg1 in #[false, true] do
            match bi.ternarySumSigned bj neg1 with
            | some s01 =>
              for k in [j + 1 : ell] do
                let bk := brows[k]!
                match s01.ternarySumSigned bk false with
                | some s3 => if s3.wt > 0 then out := out.push s3
                | none => pure ()
                match s01.ternarySumSigned bk true with
                | some s3 => if s3.wt > 0 then out := out.push s3
                | none => pure ()
            | none => pure ()
        return ForInStep.yield out : Id (ForInStep (Array BitRow))) =
      pure (ForInStep.yield (fLoop2 i arr)) := by
    intro i arr
    dsimp only [Id.run, pure, bind, fLoop2]
    congr 1; congr 1; funext j out2
    congr 1; congr 1; funext neg1 out3
    cases brows[i]!.ternarySumSigned brows[j]! neg1 with
    | none => rfl
    | some s01 =>
      dsimp only; congr 1; congr 1; funext k out4; exact hpair_do s01 brows[k]! out4
  have hdo_eq : buildPairs23 brows ell =
      (let a1 := if ell >= 2 then Id.run (forIn [0 : ell] (Array.mkEmpty 64) fun i arr => pure (ForInStep.yield (fLoop1 i arr))) else Array.mkEmpty 64
       if ell >= 3 then Id.run (forIn [0 : ell] a1 fun i arr => pure (ForInStep.yield (fLoop2 i arr))) else a1) := by
    unfold buildPairs23
    dsimp only [Id.run, pure, bind]
    split_ifs
    · have h1' : (forIn (m := Id) [0 : ell] (Array.mkEmpty 64) fun i __s =>
          (do
            let mut out := __s
            let bi := brows[i]!
            for j in [i + 1 : ell] do
              let bj := brows[j]!
              match bi.ternarySumSigned bj false with
              | some s => if s.wt > 0 then out := out.push s
              | none => pure ()
              match bi.ternarySumSigned bj true with
              | some s => if s.wt > 0 then out := out.push s
              | none => pure ()
            return ForInStep.yield out : Id (ForInStep (Array BitRow)))).run =
          (forIn (m := Id) [0 : ell] (Array.mkEmpty 64) fun i arr => pure (ForInStep.yield (fLoop1 i arr))).run := by
        congr 1; congr 1; funext i arr; exact hbody1 i arr
      have h2' : ∀ arr, (forIn (m := Id) [0 : ell] arr fun i __s =>
          (do
            let mut out := __s
            let bi := brows[i]!
            for j in [i + 1 : ell] do
              let bj := brows[j]!
              for neg1 in #[false, true] do
                match bi.ternarySumSigned bj neg1 with
                | some s01 =>
                  for k in [j + 1 : ell] do
                    let bk := brows[k]!
                    match s01.ternarySumSigned bk false with
                    | some s3 => if s3.wt > 0 then out := out.push s3
                    | none => pure ()
                    match s01.ternarySumSigned bk true with
                    | some s3 => if s3.wt > 0 then out := out.push s3
                    | none => pure ()
                | none => pure ()
            return ForInStep.yield out : Id (ForInStep (Array BitRow)))).run =
          (forIn (m := Id) [0 : ell] arr fun i a => pure (ForInStep.yield (fLoop2 i a))).run := by
        intro arr; congr 1; congr 1; funext i a; exact hbody2 i a
      exact (h2' _).trans (congrArg (fun arr => (forIn (m := Id) [0 : ell] arr fun i a => pure (ForInStep.yield (fLoop2 i a))).run) h1')
    · congr 1; funext i arr; exact hbody1 i arr
    · omega
    · rfl
  rw [hdo_eq]
  exact hstep2 _ (hstep1 _ hinit)

/-- Every `BitRow` produced by `buildNewPairs23 brows ell br include3` is a valid nonzero
ternary vector in `span_ℚ(brows[0..ell-1], br)`. -/
theorem buildNewPairs23_spec {a ell : Nat} {brows : Array BitRow} {br : BitRow} {include3 : Bool}
    (hvalid : ∀ i < ell, ValidBitRow a brows[i]!) (hbr : ValidBitRow a br) :
    ∀ p ∈ (buildNewPairs23 brows ell br include3).toList,
      ValidBitRow a p ∧ 0 < p.wt.toNat ∧
      vecQ (p.vecFin a) ∈
        Submodule.span ℚ (insert (vecQ (br.vecFin a))
          (Set.range fun k : Fin ell => vecQ (brows[k.1]!.vecFin a))) := by
  let S : Set (Fin a → ℚ) :=
    insert (vecQ (br.vecFin a)) (Set.range fun k : Fin ell => vecQ (brows[k.1]!.vecFin a))
  let P (arr : Array BitRow) : Prop :=
    ∀ p ∈ arr.toList, ValidBitRow a p ∧ 0 < p.wt.toNat ∧ vecQ (p.vecFin a) ∈ Submodule.span ℚ S
  have hpush : ∀ (arr : Array BitRow) (r1 r2 : BitRow) (neg : Bool),
      P arr → ValidBitRow a r1 → ValidBitRow a r2 →
      vecQ (r1.vecFin a) ∈ Submodule.span ℚ S → vecQ (r2.vecFin a) ∈ Submodule.span ℚ S →
      P (match r1.ternarySumSigned r2 neg with
         | some s => if s.wt > 0 then arr.push s else arr
         | none => arr) := by
    intro arr r1 r2 neg hP hr1 hr2 hs1 hs2
    cases hts : r1.ternarySumSigned r2 neg with
    | none => exact hP
    | some s =>
      dsimp only
      split_ifs with hgt
      · intro p hp
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | hp
        · exact hP p hp
        · subst p
          rcases BitRow.ternarySumSigned_spec hr1 hr2 hts with ⟨hs_v, hs_vec⟩
          refine ⟨hs_v, hgt, ?_⟩
          have heq : s.vecFin a = fun c => r1.vec c.1 + (if neg then -1 else 1) * r2.vec c.1 := by
            funext c; exact hs_vec c.1
          rw [heq]; exact mem_span_Q_add_smul hs1 hs2 neg
      · exact hP
  have hmemBr : vecQ (br.vecFin a) ∈ Submodule.span ℚ S := Submodule.subset_span (Set.mem_insert _ _)
  have hmemS : ∀ i (hi : i < ell), vecQ (brows[i]!.vecFin a) ∈ Submodule.span ℚ S := fun i hi =>
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨i, hi⟩, rfl⟩)
  have hinit : P (Array.mkEmpty 64) := fun _ hp => by simp at hp
  have hloop1 : P (Id.run (forIn [0 : ell] (Array.mkEmpty 64) fun j out => pure (ForInStep.yield (
      let out1 := match br.ternarySumSigned brows[j]! false with
        | some s => if s.wt > 0 then out.push s else out
        | none => out
      match br.ternarySumSigned brows[j]! true with
        | some s => if s.wt > 0 then out1.push s else out1
        | none => out1)))) := by
    apply foldl_inv_range 0 ell _ P _ hinit
    intro j a1 _ hj hPa1
    have hp1 := hpush a1 br brows[j]! false hPa1 hbr (hvalid j hj) hmemBr (hmemS j hj)
    exact hpush _ br brows[j]! true hp1 hbr (hvalid j hj) hmemBr (hmemS j hj)
  have hloop2 : ∀ (arr : Array BitRow), P arr →
      P (if include3 && ell >= 2 then
          Id.run (forIn [0 : ell] arr fun j out => pure (ForInStep.yield (
            Id.run (forIn [j + 1 : ell] out fun k out2 => pure (ForInStep.yield (
              Id.run (forIn #[false, true] out2 fun neg1 out3 => pure (ForInStep.yield (
                match brows[j]!.ternarySumSigned brows[k]! neg1 with
                | some sjk =>
                  let out4 := match br.ternarySumSigned sjk false with
                    | some s3 => if s3.wt > 0 then out3.push s3 else out3
                    | none => out3
                  match br.ternarySumSigned sjk true with
                    | some s3 => if s3.wt > 0 then out4.push s3 else out4
                    | none => out4
                | none => out3)))))))))
         else arr) := by
    intro arr hP
    split_ifs
    · apply foldl_inv_range 0 ell arr P _ hP
      intro j a1 _ hj hPa1
      apply foldl_inv_range (j + 1) ell a1 P _ hPa1
      intro k a2 _ hk hPa2
      rw [forIn_array_foldl]
      have hstep : ∀ (neg1 : Bool) (a3 : Array BitRow), P a3 →
          P (match brows[j]!.ternarySumSigned brows[k]! neg1 with
            | some sjk =>
              let a4 := match br.ternarySumSigned sjk false with
                | some s3 => if s3.wt > 0 then a3.push s3 else a3
                | none => a3
              match br.ternarySumSigned sjk true with
                | some s3 => if s3.wt > 0 then a4.push s3 else a4
                | none => a4
            | none => a3) := by
        intro neg1 a3 hPa3
        cases hts : brows[j]!.ternarySumSigned brows[k]! neg1 with
        | none => exact hPa3
        | some sjk =>
          rcases BitRow.ternarySumSigned_spec (hvalid j hj) (hvalid k hk) hts with ⟨hsjk_v, hsjk_vec⟩
          have hsjk_mem : vecQ (sjk.vecFin a) ∈ Submodule.span ℚ S := by
            have heq : sjk.vecFin a = fun c => brows[j]!.vec c.1 + (if neg1 then -1 else 1) * brows[k]!.vec c.1 := by
              funext c; exact hsjk_vec c.1
            rw [heq]; exact mem_span_Q_add_smul (hmemS j hj) (hmemS k hk) neg1
          have hp1 := hpush a3 br sjk false hPa3 hbr hsjk_v hmemBr hsjk_mem
          exact hpush _ br sjk true hp1 hbr hsjk_v hmemBr hsjk_mem
      exact hstep true _ (hstep false a2 hPa2)
    · exact hP
  let fPair (r1 r2 : BitRow) (arr : Array BitRow) : Array BitRow :=
    let arr1 := match r1.ternarySumSigned r2 false with
      | some s => if s.wt > 0 then arr.push s else arr
      | none => arr
    match r1.ternarySumSigned r2 true with
      | some s => if s.wt > 0 then arr1.push s else arr1
      | none => arr1
  have hpair_do : ∀ (r1 r2 : BitRow) (arr : Array BitRow),
      (do
        let mut out := arr
        match r1.ternarySumSigned r2 false with
        | some s => if s.wt > 0 then out := out.push s
        | none => pure ()
        match r1.ternarySumSigned r2 true with
        | some s => if s.wt > 0 then out := out.push s
        | none => pure ()
        return ForInStep.yield out : Id (ForInStep (Array BitRow))) =
      pure (ForInStep.yield (fPair r1 r2 arr)) := by
    intro r1 r2 arr
    dsimp only [Id.run, pure, bind, fPair]
    cases r1.ternarySumSigned r2 false with
    | none =>
      cases r1.ternarySumSigned r2 true with
      | none => rfl
      | some s => dsimp only; split_ifs <;> rfl
    | some s1 =>
      dsimp only; split_ifs <;>
      cases r1.ternarySumSigned r2 true with
      | none => rfl
      | some s2 => dsimp only; split_ifs <;> rfl
  let fLoop2 (j : Nat) (arr : Array BitRow) : Array BitRow :=
    Id.run (forIn [j + 1 : ell] arr fun k out2 => pure (ForInStep.yield (
      Id.run (forIn #[false, true] out2 fun neg1 out3 => pure (ForInStep.yield (
        match brows[j]!.ternarySumSigned brows[k]! neg1 with
        | some sjk => fPair br sjk out3
        | none => out3))))))
  have hbody2 : ∀ (j : Nat) (arr : Array BitRow),
      (do
        let mut out := arr
        let bj := brows[j]!
        for k in [j + 1 : ell] do
          let bk := brows[k]!
          for neg1 in #[false, true] do
            match bj.ternarySumSigned bk neg1 with
            | some sjk =>
              match br.ternarySumSigned sjk false with
              | some s3 => if s3.wt > 0 then out := out.push s3
              | none => pure ()
              match br.ternarySumSigned sjk true with
              | some s3 => if s3.wt > 0 then out := out.push s3
              | none => pure ()
            | none => pure ()
        return ForInStep.yield out : Id (ForInStep (Array BitRow))) =
      pure (ForInStep.yield (fLoop2 j arr)) := by
    intro j arr
    dsimp only [Id.run, pure, bind, fLoop2]
    congr 1; congr 1; funext k out2
    congr 1; congr 1; funext neg1 out3
    cases brows[j]!.ternarySumSigned brows[k]! neg1 with
    | none => rfl
    | some sjk => exact hpair_do br sjk out3
  have hdo_eq : buildNewPairs23 brows ell br include3 =
      (let a1 := Id.run (forIn [0 : ell] (Array.mkEmpty 64) fun j arr => pure (ForInStep.yield (fPair br brows[j]! arr)))
       if include3 && ell >= 2 then Id.run (forIn [0 : ell] a1 fun j arr => pure (ForInStep.yield (fLoop2 j arr))) else a1) := by
    unfold buildNewPairs23
    have h1' : (forIn (m := Id) [0 : ell] (Array.mkEmpty 64) fun j __s =>
        (do
          let mut out := __s
          let bj := brows[j]!
          match br.ternarySumSigned bj false with
          | some s => if s.wt > 0 then out := out.push s
          | none => pure ()
          match br.ternarySumSigned bj true with
          | some s => if s.wt > 0 then out := out.push s
          | none => pure ()
          return ForInStep.yield out : Id (ForInStep (Array BitRow)))).run =
        (forIn (m := Id) [0 : ell] (Array.mkEmpty 64) fun j arr => pure (ForInStep.yield (fPair br brows[j]! arr))).run := by
      congr 1; congr 1; funext j arr; exact hpair_do br brows[j]! arr
    dsimp only [Id.run, pure, bind]
    split_ifs
    · have h2' : ∀ arr, (forIn (m := Id) [0 : ell] arr fun j __s =>
          (do
            let mut out := __s
            let bj := brows[j]!
            for k in [j + 1 : ell] do
              let bk := brows[k]!
              for neg1 in #[false, true] do
                match bj.ternarySumSigned bk neg1 with
                | some sjk =>
                  match br.ternarySumSigned sjk false with
                  | some s3 => if s3.wt > 0 then out := out.push s3
                  | none => pure ()
                  match br.ternarySumSigned sjk true with
                  | some s3 => if s3.wt > 0 then out := out.push s3
                  | none => pure ()
                | none => pure ()
            return ForInStep.yield out : Id (ForInStep (Array BitRow)))).run =
          (forIn (m := Id) [0 : ell] arr fun j a => pure (ForInStep.yield (fLoop2 j a))).run := by
        intro arr; congr 1; congr 1; funext j a; exact hbody2 j a
      exact (h2' _).trans (congrArg (fun arr => (forIn (m := Id) [0 : ell] arr fun j a => pure (ForInStep.yield (fLoop2 j a))).run) h1')
    · exact h1'
  rw [hdo_eq]
  exact hloop2 _ hloop1

/-- Exact cardinality of `{c : Fin a | lo ≤ c.1 ∧ c.1 < hi}`. -/
lemma finset_filter_interval_card (a lo hi : Nat) (h : lo ≤ hi) (ha : hi ≤ a) :
    (Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi).card = hi - lo := by
  have hcard : (Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi).card =
      (Finset.univ : Finset (Fin (hi - lo))).card := by
    refine Finset.card_bij
      (fun (c : Fin a) (hc : c ∈ Finset.univ.filter fun c : Fin a => lo ≤ c.1 ∧ c.1 < hi) =>
        (⟨c.1 - lo, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩ : Fin (hi - lo)))
      (fun _ _ => Finset.mem_univ _)
      (fun c1 hc1 c2 hc2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        have hval := congrArg Fin.val heq; dsimp only at hval
        exact Fin.ext (by omega))
      (fun i _ => ⟨⟨lo + i.1, by omega⟩, by simp; omega, Fin.ext (by dsimp only; omega)⟩)
  simpa using hcard

private lemma mk_valid_bitRow {u w kNew a : Nat} {newMask pM nM : UInt32}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hkw : kNew ≤ w)
    (hnewMask_bit : ∀ c, bitAt32 newMask c = decide (u ≤ c ∧ c < u + kNew))
    (hdisj : (pM &&& nM) = 0)
    (hhi : ∀ c ≥ u, bitAt32 pM c = false ∧ bitAt32 nM c = false)
    (hpc : (popcount32 (pM ||| nM)).toNat = w - kNew) :
    ValidBitRow a { pos := pM ||| newMask, neg := nM, wt := UInt32.ofNat w } := by
  have hdisj' : ((pM ||| newMask) &&& nM) = 0 := by
    rw [uint32_eq_zero_iff_bitAt32]; intro c _
    rw [bitAt32_and, bitAt32_or, hnewMask_bit c]
    by_cases hcu : c < u
    · have h1 : ¬(u ≤ c ∧ c < u + kNew) := by omega
      simp only [h1, decide_false, Bool.or_false]
      have := congrArg (fun z => bitAt32 z c) hdisj
      rwa [bitAt32_and, bitAt32_zero] at this
    · rw [(hhi c (by omega)).2]; simp
  have hhi' : ∀ c ≥ a, bitAt32 (pM ||| newMask) c = false ∧ bitAt32 nM c = false := by
    intro c hc
    rw [bitAt32_or, (hhi c (by omega)).1, hnewMask_bit c]
    have h1 : ¬(u ≤ c ∧ c < u + kNew) := by omega
    exact ⟨by simp [h1], (hhi c (by omega)).2⟩
  have hwt' : UInt32.ofNat w = popcount32 ((pM ||| newMask) ||| nM) := by
    apply UInt32.toNat_inj.mp
    have hw_le_a : w ≤ a := by
      have hpc_le : (popcount32 (pM ||| nM)).toNat ≤ u := by
        rw [popcount32_toNat_fin (pM ||| nM) (a := u) (by omega)
          (fun c hc => by rw [bitAt32_or, (hhi c hc).1, (hhi c hc).2]; rfl)]
        exact (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [uint32_toNat_ofNat_lt (by omega : w < 2 ^ 32)]
    have hhi_all : ∀ c ≥ a, bitAt32 ((pM ||| newMask) ||| nM) c = false := by
      intro c hc; rw [bitAt32_or, (hhi' c hc).1, (hhi' c hc).2]; rfl
    rw [popcount32_toNat_fin _ (a := a) (by omega) hhi_all]
    have hsplit : (Finset.univ.filter fun c : Fin a => bitAt32 ((pM ||| newMask) ||| nM) c.1) =
        (Finset.univ.filter fun c : Fin a => bitAt32 (pM ||| nM) c.1) ∪
        (Finset.univ.filter fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, bitAt32_or,
        hnewMask_bit, Bool.or_eq_true, decide_eq_true_eq]
      tauto
    have hdisj_f : Disjoint (Finset.univ.filter fun c : Fin a => bitAt32 (pM ||| nM) c.1)
        (Finset.univ.filter fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      rw [bitAt32_or, (hhi c.1 hc2.1).1, (hhi c.1 hc2.1).2] at hc1
      exact Bool.false_ne_true hc1
    rw [hsplit, Finset.card_union_of_disjoint hdisj_f]
    have hcard1 : (Finset.univ.filter fun c : Fin a => bitAt32 (pM ||| nM) c.1).card = w - kNew := by
      rw [← popcount32_toNat_fin (pM ||| nM) (a := a) (by omega)
        (fun c hc => by rw [bitAt32_or, (hhi c (by omega)).1, (hhi c (by omega)).2]; rfl), hpc]
    have hcard2 : (Finset.univ.filter fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew).card = kNew := by
      simpa [Nat.add_sub_cancel_left] using finset_filter_interval_card a u (u + kNew) (by omega) hu
    rw [hcard1, hcard2]; omega
  exact ⟨ha, hdisj', hhi', hwt'⟩

private lemma generateRows_go_rem0 (u : Nat) (newMask wtU : UInt32) (posIdx : Nat)
    (firstNz : Bool) (pM nM : UInt32) (acc : Array BitRow) :
    generateRows.go u newMask wtU posIdx 0 firstNz pM nM acc =
      acc.push { pos := pM ||| newMask, neg := nM, wt := wtU } := by
  rw [generateRows.go]; simp

private lemma generateRows_go_ge (u : Nat) (newMask wtU : UInt32) (posIdx rem : Nat)
    (firstNz : Bool) (pM nM : UInt32) (acc : Array BitRow) (hrem : rem ≠ 0) (hge : posIdx ≥ u) :
    generateRows.go u newMask wtU posIdx rem firstNz pM nM acc = acc := by
  rw [generateRows.go]; simp [beq_false_of_ne hrem, hge]

private lemma generateRows_go_short (u : Nat) (newMask wtU : UInt32) (posIdx rem : Nat)
    (firstNz : Bool) (pM nM : UInt32) (acc : Array BitRow)
    (hrem : rem ≠ 0) (hlt : posIdx < u) (hshort : u - posIdx < rem) :
    generateRows.go u newMask wtU posIdx rem firstNz pM nM acc = acc := by
  rw [generateRows.go]; simp [beq_false_of_ne hrem, show ¬(posIdx ≥ u) by omega, hshort]

private lemma generateRows_go_step (u : Nat) (newMask wtU : UInt32) (posIdx rem : Nat)
    (firstNz : Bool) (pM nM : UInt32) (acc : Array BitRow)
    (hrem : rem ≠ 0) (hlt : posIdx < u) (hnshort : ¬(u - posIdx < rem)) :
    generateRows.go u newMask wtU posIdx rem firstNz pM nM acc =
      let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat posIdx
      let acc1 := generateRows.go u newMask wtU (posIdx + 1) (rem - 1) true (pM ||| bit) nM acc
      let acc2 := if u - posIdx > rem then generateRows.go u newMask wtU (posIdx + 1) rem firstNz pM nM acc1 else acc1
      if firstNz = true then generateRows.go u newMask wtU (posIdx + 1) (rem - 1) true pM (nM ||| bit) acc2 else acc2 := by
  rw [generateRows.go]; simp [beq_false_of_ne hrem, show ¬(posIdx ≥ u) by omega, hnshort]

private lemma generateRows_go_spec_rem0 {u w kNew a posIdx : Nat} {newMask pM nM : UInt32}
    {firstNz : Bool} {acc : Array BitRow}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hkw : kNew ≤ w) (hkOld_le : w - kNew ≤ u)
    (hnewMask_bit : ∀ c, bitAt32 newMask c = decide (u ≤ c ∧ c < u + kNew))
    (hpu : posIdx ≤ u) (hdisj : (pM &&& nM) = 0)
    (hhi : ∀ c ≥ posIdx, bitAt32 pM c = false ∧ bitAt32 nM c = false)
    (hpc : (popcount32 (pM ||| nM)).toNat = w - kNew) :
    ∃ L : List BitRow,
      (generateRows.go u newMask (UInt32.ofNat w) posIdx 0 firstNz pM nM acc).toList = acc.toList ++ L ∧
      (∀ br ∈ L, ValidBitRow a br ∧ br.wt.toNat = w ∧
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0)) ∧
      (∀ i j, (hij : i < j) → (hj : j < L.length) → (L[i]'(by omega)).gt (L[j]'hj) = true) ∧
      (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) →
        (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
        (∀ c, u + kNew ≤ c → br.vec c = 0) →
        (firstNz = false → 0 > 0 → ∃ c, posIdx ≤ c ∧ c < u ∧ (∀ j, posIdx ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
        br ∈ L) := by
  rw [generateRows_go_rem0, Array.toList_push]
  have hval := mk_valid_bitRow ha hu hkw hnewMask_bit hdisj (fun c hc => hhi c (by omega)) hpc
  refine ⟨[{ pos := pM ||| newMask, neg := nM, wt := UInt32.ofNat w }], rfl, ?_, ?_, ?_⟩
  · intro br hmem; rw [List.mem_singleton] at hmem; subst hmem
    refine ⟨hval, uint32_toNat_ofNat_lt (by omega), ?_⟩
    intro c hc; unfold BitRow.vec; dsimp only; rw [bitAt32_or, hnewMask_bit c]
    have hno : ¬(u ≤ c ∧ c < u + kNew) := by omega
    simp [hno]
  · intro i j hij hj; simp at hj; omega
  · intro br hbr hwt hpre hnew hhi_br _
    rw [List.mem_singleton]
    apply ValidBitRow.ext hbr hval
    have hzero_mid : ∀ c, posIdx ≤ c → c < u → br.vec c = 0 := by
      have hsum_pre : (∑ c : Fin a, if c.1 < posIdx ∨ (u ≤ c.1 ∧ c.1 < u + kNew) then (br.vec c.1).natAbs else 0) = w := by
        have hdisj_s : (Finset.univ.filter fun c : Fin a => c.1 < posIdx ∨ (u ≤ c.1 ∧ c.1 < u + kNew)) =
            (Finset.univ.filter fun c : Fin a => c.1 < posIdx) ∪
            (Finset.univ.filter fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew) := by
          ext c; simp
        rw [← Finset.sum_filter, hdisj_s, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro c h1 h2; simp at h1 h2; omega)]
        have hs1 : (∑ c ∈ Finset.univ.filter (fun c : Fin a => c.1 < posIdx), (br.vec c.1).natAbs) = w - kNew := by
          rw [Finset.sum_filter, ← hpc, popcount32_toNat_fin (pM ||| nM) (a := a) (by omega)
            (fun c hc => by rw [bitAt32_or, (hhi c (by omega)).1, (hhi c (by omega)).2]; rfl), Finset.card_filter]
          apply Finset.sum_congr rfl; intro c _
          by_cases hc : c.1 < posIdx
          · simp only [hc, ↓reduceIte, hpre c.1 hc, bitAt32_or]
            cases hp' : bitAt32 pM c.1 <;> cases hn' : bitAt32 nM c.1
            · simp
            · simp
            · simp
            · exfalso; have := congrArg (fun z => bitAt32 z c.1) hdisj
              rw [bitAt32_and, bitAt32_zero, hp', hn'] at this; simp at this
          · simp [hc, bitAt32_or, (hhi c.1 (by omega)).1, (hhi c.1 (by omega)).2]
        have hs2 : (∑ c ∈ Finset.univ.filter (fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew), (br.vec c.1).natAbs) = kNew := by
          have h1 : ∀ c ∈ Finset.univ.filter (fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew), (br.vec c.1).natAbs = 1 := by
            intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hnew c.1 hc.1 hc.2]; rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          simpa [Nat.add_sub_cancel_left] using finset_filter_interval_card a u (u + kNew) (by omega) hu
        rw [hs1, hs2]; omega
      intro c h1 h2
      have hca : c < a := by omega
      have hwt_sum := hbr.wt_eq_sum_natAbs; rw [hwt] at hwt_sum
      have hmem : (⟨c, hca⟩ : Fin a) ∉ Finset.univ.filter (fun x : Fin a => x.1 < posIdx ∨ (u ≤ x.1 ∧ x.1 < u + kNew)) := by
        simp; omega
      have hle : (br.vec c).natAbs + w ≤ w := by
        calc (br.vec c).natAbs + w
            = (br.vec c).natAbs + ∑ x ∈ Finset.univ.filter (fun x : Fin a => x.1 < posIdx ∨ (u ≤ x.1 ∧ x.1 < u + kNew)), (br.vec x.1).natAbs := by
                rw [← hsum_pre, Finset.sum_filter]
          _ = ∑ x ∈ insert (⟨c, hca⟩ : Fin a) (Finset.univ.filter (fun x : Fin a => x.1 < posIdx ∨ (u ≤ x.1 ∧ x.1 < u + kNew))), (br.vec x.1).natAbs :=
                (Finset.sum_insert (f := fun x : Fin a => (br.vec x.1).natAbs) hmem).symm
          _ ≤ ∑ x : Fin a, (br.vec x.1).natAbs := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = w := hwt_sum.symm
      exact Int.natAbs_eq_zero.mp (by omega)
    intro c _
    by_cases hc1 : c < posIdx
    · rw [hpre c hc1]; unfold BitRow.vec; dsimp only; rw [bitAt32_or, hnewMask_bit c]
      have hno : ¬(u ≤ c ∧ c < u + kNew) := by omega
      simp [hno]
    · by_cases hc2 : c < u
      · rw [hzero_mid c (by omega) hc2]; unfold BitRow.vec; dsimp only
        rw [bitAt32_or, (hhi c (by omega)).1, (hhi c (by omega)).2, hnewMask_bit c]
        have hno : ¬(u ≤ c ∧ c < u + kNew) := by omega
        simp [hno]
      · by_cases hc3 : c < u + kNew
        · rw [hnew c (by omega) hc3]; unfold BitRow.vec; dsimp only; rw [bitAt32_or, hnewMask_bit c]
          have hyes : u ≤ c ∧ c < u + kNew := ⟨by omega, hc3⟩
          simp [hyes]
        · rw [hhi_br c (by omega)]; unfold BitRow.vec; dsimp only
          rw [bitAt32_or, (hhi c (by omega)).1, (hhi c (by omega)).2, hnewMask_bit c]
          have hno : ¬(u ≤ c ∧ c < u + kNew) := by omega
          simp [hno]

private lemma generateRows_go_spec_short {u w kNew a posIdx rem : Nat} {newMask pM nM : UInt32}
    {firstNz : Bool} {acc : Array BitRow}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hkw : kNew ≤ w)
    (hpu : posIdx ≤ u) (hrem0 : rem ≠ 0) (hshort : u - posIdx < rem)
    (hdisj : (pM &&& nM) = 0)
    (hhi : ∀ c ≥ posIdx, bitAt32 pM c = false ∧ bitAt32 nM c = false)
    (hpc : (popcount32 (pM ||| nM)).toNat + rem = w - kNew) :
    ∃ L : List BitRow,
      (generateRows.go u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc).toList = acc.toList ++ L ∧
      (∀ br ∈ L, ValidBitRow a br ∧ br.wt.toNat = w ∧
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0)) ∧
      (∀ i j, (hij : i < j) → (hj : j < L.length) → (L[i]'(by omega)).gt (L[j]'hj) = true) ∧
      (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) →
        (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
        (∀ c, u + kNew ≤ c → br.vec c = 0) →
        (firstNz = false → rem > 0 → ∃ c, posIdx ≤ c ∧ c < u ∧ (∀ j, posIdx ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
        br ∈ L) := by
  have hgo_eq : generateRows.go u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc = acc := by
    by_cases hlt : posIdx < u
    · exact generateRows_go_short u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc hrem0 hlt hshort
    · exact generateRows_go_ge u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc hrem0 (by omega)
  rw [hgo_eq]
  refine ⟨[], by simp, fun _ h => by simp at h, fun _ _ _ hj => by simp at hj, ?_⟩
  intro br hbr hwt hpre hnew hhi_br _
  exfalso
  have hsum_ub : (∑ c : Fin a, (br.vec c.1).natAbs) ≤ (popcount32 (pM ||| nM)).toNat + (u - posIdx) + kNew := by
    have hpart : ∀ c : Fin a, (br.vec c.1).natAbs =
        (if c.1 < posIdx then (br.vec c.1).natAbs else 0) +
        (if posIdx ≤ c.1 ∧ c.1 < u then (br.vec c.1).natAbs else 0) +
        (if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) := by
      intro c
      by_cases h1 : c.1 < posIdx
      · have h2 : ¬(posIdx ≤ c.1 ∧ c.1 < u) := by omega
        have h3 : ¬(u ≤ c.1 ∧ c.1 < u + kNew) := by omega
        simp [h1, h2, h3]
      · by_cases h2 : c.1 < u
        · have h2' : posIdx ≤ c.1 ∧ c.1 < u := ⟨by omega, h2⟩
          have h3 : ¬(u ≤ c.1 ∧ c.1 < u + kNew) := by omega
          simp [h1, h2', h3]
        · by_cases h3 : c.1 < u + kNew
          · have h2' : ¬(posIdx ≤ c.1 ∧ c.1 < u) := by omega
            have h3' : u ≤ c.1 ∧ c.1 < u + kNew := ⟨by omega, h3⟩
            simp [h1, h2', h3']
          · have h2' : ¬(posIdx ≤ c.1 ∧ c.1 < u) := by omega
            have h3' : ¬(u ≤ c.1 ∧ c.1 < u + kNew) := by omega
            simp [h1, h2', h3', hhi_br c.1 (by omega)]
    have hsum_part : (∑ c : Fin a, (br.vec c.1).natAbs) =
        (∑ c : Fin a, if c.1 < posIdx then (br.vec c.1).natAbs else 0) +
        (∑ c : Fin a, if posIdx ≤ c.1 ∧ c.1 < u then (br.vec c.1).natAbs else 0) +
        (∑ c : Fin a, if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => hpart c
    rw [hsum_part]
    have hs1 : (∑ c : Fin a, if c.1 < posIdx then (br.vec c.1).natAbs else 0) = (popcount32 (pM ||| nM)).toNat := by
      rw [popcount32_toNat_fin (pM ||| nM) (a := a) (by omega)
        (fun c hc => by rw [bitAt32_or, (hhi c (by omega)).1, (hhi c (by omega)).2]; rfl), Finset.card_filter]
      apply Finset.sum_congr rfl; intro c _
      by_cases hc : c.1 < posIdx
      · simp only [hc, ↓reduceIte, hpre c.1 hc, bitAt32_or]
        cases hp' : bitAt32 pM c.1 <;> cases hn' : bitAt32 nM c.1
        · simp
        · simp
        · simp
        · exfalso; have := congrArg (fun z => bitAt32 z c.1) hdisj
          rw [bitAt32_and, bitAt32_zero, hp', hn'] at this; simp at this
      · simp [hc, bitAt32_or, (hhi c.1 (by omega)).1, (hhi c.1 (by omega)).2]
    have hs2 : (∑ c : Fin a, if posIdx ≤ c.1 ∧ c.1 < u then (br.vec c.1).natAbs else 0) ≤ u - posIdx := by
      calc _ ≤ ∑ c : Fin a, if posIdx ≤ c.1 ∧ c.1 < u then 1 else 0 :=
            Finset.sum_le_sum fun c _ => by split_ifs; exact hbr.vec_natAbs_le_one c.1; exact le_rfl
        _ = (Finset.univ.filter fun c : Fin a => posIdx ≤ c.1 ∧ c.1 < u).card := by rw [Finset.card_filter]
        _ = u - posIdx := finset_filter_interval_card a posIdx u (by omega) (by omega)
    have hs3 : (∑ c : Fin a, if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) = kNew := by
      have h1 : ∀ c : Fin a, (if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) =
          if u ≤ c.1 ∧ c.1 < u + kNew then 1 else 0 := fun c => by
        split_ifs with hr; rw [hnew c.1 hr.1 hr.2]; rfl; rfl
      simp_rw [h1, ← Finset.card_filter]
      simpa [Nat.add_sub_cancel_left] using finset_filter_interval_card a u (u + kNew) (by omega) hu
    omega
  have hwt_sum := hbr.wt_eq_sum_natAbs; omega

private lemma generateRows_go_spec_step {u w kNew a posIdx rem : Nat} {newMask pM nM : UInt32}
    {firstNz : Bool} {acc : Array BitRow}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hkw : kNew ≤ w)
    (hlt_u : posIdx < u) (hrem0 : rem ≠ 0) (hshort : ¬(u - posIdx < rem))
    (hdisj : (pM &&& nM) = 0)
    (hhi : ∀ c ≥ posIdx, bitAt32 pM c = false ∧ bitAt32 nM c = false)
    (hpc : (popcount32 (pM ||| nM)).toNat + rem = w - kNew)
    (hfnz : firstNz = true ↔ (pM ||| nM) ≠ 0)
    (ih : ∀ (rem' : Nat) (firstNz' : Bool) (pM' nM' : UInt32) (acc' : Array BitRow),
      (pM' &&& nM') = 0 →
      (∀ c ≥ posIdx + 1, bitAt32 pM' c = false ∧ bitAt32 nM' c = false) →
      (popcount32 (pM' ||| nM')).toNat + rem' = w - kNew →
      (firstNz' = true ↔ (pM' ||| nM') ≠ 0) →
      ∃ L : List BitRow,
        (generateRows.go u newMask (UInt32.ofNat w) (posIdx + 1) rem' firstNz' pM' nM' acc').toList = acc'.toList ++ L ∧
        (∀ br ∈ L, ValidBitRow a br ∧ br.wt.toNat = w ∧
          (∀ c < posIdx + 1, br.vec c = if bitAt32 pM' c then 1 else if bitAt32 nM' c then -1 else 0)) ∧
        (∀ i j, (hij : i < j) → (hj : j < L.length) → (L[i]'(by omega)).gt (L[j]'hj) = true) ∧
        (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
          (∀ c < posIdx + 1, br.vec c = if bitAt32 pM' c then 1 else if bitAt32 nM' c then -1 else 0) →
          (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
          (∀ c, u + kNew ≤ c → br.vec c = 0) →
          (firstNz' = false → rem' > 0 → ∃ c, posIdx + 1 ≤ c ∧ c < u ∧ (∀ j, posIdx + 1 ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
          br ∈ L)) :
    ∃ L : List BitRow,
      (generateRows.go u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc).toList = acc.toList ++ L ∧
      (∀ br ∈ L, ValidBitRow a br ∧ br.wt.toNat = w ∧
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0)) ∧
      (∀ i j, (hij : i < j) → (hj : j < L.length) → (L[i]'(by omega)).gt (L[j]'hj) = true) ∧
      (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) →
        (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
        (∀ c, u + kNew ≤ c → br.vec c = 0) →
        (firstNz = false → rem > 0 → ∃ c, posIdx ≤ c ∧ c < u ∧ (∀ j, posIdx ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
        br ∈ L) := by
  rw [generateRows_go_step u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc hrem0 hlt_u hshort]
  dsimp only
  let bit : UInt32 := (1 : UInt32) <<< UInt32.ofNat posIdx
  have hbit_spec : ∀ c, bitAt32 bit c = decide (c = posIdx) := fun c => bitAt32_one_shl (by omega)
  have hpop_or : ∀ (m : UInt32), (∀ c ≥ posIdx, bitAt32 m c = false) →
      (popcount32 (m ||| bit)).toNat = (popcount32 m).toNat + 1 := by
    intro m hm
    have hhi_m : ∀ c ≥ posIdx + 1, bitAt32 (m ||| bit) c = false := by
      intro c hc; rw [bitAt32_or, hm c (by omega), hbit_spec c]; simp [show c ≠ posIdx by omega]
    rw [popcount32_toNat_fin (m ||| bit) (a := posIdx + 1) (by omega) hhi_m,
        popcount32_toNat_fin m (a := posIdx + 1) (by omega) (fun c hc => hm c (by omega))]
    have hfilt : (Finset.univ.filter fun c : Fin (posIdx + 1) => bitAt32 (m ||| bit) c.1) =
        insert ⟨posIdx, by omega⟩ (Finset.univ.filter fun c : Fin (posIdx + 1) => bitAt32 m c.1) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        bitAt32_or, hbit_spec, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      tauto
    have hnotmem : (⟨posIdx, by omega⟩ : Fin (posIdx + 1)) ∉
        Finset.univ.filter (fun c : Fin (posIdx + 1) => bitAt32 m c.1) := by
      simp [hm posIdx le_rfl]
    rw [hfilt, Finset.card_insert_of_notMem hnotmem]
  have hdisj1 : ((pM ||| bit) &&& nM) = 0 := by
    rw [uint32_eq_zero_iff_bitAt32]; intro c _
    rw [bitAt32_and, bitAt32_or, hbit_spec c]
    by_cases hcp : c = posIdx
    · subst c; rw [(hhi posIdx le_rfl).2]; simp
    · simp only [hcp, decide_false, Bool.or_false]
      have := congrArg (fun z => bitAt32 z c) hdisj
      rwa [bitAt32_and, bitAt32_zero] at this
  have hhi1 : ∀ c ≥ posIdx + 1, bitAt32 (pM ||| bit) c = false ∧ bitAt32 nM c = false := by
    intro c hc; rw [bitAt32_or, (hhi c (by omega)).1, hbit_spec c]
    exact ⟨by simp [show c ≠ posIdx by omega], (hhi c (by omega)).2⟩
  have hpc1 : (popcount32 ((pM ||| bit) ||| nM)).toNat + (rem - 1) = w - kNew := by
    have hor : ((pM ||| bit) ||| nM) = ((pM ||| nM) ||| bit) := by
      rw [uint32_eq_iff_bitAt32]; intro c _; simp only [bitAt32_or]; cases bitAt32 pM c <;> cases bitAt32 bit c <;> cases bitAt32 nM c <;> rfl
    rw [hor, hpop_or (pM ||| nM) (fun c hc => by rw [bitAt32_or, (hhi c hc).1, (hhi c hc).2]; rfl)]
    omega
  have hnz1 : (true = true ↔ ((pM ||| bit) ||| nM) ≠ 0) := by
    simp only [true_iff, ne_eq]
    intro h0; have := congrArg (fun z => bitAt32 z posIdx) h0
    rw [bitAt32_or, bitAt32_or, hbit_spec posIdx, bitAt32_zero] at this; simp at this
  rcases ih (rem - 1) true (pM ||| bit) nM acc hdisj1 hhi1 hpc1 hnz1 with ⟨L1, hL1_eq, hL1_v, hL1_s, hL1_m⟩
  let acc1 := generateRows.go u newMask (UInt32.ofNat w) (posIdx + 1) (rem - 1) true (pM ||| bit) nM acc
  have hB2 : ∃ L2 : List BitRow,
      (if u - posIdx > rem then
        generateRows.go u newMask (UInt32.ofNat w) (posIdx + 1) rem firstNz pM nM acc1
       else acc1).toList = acc1.toList ++ L2 ∧
      (∀ br ∈ L2, ValidBitRow a br ∧ br.wt.toNat = w ∧
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) ∧
        br.vec posIdx = 0) ∧
      (∀ i j, (hij : i < j) → (hj : j < L2.length) → (L2[i]'(by omega)).gt (L2[j]'hj) = true) ∧
      (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) →
        br.vec posIdx = 0 →
        (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
        (∀ c, u + kNew ≤ c → br.vec c = 0) →
        (firstNz = false → rem > 0 → ∃ c, posIdx ≤ c ∧ c < u ∧ (∀ j, posIdx ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
        br ∈ L2) := by
    by_cases hgt : u - posIdx > rem
    · simp only [hgt, ↓reduceIte]
      rcases ih rem firstNz pM nM acc1 hdisj (fun c hc => hhi c (by omega)) hpc hfnz with ⟨L2, hL2_eq, hL2_v, hL2_s, hL2_m⟩
      refine ⟨L2, hL2_eq, ?_, hL2_s, ?_⟩
      · intro br hmem; rcases hL2_v br hmem with ⟨hv, hw, hpre2⟩
        refine ⟨hv, hw, fun c hc => hpre2 c (by omega), ?_⟩
        rw [hpre2 posIdx (by omega), (hhi posIdx le_rfl).1, (hhi posIdx le_rfl).2]; rfl
      · intro br hbr hwt hpre h0 hnew hhi_br hfnz_br
        apply hL2_m br hbr hwt _ hnew hhi_br
        · intro hf hr; rcases hfnz_br hf hr with ⟨c, hc1, hc2, hzc, h1c⟩
          have hne : c ≠ posIdx := fun h => by subst h; rw [h0] at h1c; omega
          exact ⟨c, by omega, hc2, fun j hj1 hj2 => hzc j (by omega) hj2, h1c⟩
        · intro c hc
          by_cases hcp : c < posIdx
          · exact hpre c hcp
          · have heq : c = posIdx := by omega
            subst c; rw [h0, (hhi posIdx le_rfl).1, (hhi posIdx le_rfl).2]; rfl
    · simp only [hgt, ↓reduceIte]
      refine ⟨[], by simp, fun _ h => by simp at h, fun _ _ _ hj => by simp at hj, ?_⟩
      intro br hbr hwt hpre h0 hnew hhi_br _
      exfalso
      have hsum_ub : (∑ c : Fin a, (br.vec c.1).natAbs) ≤ (popcount32 (pM ||| nM)).toNat + (u - (posIdx + 1)) + kNew := by
        have hpart : ∀ c : Fin a, (br.vec c.1).natAbs =
            (if c.1 < posIdx then (br.vec c.1).natAbs else 0) +
            (if posIdx + 1 ≤ c.1 ∧ c.1 < u then (br.vec c.1).natAbs else 0) +
            (if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) := by
          intro c
          by_cases h1 : c.1 < posIdx
          · have h2 : ¬(posIdx + 1 ≤ c.1 ∧ c.1 < u) := by omega
            have h3 : ¬(u ≤ c.1 ∧ c.1 < u + kNew) := by omega
            simp only [h1, h2, h3, ↓reduceIte, add_zero]
          · by_cases h2 : posIdx + 1 ≤ c.1 ∧ c.1 < u
            · have h3 : ¬(u ≤ c.1 ∧ c.1 < u + kNew) := by omega
              simp only [h1, h2, h3, and_self, ↓reduceIte, add_zero, zero_add]
            · by_cases h3 : u ≤ c.1 ∧ c.1 < u + kNew
              · simp only [h1, h2, h3, and_self, ↓reduceIte, add_zero, zero_add]
              · simp only [h1, h2, h3, ↓reduceIte, add_zero]
                by_cases hpe : c.1 = posIdx
                · rw [hpe, h0]; rfl
                · rw [hhi_br c.1 (by omega)]; rfl
        have hsum_part : (∑ c : Fin a, (br.vec c.1).natAbs) =
            (∑ c : Fin a, if c.1 < posIdx then (br.vec c.1).natAbs else 0) +
            (∑ c : Fin a, if posIdx + 1 ≤ c.1 ∧ c.1 < u then (br.vec c.1).natAbs else 0) +
            (∑ c : Fin a, if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => hpart c
        rw [hsum_part]
        have hs1 : (∑ c : Fin a, if c.1 < posIdx then (br.vec c.1).natAbs else 0) = (popcount32 (pM ||| nM)).toNat := by
          rw [popcount32_toNat_fin (pM ||| nM) (a := a) (by omega)
            (fun c hc => by rw [bitAt32_or, (hhi c (by omega)).1, (hhi c (by omega)).2]; rfl), Finset.card_filter]
          apply Finset.sum_congr rfl; intro c _
          by_cases hc : c.1 < posIdx
          · simp only [hc, ↓reduceIte, hpre c.1 hc, bitAt32_or]
            cases hp' : bitAt32 pM c.1 <;> cases hn' : bitAt32 nM c.1
            · simp
            · simp
            · simp
            · exfalso; have := congrArg (fun z => bitAt32 z c.1) hdisj
              rw [bitAt32_and, bitAt32_zero, hp', hn'] at this; simp at this
          · simp [hc, bitAt32_or, (hhi c.1 (by omega)).1, (hhi c.1 (by omega)).2]
        have hs2 : (∑ c : Fin a, if posIdx + 1 ≤ c.1 ∧ c.1 < u then (br.vec c.1).natAbs else 0) ≤ u - (posIdx + 1) := by
          calc _ ≤ ∑ c : Fin a, if posIdx + 1 ≤ c.1 ∧ c.1 < u then 1 else 0 :=
                Finset.sum_le_sum fun c _ => by split_ifs; exact hbr.vec_natAbs_le_one c.1; exact le_rfl
            _ = (Finset.univ.filter fun c : Fin a => posIdx + 1 ≤ c.1 ∧ c.1 < u).card := by rw [Finset.card_filter]
            _ = u - (posIdx + 1) := finset_filter_interval_card a (posIdx + 1) u (by omega) (by omega)
        have hs3 : (∑ c : Fin a, if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) = kNew := by
          have h1 : ∀ c : Fin a, (if u ≤ c.1 ∧ c.1 < u + kNew then (br.vec c.1).natAbs else 0) =
              if u ≤ c.1 ∧ c.1 < u + kNew then 1 else 0 := fun c => by
            split_ifs with hr; rw [hnew c.1 hr.1 hr.2]; rfl; rfl
          simp_rw [h1, ← Finset.card_filter]
          simpa [Nat.add_sub_cancel_left] using finset_filter_interval_card a u (u + kNew) (by omega) hu
        omega
      have hwt_sum := hbr.wt_eq_sum_natAbs; omega
  rcases hB2 with ⟨L2, hL2_eq, hL2_v, hL2_s, hL2_m⟩
  let acc2 := if u - posIdx > rem then
    generateRows.go u newMask (UInt32.ofNat w) (posIdx + 1) rem firstNz pM nM acc1 else acc1
  have hB3 : ∃ L3 : List BitRow,
      (if firstNz = true then
        generateRows.go u newMask (UInt32.ofNat w) (posIdx + 1) (rem - 1) true pM (nM ||| bit) acc2
       else acc2).toList = acc2.toList ++ L3 ∧
      (∀ br ∈ L3, ValidBitRow a br ∧ br.wt.toNat = w ∧
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) ∧
        br.vec posIdx = -1) ∧
      (∀ i j, (hij : i < j) → (hj : j < L3.length) → (L3[i]'(by omega)).gt (L3[j]'hj) = true) ∧
      (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
        (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) →
        br.vec posIdx = -1 →
        (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
        (∀ c, u + kNew ≤ c → br.vec c = 0) →
        (firstNz = false → rem > 0 → ∃ c, posIdx ≤ c ∧ c < u ∧ (∀ j, posIdx ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
        br ∈ L3) := by
    cases firstNz
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨[], by simp, fun _ h => by simp at h, fun _ _ _ hj => by simp at hj, ?_⟩
      intro br _ _ _ hm1 _ _ hfnz_br
      exfalso
      rcases hfnz_br trivial (by omega) with ⟨c, hc1, _, hzc, h1c⟩
      by_cases hcp : c = posIdx
      · subst c; omega
      · have := hzc posIdx le_rfl (by omega); omega
    · simp only [↓reduceIte]
      have hdisj3 : (pM &&& (nM ||| bit)) = 0 := by
        rw [uint32_eq_zero_iff_bitAt32]; intro c _
        rw [bitAt32_and, bitAt32_or, hbit_spec c]
        by_cases hcp : c = posIdx
        · subst c; rw [(hhi posIdx le_rfl).1]; simp
        · simp only [hcp, decide_false, Bool.or_false]
          have := congrArg (fun z => bitAt32 z c) hdisj
          rwa [bitAt32_and, bitAt32_zero] at this
      have hhi3 : ∀ c ≥ posIdx + 1, bitAt32 pM c = false ∧ bitAt32 (nM ||| bit) c = false := by
        intro c hc; rw [bitAt32_or, (hhi c (by omega)).2, hbit_spec c]
        exact ⟨(hhi c (by omega)).1, by simp [show c ≠ posIdx by omega]⟩
      have hpc3 : (popcount32 (pM ||| (nM ||| bit))).toNat + (rem - 1) = w - kNew := by
        have hor : (pM ||| (nM ||| bit)) = ((pM ||| nM) ||| bit) := by
          rw [uint32_eq_iff_bitAt32]; intro c _; simp only [bitAt32_or]; cases bitAt32 pM c <;> cases bitAt32 nM c <;> cases bitAt32 bit c <;> rfl
        rw [hor, hpop_or (pM ||| nM) (fun c hc => by rw [bitAt32_or, (hhi c hc).1, (hhi c hc).2]; rfl)]
        omega
      have hnz3 : (true = true ↔ (pM ||| (nM ||| bit)) ≠ 0) := by
        simp only [true_iff, ne_eq]
        intro h0; have := congrArg (fun z => bitAt32 z posIdx) h0
        rw [bitAt32_or, bitAt32_or, hbit_spec posIdx, bitAt32_zero] at this; simp at this
      rcases ih (rem - 1) true pM (nM ||| bit) acc2 hdisj3 hhi3 hpc3 hnz3 with ⟨L3, hL3_eq, hL3_v, hL3_s, hL3_m⟩
      refine ⟨L3, hL3_eq, ?_, hL3_s, ?_⟩
      · intro br hmem; rcases hL3_v br hmem with ⟨hv, hw, hpre3⟩
        refine ⟨hv, hw, ?_, ?_⟩
        · intro c hc; rw [hpre3 c (by omega), bitAt32_or, hbit_spec c]
          simp [show c ≠ posIdx by omega]
        · rw [hpre3 posIdx (by omega), (hhi posIdx le_rfl).1, bitAt32_or, hbit_spec posIdx]; simp
      · intro br hbr hwt hpre hm1 hnew hhi_br _
        apply hL3_m br hbr hwt _ hnew hhi_br (fun hc => by simp at hc)
        intro c hc
        by_cases hcp : c < posIdx
        · rw [hpre c hcp, bitAt32_or, hbit_spec c]; simp [show c ≠ posIdx by omega]
        · have heq : c = posIdx := by omega
          subst c; rw [hm1, (hhi posIdx le_rfl).1, bitAt32_or, hbit_spec posIdx]; simp
  rcases hB3 with ⟨L3, hL3_eq, hL3_v, hL3_s, hL3_m⟩
  have hL1_pos : ∀ br ∈ L1, ValidBitRow a br ∧ br.wt.toNat = w ∧
      (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) ∧
      br.vec posIdx = 1 := by
    intro br hmem; rcases hL1_v br hmem with ⟨hv, hw, hpre1⟩
    refine ⟨hv, hw, ?_, ?_⟩
    · intro c hc; rw [hpre1 c (by omega), bitAt32_or, hbit_spec c]; simp [show c ≠ posIdx by omega]
    · rw [hpre1 posIdx (by omega), bitAt32_or, hbit_spec posIdx]; simp
  have hgt_cross : ∀ r1 r2 : BitRow, ValidBitRow a r1 → ValidBitRow a r2 →
      (∀ c < posIdx, r1.vec c = r2.vec c) → r2.vec posIdx < r1.vec posIdx → r1.gt r2 = true :=
    fun r1 r2 h1 h2 hag hlt => (BitRow.gt_iff h1 h2).mpr ⟨posIdx, by omega, hag, hlt⟩
  have hcat_sort : ∀ (A B : List BitRow),
      (∀ i j, (hij : i < j) → (hj : j < A.length) → (A[i]'(by omega)).gt (A[j]'hj) = true) →
      (∀ i j, (hij : i < j) → (hj : j < B.length) → (B[i]'(by omega)).gt (B[j]'hj) = true) →
      (∀ x ∈ A, ∀ y ∈ B, x.gt y = true) →
      ∀ i j, (hij : i < j) → (hj : j < (A ++ B).length) → ((A ++ B)[i]'(by omega)).gt ((A ++ B)[j]'hj) = true := by
    intro A B hA hB hAB i j hij hj
    rw [List.length_append] at hj
    by_cases hi : i < A.length
    · by_cases hjA : j < A.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hjA]; exact hA i j hij hjA
      · rw [List.getElem_append_left hi, List.getElem_append_right (by omega)]
        exact hAB _ (List.getElem_mem hi) _ (List.getElem_mem (by omega))
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      exact hB (i - A.length) (j - A.length) (by omega) (by omega)
  have htoList_eq : (if firstNz = true then
      generateRows.go u newMask (UInt32.ofNat w) (posIdx + 1) (rem - 1) true pM (nM ||| bit) acc2
     else acc2).toList = acc.toList ++ (L1 ++ L2 ++ L3) := by
    calc _ = acc2.toList ++ L3 := hL3_eq
      _ = (acc1.toList ++ L2) ++ L3 := by rw [hL2_eq]
      _ = ((acc.toList ++ L1) ++ L2) ++ L3 := by rw [hL1_eq]
      _ = acc.toList ++ (L1 ++ L2 ++ L3) := by simp [List.append_assoc]
  refine ⟨L1 ++ L2 ++ L3, htoList_eq, ?_, ?_, ?_⟩
  · intro br hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · rcases hL1_pos br h1 with ⟨hv, hw, hp, _⟩; exact ⟨hv, hw, hp⟩
    · rcases hL2_v br h2 with ⟨hv, hw, hp, _⟩; exact ⟨hv, hw, hp⟩
    · rcases hL3_v br h3 with ⟨hv, hw, hp, _⟩; exact ⟨hv, hw, hp⟩
  · apply hcat_sort (L1 ++ L2) L3
    · apply hcat_sort L1 L2 hL1_s hL2_s
      intro x hx y hy
      rcases hL1_pos x hx with ⟨hvx, _, hpx, hx1⟩
      rcases hL2_v y hy with ⟨hvy, _, hpy, hy0⟩
      exact hgt_cross x y hvx hvy (fun c hc => (hpx c hc).trans (hpy c hc).symm) (by omega)
    · exact hL3_s
    · intro x hx y hy
      rcases hL3_v y hy with ⟨hvy, _, hpy, hym1⟩
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rcases hL1_pos x hx1 with ⟨hvx, _, hpx, hx1v⟩
        exact hgt_cross x y hvx hvy (fun c hc => (hpx c hc).trans (hpy c hc).symm) (by omega)
      · rcases hL2_v x hx2 with ⟨hvx, _, hpx, hx0⟩
        exact hgt_cross x y hvx hvy (fun c hc => (hpx c hc).trans (hpy c hc).symm) (by omega)
  · intro br hbr hwt hpre hnew hhi_br hfnz_br
    simp only [List.mem_append]
    rcases hbr.vec_ternary posIdx with hv1 | hvm1 | hv0
    · left; left
      apply hL1_m br hbr hwt _ hnew hhi_br (fun hc => by simp at hc)
      intro c hc
      by_cases hcp : c < posIdx
      · rw [hpre c hcp, bitAt32_or, hbit_spec c]; simp [show c ≠ posIdx by omega]
      · have heq : c = posIdx := by omega
        subst c; rw [hv1, bitAt32_or, hbit_spec posIdx]; simp
    · right
      exact hL3_m br hbr hwt hpre hvm1 hnew hhi_br hfnz_br
    · left; right
      exact hL2_m br hbr hwt hpre hv0 hnew hhi_br hfnz_br

private lemma generateRows_go_spec {u w kNew a : Nat} {newMask : UInt32}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hkw : kNew ≤ w) (hkOld_le : w - kNew ≤ u)
    (hnewMask_bit : ∀ c, bitAt32 newMask c = decide (u ≤ c ∧ c < u + kNew)) :
    ∀ (posIdx rem : Nat) (firstNz : Bool) (pM nM : UInt32) (acc : Array BitRow),
      posIdx ≤ u → (pM &&& nM) = 0 →
      (∀ c ≥ posIdx, bitAt32 pM c = false ∧ bitAt32 nM c = false) →
      (popcount32 (pM ||| nM)).toNat + rem = w - kNew →
      (firstNz = true ↔ (pM ||| nM) ≠ 0) →
      ∃ L : List BitRow,
        (generateRows.go u newMask (UInt32.ofNat w) posIdx rem firstNz pM nM acc).toList = acc.toList ++ L ∧
        (∀ br ∈ L, ValidBitRow a br ∧ br.wt.toNat = w ∧
          (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0)) ∧
        (∀ i j, (hij : i < j) → (hj : j < L.length) → (L[i]'(by omega)).gt (L[j]'hj) = true) ∧
        (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
          (∀ c < posIdx, br.vec c = if bitAt32 pM c then 1 else if bitAt32 nM c then -1 else 0) →
          (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
          (∀ c, u + kNew ≤ c → br.vec c = 0) →
          (firstNz = false → rem > 0 → ∃ c, posIdx ≤ c ∧ c < u ∧ (∀ j, posIdx ≤ j → j < c → br.vec j = 0) ∧ br.vec c = 1) →
          br ∈ L) := by
  intro posIdx
  induction hstep : u - posIdx generalizing posIdx with
  | zero =>
    intro rem firstNz pM nM acc hpu hdisj hhi hpc hfnz
    by_cases hrem0 : rem = 0
    · subst hrem0
      exact generateRows_go_spec_rem0 ha hu hkw hkOld_le hnewMask_bit hpu hdisj hhi ((Nat.add_zero _).symm.trans hpc)
    · have hshort : u - posIdx < rem := Nat.lt_of_le_of_ne (hstep ▸ Nat.zero_le rem) (fun h => hrem0 (hstep ▸ h).symm)
      exact generateRows_go_spec_short ha hu hkw hpu hrem0 hshort hdisj hhi hpc
  | succ d ih =>
    intro rem firstNz pM nM acc hpu hdisj hhi hpc hfnz
    by_cases hrem0 : rem = 0
    · subst hrem0
      exact generateRows_go_spec_rem0 ha hu hkw hkOld_le hnewMask_bit hpu hdisj hhi ((Nat.add_zero _).symm.trans hpc)
    · by_cases hshort : u - posIdx < rem
      · exact generateRows_go_spec_short ha hu hkw hpu hrem0 hshort hdisj hhi hpc
      · have hlt : posIdx < u := Nat.lt_of_sub_eq_succ hstep
        have hd1 : u - (posIdx + 1) = d := by rw [Nat.sub_add_eq, hstep]; rfl
        have hle1 : posIdx + 1 ≤ u := hlt
        exact generateRows_go_spec_step ha hu hkw hlt hrem0 hshort hdisj hhi hpc hfnz
          (fun rem' firstNz' pM' nM' acc' => ih (posIdx + 1) hd1 rem' firstNz' pM' nM' acc' hle1)

/-- Completeness and validity of `generateRows` for `ell = 1` and `ell ≥ 2`, plus strict
descending-lex ordering for `findLexStart`. -/
theorem generateRows_spec {ell u w kNew a : Nat}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hkw : kNew ≤ w) (hkOld_le : w - kNew ≤ u) :
    (∀ br ∈ (generateRows ell u w kNew).toList, ValidBitRow a br ∧ br.wt.toNat = w) ∧
    (∀ i j, (hij : i < j) → (hj : j < (generateRows ell u w kNew).size) →
      ((generateRows ell u w kNew)[i]'(by omega)).gt ((generateRows ell u w kNew)[j]'hj) = true) ∧
    (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
      (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
      (∀ c, u + kNew ≤ c → br.vec c = 0) →
      (ell = 1 → ∃ p m, p + m = w - kNew ∧ m ≤ p ∧ p + m ≤ u ∧
        (∀ c < p, br.vec c = 1) ∧
        (∀ c, p ≤ c → c < p + m → br.vec c = -1) ∧
        (∀ c, p + m ≤ c → c < u → br.vec c = 0)) →
      (ell ≠ 1 → w - kNew > 0 → ∃ c < u, (∀ j < c, br.vec j = 0) ∧ br.vec c = 1) →
      br ∈ (generateRows ell u w kNew).toList) := by
  set kOld := w - kNew
  set newMask : UInt32 :=
    if kNew == 0 then 0
    else (((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u
  have hnewMask_bit : ∀ c, bitAt32 newMask c = decide (u ≤ c ∧ c < u + kNew) := by
    intro c; dsimp only [newMask]
    by_cases hk0 : kNew = 0
    · subst hk0; simp [bitAt32_zero]
    · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte]
      exact bitAt32_shl_mask (by omega) (by omega) (by omega)
  have hgen_k0 : kOld = 0 → generateRows ell u w kNew = #[{ pos := newMask, neg := 0, wt := UInt32.ofNat w }] := by
    intro hk0; unfold generateRows
    have hle : ¬ (w - kNew > u) := by omega
    have hb : (w - kNew == 0) = true := beq_iff_eq.mpr hk0
    simp only [hle, hb, ↓reduceIte]; rfl
  have hgen_e1 : kOld ≠ 0 → ell = 1 →
      generateRows ell u w kNew =
      Id.run (forIn [0 : kOld / 2 + 1] (#[] : Array BitRow) fun m out =>
        pure (ForInStep.yield (out.push (
          let p := kOld - m
          let posOld : UInt32 := if p == 0 then 0 else ((1 : UInt32) <<< UInt32.ofNat p) - 1
          let negOld : UInt32 :=
            if m == 0 then 0 else (((1 : UInt32) <<< UInt32.ofNat m) - 1) <<< UInt32.ofNat p
          { pos := posOld ||| newMask, neg := negOld, wt := UInt32.ofNat w })))) := by
    intro hk0 he1; subst he1; unfold generateRows
    have hle : ¬ (w - kNew > u) := by omega
    have hb : (w - kNew == 0) = false := beq_false_of_ne hk0
    simp only [hle, hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    dsimp only [Id.run, pure, bind]
  have hgen_go : kOld ≠ 0 → ell ≠ 1 →
      generateRows ell u w kNew = generateRows.go u newMask (UInt32.ofNat w) 0 kOld false 0 0 #[] := by
    intro hk0 he1; unfold generateRows
    have hle : ¬ (w - kNew > u) := by omega
    have hb0 : (w - kNew == 0) = false := beq_false_of_ne hk0
    have hb1 : (ell == 1) = false := beq_false_of_ne he1
    simp only [hle, hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rfl
  by_cases hkOld0 : kOld = 0
  · have hlist0 : (generateRows ell u w kNew).toList = [{ pos := newMask, neg := 0, wt := UInt32.ofNat w }] := by
      rw [hgen_k0 hkOld0]
    have hw_eq : w = kNew := by omega
    have hval0 : ValidBitRow a { pos := newMask, neg := 0, wt := UInt32.ofNat w } := by
      simpa [UInt32.zero_or] using mk_valid_bitRow ha hu hkw hnewMask_bit (pM := 0) (nM := 0) (by decide)
        (fun _ _ => ⟨bitAt32_zero _, bitAt32_zero _⟩)
        (by rw [show (popcount32 (0 ||| 0)).toNat = 0 by decide]; omega)
    refine ⟨?_, ?_, ?_⟩
    · intro br hmem; rw [hlist0, List.mem_singleton] at hmem; subst hmem
      exact ⟨hval0, uint32_toNat_ofNat_lt (by omega)⟩
    · intro i j hij hj
      have hsz : (generateRows ell u w kNew).size = 1 := by
        rw [← Array.length_toList, hlist0]; rfl
      omega
    · intro br hbr hwt hnew hhi _ _
      rw [hlist0, List.mem_singleton]
      apply ValidBitRow.ext hbr hval0
      intro c hca
      have hzero_old : ∀ j < u, br.vec j = 0 := by
        have hsum_new : (∑ j : Fin a, if u ≤ j.1 ∧ j.1 < u + kNew then (br.vec j.1).natAbs else 0) = kNew := by
          have h1 : ∀ j : Fin a, (if u ≤ j.1 ∧ j.1 < u + kNew then (br.vec j.1).natAbs else 0) =
              if u ≤ j.1 ∧ j.1 < u + kNew then 1 else 0 := fun j => by
            split_ifs with hr
            · rw [hnew j.1 hr.1 hr.2]; rfl
            · rfl
          simp_rw [h1, ← Finset.card_filter]
          simpa [Nat.add_sub_cancel_left] using finset_filter_interval_card a u (u + kNew) (by omega) hu
        have hwt_sum := hbr.wt_eq_sum_natAbs; rw [hwt] at hwt_sum
        intro j hju
        have hlt_a : j < a := by omega
        have hrem_zero : (br.vec j).natAbs + kNew ≤ w := by
          rw [hwt_sum, ← hsum_new]
          have hmem : (⟨j, hlt_a⟩ : Fin a) ∉ Finset.univ.filter (fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew) := by
            simp; omega
          rw [← Finset.sum_filter]
          have hsub : insert (⟨j, hlt_a⟩ : Fin a) (Finset.univ.filter (fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew)) ⊆ Finset.univ :=
            Finset.subset_univ _
          calc (br.vec j).natAbs + ∑ x ∈ Finset.univ.filter (fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew), (br.vec x.1).natAbs
              = ∑ x ∈ insert (⟨j, hlt_a⟩ : Fin a) (Finset.univ.filter (fun c : Fin a => u ≤ c.1 ∧ c.1 < u + kNew)), (br.vec x.1).natAbs :=
                  (Finset.sum_insert (f := fun x : Fin a => (br.vec x.1).natAbs) hmem).symm
            _ ≤ ∑ x : Fin a, (br.vec x.1).natAbs :=
                  Finset.sum_le_sum_of_subset hsub
        exact Int.natAbs_eq_zero.mp (by omega)
      change br.vec c = (if bitAt32 newMask c then 1 else if bitAt32 0 c then -1 else 0)
      rw [hnewMask_bit c, bitAt32_zero]
      by_cases hcu : c < u
      · have h1 : ¬(u ≤ c ∧ c < u + kNew) := by omega
        rw [hzero_old c hcu]; simp [h1]
      · by_cases hcuk : c < u + kNew
        · have h1 : u ≤ c ∧ c < u + kNew := ⟨by omega, hcuk⟩
          rw [hnew c (by omega) hcuk]; simp [h1]
        · have h1 : ¬(u ≤ c ∧ c < u + kNew) := by omega
          rw [hhi c (by omega)]; simp [h1]
  · by_cases hell1 : ell = 1
    · let rowOf (m : Nat) : BitRow :=
        let p := kOld - m
        let posOld : UInt32 := if p == 0 then 0 else ((1 : UInt32) <<< UInt32.ofNat p) - 1
        let negOld : UInt32 := if m == 0 then 0 else (((1 : UInt32) <<< UInt32.ofNat m) - 1) <<< UInt32.ofNat p
        { pos := posOld ||| newMask, neg := negOld, wt := UInt32.ofNat w }
      have hlist : (generateRows ell u w kNew).toList = (List.range (kOld / 2 + 1)).map rowOf := by
        rw [hgen_e1 hkOld0 hell1]
        change (Id.run (forIn [0 : kOld / 2 + 1] (#[] : Array BitRow)
          fun m out => pure (ForInStep.yield (out.push (rowOf m))))).toList = _
        rw [forIn_range_foldl, foldl_push_toList]
        simp
      have hrow_valid : ∀ m ≤ kOld / 2, ValidBitRow a (rowOf m) ∧ (rowOf m).wt.toNat = w ∧
          (∀ c < kOld - m, (rowOf m).vec c = 1) ∧
          (∀ c, kOld - m ≤ c → c < kOld → (rowOf m).vec c = -1) ∧
          (∀ c, kOld ≤ c → c < u → (rowOf m).vec c = 0) ∧
          (∀ c, u ≤ c → c < u + kNew → (rowOf m).vec c = 1) ∧
          (∀ c, u + kNew ≤ c → (rowOf m).vec c = 0) := by
        intro m hm
        set p := kOld - m
        set posOld : UInt32 := if p == 0 then 0 else ((1 : UInt32) <<< UInt32.ofNat p) - 1
        set negOld : UInt32 := if m == 0 then 0 else (((1 : UInt32) <<< UInt32.ofNat m) - 1) <<< UInt32.ofNat p
        have hpos_bit : ∀ c, bitAt32 posOld c = decide (c < p) := by
          intro c; dsimp only [posOld]
          by_cases hp0 : p = 0
          · simp [hp0, bitAt32_zero]
          · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
            exact bitAt32_mask_lt (by omega)
        have hneg_bit : ∀ c, bitAt32 negOld c = decide (p ≤ c ∧ c < p + m) := by
          intro c; dsimp only [negOld]
          by_cases hm0 : m = 0
          · subst hm0; simp [bitAt32_zero]
          · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
            exact bitAt32_shl_mask (by omega) (by omega) (by omega)
        have hdisj : (posOld &&& negOld) = 0 := by
          rw [uint32_eq_zero_iff_bitAt32]; intro c _
          rw [bitAt32_and, hpos_bit c, hneg_bit c]
          by_cases hcp : c < p
          · simp [hcp, show ¬(p ≤ c ∧ c < p + m) by omega]
          · simp [hcp]
        have hhi : ∀ c ≥ u, bitAt32 posOld c = false ∧ bitAt32 negOld c = false := by
          intro c hc; rw [hpos_bit c, hneg_bit c]
          exact ⟨by simp [show ¬(c < p) by omega], by simp [show ¬(p ≤ c ∧ c < p + m) by omega]⟩
        have hpc : (popcount32 (posOld ||| negOld)).toNat = kOld := by
          have hhi_or : ∀ c ≥ u, bitAt32 (posOld ||| negOld) c = false := by
            intro c hc; rw [bitAt32_or, (hhi c hc).1, (hhi c hc).2]; rfl
          rw [popcount32_toNat_fin _ (a := u) (by omega) hhi_or]
          have hfilt : (Finset.univ.filter fun c : Fin u => bitAt32 (posOld ||| negOld) c.1) =
              Finset.univ.filter fun c : Fin u => 0 ≤ c.1 ∧ c.1 < kOld := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitAt32_or,
              hpos_bit, hneg_bit, Bool.or_eq_true, decide_eq_true_eq, Nat.zero_le]
            omega
          rw [hfilt]; simpa using finset_filter_interval_card u 0 kOld (Nat.zero_le _) hkOld_le
        have hval := mk_valid_bitRow ha hu hkw hnewMask_bit hdisj hhi hpc
        refine ⟨hval, uint32_toNat_ofNat_lt (by omega), ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc; unfold BitRow.vec; dsimp only [rowOf]; rw [bitAt32_or, hpos_bit c]; simp [hc]
        · intro c h1 h2; unfold BitRow.vec; dsimp only [rowOf]
          rw [bitAt32_or, hpos_bit c, hnewMask_bit c, hneg_bit c]
          have : ¬(c < p) := by omega
          have : ¬(u ≤ c ∧ c < u + kNew) := by omega
          have : p ≤ c ∧ c < p + m := ⟨by omega, by omega⟩
          simp [*]
        · intro c h1 h2; unfold BitRow.vec; dsimp only [rowOf]
          rw [bitAt32_or, hpos_bit c, hnewMask_bit c, hneg_bit c]
          have : ¬(c < p) := by omega
          have : ¬(u ≤ c ∧ c < u + kNew) := by omega
          have : ¬(p ≤ c ∧ c < p + m) := by omega
          simp [*]
        · intro c h1 h2; unfold BitRow.vec; dsimp only [rowOf]
          rw [bitAt32_or, hnewMask_bit c]
          have : u ≤ c ∧ c < u + kNew := ⟨h1, h2⟩
          simp [this]
        · intro c hc; exact hval.vec_eq_zero_of_ge (by omega) |> fun _ => by
            unfold BitRow.vec; dsimp only [rowOf]
            rw [bitAt32_or, hpos_bit c, hnewMask_bit c, hneg_bit c]
            have : ¬(c < p) := by omega
            have : ¬(u ≤ c ∧ c < u + kNew) := by omega
            have : ¬(p ≤ c ∧ c < p + m) := by omega
            simp [*]
      refine ⟨?_, ?_, ?_⟩
      · intro br hmem
        rw [hlist, List.mem_map] at hmem
        rcases hmem with ⟨m, hm, rfl⟩
        rw [List.mem_range] at hm
        exact ⟨(hrow_valid m (by omega)).1, (hrow_valid m (by omega)).2.1⟩
      · intro i j hij hj
        have hsz : (generateRows ell u w kNew).size = kOld / 2 + 1 := by
          rw [← Array.length_toList, hlist, List.length_map, List.length_range]
        have hi_lt : i < (generateRows ell u w kNew).size := by omega
        have hget : ∀ idx (hidx : idx < (generateRows ell u w kNew).size),
            (generateRows ell u w kNew)[idx]'hidx = rowOf idx := by
          intro idx hidx
          have := Array.getElem_toList (xs := generateRows ell u w kNew) (i := idx) (h := hidx)
          rw [← this]; simp [hlist, List.getElem_map, List.getElem_range]
        rw [hget i hi_lt, hget j hj]
        have hvi := (hrow_valid i (by omega))
        have hvj := (hrow_valid j (by omega))
        rw [BitRow.gt_iff hvi.1 hvj.1]
        refine ⟨kOld - j, by omega, ?_, ?_⟩
        · intro c hc
          rw [hvi.2.2.1 c (by omega), hvj.2.2.1 c hc]
        · rw [hvi.2.2.1 (kOld - j) (by omega), hvj.2.2.2.1 (kOld - j) le_rfl (by omega)]
          omega
      · intro br hbr _ hnew hhi h1 _
        rcases h1 hell1 with ⟨p, m, hpm, hmp, hpmu, hp1, hm1, hz0⟩
        rw [hlist, List.mem_map]
        refine ⟨m, List.mem_range.mpr (by omega), ?_⟩
        have hvm := hrow_valid m (by omega)
        apply ValidBitRow.ext hvm.1 hbr
        intro c _
        by_cases hcp : c < p
        · rw [hvm.2.2.1 c (by omega), hp1 c hcp]
        · by_cases hck : c < kOld
          · rw [hvm.2.2.2.1 c (by omega) hck, hm1 c (by omega) (by omega)]
          · by_cases hcu : c < u
            · rw [hvm.2.2.2.2.1 c (by omega) hcu, hz0 c (by omega) hcu]
            · by_cases hcuk : c < u + kNew
              · rw [hvm.2.2.2.2.2.1 c (by omega) hcuk, hnew c (by omega) hcuk]
              · rw [hvm.2.2.2.2.2.2 c (by omega), hhi c (by omega)]
    · rcases generateRows_go_spec ha hu hkw hkOld_le hnewMask_bit 0 kOld false 0 0 #[]
        (Nat.zero_le u) (by decide)
        (fun _ _ => ⟨bitAt32_zero _, bitAt32_zero _⟩)
        (by rw [show (popcount32 (0 ||| 0)).toNat = 0 by decide]; omega)
        (by simp) with ⟨L, hL_eq, hL_v, hL_s, hL_m⟩
      have htoList : (generateRows ell u w kNew).toList = L := by
        rw [hgen_go hkOld0 hell1]; simpa using hL_eq
      refine ⟨?_, ?_, ?_⟩
      · intro br hmem
        rw [htoList] at hmem; rcases hL_v br hmem with ⟨hv, hw, _⟩; exact ⟨hv, hw⟩
      · intro i j hij hj
        have hi_lt : i < (generateRows ell u w kNew).size := by omega
        have hiL : i < L.length := by rw [← htoList]; exact hi_lt
        have hjL : j < L.length := by rw [← htoList]; exact hj
        have hget : ∀ idx (hidx : idx < (generateRows ell u w kNew).size) (hidxL : idx < L.length),
            (generateRows ell u w kNew)[idx]'hidx = L[idx]'hidxL := by
          intro idx hidx hidxL
          rw [← Array.getElem_toList (h := hidx)]
          exact List.getElem_of_eq htoList hidx
        rw [hget i hi_lt hiL, hget j hj hjL]
        exact hL_s i j hij hjL
      · intro br hbr hwt hnew hhi _ h2
        rw [htoList]
        apply hL_m br hbr hwt (fun c hc => by omega) hnew hhi
        intro _ _
        rcases h2 hell1 (by omega) with ⟨c, hcu, hzc, h1c⟩
        exact ⟨c, Nat.zero_le c, hcu, fun j _ hjc => hzc j hjc, h1c⟩

/-- Exact specification of `findLexStart`: on any descending-sorted array `cands`, returns the
first index `idx` with `prev.gt cands[idx] = true` (so every `br ∈ cands` with `prev.gt br = true`
appears at some index `≥ findLexStart cands prev`). -/
theorem findLexStart_spec {a : Nat} {cands : Array BitRow} {prev : BitRow}
    (hprev : ValidBitRow a prev)
    (hvalid : ∀ i (hi : i < cands.size), ValidBitRow a (cands[i]'hi))
    (hdesc : ∀ i j, (hij : i < j) → (hj : j < cands.size) → (cands[i]'(by omega)).gt (cands[j]'hj) = true) :
    findLexStart cands prev ≤ cands.size ∧
    ∀ i (hi : i < cands.size), prev.gt (cands[i]'hi) = true → findLexStart cands prev ≤ i := by
  have hgo : ∀ (d lo hi : Nat), hi - lo = d → lo ≤ hi → hi ≤ cands.size →
      (∀ i (hi' : i < cands.size), i < lo → prev.gt (cands[i]'hi') = false) →
      (∀ i (hi' : i < cands.size), hi ≤ i → prev.gt (cands[i]'hi') = true) →
      let res := findLexStart.go cands prev lo hi
      res ≤ cands.size ∧ ∀ i (hi' : i < cands.size), prev.gt (cands[i]'hi') = true → res ≤ i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lo hi hd hle hhi hbelow habove
      by_cases hd0 : d = 0
      · have heq : lo = hi := by omega
        subst lo
        unfold findLexStart.go
        simp only [le_refl, ↓reduceIte]
        refine ⟨hhi, ?_⟩
        intro i hi' hgt
        by_contra hlt
        have hf := hbelow i hi' (by omega)
        rw [hf] at hgt; exact Bool.false_ne_true hgt
      · have hlt : lo < hi := by omega
        unfold findLexStart.go
        have hnge : ¬(lo ≥ hi) := by omega
        simp only [hnge, ↓reduceIte]
        set mid := (lo + hi) >>> 1
        have hmid_val : mid = (lo + hi) / 2 := by simp [mid, Nat.shiftRight_eq_div_pow]
        have hmid_lo : lo ≤ mid := by omega
        have hmid_hi : mid < hi := by omega
        have hmid_sz : mid < cands.size := by omega
        have hget : cands[mid]! = cands[mid]'hmid_sz := by simp [hmid_sz]
        rw [hget]
        cases hgt : prev.gt (cands[mid]'hmid_sz)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhi _ habove
          intro i hi' hilt
          by_cases him : i = mid
          · subst him; exact hgt
          · cases hgi : prev.gt (cands[i]'hi')
            · rfl
            · exfalso
              have htr := BitRow.gt_trans hprev (hvalid i hi') (hvalid mid hmid_sz) hgi (hdesc i mid (by omega) hmid_sz)
              rw [htr] at hgt; exact Bool.false_ne_true hgt.symm
        · simp only [↓reduceIte]
          apply ih (mid - lo) (by omega) lo mid rfl hmid_lo (by omega) hbelow
          intro i hi' hge
          by_cases him : i = mid
          · subst him; exact hgt
          · exact BitRow.gt_trans hprev (hvalid mid hmid_sz) (hvalid i hi') hgt (hdesc mid i (by omega) hi')
  exact hgo cands.size 0 cands.size (by omega) (Nat.zero_le _) le_rfl (fun _ _ h => by omega) (fun _ hi' h => by omega)

lemma blocksOk_iff (blocks : Array UInt32) (br : BitRow) :
    blocksOk blocks br = true ↔ ∀ i < blocks.size, br.sortedDescOnMask blocks[i]! = true := by
  have hgo : ∀ k ≤ blocks.size,
      blocksOk.go blocks br k = true ↔ ∀ i, k ≤ i → i < blocks.size → br.sortedDescOnMask blocks[i]! = true := by
    intro k
    induction hrem : blocks.size - k generalizing k with
    | zero =>
      intro hk
      have heq : k = blocks.size := by omega
      subst k
      unfold blocksOk.go; simp only [le_refl, ↓reduceIte, true_iff]; intro i h1 h2; omega
    | succ d ih =>
      intro hk; have hlt : k < blocks.size := by omega
      unfold blocksOk.go
      have hnge : ¬(k ≥ blocks.size) := by omega
      simp only [hnge, ↓reduceIte]
      cases hs : br.sortedDescOnMask blocks[k]!
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨k, le_rfl, hlt, by simp [hs]⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih (k + 1) (by omega) (by omega)]
        constructor
        · intro hall i hki hil; by_cases hik : i = k; subst hik; exact hs; exact hall i (by omega) hil
        · intro hall i hki hil; exact hall i (by omega) hil
  unfold blocksOk
  simpa using hgo 0 (Nat.zero_le _)

/-- Column-equivalence block invariant: every mask `m ∈ blocks` is supported in `[0, u)`, and
for any two columns `c1, c2` in the same block `m`, all rows `0..ell-1` agree on `c1` and `c2`. -/
def BlocksValid (_a u ell : Nat) (brows : Nat → BitRow) (blocks : Array UInt32) : Prop :=
  ∀ m ∈ blocks.toList,
    (∀ c ≥ u, bitAt32 m c = false) ∧
    (∀ c1 c2, bitAt32 m c1 = true → bitAt32 m c2 = true →
      ∀ k < ell, (brows k).vec c1 = (brows k).vec c2)

/-- `refineBlocks` preserves `BlocksValid` when adding `br` supported on `[0, u + kNew)` with
constant `+1` on `[u, u + kNew)`. -/
theorem refineBlocks_spec {a u kNew ell : Nat} {brows : Nat → BitRow}
    {oldBlocks : Array UInt32} {br : BitRow}
    (ha : a ≤ 20) (hu : u + kNew ≤ a) (hbr : ValidBitRow a br)
    (hbrows_hi : ∀ k < ell, ∀ c ≥ u, (brows k).vec c = 0)
    (hbr_new : ∀ c, u ≤ c → c < u + kNew → br.vec c = 1)
    (hold : BlocksValid a u ell brows oldBlocks)
    (hnext : ∀ k < ell + 1, brows k = if k = ell then br else brows k) :
    BlocksValid a (u + kNew) (ell + 1) brows (refineBlocks oldBlocks br u kNew) := by
  let P (arr : Array UInt32) : Prop := BlocksValid a (u + kNew) (ell + 1) brows arr
  have hpush : ∀ (arr : Array UInt32) (m : UInt32), P arr →
      (∀ c ≥ u + kNew, bitAt32 m c = false) →
      (∀ c1 c2, bitAt32 m c1 = true → bitAt32 m c2 = true →
        ∀ k < ell + 1, (brows k).vec c1 = (brows k).vec c2) →
      P (if popcount32 m >= 2 then arr.push m else arr) := by
    intro arr m hP hm_hi hm_eq
    split_ifs
    · intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hP x hx
      · exact ⟨hm_hi, hm_eq⟩
    · exact hP
  have hstep_m : ∀ (m : UInt32) (arr : Array UInt32), m ∈ oldBlocks.toList → P arr →
      let supp := br.pos ||| br.neg
      let out1 := if popcount32 (m &&& br.pos) >= 2 then arr.push (m &&& br.pos) else arr
      let out2 := if popcount32 (m &&& br.neg) >= 2 then out1.push (m &&& br.neg) else out1
      P (if popcount32 (m &&& (~~~supp)) >= 2 then out2.push (m &&& (~~~supp)) else out2) := by
    intro m arr hm hP
    rcases hold m hm with ⟨hm_hi, hm_eq⟩
    have hbr_eq : brows ell = br := by simpa using hnext ell (Nat.lt_succ_self ell)
    set out1 := if popcount32 (m &&& br.pos) >= 2 then arr.push (m &&& br.pos) else arr
    have hP1 : P out1 := by
      apply hpush arr (m &&& br.pos) hP
      · intro c hc; rw [bitAt32_and, hm_hi c (by omega)]; rfl
      · intro c1 c2 h1 h2 k hk
        rw [bitAt32_and, Bool.and_eq_true] at h1 h2
        by_cases hke : k = ell
        · subst hke; rw [hbr_eq, (hbr.vec_eq_one_iff c1).mpr h1.2, (hbr.vec_eq_one_iff c2).mpr h2.2]
        · exact hm_eq c1 c2 h1.1 h2.1 k (by omega)
    set out2 := if popcount32 (m &&& br.neg) >= 2 then out1.push (m &&& br.neg) else out1
    have hP2 : P out2 := by
      apply hpush out1 (m &&& br.neg) hP1
      · intro c hc; rw [bitAt32_and, hm_hi c (by omega)]; rfl
      · intro c1 c2 h1 h2 k hk
        rw [bitAt32_and, Bool.and_eq_true] at h1 h2
        by_cases hke : k = ell
        · subst hke; rw [hbr_eq, (hbr.vec_eq_neg_one_iff c1).mpr h1.2, (hbr.vec_eq_neg_one_iff c2).mpr h2.2]
        · exact hm_eq c1 c2 h1.1 h2.1 k (by omega)
    apply hpush out2 (m &&& (~~~(br.pos ||| br.neg))) hP2
    · intro c hc; rw [bitAt32_and, hm_hi c (by omega)]; rfl
    · intro c1 c2 h1 h2 k hk
      rw [bitAt32_and, Bool.and_eq_true] at h1 h2
      have hc1_lt : c1 < 32 := by
        by_contra hge; have := hm_hi c1 (by omega); rw [h1.1] at this; exact Bool.false_ne_true this.symm
      have hc2_lt : c2 < 32 := by
        by_contra hge; have := hm_hi c2 (by omega); rw [h2.1] at this; exact Bool.false_ne_true this.symm
      rw [bitAt32_compl _ hc1_lt, Bool.not_eq_true', bitAt32_or, Bool.or_eq_false_iff] at h1
      rw [bitAt32_compl _ hc2_lt, Bool.not_eq_true', bitAt32_or, Bool.or_eq_false_iff] at h2
      by_cases hke : k = ell
      · subst hke; rw [hbr_eq, (hbr.vec_eq_zero_iff c1).mpr h1.2, (hbr.vec_eq_zero_iff c2).mpr h2.2]
      · exact hm_eq c1 c2 h1.1 h2.1 k (by omega)
  have hloop : P (Id.run (forIn oldBlocks (Array.mkEmpty (oldBlocks.size + 3))
      fun m out => pure (ForInStep.yield (
        let bp := m &&& br.pos
        let out := if popcount32 bp >= 2 then out.push bp else out
        let bn := m &&& br.neg
        let out := if popcount32 bn >= 2 then out.push bn else out
        let bz := m &&& (~~~(br.pos ||| br.neg))
        if popcount32 bz >= 2 then out.push bz else out)))) := by
    rw [forIn_array_foldl]
    have hfold : ∀ (xs : List UInt32) (init : Array UInt32),
        (∀ m ∈ xs, m ∈ oldBlocks.toList) → P init →
        P (xs.foldl (fun out m =>
          let bp := m &&& br.pos
          let out := if popcount32 bp >= 2 then out.push bp else out
          let bn := m &&& br.neg
          let out := if popcount32 bn >= 2 then out.push bn else out
          let bz := m &&& (~~~(br.pos ||| br.neg))
          if popcount32 bz >= 2 then out.push bz else out) init) := by
      intro xs
      induction xs with
      | nil => intro init _ hP; exact hP
      | cons m ms ih =>
        intro init hsub hP
        rw [List.foldl_cons]
        exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (hstep_m m init (hsub m (List.mem_cons_self ..)) hP)
    exact hfold oldBlocks.toList _ (fun _ hm => hm) (fun _ hx => by simp at hx)
  have hfin : P (if kNew >= 2 then
      (Id.run (forIn oldBlocks (Array.mkEmpty (oldBlocks.size + 3))
        fun m out => pure (ForInStep.yield (
          let bp := m &&& br.pos
          let out := if popcount32 bp >= 2 then out.push bp else out
          let bn := m &&& br.neg
          let out := if popcount32 bn >= 2 then out.push bn else out
          let bz := m &&& (~~~(br.pos ||| br.neg))
          if popcount32 bz >= 2 then out.push bz else out)))).push
        ((((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u)
      else Id.run (forIn oldBlocks (Array.mkEmpty (oldBlocks.size + 3))
        fun m out => pure (ForInStep.yield (
          let bp := m &&& br.pos
          let out := if popcount32 bp >= 2 then out.push bp else out
          let bn := m &&& br.neg
          let out := if popcount32 bn >= 2 then out.push bn else out
          let bz := m &&& (~~~(br.pos ||| br.neg))
          if popcount32 bz >= 2 then out.push bz else out)))) := by
    by_cases hk2 : kNew ≥ 2
    · simp only [hk2, ↓reduceIte]
      intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hloop x hx
      · have hbit : ∀ c, bitAt32 ((((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u) c =
            decide (u ≤ c ∧ c < u + kNew) :=
          fun c => bitAt32_shl_mask (by omega) (by omega) (by omega)
        refine ⟨fun c hc => by rw [hbit c]; simp [show ¬(u ≤ c ∧ c < u + kNew) by omega], ?_⟩
        intro c1 c2 h1 h2 k hk
        rw [hbit c1, decide_eq_true_eq] at h1
        rw [hbit c2, decide_eq_true_eq] at h2
        by_cases hke : k = ell
        · subst k
          have hbr_eq : brows ell = br := by simpa using hnext ell (Nat.lt_succ_self ell)
          rw [hbr_eq, hbr_new c1 h1.1 h1.2, hbr_new c2 h2.1 h2.2]
        · rw [hbrows_hi k (by omega) c1 h1.1, hbrows_hi k (by omega) c2 h2.1]
    · simp only [hk2, ↓reduceIte]; exact hloop
  have hdo_eq : refineBlocks oldBlocks br u kNew =
    (if kNew >= 2 then
      (Id.run (forIn oldBlocks (Array.mkEmpty (oldBlocks.size + 3))
        fun m out => pure (ForInStep.yield (
          let bp := m &&& br.pos
          let out := if popcount32 bp >= 2 then out.push bp else out
          let bn := m &&& br.neg
          let out := if popcount32 bn >= 2 then out.push bn else out
          let bz := m &&& (~~~(br.pos ||| br.neg))
          if popcount32 bz >= 2 then out.push bz else out)))).push
        ((((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u)
      else Id.run (forIn oldBlocks (Array.mkEmpty (oldBlocks.size + 3))
        fun m out => pure (ForInStep.yield (
          let bp := m &&& br.pos
          let out := if popcount32 bp >= 2 then out.push bp else out
          let bn := m &&& br.neg
          let out := if popcount32 bn >= 2 then out.push bn else out
          let bz := m &&& (~~~(br.pos ||| br.neg))
          if popcount32 bz >= 2 then out.push bz else out)))) := by
    unfold refineBlocks
    dsimp only [Id.run, pure, bind]
    have h1 : ∀ (x y : Array UInt32), x = y →
        (if kNew >= 2 then x.push ((((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u) else x) =
        (if kNew >= 2 then y.push ((((1 : UInt32) <<< UInt32.ofNat kNew) - 1) <<< UInt32.ofNat u) else y) := by
      rintro x _ rfl; rfl
    apply h1
    congr 1
    funext m out
    split_ifs <;> rfl
  rw [hdo_eq]
  exact hfin

/-- Exact specification of `CandTable.get`: for any valid profile and `(ell, u, kNew)` in range,
`ct.get ell u kNew = generateRows ell u profile[ell]! kNew`. -/
theorem CandTable.get_eq {profile : Array Nat} {a ell u kNew : Nat}
    (hell1 : 1 ≤ ell) (hell : ell < profile.size)
    (hu_lo : profile[0]! ≤ u)
    (hu_hi : u ≤ min (∑ i : Fin ell, profile[i.1]!) a)
    (hk_lo : (a - u) - min (a - u) (∑ i : Fin (profile.size - (ell + 1)), profile[ell + 1 + i.1]!) ≤ kNew)
    (hk_hi : kNew ≤ min profile[ell]! (a - u)) :
    (CandTable.build profile a).get ell u kNew = generateRows ell u profile[ell]! kNew := by
  -- Helper: any nested `set!` loop writes `idx -> generateRows ...` and never overwrites `idx`
  -- with a different `(ell', u', kNew')` because `(ell * (a+1) + u) * (a+1) + kNew` is injective!
  unfold CandTable.build CandTable.get
  set r := profile.size
  set ap1 := a + 1
  have hsum_range : ∀ (lo hi : Nat),
      Id.run (forIn [lo : hi] 0 fun i s => pure (ForInStep.yield (s + profile[i]!))) =
        ∑ i : Fin (hi - lo), profile[lo + i.1]! := by
    intro lo hi
    rw [forIn_range_foldl]
    have hfold : ∀ n (acc : Nat),
        ((List.range n).map (· + lo)).foldl (fun s i => s + profile[i]!) acc =
          acc + ∑ i : Fin n, profile[lo + i.1]! := by
      intro n
      induction n with
      | zero => intro acc; simp
      | succ d ih =>
        intro acc
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih, Fin.sum_univ_castSucc, Nat.add_comm d lo, Nat.add_assoc]
        rfl
    simpa using hfold (hi - lo) 0
  have hinj : ∀ e1 e2 u1 u2 k1 k2, u1 < ap1 → u2 < ap1 → k1 < ap1 → k2 < ap1 →
      (e1 * ap1 + u1) * ap1 + k1 = (e2 * ap1 + u2) * ap1 + k2 → e1 = e2 ∧ u1 = u2 ∧ k1 = k2 := by
    intro e1 e2 u1 u2 k1 k2 hu1 hu2 hk1 hk2 heq
    have hmod1 : ((e1 * ap1 + u1) * ap1 + k1) % ap1 = k1 := by
      rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk1]
    have hmod2 : ((e2 * ap1 + u2) * ap1 + k2) % ap1 = k2 := by
      rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk2]
    have hk_eq : k1 = k2 := by rw [← hmod1, heq, hmod2]
    have hdiv1 : ((e1 * ap1 + u1) * ap1 + k1) / ap1 = e1 * ap1 + u1 := by
      rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < ap1),
        Nat.div_eq_of_lt hk1, Nat.zero_add]
    have hdiv2 : ((e2 * ap1 + u2) * ap1 + k2) / ap1 = e2 * ap1 + u2 := by
      rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < ap1),
        Nat.div_eq_of_lt hk2, Nat.zero_add]
    have heu : e1 * ap1 + u1 = e2 * ap1 + u2 := by rw [← hdiv1, heq, hdiv2]
    have hu_eq : u1 = u2 := by
      have hm1 : (e1 * ap1 + u1) % ap1 = u1 := by
        rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu1]
      have hm2 : (e2 * ap1 + u2) % ap1 = u2 := by
        rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu2]
      rw [← hm1, heu, hm2]
    have he_eq : e1 = e2 := by
      have hd1 : (e1 * ap1 + u1) / ap1 = e1 := by
        rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < ap1),
          Nat.div_eq_of_lt hu1, Nat.zero_add]
      have hd2 : (e2 * ap1 + u2) / ap1 = e2 := by
        rw [Nat.mul_comm _ ap1, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < ap1),
          Nat.div_eq_of_lt hu2, Nat.zero_add]
      rw [← hd1, heu, hd2]
    exact ⟨he_eq, hu_eq, hk_eq⟩
  set targetIdx := (ell * ap1 + u) * ap1 + kNew
  have htarget_lt : targetIdx < r * ap1 * ap1 := by
    have h1 : u ≤ a := le_trans hu_hi (min_le_right _ _)
    have h2 : kNew ≤ a := le_trans hk_hi (le_trans (min_le_right _ _) (Nat.sub_le _ _))
    dsimp only [targetIdx, ap1]
    have : ell * (a + 1) + u + 1 ≤ r * (a + 1) := by
      calc ell * (a + 1) + u + 1 ≤ ell * (a + 1) + (a + 1) := by omega
        _ = (ell + 1) * (a + 1) := by ring
        _ ≤ r * (a + 1) := Nat.mul_le_mul_right _ hell
    calc (ell * (a + 1) + u) * (a + 1) + kNew < (ell * (a + 1) + u + 1) * (a + 1) := by
          have : (ell * (a + 1) + u + 1) * (a + 1) = (ell * (a + 1) + u) * (a + 1) + (a + 1) := by ring
          omega
      _ ≤ (r * (a + 1)) * (a + 1) := Nat.mul_le_mul_right _ this
  -- Prove the exact foldl writes `targetIdx` at `(ell, u, kNew)` and preserves it thereafter!
  let stepK (e u' : Nat) (arr : Array (Array BitRow)) (k' : Nat) : Array (Array BitRow) :=
    arr.set! ((e * ap1 + u') * ap1 + k') (generateRows e u' profile[e]! k')
  let stepU (e remS : Nat) (arr : Array (Array BitRow)) (u' : Nat) : Array (Array BitRow) :=
    let minK := (a - u') - min (a - u') remS
    let maxK := min profile[e]! (a - u')
    ((List.range (maxK + 1 - minK)).map (· + minK)).foldl (stepK e u') arr
  let stepE (arr : Array (Array BitRow)) (e : Nat) : Array (Array BitRow) :=
    let sumPre := ∑ i : Fin e, profile[i.1]!
    let maxU := min sumPre a
    let remSum := ∑ i : Fin (r - (e + 1)), profile[e + 1 + i.1]!
    ((List.range (maxU + 1 - profile[0]!)).map (· + profile[0]!)).foldl (stepU e remSum) arr
  have hfold_pres : ∀ {α : Type} (xs : List α) (f : Array (Array BitRow) → α → Array (Array BitRow))
      (arr : Array (Array BitRow)),
      arr.size = r * ap1 * ap1 →
      (∀ b x, x ∈ xs → b.size = r * ap1 * ap1 → (f b x).size = r * ap1 * ap1 ∧ (f b x)[targetIdx]! = b[targetIdx]!) →
      (xs.foldl f arr).size = r * ap1 * ap1 ∧ (xs.foldl f arr)[targetIdx]! = arr[targetIdx]! := by
    intro α xs f
    induction xs with
    | nil => intro arr hsz _; exact ⟨hsz, rfl⟩
    | cons x xs ih =>
      intro arr hsz hstep
      rw [List.foldl_cons]
      have h1 := hstep arr x (List.mem_cons_self ..) hsz
      have h2 := ih (f arr x) h1.1 (fun b y hy hb => hstep b y (List.mem_cons_of_mem _ hy) hb)
      exact ⟨h2.1, h2.2.trans h1.2⟩
  have hfold_hit : ∀ {α : Type} [DecidableEq α] (xs : List α) (x0 : α)
      (f : Array (Array BitRow) → α → Array (Array BitRow)) (arr : Array (Array BitRow)) (val : Array BitRow),
      x0 ∈ xs → xs.Nodup → arr.size = r * ap1 * ap1 →
      (∀ b, b.size = r * ap1 * ap1 → (f b x0).size = r * ap1 * ap1 ∧ (f b x0)[targetIdx]! = val) →
      (∀ b x, x ∈ xs → x ≠ x0 → b.size = r * ap1 * ap1 → (f b x).size = r * ap1 * ap1 ∧ (f b x)[targetIdx]! = b[targetIdx]!) →
      (xs.foldl f arr).size = r * ap1 * ap1 ∧ (xs.foldl f arr)[targetIdx]! = val := by
    intro α _ xs x0 f
    induction xs with
    | nil => intro _ _ hmem; simp at hmem
    | cons x xs ih =>
      intro arr val hmem hnodup hsz hhit hother
      rw [List.nodup_cons] at hnodup
      rw [List.foldl_cons]
      by_cases hx : x = x0
      · subst hx
        have h1 := hhit arr hsz
        have h2 := hfold_pres xs f (f arr x) h1.1 (fun b y hy hb =>
          hother b y (List.mem_cons_of_mem _ hy) (fun h => hnodup.1 (h ▸ hy)) hb)
        exact ⟨h2.1, h2.2.trans h1.2⟩
      · have h1 := hother arr x (List.mem_cons_self ..) hx hsz
        have hmem' : x0 ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hx)
        exact ih (f arr x) val hmem' hnodup.2 h1.1 hhit (fun b y hy hne hb =>
          hother b y (List.mem_cons_of_mem _ hy) hne hb)
  have hnodup_range_map : ∀ n off, ((List.range n).map (· + off)).Nodup := fun n off =>
    (List.nodup_range).map (fun x y h => by omega)
  have hstepK_other : ∀ e u' k' (b : Array (Array BitRow)),
      u' < ap1 → k' < ap1 → (e ≠ ell ∨ u' ≠ u ∨ k' ≠ kNew) → b.size = r * ap1 * ap1 →
      (stepK e u' b k').size = r * ap1 * ap1 ∧ (stepK e u' b k')[targetIdx]! = b[targetIdx]! := by
    intro e u' k' b hu' hk' hne hsz
    have hidx_ne : (e * ap1 + u') * ap1 + k' ≠ targetIdx := by
      intro heq
      have hu_lt : u < ap1 := by have := le_trans hu_hi (min_le_right _ _); omega
      have hk_lt : kNew < ap1 := by have := le_trans hk_hi (le_trans (min_le_right _ _) (Nat.sub_le _ _)); omega
      rcases hinj e ell u' u k' kNew hu' hu_lt hk' hk_lt heq with ⟨rfl, rfl, rfl⟩
      rcases hne with h | h | h <;> exact h rfl
    dsimp only [stepK]
    simp only [Array.set!_eq_setIfInBounds]
    refine ⟨by simp [hsz], ?_⟩
    have hlt' : targetIdx < (b.setIfInBounds ((e * ap1 + u') * ap1 + k') (generateRows e u' profile[e]! k')).size := by
      simp [hsz, htarget_lt]
    have hlt_b : targetIdx < b.size := by omega
    have h1 : (b.setIfInBounds ((e * ap1 + u') * ap1 + k') (generateRows e u' profile[e]! k'))[targetIdx]! =
        (b.setIfInBounds ((e * ap1 + u') * ap1 + k') (generateRows e u' profile[e]! k'))[targetIdx]'hlt' :=
      getElem!_pos (b.setIfInBounds ((e * ap1 + u') * ap1 + k') (generateRows e u' profile[e]! k')) targetIdx hlt'
    have h2 : b[targetIdx]! = b[targetIdx]'hlt_b := getElem!_pos b targetIdx hlt_b
    rw [h1, h2, Array.getElem_setIfInBounds (hj := hlt_b)]
    split_ifs with heq
    · exact absurd heq hidx_ne
    · rfl
  have hstepU_other : ∀ e remS u' (b : Array (Array BitRow)),
      u' < ap1 → (e ≠ ell ∨ u' ≠ u) → b.size = r * ap1 * ap1 →
      (stepU e remS b u').size = r * ap1 * ap1 ∧ (stepU e remS b u')[targetIdx]! = b[targetIdx]! := by
    intro e remS u' b hu' hne hsz
    apply hfold_pres _ (stepK e u') b hsz
    intro b' k' hk' hb'
    rw [List.mem_map] at hk'; rcases hk' with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
    have hk_lt : j + ((a - u') - min (a - u') remS) < ap1 := by omega
    exact hstepK_other e u' _ b' hu' hk_lt (by rcases hne with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) hb'
  have hstepE_other : ∀ e (b : Array (Array BitRow)), e ≠ ell → b.size = r * ap1 * ap1 →
      (stepE b e).size = r * ap1 * ap1 ∧ (stepE b e)[targetIdx]! = b[targetIdx]! := by
    intro e b hne hsz
    apply hfold_pres _ (stepU e _) b hsz
    intro b' u' hu' hb'
    rw [List.mem_map] at hu'; rcases hu' with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
    have hu_lt : j + profile[0]! < ap1 := by have : min (∑ i : Fin e, profile[i.1]!) a ≤ a := min_le_right _ _; omega
    exact hstepU_other e _ _ b' hu_lt (Or.inl hne) hb'
  have hstepE_hit : ∀ b, b.size = r * ap1 * ap1 →
      (stepE b ell).size = r * ap1 * ap1 ∧ (stepE b ell)[targetIdx]! = generateRows ell u profile[ell]! kNew := by
    intro b hsz
    dsimp only [stepE]
    set remS := ∑ i : Fin (r - (ell + 1)), profile[ell + 1 + i.1]!
    apply hfold_hit _ u (stepU ell remS) b (generateRows ell u profile[ell]! kNew)
    · rw [List.mem_map]; refine ⟨u - profile[0]!, List.mem_range.mpr (by omega), by omega⟩
    · exact hnodup_range_map _ _
    · exact hsz
    · intro b' hb'
      dsimp only [stepU]
      apply hfold_hit _ kNew (stepK ell u) b' (generateRows ell u profile[ell]! kNew)
      · rw [List.mem_map]; refine ⟨kNew - ((a - u) - min (a - u) remS), List.mem_range.mpr (by omega), by omega⟩
      · exact hnodup_range_map _ _
      · exact hb'
      · intro b'' hb''
        dsimp only [stepK]
        simp only [Array.set!_eq_setIfInBounds]
        refine ⟨by simp [hb''], ?_⟩
        have hlt' : targetIdx < (b''.setIfInBounds targetIdx (generateRows ell u profile[ell]! kNew)).size := by
          simp [hb'', htarget_lt]
        have hlt_b : targetIdx < b''.size := by omega
        have h1 : (b''.setIfInBounds targetIdx (generateRows ell u profile[ell]! kNew))[targetIdx]! =
            (b''.setIfInBounds targetIdx (generateRows ell u profile[ell]! kNew))[targetIdx]'hlt' :=
          getElem!_pos (b''.setIfInBounds targetIdx (generateRows ell u profile[ell]! kNew)) targetIdx hlt'
        rw [h1, Array.getElem_setIfInBounds (hj := hlt_b)]
        simp
      · intro b'' k' hk' hne hb''
        rw [List.mem_map] at hk'; rcases hk' with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
        have hu_lt : u < ap1 := by have := le_trans hu_hi (min_le_right _ _); omega
        exact hstepK_other ell u _ b'' hu_lt (by omega) (Or.inr (Or.inr hne)) hb''
    · intro b' u' hu' hne hb'
      rw [List.mem_map] at hu'; rcases hu' with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have : min (∑ i : Fin ell, profile[i.1]!) a ≤ a := min_le_right _ _
      exact hstepU_other ell remS _ b' (by omega) (Or.inr hne) hb'
  -- Rewrite the nested `Id.run do` in `CandTable.build` to `((List.range (r - 1)).map (· + 1)).foldl stepE ...`!
  have hbuild_eq : (Id.run (forIn [1 : r] (Array.replicate (r * ap1 * ap1) #[]) fun e buckets => pure (ForInStep.yield (
      let w := profile[e]!
      let minU := profile[0]!
      let sumPre := Id.run (forIn [0 : e] 0 fun i s => pure (ForInStep.yield (s + profile[i]!)))
      let maxU := min sumPre a
      let remSum := Id.run (forIn [e + 1 : r] 0 fun i s => pure (ForInStep.yield (s + profile[i]!)))
      Id.run (forIn [minU : maxU + 1] buckets fun u' b => pure (ForInStep.yield (
        let minKNew := (a - u') - min (a - u') remSum
        let maxKNew := min w (a - u')
        Id.run (forIn [minKNew : maxKNew + 1] b fun kNew' b2 => pure (ForInStep.yield (
          b2.set! ((e * ap1 + u') * ap1 + kNew') (generateRows e u' w kNew'))))))))))) =
      ((List.range (r - 1)).map (· + 1)).foldl stepE (Array.replicate (r * ap1 * ap1) #[]) := by
    rw [forIn_range_foldl]
    apply congrArg (fun f => ((List.range (r - 1)).map (· + 1)).foldl f (Array.replicate (r * ap1 * ap1) #[]))
    funext arr e
    have hsp : Id.run (forIn [0 : e] 0 fun i s => pure (ForInStep.yield (s + profile[i]!))) =
        ∑ i : Fin e, profile[i.1]! := by simpa using hsum_range 0 e
    have hrs : Id.run (forIn [e + 1 : r] 0 fun i s => pure (ForInStep.yield (s + profile[i]!))) =
        ∑ i : Fin (r - (e + 1)), profile[e + 1 + i.1]! := hsum_range (e + 1) r
    dsimp only [stepE, stepU, stepK]
    rw [hsp, hrs, forIn_range_foldl]
    congr 1; funext b u'; exact forIn_range_foldl _ _ _ _
  have hgoal_eq : (CandTable.build profile a).ap1 = ap1 ∧
      (CandTable.build profile a).buckets =
      Id.run (forIn [1 : r] (Array.replicate (r * ap1 * ap1) #[]) fun e buckets => pure (ForInStep.yield (
        let w := profile[e]!
        let minU := profile[0]!
        let sumPre := Id.run (forIn [0 : e] 0 fun i s => pure (ForInStep.yield (s + profile[i]!)))
        let maxU := min sumPre a
        let remSum := Id.run (forIn [e + 1 : r] 0 fun i s => pure (ForInStep.yield (s + profile[i]!)))
        Id.run (forIn [minU : maxU + 1] buckets fun u' b => pure (ForInStep.yield (
          let minKNew := (a - u') - min (a - u') remSum
          let maxKNew := min w (a - u')
          Id.run (forIn [minKNew : maxKNew + 1] b fun kNew' b2 => pure (ForInStep.yield (
            b2.set! ((e * ap1 + u') * ap1 + kNew') (generateRows e u' w kNew')))))))))) := by
    unfold CandTable.build
    dsimp only [Id.run, pure, bind]
    refine ⟨rfl, ?_⟩
    rfl
  change (CandTable.build profile a).buckets[(ell * (CandTable.build profile a).ap1 + u) * (CandTable.build profile a).ap1 + kNew]! = _
  rw [hgoal_eq.1, hgoal_eq.2, hbuild_eq]
  exact (hfold_hit _ ell stepE (Array.replicate (r * ap1 * ap1) #[])
    (generateRows ell u profile[ell]! kNew)
    (by rw [List.mem_map]; refine ⟨ell - 1, List.mem_range.mpr (by omega), by omega⟩)
    (hnodup_range_map _ _) (Array.size_replicate) hstepE_hit
    (fun b e _ hne hb => hstepE_other e b hne hb)).2

end LonelyRunner.FastGenumCore





