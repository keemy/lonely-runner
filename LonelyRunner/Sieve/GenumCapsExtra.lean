module

public import Mathlib
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.LinearMetricW
public import LonelyRunner.Sieve.Hkz3Pooling

@[expose] public section

/-!
# Additive Extra `(6, 11)/(6, 12)` Relation-Cell Caps (`BT#4a`) & Stacked `LinearMetricW` + `HKZ-3` Bridge

Provides:
1. **Additive audited `lr-genum` caps (`BT#4a`)** on `(6, 11)` at `n = 18` and `(6, 12)` at `n = 18, 20`
   (plus `n = 19` ceiling check), extending `GenumCaps.genumCaps18_SetII` / `genumCaps20` cleanly
   without modifying the frozen `GenumCaps.lean`.
2. **Pure-kernel `hkz3CertC16` (`1 ≤ L ≤ 16`)**: extends `Hkz3Pooling.hkz3CertC14` to `L = 15, 16`
   via `Hkz3Pooling.checkHkz3IntSandwich` (`D = 30000`, `decide +kernel`), covering every cell
   `r ≥ 4` through `n = 20` (`m = n - 1 - r ≤ 15`).
3. **Pure-`ℕ` integer-scaled HKZ-3 pooling checker (`checkPoolHKZ3Nat`, `S = 10⁸`)**: eliminates
   all `ℚ` gcd overhead during `decide +kernel`, proves exact soundness against
   `Hkz3Pooling.checkPoolHKZ3` / `prod_ge_of_checkPoolHKZ3`, and delivers the end-to-end
   stacked theorem `lonelyRunnerPosInt_of_wlin_hkz3_tables` used by `StagedCellsWLinHkz18..21.lean`.

All proofs use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

namespace LonelyRunner.GenumCapsExtra

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.Staged
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling

set_option exponentiation.threshold 8192

/-! ## §1. Additive Verified Extra `(6, 11)/(6, 12)` Relation-Cell Caps (`BT#4a`) -/

section ExtraCaps

/-- Additive `lr-genum` caps for `n = 18` (`k = 19`, `SetII`):
- `(6, 11)`: `maxg = 36249` (down from `scCap18 6 11 = 40127`; `g_min = 36250`, `0` admitted bases, `5.95s`).
- `(6, 12)`: `maxg = 36249` (down from `scCap18 6 12 = 40127`; `g_min = 36250`, `0` admitted bases, `19.03s`). -/
def genumCapsExtra18 : List GenumCaps.CellCapEntry :=
[
  { r := 6, a := 11, maxg := 36249 },
  { r := 6, a := 12, maxg := 36249 }
]

/-- Additive `lr-genum` caps for `n = 19` (`k = 20`).
(`(6, 12)` already has `scCap19 6 12 = 36220` in `RelationCapsCore.lean`; `g_min ≤ 36150` hits the
5-minute enumeration wall due to lower-product profile explosion.) -/
def genumCapsExtra19 : List GenumCaps.CellCapEntry := []

/-- Additive `lr-genum` caps for `n = 20` (`k = 21`):
- `(6, 12)`: `maxg = 35999` (down from `scCap20 6 12 = 36220`; `g_min = 36000`, `0` admitted bases, `92.64s`). -/
def genumCapsExtra20 : List GenumCaps.CellCapEntry :=
[
  { r := 6, a := 12, maxg := 35999 }
]

/-- Extended audited relation-cell caps for `n = 18` (`SetII`). -/
def genumCaps18_SetII_ext : List GenumCaps.CellCapEntry :=
  GenumCaps.genumCaps18_SetII ++ genumCapsExtra18

/-- Extended audited relation-cell caps for `n = 19`. -/
def genumCaps19_ext : List GenumCaps.CellCapEntry :=
  GenumCaps.genumCaps19 ++ genumCapsExtra19

/-- Extended audited relation-cell caps for `n = 20`. -/
def genumCaps20_ext : List GenumCaps.CellCapEntry :=
  GenumCaps.genumCaps20 ++ genumCapsExtra20

/-- Combining two sound relation-cell cap lists preserves `HasRelationCellCaps`. -/
theorem hasRelationCellCaps_append {n : ℕ} {caps₁ caps₂ : List GenumCaps.CellCapEntry}
    (h₁ : GenumCaps.HasRelationCellCaps n caps₁)
    (h₂ : GenumCaps.HasRelationCellCaps n caps₂) :
    GenumCaps.HasRelationCellCaps n (caps₁ ++ caps₂) := by
  intro v hv_pos hv_inj hce e he
  rcases List.mem_append.mp he with h | h
  · exact h₁ v hv_pos hv_inj hce e h
  · exact h₂ v hv_pos hv_inj hce e h

theorem genumCapsExtra_checks :
    GenumCaps.cellMaxg? genumCaps18_SetII_ext 6 11 = some 36249 ∧
    GenumCaps.cellMaxg? genumCaps18_SetII_ext 6 12 = some 36249 ∧
    GenumCaps.cellMaxg? genumCaps20_ext 6 12 = some 35999 := by
  refine ⟨rfl, rfl, rfl⟩

end ExtraCaps

/-! ## §2. Pure-Kernel `hkz3CertC16` (`1 ≤ L ≤ 16`, `D = 30000` Integer Sandwich) -/

section CertC16

/-- 16-entry integer lower table (`D = 30000`) for `hkz3Seq 0..15`. -/
def hkz3Lo16 (i : Fin 16) : ℕ :=
  match i.1 with
  | 0  => 30000
  | 1  => 40000
  | 2  => 48989
  | 3  => 62602
  | 4  => 78317
  | 5  => 99023
  | 6  => 124540
  | 7  => 157049
  | 8  => 197782
  | 9  => 249244
  | 10 => 313993
  | 11 => 395628
  | 12 => 498446
  | 13 => 628011
  | 14 => 791238
  | _  => 996901

/-- 16-entry integer upper table (`D = 30000`) for `hkz3Seq 0..15`. -/
def hkz3Hi16 (i : Fin 16) : ℕ :=
  match i.1 with
  | 0  => 30000
  | 1  => 40000
  | 2  => 48990
  | 3  => 62604
  | 4  => 78320
  | 5  => 99027
  | 6  => 124546
  | 7  => 157057
  | 8  => 197792
  | 9  => 249258
  | 10 => 314011
  | 11 => 395651
  | 12 => 498476
  | 13 => 628049
  | 14 => 791287
  | _  => 996963

/-- Pure-kernel verification that `(hkz3Lo16, hkz3Hi16)` with `D = 30000` is a valid sandwich
for `hkz3Seq 0..15`. -/
theorem hkz3_sandwich16_ok : checkHkz3IntSandwich 30000 hkz3Lo16 hkz3Hi16 = true := by
  decide +kernel

/-- Numerators of certified upper bounds `hkz3CertC16 (j + 1)` (`1 ≤ L ≤ 16`). -/
def hkz3CertNum16 (i : Fin 16) : ℕ :=
  match i.1 with
  | 0  => 1
  | 1  => 49
  | 2  => 35823
  | 3  => 738717
  | 4  => 1028879
  | 5  => 749338867
  | 6  => 1737500
  | 7  => 50767708
  | 8  => 1852559191
  | 9  => 84149659974
  | 10 => 4746203859144
  | 11 => 332274225323762
  | 12 => 28875843235296767
  | 13 => 3117595285750683081
  | 14 => 418587598521110169008
  | _  => 69978243607628398543942

/-- Denominators of certified upper bounds `hkz3CertC16 (j + 1)` (`1 ≤ L ≤ 16`). -/
def hkz3CertDen16 (i : Fin 16) : ℕ :=
  match i.1 with
  | 0  => 1
  | 1  => 12
  | 2  => 1250
  | 3  => 2500
  | 4  => 250
  | 5  => 10000
  | _  => 1

/-- Explicit certified upper-bound table `C_cert(L)` for `hkz3BlockConst L` (`1 ≤ L ≤ 16`). -/
def hkz3CertC16 (L : ℕ) : ℚ :=
  if h : 1 ≤ L ∧ L ≤ 16 then
    (hkz3CertNum16 ⟨L - 1, by omega⟩ : ℚ) / (hkz3CertDen16 ⟨L - 1, by omega⟩ : ℚ)
  else
    0

private theorem hkz3Cert16_nat_ok :
    ∀ j : Fin 16,
      0 < hkz3CertDen16 j ∧
      (∑ i : Fin (j.1 + 1), hkz3Hi16 ⟨i.1, by omega⟩) ^ (j.1 + 1) * hkz3CertDen16 j ≤
        (∏ i : Fin (j.1 + 1), hkz3Lo16 ⟨i.1, by omega⟩) * hkz3CertNum16 j := by
  decide +kernel

/-- **Soundness of `hkz3CertC16` (`1 ≤ L ≤ 16`):**
Every entry `hkz3CertC16 L` is a kernel-certified rational upper bound on `hkz3BlockConst L`. -/
theorem hkz3BlockConst_le_cert16 (L : ℕ) (hL1 : 1 ≤ L) (hL16 : L ≤ 16) :
    hkz3BlockConst L ≤ (hkz3CertC16 L : ℝ) := by
  let j : Fin 16 := ⟨L - 1, by omega⟩
  have hL_eq : L = j.1 + 1 := by dsimp [j]; omega
  have hC_eq : hkz3CertC16 L = (hkz3CertNum16 j : ℚ) / (hkz3CertDen16 j : ℚ) := by
    unfold hkz3CertC16
    simp only [hL1, hL16, and_self, ↓reduceDIte]
    rfl
  rw [hC_eq, hL_eq]
  have hle := hkz3BlockConst_le_of_intSandwich hkz3_sandwich16_ok (j.1 + 1) (by omega)
  have hok := hkz3Cert16_nat_ok j
  have hden_pos : (0 : ℝ) < (hkz3CertDen16 j : ℝ) := Nat.cast_pos.mpr hok.1
  have hlo_pos : (0 : ℝ) < ((∏ i : Fin (j.1 + 1), hkz3Lo16 ⟨i.1, by omega⟩ : ℕ) : ℝ) := by
    have hsw := hkz3_sandwich16_ok
    unfold checkHkz3IntSandwich at hsw
    rcases decide_eq_true_eq.mp hsw with ⟨_, hpos_le, _, _, _⟩
    exact_mod_cast Finset.prod_pos fun (i : Fin (j.1 + 1)) _ => (hpos_le ⟨i.1, by omega⟩).1
  refine hle.trans ?_
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_div_iff₀ hlo_pos hden_pos,
    mul_comm (hkz3CertNum16 j : ℝ)]
  exact_mod_cast hok.2

end CertC16

/-! ## §3. Pure-`ℕ` Integer-Scaled HKZ-3 Pooling Verifier & Stacked Closure Theorem -/

section StackedClosure

/-- Fixed integer scale `S = 10⁸` for pure-`ℕ` HKZ-3 pooling certificates (`FsNat j / S ≤ Fs j`). -/
def hkz3Scale : ℕ := 100000000

/-- Natural-number list lookup `Fin m → ℕ`. -/
def listToFinNat (m : ℕ) (xs : List ℕ) : Fin m → ℕ :=
  fun i => xs.getD i.1 0

/-- Natural prefix helper `F(a - 1)` extended with `F(-1) = 0`. -/
def prevNat {m : ℕ} (f : Fin m → ℕ) (a : Fin m) : ℕ :=
  if h : a.1 = 0 then 0 else f ⟨a.1 - 1, by omega⟩

/-- Natural prefix-product helper `P(a - 1)` extended with `P(-1) = 1`. -/
def prevProdNat {m : ℕ} (p : Fin m → ℕ) (a : Fin m) : ℕ :=
  if h : a.1 = 0 then 1 else p ⟨a.1 - 1, by omega⟩

/-- Pure-`ℕ` HKZ-3 DP pooling verifier (zero `ℚ` gcd overhead):
verifies strict increase of `FsNat`, positivity of `PsNat`, and the scaled DP recurrence
`PsNat b * C_num(b - a + 1) ≤ prevProdNat PsNat a * (FsNat b - prevNat FsNat a)^(b - a + 1) * C_den(b - a + 1)`
for all `0 ≤ a ≤ b < m` (`1 ≤ m ≤ 16`). -/
def checkPoolHKZ3Nat (m : ℕ) (FsNat PsNat : Fin m → ℕ) : Bool :=
  if hm : 0 < m ∧ m ≤ 16 then
    decide ((∀ j : Fin m, prevNat FsNat j < FsNat j) ∧
      (∀ i : Fin m, 0 < PsNat i) ∧
      (∀ a b : Fin m, a ≤ b →
        PsNat b * hkz3CertNum16 ⟨b.1 - a.1, by omega⟩ ≤
          prevProdNat PsNat a * (FsNat b - prevNat FsNat a) ^ (b.1 - a.1 + 1) *
            hkz3CertDen16 ⟨b.1 - a.1, by omega⟩))
  else
    false

private theorem strictMono_of_prevNat_lt {m : ℕ} {f : Fin m → ℕ}
    (hinc : ∀ j : Fin m, prevNat f j < f j) :
    ∀ a b : Fin m, a ≤ b → prevNat f a < f b := by
  intro a b hab
  have hmono : ∀ k : ℕ, (hk : k < m) → a.1 ≤ k → prevNat f a < f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk ha0
      have ha_eq : a = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha0)
      subst ha_eq
      exact hinc ⟨0, hk⟩
    | succ k' ih =>
      intro hk hak
      by_cases hlt : a.1 ≤ k'
      · have h1 := ih (by omega) hlt
        have h2 := hinc ⟨k' + 1, hk⟩
        unfold prevNat at h2
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h2
        omega
      · have ha_eq : a = ⟨k' + 1, hk⟩ := Fin.ext (show a.1 = k' + 1 by omega)
        subst ha_eq
        exact hinc ⟨k' + 1, hk⟩
  exact hmono b.1 b.isLt hab

/-- **Exact Bridge (`checkPoolHKZ3Nat` → `Hkz3Pooling.checkPoolHKZ3`):**
Homogeneous `S^{b+1}` cancellation converts the pure-`ℕ` DP check directly into a
`Hkz3Pooling.checkPoolHKZ3` certificate at `Fs j = FsNat j / S`, `Ps j = PsNat j / S^{j+1}`. -/
theorem checkPoolHKZ3_of_nat {m : ℕ} (FsNat PsNat : Fin m → ℕ)
    (h : checkPoolHKZ3Nat m FsNat PsNat = true) :
    0 < m ∧ m ≤ 16 ∧
    checkPoolHKZ3
      (fun j : Fin m => (FsNat j : ℚ) / (hkz3Scale : ℚ))
      (fun j : Fin m => (PsNat j : ℚ) / (hkz3Scale : ℚ) ^ (j.1 + 1))
      hkz3CertC16 = true := by
  unfold checkPoolHKZ3Nat at h
  split_ifs at h with hm
  rcases hm with ⟨hm0, hm16⟩
  rcases decide_eq_true_eq.mp h with ⟨hinc, hpos, hdp⟩
  refine ⟨hm0, hm16, ?_⟩
  unfold checkPoolHKZ3
  refine decide_eq_true ⟨?_, ?_, ?_⟩
  · intro j
    have hS : (0 : ℚ) < (hkz3Scale : ℚ) := by norm_num [hkz3Scale]
    unfold prevFQ
    have hj := hinc j
    unfold prevNat at hj
    split_ifs with hz
    · simp only [hz, ↓reduceDIte] at hj
      exact div_pos (Nat.cast_pos.mpr hj) hS
    · simp only [hz, ↓reduceDIte] at hj
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) hS
  · intro i
    have hS0 : (0 : ℚ) < (hkz3Scale : ℚ) := by norm_num [hkz3Scale]
    have hS : (0 : ℚ) < (hkz3Scale : ℚ) ^ (i.1 + 1) := pow_pos hS0 _
    exact div_pos (Nat.cast_pos.mpr (hpos i)) hS
  · intro a b hab
    have hS_pos : (0 : ℚ) < (hkz3Scale : ℚ) := by norm_num [hkz3Scale]
    have hL1 : 1 ≤ b.1 - a.1 + 1 := by omega
    have hL16 : b.1 - a.1 + 1 ≤ 16 := by omega
    let idx : Fin 16 := ⟨b.1 - a.1, by omega⟩
    have hC_eq : hkz3CertC16 (b.1 - a.1 + 1) = (hkz3CertNum16 idx : ℚ) / (hkz3CertDen16 idx : ℚ) := by
      unfold hkz3CertC16
      simp [hL1, hL16, idx]
    have hden_pos : (0 : ℚ) < (hkz3CertDen16 idx : ℚ) := Nat.cast_pos.mpr (hkz3Cert16_nat_ok idx).1
    have hprevF : prevFQ (fun j : Fin m => (FsNat j : ℚ) / (hkz3Scale : ℚ)) a =
        (prevNat FsNat a : ℚ) / (hkz3Scale : ℚ) := by
      unfold prevFQ prevNat
      split_ifs <;> simp
    have hprevP : prevPQ (fun j : Fin m => (PsNat j : ℚ) / (hkz3Scale : ℚ) ^ (j.1 + 1)) a =
        (prevProdNat PsNat a : ℚ) / (hkz3Scale : ℚ) ^ a.1 := by
      unfold prevPQ prevProdNat
      split_ifs with hz
      · simp [hz]
      · have ha1 : a.1 - 1 + 1 = a.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
        simp [ha1]
    have hlt_ab : prevNat FsNat a < FsNat b := strictMono_of_prevNat_lt hinc a b hab
    have hsub : (FsNat b : ℚ) / (hkz3Scale : ℚ) - (prevNat FsNat a : ℚ) / (hkz3Scale : ℚ) =
        ((FsNat b - prevNat FsNat a : ℕ) : ℚ) / (hkz3Scale : ℚ) := by
      rw [← sub_div, Nat.cast_sub hlt_ab.le]
    have hpow_eq : (hkz3Scale : ℚ) ^ a.1 * (hkz3Scale : ℚ) ^ (b.1 - a.1 + 1) =
        (hkz3Scale : ℚ) ^ (b.1 + 1) := by
      rw [← pow_add]
      congr 1
      have : a.1 ≤ b.1 := hab
      omega
    rw [hC_eq, hprevF, hprevP, hsub, div_pow]
    have hSb_pos : (0 : ℚ) < (hkz3Scale : ℚ) ^ (b.1 + 1) := pow_pos hS_pos _
    have hL_eq :
        ((PsNat b : ℚ) / (hkz3Scale : ℚ) ^ (b.1 + 1)) *
          ((hkz3CertNum16 idx : ℚ) / (hkz3CertDen16 idx : ℚ)) =
        ((PsNat b : ℚ) * (hkz3CertNum16 idx : ℚ)) /
          ((hkz3Scale : ℚ) ^ (b.1 + 1) * (hkz3CertDen16 idx : ℚ)) := by
      ring
    have hR_eq :
        ((prevProdNat PsNat a : ℚ) / (hkz3Scale : ℚ) ^ a.1) *
          (((FsNat b - prevNat FsNat a : ℕ) : ℚ) ^ (b.1 - a.1 + 1) /
            (hkz3Scale : ℚ) ^ (b.1 - a.1 + 1)) =
        ((prevProdNat PsNat a : ℚ) * ((FsNat b - prevNat FsNat a : ℕ) : ℚ) ^ (b.1 - a.1 + 1) *
          (hkz3CertDen16 idx : ℚ)) /
          ((hkz3Scale : ℚ) ^ (b.1 + 1) * (hkz3CertDen16 idx : ℚ)) := by
      rw [div_mul_div_comm, hpow_eq]
      field_simp [hden_pos.ne', hSb_pos.ne']
    rw [hL_eq, hR_eq]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hSb_pos hden_pos).le
    exact_mod_cast hdp a b hab

/-- Verifies `(FsNat j : ℚ) / hkz3Scale ≤ Fs j` for all `j : Fin m`. -/
def checkFsNatLe (m : ℕ) (FsNat : Fin m → ℕ) (Fs : Fin m → ℚ) : Bool :=
  decide (∀ j : Fin m, (FsNat j : ℚ) / (hkz3Scale : ℚ) ≤ Fs j)

/-- Exact HKZ-3 cell ratio replacing `∏ ds_j` with the DP product lower bound `P_last`. -/
def cellRatioHkz3 (n r m : ℕ) (X P_last : ℚ) : ℚ :=
  ((X * Staged.flagTau n r) / (P_last / ∏ j : Fin m, Staged.flagC n (j.val + 1))) /
    (4 * (n : ℚ) ^ 2 * Staged.flagK n)

/-- Compact staged cell row carrying pure-`ℕ` HKZ-3 pooling certificates `(FsNat, PsNat)`. -/
structure CellRowHkz3 where
  r : ℕ
  m : ℕ
  dCell : ℕ
  X : ℚ
  Fs : List ℚ
  FsNat : List ℕ
  PsNat : List ℕ
  B' : ℚ
  cert : RatLogCert
  deriving DecidableEq, Repr

/-- Pure-kernel row checker for stacked `LinearMetricW` + `HKZ-3` cells. -/
def checkCellRowHkz3 (n : ℕ) (B_scen : ℚ) (row : CellRowHkz3) : Bool :=
  if hm : 0 < row.m ∧ row.m ≤ 16 then
    decide (row.Fs.length = row.m ∧ row.FsNat.length = row.m ∧ row.PsNat.length = row.m ∧
      row.B' ≤ B_scen) &&
    checkFsNatLe row.m (listToFinNat row.m row.FsNat) (listToFin row.m row.Fs) &&
    checkPoolHKZ3Nat row.m (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat) &&
    Staged.checkRatLogCert n
      (cellRatioHkz3 n row.r row.m row.X
        (((listToFinNat row.m row.PsNat ⟨row.m - 1, by omega⟩ : ℕ) : ℚ) /
          (hkz3Scale : ℚ) ^ row.m))
      row.B' row.cert
  else
    false

/-- Pure-kernel `lamList` consistency checker for HKZ-3 cells (`dCell / P_last ≤ lam_r`). -/
def checkCellRowLamHkz3 (lamList : List (ℕ × ℚ)) (row : CellRowHkz3) : Bool :=
  if 0 < row.m ∧ row.PsNat.length = row.m then
    match lamList.find? (fun p => p.1 == row.r) with
    | none => false
    | some (_, lam) =>
      let pLast : ℚ := ((row.PsNat.getD (row.m - 1) 0 : ℕ) : ℚ) / (hkz3Scale : ℚ) ^ row.m
      decide (0 < pLast ∧ (row.dCell : ℚ) / pLast ≤ lam)
  else
    false

/-- HKZ-3 section-bound predicate: carries an HKZ-3 reduced dual basis profile `t : Fin m → ℝ`
(`3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`, as produced unconditionally by
`Hkz3Pooling.exists_hkz3_flag_weighted_ortho_dual`) satisfying `tSum j ≤ ∑_{i ≤ j} t_i`
and the projected covolume bound. -/
def SectionBoundHoldsHkz3 {n : ℕ} (v : Fin n → ℕ) (r m : ℕ) (X : ℚ) (tSum : Fin m → ℝ) : Prop :=
  0 < (X : ℝ) ∧
  ∃ t : Fin m → ℝ,
    (∀ i : Fin m, 0 < t i) ∧
    (∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) ∧
    (∀ (i : Fin m) (h : i.1 + 2 < m), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) ∧
    (∀ j : Fin m, tSum j ≤ ∑ i ∈ Finset.Iic j, t i) ∧
    Real.log (speedProd v : ℝ) ≤
      ((n : ℝ) / 2) *
        Real.log ((((X : ℝ) * (Staged.flagTau n r : ℝ)) /
          ((∏ j : Fin m, t j) / (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)))

/-- Direct derivation of `SectionBoundHoldsHkz3` from `Hkz3Pooling.exists_hkz3_flag_weighted_ortho_dual`
plus the projected covolume inequality `(∏ v)^{2/n} ≤ twoR_sq * detAQA / (4 n² ∏ t)` with
`twoR_sq * detAQA ≤ X`. -/
theorem sectionBoundHoldsHkz3_of_covol {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (tSum : Fin m → ℝ) (htSum : ∀ j : Fin m, tSum j ≤ ∑ i ∈ Finset.Iic j, t i)
    {X : ℚ} {twoR_sq detAQA : ℝ}
    (hX_pos : 0 < (X : ℝ))
    (hX_le : twoR_sq * detAQA ≤ (X : ℝ))
    (hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)) :
    SectionBoundHoldsHkz3 v r m X tSum := by
  refine ⟨hX_pos, t, ht_pos, ht2, ht3, htSum, ?_⟩
  have hn1 : 1 ≤ n := hn
  have hr : r ≤ n - 1 := by omega
  have hτ_pos : (0 : ℝ) < (Staged.flagTau n r : ℝ) := Staged.flagTau_pos hn1 hr
  have hc_pos : ∀ j : Fin m, (0 : ℝ) < (Staged.flagC n (j.val + 1) : ℝ) := fun j =>
    Staged.flagC_pos (Nat.succ_pos _) (by omega)
  have hc_prod_pos : 0 < ∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ) :=
    Finset.prod_pos fun j _ => hc_pos j
  have ht_prod_pos : 0 < ∏ j : Fin m, t j := Finset.prod_pos fun j _ => ht_pos j
  have hKn_eq : (Staged.flagK n : ℝ) =
      (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)) * (Staged.flagTau n r : ℝ) := by
    have hq := Staged.flagK_eq_prod_flagC_mul_flagTau hn1 hmr
    have hR := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa only [Rat.cast_mul, Rat.cast_prod] using hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKn_pos : 0 < (Staged.flagK n : ℝ) := by rw [hKn_eq]; exact mul_pos hc_prod_pos hτ_pos
  have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
  have hstep1 :
      twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) ≤
        (X : ℝ) / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) :=
    div_le_div_of_nonneg_right hX_le hden_pos.le
  have hstep2 :
      (X : ℝ) / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) =
        (((X : ℝ) * (Staged.flagTau n r : ℝ)) /
          ((∏ j : Fin m, t j) / (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
    rw [hKn_eq]
    field_simp [hn_pos.ne', hτ_pos.ne', hc_prod_pos.ne', ht_prod_pos.ne']
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hv_rpow_pos : 0 < (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hv_prod_pos _
  have hlog := Real.log_le_log hv_rpow_pos ((hcovol.trans hstep1).trans_eq hstep2)
  rw [Real.log_rpow hv_prod_pos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hcancel :
      ((n : ℝ) / 2) * (((2 : ℝ) / (n : ℝ)) * Real.log (∏ i : Fin n, (v i : ℝ))) =
        Real.log (∏ i : Fin n, (v i : ℝ)) := by
    field_simp [hn_pos.ne']
  rw [cast_speedProd_eq_prod]
  linarith

/-- Single-cell soundness for `checkCellRowHkz3`:
any `v` satisfying `SectionBoundHoldsHkz3` and `Fs ≤ tSum` obeys `log (speedProd v) < B_scen`. -/
theorem log_speedProd_lt_of_checkCellRowHkz3 {n : ℕ} (hn : 0 < n) (v : Fin n → ℕ)
    {row : CellRowHkz3} {tSum : Fin row.m → ℝ} {B_scen : ℚ}
    (hsec : SectionBoundHoldsHkz3 v row.r row.m row.X tSum)
    (hsat : ∀ j : Fin row.m, (listToFin row.m row.Fs j : ℝ) ≤ tSum j)
    (hchk : checkCellRowHkz3 n B_scen row = true) :
    Real.log (speedProd v : ℝ) < (B_scen : ℝ) := by
  unfold checkCellRowHkz3 at hchk
  split_ifs at hchk with hm
  rcases hm with ⟨hm0, hm16⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _, _, hBB⟩, hfs_le⟩, hpool_nat⟩, hrat⟩
  rcases checkPoolHKZ3_of_nat (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat)
    hpool_nat with ⟨_, _, hpool_q⟩
  rcases hsec with ⟨hX_pos, t, ht_pos, ht2, ht3, htSum, hlog_t⟩
  have hfs_le' : ∀ j : Fin row.m,
      ((listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) : ℝ) ≤
        ∑ i ∈ Finset.Iic j, t i := by
    intro j
    have h1 : (listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) ≤
        listToFin row.m row.Fs j :=
      decide_eq_true_eq.mp hfs_le j
    have h1R : (((listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) : ℚ) : ℝ) ≤
        (listToFin row.m row.Fs j : ℝ) := by
      exact_mod_cast h1
    push_cast at h1R
    exact (h1R.trans (hsat j)).trans (htSum j)
  have hprod_ge := prod_ge_of_checkPoolHKZ3 hm0
    (fun j : Fin row.m => (listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ))
    (fun j : Fin row.m => (listToFinNat row.m row.PsNat j : ℚ) / (hkz3Scale : ℚ) ^ (j.1 + 1))
    hkz3CertC16 hpool_q
    (fun L hL1 hLm => hkz3BlockConst_le_cert16 L hL1 (hLm.trans hm16))
    t ht_pos ht2 ht3 (fun k => by
      have hk := hfs_le' k
      simpa [Rat.cast_div, Rat.cast_natCast] using hk)
  set P_last : ℚ :=
    ((listToFinNat row.m row.PsNat ⟨row.m - 1, by omega⟩ : ℕ) : ℚ) / (hkz3Scale : ℚ) ^ row.m
  have hm_sub : row.m - 1 + 1 = row.m := by omega
  have hP_le : (P_last : ℝ) ≤ ∏ i : Fin row.m, t i := by
    simpa [P_last, hm_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hprod_ge
  have hP_pos : 0 < (P_last : ℝ) := by
    unfold checkPoolHKZ3Nat at hpool_nat
    simp only [hm0, hm16, and_self, ↓reduceDIte] at hpool_nat
    rcases decide_eq_true_eq.mp hpool_nat with ⟨_, hpos_p, _⟩
    have hp := hpos_p ⟨row.m - 1, by omega⟩
    have hS : (0 : ℝ) < (hkz3Scale : ℝ) ^ row.m := by
      have : (0 : ℝ) < (hkz3Scale : ℝ) := by norm_num [hkz3Scale]
      positivity
    dsimp [P_last]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
    exact div_pos (Nat.cast_pos.mpr hp) hS
  have hlt_B' : ((n : ℝ) / 2) * Real.log ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) <
      (row.B' : ℝ) :=
    Staged.half_mul_log_lt_of_checkRatLogCert hrat
  have hrat_pos : 0 < ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) := by
    unfold Staged.checkRatLogCert at hrat
    rcases decide_eq_true_eq.mp hrat with ⟨h0, _, _, _⟩
    exact_mod_cast h0
  have hprod_t_pos : 0 < ∏ j : Fin row.m, t j := Finset.prod_pos fun j _ => ht_pos j
  have hratio_mono :
      ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) ≤
        ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) := by
    have hcr_cast : ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) =
        (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
      unfold cellRatioHkz3
      push_cast
      rfl
    rw [hcr_cast]
    have hcr_pos' : 0 < (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
        ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
          (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by rwa [← hcr_cast]
    have hratio_id :
        ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
            ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) =
          ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
            ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) * ((P_last : ℝ) / ∏ j : Fin row.m, t j) := by
      field_simp [hP_pos.ne', hprod_t_pos.ne']
    rw [hratio_id]
    have hle1 : (P_last : ℝ) / ∏ j : Fin row.m, t j ≤ 1 := (div_le_one hprod_t_pos).mpr hP_le
    exact mul_le_of_le_one_right hcr_pos'.le hle1
  have hterm_pos :
      0 < ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) := by
    have hcr_cast : ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) =
        (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
      unfold cellRatioHkz3; push_cast; rfl
    have hcr_pos' : 0 < (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
        ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
          (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by rwa [← hcr_cast]
    have hratio_id :
        ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
            ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) =
          ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
            ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) * ((P_last : ℝ) / ∏ j : Fin row.m, t j) := by
      field_simp [hP_pos.ne', hprod_t_pos.ne']
    rw [hratio_id]
    exact mul_pos hcr_pos' (div_pos hP_pos hprod_t_pos)
  have hlog_mono :
      ((n : ℝ) / 2) * Real.log ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) ≤
        ((n : ℝ) / 2) * Real.log ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hterm_pos hratio_mono) (by positivity)
  have hBB_R : (row.B' : ℝ) ≤ (B_scen : ℝ) := by exact_mod_cast hBB
  linarith

/-- Tagged `W_lin`-interval HKZ-3 cell table `[lo, hi]` for `StagedCellsWLinHkz18..21`. -/
structure WIntervalCellsLinHkz3 where
  lo : ℚ
  hi : ℚ
  rows : List CellRowHkz3
  deriving DecidableEq, Repr

/-- **End-to-End `LonelyRunnerPosInt n (1 / (n + 1))` Deduction from Stacked `W_lin + HKZ-3` Tables:**
Pure-kernel closure matching `StagedCellsWLinHkz18..21`! -/
theorem lonelyRunnerPosInt_of_wlin_hkz3_tables {n : ℕ} (hn : 0 < n)
    (tables₂ : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (D : ℕ) (B_cert : ℚ) (primes : List ℕ)
    (m_c k_c c_c d_c modulus : ℕ)
    (hprime : checkPrimeCert D B_cert primes m_c k_c c_c d_c modulus = true)
    (hB_cert : B_target ≤ B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverLin n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (htables₂_ok : ∀ t ∈ tables₂, t.rows.all (checkCellRowHkz3 n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWLin (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWLin (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine TorusRpp.lonelyRunnerPosInt_of_lrc (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWLin_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverLin hcover hW_bounds.1 hW_bounds.2 with ⟨I, hI_map, hI_lo, hI_hi⟩
  rcases List.mem_map.mp hI_map with ⟨t, ht_mem, rfl⟩
  have hdiv_all : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (D * ∏ q ∈ primes.toFinset, q : ℕ) ≤ speedProd v :=
    Nat.le_of_dvd hsp_pos hdiv_all
  have hmod_pos : (0 : ℝ) < ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv_all hsp_pos
  have hlog_ge : (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) := by
    have hlog_le : Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
      Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
    linarith
  rcases hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi
    (hq v hv hprim) with ⟨c, tSum, hsec, hinit, hstep⟩
  have hfinal_sat : ∀ j : Fin c.1.m, (F₂_stage t (S₂ t) c j : ℝ) ≤ tSum j := by
    have hind : ∀ s ≤ S₂ t, ∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j := by
      intro s
      induction s with
      | zero => intro _; exact hinit
      | succ s' ih =>
        intro hs
        exact hstep s' (by omega) hlog_ge (ih (by omega))
    exact hind (S₂ t) le_rfl
  rw [hF₂_end t c] at hfinal_sat
  have hrow_ok : checkCellRowHkz3 n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables₂_ok t ht_mem)) c.1 c.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    log_speedProd_lt_of_checkCellRowHkz3 hn v hsec hfinal_sat hrow_ok
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

end StackedClosure

end LonelyRunner.GenumCapsExtra
