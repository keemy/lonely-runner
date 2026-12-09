module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts17
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 18` (`n = 17`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 2048,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 655.0000`
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`):** `96` primes `[19..587]`, `ln(D · ∏ Q) = 528.1486 > B_tgt = 527.5000` across `8` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.EighteenWCerts.TrackG

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps
open LonelyRunner.GenumCaps

/-! ## §1  Base Parameters (`D = 12252240`, `M_17`) and Profile Row Caps -/

def facsBase17 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]

theorem checkDvdFacs_17_ok : PddWaste.checkDvdFacs 12252240 facsBase17 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_17_dvd_ce (v : Fin 17 → ℕ) (hv : IsCounterexample v) :
    12252240 ∣ speedProd v := by
  rw [← baseLcm_seventeen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_17_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 17 ≤ (StagedCells.sharpM_17 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCells.sharpM_17_bound x hx0 hx1

private theorem scCap17_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 17 → scCap17 4 a ≤ 253 := by
  decide +kernel
private theorem scCap17_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 17 → scCap17 5 a ≤ 4295 := by
  decide +kernel
private theorem scCap17_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 17 → scCap17 6 a ≤ 64416 := by
  decide +kernel
private theorem scCap17_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 17 → scCap17 7 a ≤ 966240 := by
  decide +kernel
private theorem scCap17_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 17 → scCap17 8 a ≤ 27163265 := by
  decide +kernel
private theorem scCap17_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 17 → scCap17 9 a ≤ 461775501 := by
  decide +kernel
private theorem scCap17_P_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 17 → scCap17 10 a ≤ 16470692177 := by
  decide +kernel
private theorem scCap17_P_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 17 → scCap17 11 a ≤ 34271896307633 := by
  decide +kernel

private theorem schurWJensen_17_r10_w1_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((347 / 25 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (347 / 25 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW

private theorem schurWJensen_17_r11_w1_2 :
    ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((179 / 20 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
        (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 17) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (179 / 20 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_17_c1 (by decide +kernel) u hu0 hu hW


/-- Unconditional `H₀ = 1522` `r = 0` shape inequality for any `n = 17` counterexample,
reusing the exact Bernstein brackets of `ProductBoundExtHigh.lean` (`ellipsoid_speed_product_bound_seventeen`). -/
theorem h0_shape_seventeen_1522 (v : Fin 17 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 17) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 17 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 17 → ℝ := fun i => Staged.speedWeight (u i)
    ((1522 : ℚ) : ℝ) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / (17 : ℝ)) ≤
      (∑ i : Fin 17, u i ^ 2 / q i) * (∏ i : Fin 17, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 17) (K := 10) (p₁ := 152) (p₂ := 4) (pm := 1)
    (Cm := 1149652945331041548834299576318) (Cp := 4428803573224240697880918971843438674702040887928905083734048564124027) (H₀ := 1522)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hv.1 hv.2 k₀ hmax
  · -- Middle factor: `A = 169`, `B = 18`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 169) (B := 18) (r₁l := (14 / 219)) (r₁h := (25 / 391))
      (r₂l := (183 / 208)) (r₂h := (205 / 233)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (14 / 219 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (14 / 219 : ℝ) ^ 2 := by norm_num
        suffices h : (14 / 219 : ℝ) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (14 / 219 : ℝ) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((18 : ℝ) * ((14 / 219 : ℝ) - x) ^2 +
              (3656 / 219 : ℝ) * ((14 / 219 : ℝ) - x) * x +
              (86 / 47961 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18 : ℝ) * ((14 / 219 : ℝ) - x) ^2 +
              (3656 / 219 : ℝ) * ((14 / 219 : ℝ) - x) * x +
              (86 / 47961 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (25 / 391 : ℝ) := by linarith
        have hb : 0 ≤ (183 / 208 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            (192 / 152881 : ℝ) * ((183 / 208 : ℝ) - x) ^2 +
              (8661799 / 40664 : ℝ) * ((183 / 208 : ℝ) - x) * (x - (25 / 391 : ℝ)) +
              (3 / 1352 : ℝ) * (x - (25 / 391 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (205 / 233 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((172 / 54289 : ℝ) * ((1 : ℝ) - x) ^2 +
              (7312 / 233 : ℝ) * ((1 : ℝ) - x) * (x - (205 / 233 : ℝ)) +
              (36 : ℝ) * (x - (205 / 233 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (172 / 54289 : ℝ) * ((1 : ℝ) - x) ^2 +
              (7312 / 233 : ℝ) * ((1 : ℝ) - x) * (x - (205 / 233 : ℝ)) +
              (36 : ℝ) * (x - (205 / 233 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 170`, `Ap = 166`, `Bp = 32`, `Cp = 320`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 17) (M := 170) (Ap := 166) (Bp := 32) (Cp := 320)
      (z₁l := (39 / 307)) (z₁h := (31 / 244)) (z₂l := (87 / 97)) (z₂h := (235 / 262))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 307 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 307 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 307 : ℝ) ^ 5 * pairDerivPoly 17 170 166 32 320 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 307 : ℝ) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            -((157216 : ℝ) * ((39 / 307 : ℝ) - x) ^5 +
              (185151896 / 307 : ℝ) * ((39 / 307 : ℝ) - x) ^4 * x +
              (81668086768 / 94249 : ℝ) * ((39 / 307 : ℝ) - x) ^3 * x ^2 +
              (15989253158488 / 28934443 : ℝ) * ((39 / 307 : ℝ) - x) ^2 * x ^3 +
              (1172410241610032 / 8882874001 : ℝ) * ((39 / 307 : ℝ) - x) * x ^4 +
              (33204391879312 / 2727042318307 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (157216 : ℝ) * ((39 / 307 : ℝ) - x) ^5 +
              (185151896 / 307 : ℝ) * ((39 / 307 : ℝ) - x) ^4 * x +
              (81668086768 / 94249 : ℝ) * ((39 / 307 : ℝ) - x) ^3 * x ^2 +
              (15989253158488 / 28934443 : ℝ) * ((39 / 307 : ℝ) - x) ^2 * x ^3 +
              (1172410241610032 / 8882874001 : ℝ) * ((39 / 307 : ℝ) - x) * x ^4 +
              (33204391879312 / 2727042318307 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (31 / 244 : ℝ) := by linarith
        have hb : 0 ≤ (87 / 97 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            (22800090265 / 13513540816 : ℝ) * ((87 / 97 : ℝ) - x) ^5 +
              (17179425665076261 / 21488745232 : ℝ) * ((87 / 97 : ℝ) - x) ^4 * (x - (31 / 244 : ℝ)) +
              (39085676712760121 / 17085313832 : ℝ) * ((87 / 97 : ℝ) - x) ^3 * (x - (31 / 244 : ℝ)) ^2 +
              (14785428844748061 / 6792112466 : ℝ) * ((87 / 97 : ℝ) - x) ^2 * (x - (31 / 244 : ℝ)) ^3 +
              (3719853438588416 / 5400286141 : ℝ) * ((87 / 97 : ℝ) - x) * (x - (31 / 244 : ℝ)) ^4 +
              (140591849840 / 8587340257 : ℝ) * (x - (31 / 244 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (235 / 262 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            -((726530561836 / 38579489651 : ℝ) * ((1 : ℝ) - x) ^5 +
              (27181599456139 / 294499921 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (235 / 262 : ℝ)) +
              (852843266551 / 2248091 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (235 / 262 : ℝ)) ^2 +
              (10025959970 / 17161 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (235 / 262 : ℝ)) ^3 +
              (52329872 / 131 : ℝ) * ((1 : ℝ) - x) * (x - (235 / 262 : ℝ)) ^4 +
              (102320 : ℝ) * (x - (235 / 262 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (726530561836 / 38579489651 : ℝ) * ((1 : ℝ) - x) ^5 +
              (27181599456139 / 294499921 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (235 / 262 : ℝ)) +
              (852843266551 / 2248091 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (235 / 262 : ℝ)) ^2 +
              (10025959970 / 17161 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (235 / 262 : ℝ)) ^3 +
              (52329872 / 131 : ℝ) * ((1 : ℝ) - x) * (x - (235 / 262 : ℝ)) ^4 +
              (102320 : ℝ) * (x - (235 / 262 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 17 170 166 32 320
        4428803573224240697880918971843438674702040887928905083734048564124027
        39 307 31 244 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel))
      (pair_hbox_of_nat 17 170 166 32 320
        4428803573224240697880918971843438674702040887928905083734048564124027
        87 97 235 262 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel))
      (pair_hat1_of_nat (n := 17) (by omega) (by decide +kernel))

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 655.0000`) -/

def B_pf_seventeen_W : ℚ := 655

def caps_17_w17_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (189, 4000), (23, 400), (137, 2000), (323, 4000), (377, 4000), (437, 4000), (507, 4000), (589, 4000), (69, 400), (41, 200), (501, 2000), (0, 1)]
def caps_17_w17_2 : List ℚ := ratCapsToList caps_17_w17_2_pairs
theorem caps_17_w17_2_ok : checkRatCapsNatDyadic 17 2048 17 2 caps_17_w17_2_pairs = true := by
  decide +kernel

def chain_17_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 2924680 / 4863,
  Dcell := 253,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 33417 / 50,
    cert := { m := 1336, r := 17 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 39 / 2000, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
        ds := [1893 / 10000000, 631 / 2500000, 1683 / 5000000, 561 / 1250000, 1197 / 2000000, 63 / 50000, 2391 / 1250000, 14507 / 5000000, 1111 / 250000, 69437 / 10000000, 2239 / 200000, 37789 / 2000000],
        B' := 65413 / 100,
        cert := { m := 1308, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1310, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1310, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1310, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1310, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1310, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1310, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1310, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1310, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1310, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1310, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_pf_i0_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r4 = true := by
  decide +kernel

def chain_17_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 6206275 / 479,
  Dcell := 4295,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 6607 / 10,
    cert := { m := 1321, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 39 / 2000, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
        ds := [1893 / 10000000, 631 / 2500000, 1683 / 5000000, 561 / 1250000, 1197 / 2000000, 63 / 50000, 2391 / 1250000, 14507 / 5000000, 1111 / 250000, 69437 / 10000000, 2239 / 200000],
        B' := 64649 / 100,
        cert := { m := 1292, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1310, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1310, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1310, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1310, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1310, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1310, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1310, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1310, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1310, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1310, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_pf_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r5 = true := by
  decide +kernel

def chain_17_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := []
}

theorem chain_17_pf_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r6 = true := by
  decide +kernel

def chain_17_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := []
}

theorem chain_17_pf_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r7 = true := by
  decide +kernel

def chain_17_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := []
}

theorem chain_17_pf_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r8 = true := by
  decide +kernel

def chain_17_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := []
}

theorem chain_17_pf_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r9 = true := by
  decide +kernel

def chain_17_pf_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := []
}

theorem chain_17_pf_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r10 = true := by
  decide +kernel

def chain_17_pf_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := []
}

theorem chain_17_pf_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 1 []
      B_pf_seventeen_W none caps_17_w17_2 chain_17_pf_i0_r11 = true := by
  decide +kernel

private def Wlo_17_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_pf (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_pf_i0_r4
  | _, 1 => chain_17_pf_i0_r5
  | _, 2 => chain_17_pf_i0_r6
  | _, 3 => chain_17_pf_i0_r7
  | _, 4 => chain_17_pf_i0_r8
  | _, 5 => chain_17_pf_i0_r9
  | _, 6 => chain_17_pf_i0_r10
  | _, _ => chain_17_pf_i0_r11

private def ivList_17_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 17` (`k = 18`):**
Proves `Real.log (speedProd v : ℝ) < 655.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_seventeen_multirank_W
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_seventeen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_pf_seventeen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun _ h => by cases h)
    ivList_17_pf Wlo_17_pf Whi_17_pf capsOf_17_pf (fun _ => Fin 8) chainOf_17_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_pf], by norm_num [Wlo_17_pf]; linarith, by norm_num [Whi_17_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 17 := by
      have h := LonelyRunner.rieszDelta_seventeen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 17) (r_hi := 11) (by omega) hδ
      scCap17 34271896307633 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap17 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap17 r a ≤ (chainOf_17_pf iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap17 4 a ≤ 253 := scCap17_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 5 a ≤ 4295 := scCap17_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 6 a ≤ 64416 := scCap17_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 7 a ≤ 966240 := scCap17_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 8 a ≤ 27163265 := scCap17_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 9 a ≤ 461775501 := scCap17_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 10 a ≤ 16470692177 := scCap17_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap17 11 a ≤ 34271896307633 := scCap17_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_17_pf iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_17_pf iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_pf iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_pf_i0_r4 from rfl]; dsimp only [chain_17_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (4863 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_pf_i0_r5 from rfl]; dsimp only [chain_17_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_pf_i0_r6 from rfl]; dsimp only [chain_17_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_pf_i0_r7 from rfl]; dsimp only [chain_17_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_pf_i0_r8 from rfl]; dsimp only [chain_17_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_pf_i0_r9 from rfl]; dsimp only [chain_17_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_pf_i0_r10 from rfl]; dsimp only [chain_17_pf_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_pf ⟨0, hiv⟩ ⟨7, hck⟩ = chain_17_pf_i0_r11 from rfl]; dsimp only [chain_17_pf_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_pf, caps_17_w17_2] using hRle) (by simpa [capsOf_17_pf, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_pf_i0_r4_ok
      · exact chain_17_pf_i0_r5_ok
      · exact chain_17_pf_i0_r6_ok
      · exact chain_17_pf_i0_r7_ok
      · exact chain_17_pf_i0_r8_ok
      · exact chain_17_pf_i0_r9_ok
      · exact chain_17_pf_i0_r10_ok
      · exact chain_17_pf_i0_r11_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`, `96` primes, `B_tgt = 527.5000`) -/

/-- Combined Track `G` relation-rank partition for `n = 17` (`k = 18`):
merges `GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17` (for cells present in `GenumCaps.genumCaps17`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap17` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (17) ^ 11` for `R > 11`. -/
private def effCapG_17 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCaps.genumCaps17 r a with
  | some m => min (scCap17 r a) m
  | none => scCap17 r a

private theorem exists_dual_basis_genum_17
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    {v : Fin 17 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 17 → ℤ),
      4 ≤ r ∧ r ≤ 11 ∧ r + 1 ≤ a ∧ a ≤ 17 ∧ 0 < effCapG_17 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 17, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_17 r a : ℝ)) ∨
    (∃ (h : Fin 11 → Fin 17 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 11, ∑ s : Fin 17, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((34271896307633 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (14 : ℝ) / 3 ≤ rieszDelta 17 := by
    have h := LonelyRunner.rieszDelta_seventeen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 17 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 17) hv.1 hv.2
  have hR1 : 1 ≤ R := by
    by_contra hR0
    have hRz : R = 0 := by omega
    have hO_empty : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hsp := hh_span x hx
      have h0 : vecQ x = 0 := by
        have hemp : (Set.range fun k : Fin R => vecQ (h_raw k)) = ∅ := by
          subst hRz; exact Set.range_eq_empty _
        rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hsp
        exact hsp
      have hx0 : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun h0 i)
      have hodd := (Finset.mem_filter.mp hx).2
      rw [hx0, l1Weight_zero] at hodd
      exact Nat.not_odd_zero hodd
    rw [hO_empty, Finset.sum_empty] at hriesz_orig
    have hE_nn : 0 ≤ ∑ h ∈ (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)),
        (rieszDelta 17 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 17 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 17) := Finset.univ.filter fun s : Fin 17 => ∃ k : Fin R, h_raw k s ≠ 0
  have hS_eq_supp : suppSub U = S := by
    ext s
    simp only [suppSub, S, U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, hus⟩
      by_contra hnone
      push Not at hnone
      have hu0 : u s = 0 := by
        refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨k, rfl⟩; simp [vecQ, hnone k]
        · simp
        · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
        · intro c y _ hy; simp [hy]
      exact hus hu0
    · rintro ⟨k, hk⟩
      exact ⟨vecQ (h_raw k), Submodule.subset_span ⟨k, rfl⟩, by simpa [vecQ] using hk⟩
  by_cases hlt : R < 4
  ·
      by_cases hR3 : R = 3
      · subst hR3
        exact (no_greedy_odd_rank_three (by omega) hv.1 hv_inj hδ_lo
          hriesz_orig hh_O hh_li hh_mono hh_span hh_greedy).elim
      · exact (no_greedy_odd_rank_le_two hR1 (by omega) (by omega) hv.1 hv_inj (by linarith)
          hriesz_orig hh_O hh_li hh_span).elim
  · by_cases hle : R ≤ 11
    · left
      let emb : Fin S.card ↪o Fin 17 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 17), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 17 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 17 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 17 → ℤ}, (∀ s ∉ S, x s = 0) →
          extendFromSupport S rfl (fun i => x (emb i)) = x := by
        intro x hx; funext s; by_cases hs : s ∈ S
        · unfold extendFromSupport; simp only [hs, ↓reduceDIte]
          have hval : emb ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩) = s := by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s; simp
          rw [hval]
        · rw [extendFromSupport_apply_notMem S rfl _ hs, hx s hs]
      have hrestrict_ext : ∀ (y : Fin S.card → ℤ),
          (fun i => extendFromSupport S rfl y (emb i)) = y := fun y => by
        funext i; exact extendFromSupport_apply_emb S rfl y i
      have hext_mem_ter : ∀ {y : Fin S.card → ℤ},
          y ∈ ternaryRels v_sub ↔ extendFromSupport S rfl y ∈ ternaryRels v := by
        intro y; rw [mem_ternaryRels, mem_ternaryRels, extendFromSupport_dot_eq S rfl y v]
        constructor
        · rintro ⟨hbox, hdot⟩; refine ⟨fun s => ?_, hdot⟩
          by_cases hs : s ∈ S
          · unfold extendFromSupport; simp only [hs, ↓reduceDIte]; exact hbox _
          · rw [extendFromSupport_apply_notMem S rfl y hs]; exact Or.inr (Or.inl rfl)
        · rintro ⟨hbox, hdot⟩; refine ⟨fun i => ?_, hdot⟩
          have h1 := hbox (emb i); rwa [extendFromSupport_apply_emb S rfl y i] at h1
      have hv_sub_pos : ∀ i, 0 < v_sub i := fun i => hv.1 (emb i)
      have hv_sub_inj : Function.Injective v_sub := fun i₁ i₂ h => emb.injective (hv_inj h)
      have hh_sub_li : LinearIndependent ℚ (fun k : Fin R => vecQ (h_sub k)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        refine Fintype.linearIndependent_iff.mp hh_li c ?_; funext s
        by_cases hs : s ∈ S
        · let i := (S.orderIsoOfFin rfl).symm ⟨s, hs⟩
          have hval : emb i = s := by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s; simp
          have hi := congrFun hc i
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ, h_sub, hval] using hi
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
          exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out k s hs]
      have hh_sub_O : ∀ k : Fin R, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) := by
        intro k; have hk := hh_O k
        have heq : extendFromSupport S rfl (h_sub k) = h_raw k := hext_restrict (hraw_zero_out k)
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hext_mem_ter.mpr (heq.symm ▸ hk.1), ?_⟩
        rw [← extendFromSupport_l1Weight S rfl (h_sub k), heq]; exact hk.2
      have hwt_sub_eq : ∀ k : Fin R, l1Weight (h_sub k) = l1Weight (h_raw k) := fun k => by
        rw [← extendFromSupport_l1Weight S rfl (h_sub k), hext_restrict (hraw_zero_out k)]
      have hRa : R + 1 ≤ S.card := by
        have hR_le_a : R ≤ S.card := by
          have h := hh_sub_li.fintype_card_le_finrank
          simpa [Module.finrank_pi, Fintype.card_fin] using h
        have ha_pos : 0 < S.card := by omega
        let f : Option (Fin R) → (Fin S.card → ℚ) := fun o =>
          match o with | none => fun i => (v_sub i : ℚ) | some k => vecQ (h_sub k)
        have hf_li : LinearIndependent ℚ f := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hdot_v : c none * (∑ i : Fin S.card, (v_sub i : ℚ) ^ 2) = 0 := by
            have h0 : ∑ i : Fin S.card, (∑ o : Option (Fin R), c o * f o i) * (v_sub i : ℚ) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hi := congrFun hc i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
              rw [hi, zero_mul]
            have hsplit : ∑ i : Fin S.card, (∑ o : Option (Fin R), c o * f o i) * (v_sub i : ℚ) =
                c none * (∑ i : Fin S.card, (v_sub i : ℚ) ^ 2) +
                ∑ k : Fin R, c (some k) * (∑ i : Fin S.card, (h_sub k i : ℚ) * (v_sub i : ℚ)) := by
              simp_rw [Fintype.sum_option, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by simp [f, sq]; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by simp [f, vecQ]; ring
            have horth_k : ∀ k : Fin R, ∑ i : Fin S.card, (h_sub k i : ℚ) * (v_sub i : ℚ) = 0 := fun k => by
              have hZ := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_sub_O k)).1).2
              have hQ : ((∑ i : Fin S.card, h_sub k i * (v_sub i : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hZ
              simpa [Int.cast_sum, Int.cast_mul] using hQ
            rw [hsplit] at h0; simp only [horth_k, mul_zero, Finset.sum_const_zero, add_zero] at h0; exact h0
          have hv2_pos : (0 : ℚ) < ∑ i : Fin S.card, (v_sub i : ℚ) ^ 2 :=
            Finset.sum_pos (fun i _ => sq_pos_of_pos (Nat.cast_pos.mpr (hv_sub_pos i))) ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩
          have hc_none : c none = 0 := (mul_eq_zero.mp hdot_v).resolve_right hv2_pos.ne'
          have hc_some : ∀ k : Fin R, c (some k) = 0 := by
            refine Fintype.linearIndependent_iff.mp hh_sub_li (fun k => c (some k)) ?_; funext i
            have hi := congrFun hc i
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option, hc_none] using hi
          intro o; cases o with | none => exact hc_none | some k => exact hc_some k
        have hcard_le := hf_li.fintype_card_le_finrank
        simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_pi] at hcard_le; omega
      have ha_le : S.card ≤ 17 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 17 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
        refine Finset.sum_bij (fun x _ => fun i => x (emb i))
          (fun x hx => by
            rw [Finset.mem_filter] at hx ⊢
            have heq := hext_restrict (hO_zero_out (Finset.mem_filter.mpr hx))
            refine ⟨hext_mem_ter.mpr (heq.symm ▸ hx.1), ?_⟩
            rw [← extendFromSupport_l1Weight S rfl (fun i => x (emb i)), heq]; exact hx.2)
          (fun x₁ hx₁ x₂ hx₂ h => by
            rw [← hext_restrict (hO_zero_out hx₁), ← hext_restrict (hO_zero_out hx₂), h])
          (fun y hy => by
            rw [Finset.mem_filter] at hy
            refine ⟨extendFromSupport S rfl y, ?_, hrestrict_ext y⟩
            rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)
          (fun x hx => by
            rw [← extendFromSupport_l1Weight S rfl (fun i => x (emb i)), hext_restrict (hO_zero_out hx)])
      have heven_sum_le :
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 17 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 17 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 17 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
      have hspan_iff : ∀ (m_k : ℕ) (hm_k : m_k ≤ R) (y : Fin S.card → ℤ),
          vecQ y ∈ Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_sub ⟨k.1, by omega⟩)) ↔
          vecQ (extendFromSupport S rfl y) ∈
            Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_raw ⟨k.1, by omega⟩)) := by
        intro m_k hm_k y; rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
        constructor
        · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext s
          by_cases hs : s ∈ S
          · let i := (S.orderIsoOfFin rfl).symm ⟨s, hs⟩
            have hval : emb i = s := by
              change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s; simp
            have hi := congrFun hc i
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub, extendFromSupport, hs, hval] using hi
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ,
              extendFromSupport_apply_notMem S rfl y hs, Int.cast_zero]
            exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out ⟨k.1, by omega⟩ s hs]
        · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext i
          have hi := congrFun hc (emb i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub] at hi ⊢
          rwa [extendFromSupport_apply_emb S rfl y i] at hi
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap17 (by omega) (by omega) hRa ha_le
        hv_sub_pos hv_sub_inj hriesz_sub hh_sub_O hh_sub_li
        (fun k₁ k₂ h12 => by rw [hwt_sub_eq k₁, hwt_sub_eq k₂]; exact hh_mono k₁ k₂ h12)
        (fun y hy => by
          rw [Finset.mem_filter] at hy
          exact (hspan_iff R le_rfl y).mpr (hh_span _ (by
            rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)))
        (fun j y hy hnot => by
          rw [Finset.mem_filter] at hy
          have hmem_O : extendFromSupport S rfl y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
            rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩
          rw [hwt_sub_eq j, ← extendFromSupport_l1Weight S rfl y]
          exact hh_greedy j _ hmem_O (fun hm => hnot ((hspan_iff j.1 j.isLt.le y).mpr hm)))
        (fun i => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2)
      have hext_sc := extend_dual_basis_from_support S rfl v b_sc hb_sc_li hb_sc_v
      have hsc_pos : 0 < scCap17 R S.card := by
        have hposR : (0 : ℝ) < (scCap17 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCaps.genumCaps17 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCaps.genumCaps17 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_17, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_17, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_17 R S.card := by
          simp only [effCapG_17, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap17 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_17 R S.card = scCap17 R S.card := by
            simp [effCapG_17, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_17 R S.card = m_g := by
            simp [effCapG_17, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 11 → Fin 17 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 11 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 11 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 11 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 11, ∑ s : Fin 17, b_tr k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin 11 => vecR (b_tr k))).det ≤ ((34271896307633 : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin 11 => vecR (b_tr k))
        have hterm : ∀ k : Fin 11, normSq (vecR (b_tr k)) ≤ (17 : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have htern := (mem_ternaryRels.mp hkO.1).1
          have hns_eq : normSq (vecR (b_tr k)) = (l1Weight (b_tr k) : ℝ) := by
            unfold normSq l1Weight vecR
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
          rw [hns_eq]
          have hle_n : l1Weight (b_tr k) ≤ 17 := by
            unfold l1Weight
            calc ∑ s : Fin 17, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 17, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 17 := by simp
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          exact_mod_cast (by omega : l1Weight (b_tr k) ≤ 17)
        have hprod : ∏ k : Fin 11, normSq (vecR (b_tr k)) ≤ ((34271896307633 : ℕ) : ℝ) := by
          calc ∏ k : Fin 11, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin 11, (17 : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = ((34271896307633 : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
        exact hhad.trans hprod
      refine ⟨b_tr, hb_liR, hb_v, ?_⟩
      rw [← gramMat_eq_mul_transpose (fun k s => (b_tr k s : ℝ))]
      exact hdet_tr


private theorem effCapG_17_zero_4 : ∀ a, 5 ≤ a → a ≤ 17 → effCapG_17 4 a = 0 := by
  decide +kernel
private theorem effCapG_17_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 17 → effCapG_17 5 a ≤ 2085 := by
  decide +kernel
private theorem effCapG_17_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 17 → effCapG_17 6 a ≤ 64416 := by
  decide +kernel
private theorem effCapG_17_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 17 → effCapG_17 7 a ≤ 966240 := by
  decide +kernel
private theorem effCapG_17_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 17 → effCapG_17 8 a ≤ 27163265 := by
  decide +kernel
private theorem effCapG_17_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 17 → effCapG_17 9 a ≤ 461775501 := by
  decide +kernel
private theorem effCapG_17_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 17 → effCapG_17 10 a ≤ 16470692177 := by
  decide +kernel
private theorem effCapG_17_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 17 → effCapG_17 11 a ≤ 34271896307633 := by
  decide +kernel

def B_tgt_seventeen_W_G : ℚ := 1055 / 2
def primes_seventeen_W_G : List ℕ := [
  19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 547, 557, 571, 577, 587
]
def NQ_seventeen_W_G : ℕ := 1922154268177701628238866936944042552690094094561318379911060495381943414455526462510506000394044130569205758130992058784503063224334463193966559616720126003648129136823313340116611472434246028796420717617029513044383367983
def modulus_seventeen_W_G : ℕ := 23550695410737562997573375039503275925771678469147967507081491843938462380328579545029722038267923258325245558002866142321839811359719683323644840398362996626937753735352072638310351747017766563860657773216073680902915676536031920

theorem primes_seventeen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
      528 0 0 1 modulus_seventeen_W_G = true := by
  decide +kernel

private theorem mod_seventeen_W_G_eq : 12252240 * NQ_seventeen_W_G = modulus_seventeen_W_G := by
  decide +kernel

def B_mid0_seventeen_W_G : ℚ := 658

def chain_17_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 578 / 761,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
    B' := 34257 / 50,
    cert := { m := 1370, r := 7 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 154280000000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 39 / 2000, 5 / 234, 29 / 1000, 37 / 1000, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [809 / 10000000, 2691 / 10000000, 3589 / 10000000, 2393 / 5000000, 3191 / 5000000, 591 / 400000, 197 / 100000, 26267 / 10000000, 1111 / 250000, 69437 / 10000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 67521 / 100,
        cert := { m := 1350, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1316, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1316, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1316, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1316, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1316, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1316, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1316, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1316, r := 0, t := 1 }),
        ((6, 10), .pdd (55300000) { m := 1370, r := 0, t := 1 } 686 1 8 10),
        ((6, 11), .pdd (17800000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((7, 9), .pdd (499000000) { m := 1370, r := 1 / 5, t := 2 } 686 8 107 1000),
        ((7, 10), .pdd (121000000) { m := 1370, r := 0, t := 1 } 686 0 0 1)
      ]
    },
    {
      lamPrev := 47992000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 3 / 200, 39 / 2000, 39 / 2000, 3 / 125, 31 / 1000, 39 / 1000, 97 / 2000, 1 / 18, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [1439 / 10000000, 3331 / 10000000, 2221 / 5000000, 5923 / 10000000, 3949 / 5000000, 7699 / 5000000, 20677 / 10000000, 2757 / 1000000, 919 / 250000, 69437 / 10000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 66351 / 100,
        cert := { m := 1327, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1316, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1316, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1316, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1316, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1316, r := 0, t := 1 }),
        ((5, 11), .pdd (3380000) { m := 1350, r := 2 / 5, t := 2 } 676 4 19 100),
        ((5, 12), .dmax { m := 1316, r := 0, t := 1 }),
        ((6, 10), .pdd (23500000) { m := 1350, r := 0, t := 1 } 676 0 0 1),
        ((6, 11), .pdd (8130000) { m := 1350, r := 0, t := 1 } 676 0 0 1),
        ((7, 9), .pdd (196000000) { m := 1350, r := 0, t := 1 } 676 0 0 1),
        ((7, 10), .pdd (51800000) { m := 1350, r := 0, t := 1 } 676 0 0 1),
        ((8, 8), .pdd (2160000000) { m := 1350, r := 0, t := 1 } 676 1 79 100),
        ((8, 9), .pdd (389000000) { m := 1350, r := 0, t := 1 } 676 0 0 1)
      ]
    },
    {
      lamPrev := 12108000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 39 / 2000, 49 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 119 / 2000, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 3151 / 10000000, 2101 / 5000000, 5603 / 10000000, 8799 / 10000000, 3607 / 2500000, 22397 / 10000000, 16059 / 5000000, 1713 / 400000, 57101 / 10000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 13183 / 20,
        cert := { m := 1318, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1316, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1316, r := 0, t := 1 }),
        ((5, 11), .pdd (1520000) { m := 1327, r := 0, t := 1 } 664 0 0 1),
        ((5, 12), .dmax { m := 1316, r := 0, t := 1 }),
        ((8, 8), .pdd (707000000) { m := 1327, r := 0, t := 1 } 664 0 0 1),
        ((8, 9), .pdd (146000000) { m := 1327, r := 0, t := 1 } 664 0 0 1),
        ((9, 7), .pdd (10900000000) { m := 1327, r := 0, t := 1 } 664 1 49 100),
        ((9, 8), .pdd (1330000000) { m := 1327, r := 0, t := 1 } 664 0 0 1)
      ]
    },
    {
      lamPrev := 7252200000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 39 / 2000, 49 / 2000, 17 / 500, 41 / 1000, 49 / 1000, 123 / 2000, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 3151 / 10000000, 2101 / 5000000, 5603 / 10000000, 8799 / 10000000, 8757 / 5000000, 2919 / 1250000, 973 / 312500, 8303 / 2000000, 27677 / 5000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 32897 / 50,
        cert := { m := 1315, r := 22 / 25, t := 6 }
      },
      closures := [
        ((6, 9), .pdd (19800000) { m := 1318, r := 0, t := 1 } 660 2 4 10),
        ((6, 10), .pdd (6060000) { m := 1318, r := 0, t := 1 } 660 0 0 1),
        ((6, 11), .pdd (2360000) { m := 1318, r := 0, t := 1 } 660 0 0 1),
        ((7, 8), .pdd (216000000) { m := 1318, r := 0, t := 1 } 660 2 42 100),
        ((7, 9), .pdd (46900000) { m := 1318, r := 0, t := 1 } 660 0 0 1),
        ((7, 10), .pdd (14400000) { m := 1318, r := 0, t := 1 } 660 0 0 1),
        ((9, 7), .pdd (6120000000) { m := 1318, r := 0, t := 1 } 660 0 0 1),
        ((9, 8), .pdd (797000000) { m := 1318, r := 0, t := 1 } 660 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m0_r0_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid0_seventeen_W_G none caps_17_w17_2 chain_17_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_seventeen_W_G_m0
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid0_seventeen_W_G) (H0 := 1522) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_17_w17_2 chain_17_G_m0_r0
    rfl (by norm_num [chain_17_G_m0_r0]) rfl (by norm_num [chain_17_G_m0_r0])
    (fun k₀ hmax => h0_shape_seventeen_1522 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_17_G_m0_r0, caps_17_w17_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [caps_17_w17_2] using hRle) (by simpa [caps_17_w17_2] using hcap_ne) s hs)
    chain_17_G_m0_r0_ok

def B_mid1_seventeen_W_G : ℚ := 590

def chain_17_G_m1_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16364 / 25,
    cert := { m := 1309, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 39 / 2000, 49 / 2000, 4 / 125, 39 / 1000, 49 / 1000, 61 / 1000, 5 / 72, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 52923 / 100000000, 14113 / 20000000, 94087 / 100000000, 157827 / 100000000, 52609 / 25000000, 321197 / 100000000, 428263 / 100000000, 285509 / 50000000, 559751 / 50000000],
        B' := 32131 / 50,
        cert := { m := 1285, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 11), .pdd (680000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 9), .pdd (10900000) { m := 1309, r := 1 / 10, t := 2 } 655 2 22 100),
        ((6, 10), .pdd (3600000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((6, 11), .pdd (1590000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((7, 9), .pdd (25700000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((7, 10), .pdd (8500000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((8, 8), .pdd (207000000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((8, 9), .pdd (49600000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((9, 7), .pdd (2420000000) { m := 1309, r := 0, t := 1 } 655 2 22 100),
        ((9, 8), .pdd (359000000) { m := 1309, r := 0, t := 1 } 655 0 0 1)
      ]
    },
    {
      lamPrev := 261020000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 3 / 200, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 103 / 2000, 123 / 2000, 5 / 72, 11 / 126],
        ds := [4271 / 100000000, 1989 / 6250000, 49709 / 100000000, 66279 / 100000000, 128227 / 100000000, 17097 / 10000000, 227961 / 100000000, 303949 / 100000000, 202633 / 50000000, 108071 / 20000000, 559751 / 50000000],
        B' := 15909 / 25,
        cert := { m := 1272, r := 18 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 10), .pdd (485000) { m := 1285, r := 0, t := 1 } 643 1 3 10),
        ((5, 11), .pdd (233000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 9), .pdd (2720000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (1000000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (481000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (20200000) { m := 1285, r := 0, t := 1 } 643 1 38 100),
        ((7, 9), .pdd (5560000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (2050000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (333000000) { m := 1285, r := 0, t := 1 } 643 1 38 100),
        ((8, 8), .pdd (59400000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (16400000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (648000000) { m := 1285, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (115000000) { m := 1285, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 125030000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 117 / 2000, 123 / 2000, 77 / 1000, 11 / 126],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 69993 / 100000000, 70149 / 50000000, 37413 / 20000000, 12471 / 5000000, 332561 / 100000000, 88683 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63137 / 100,
        cert := { m := 1262, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 11), .pdd (70200) { m := 1272, r := 0, t := 1 } 637 1 6 10),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 10), .pdd (275000) { m := 1272, r := 0, t := 1 } 637 0 0 1),
        ((5, 11), .pdd (138000) { m := 1272, r := 0, t := 1 } 637 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((8, 7), .pdd (118000000) { m := 1272, r := 7 / 10, t := 2 } 637 2 3 10),
        ((8, 8), .pdd (23200000) { m := 1272, r := 0, t := 1 } 637 0 0 1),
        ((8, 9), .pdd (6890000) { m := 1272, r := 0, t := 1 } 637 0 0 1),
        ((10, 6), .pdd (4810000000) { m := 1272, r := 7 / 10, t := 2 } 637 4 16 100),
        ((10, 7), .pdd (488000000) { m := 1272, r := 0, t := 1 } 637 0 0 1)
      ]
    },
    {
      lamPrev := 69537000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 3 / 200, 9 / 400, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [639 / 10000000, 1791 / 5000000, 597 / 1250000, 10267 / 10000000, 1369 / 1000000, 9127 / 5000000, 24339 / 10000000, 8113 / 2500000, 4327 / 1000000, 6581 / 1000000, 87747 / 10000000],
        B' := 15654 / 25,
        cert := { m := 1252, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 11), .pdd (43000) { m := 1262, r := 0, t := 1 } 632 1 6 10),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((8, 7), .pdd (59900000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((8, 8), .pdd (12700000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((8, 9), .pdd (3990000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((10, 6), .pdd (2350000000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((10, 7), .pdd (265000000) { m := 1262, r := 0, t := 1 } 632 0 0 1)
      ]
    },
    {
      lamPrev := 37667000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 31 / 1000, 41 / 1000, 49 / 1000, 123 / 2000, 17 / 250, 157 / 2000, 11 / 126],
        ds := [809 / 10000000, 3509 / 10000000, 4679 / 10000000, 10969 / 10000000, 7313 / 5000000, 9751 / 5000000, 26003 / 10000000, 34671 / 10000000, 46229 / 10000000, 61639 / 10000000, 41093 / 5000000],
        B' := 2489 / 4,
        cert := { m := 1244, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 11), .pdd (27200) { m := 1252, r := 0, t := 1 } 627 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (1930000) { m := 1252, r := 0, t := 1 } 627 4 2 10),
        ((6, 9), .pdd (643000) { m := 1252, r := 0, t := 1 } 627 0 0 1),
        ((6, 10), .pdd (275000) { m := 1252, r := 0, t := 1 } 627 0 0 1),
        ((6, 11), .pdd (149000) { m := 1252, r := 0, t := 1 } 627 0 0 1),
        ((9, 6), .pdd (628000000) { m := 1252, r := 0, t := 1 } 627 4 21 100),
        ((9, 7), .pdd (79300000) { m := 1252, r := 0, t := 1 } 627 0 0 1),
        ((9, 8), .pdd (18200000) { m := 1252, r := 0, t := 1 } 627 0 0 1)
      ]
    },
    {
      lamPrev := 23763000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 31 / 2000, 49 / 2000, 67 / 2000, 9 / 200, 103 / 2000, 123 / 2000, 149 / 2000, 157 / 2000, 11 / 126],
        ds := [809 / 10000000, 3771 / 10000000, 1257 / 2500000, 10947 / 10000000, 3649 / 2500000, 9731 / 5000000, 519 / 200000, 173 / 50000, 23067 / 5000000, 7689 / 1250000, 2563 / 312500],
        B' := 15529 / 25,
        cert := { m := 1242, r := 8 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (195000) { m := 1244, r := 0, t := 1 } 623 2 37 100),
        ((5, 10), .pdd (86600) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((5, 11), .pdd (48100) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (1100000) { m := 1244, r := 1 / 2, t := 2 } 623 4 18 100),
        ((6, 9), .pdd (385000) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((6, 10), .pdd (171000) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((6, 11), .pdd (94800) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((7, 7), .pdd (11020000) { m := 1244, r := 1 / 2, t := 4 } 623 32 234 10000),
        ((7, 8), .pdd (2690000) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((7, 9), .pdd (940000) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((7, 10), .pdd (417000) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((9, 6), .pdd (283000000) { m := 1244, r := 1 / 2, t := 2 } 623 16 468 10000),
        ((9, 7), .pdd (39000000) { m := 1244, r := 0, t := 1 } 623 0 0 1),
        ((9, 8), .pdd (9520000) { m := 1244, r := 0, t := 1 } 623 0 0 1)
      ]
    },
    {
      lamPrev := 20917000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 2 / 125, 49 / 2000, 69 / 2000, 93 / 2000, 21 / 400, 123 / 2000, 19 / 250, 157 / 2000, 11 / 126],
        ds := [809 / 10000000, 4029 / 10000000, 5399 / 10000000, 10923 / 10000000, 2913 / 2000000, 971 / 500000, 12947 / 5000000, 17263 / 5000000, 9207 / 2000000, 3069 / 500000, 81841 / 10000000],
        B' := 31007 / 50,
        cert := { m := 1240, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (170000) { m := 1242, r := 0, t := 1 } 622 2 42 100),
        ((5, 10), .pdd (76000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((5, 11), .pdd (42600) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (930000) { m := 1242, r := 3 / 10, t := 4 } 622 64 131 10000),
        ((6, 9), .pdd (329000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((6, 10), .pdd (147000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((6, 11), .pdd (82500) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((7, 7), .pdd (9340000) { m := 1242, r := 0, t := 1 } 622 4 21 100),
        ((7, 8), .pdd (2320000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((7, 9), .pdd (821000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((7, 10), .pdd (367000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((9, 6), .pdd (231000000) { m := 1242, r := 0, t := 1 } 622 4 21 100),
        ((9, 7), .pdd (32500000) { m := 1242, r := 0, t := 1 } 622 0 0 1),
        ((9, 8), .pdd (8070000) { m := 1242, r := 0, t := 1 } 622 0 0 1)
      ]
    },
    {
      lamPrev := 18549000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 33 / 2000, 49 / 2000, 71 / 2000, 19 / 400, 27 / 500, 123 / 2000, 39 / 500, 157 / 2000, 11 / 126],
        ds := [809 / 10000000, 4029 / 10000000, 6049 / 10000000, 10899 / 10000000, 3633 / 2500000, 19377 / 10000000, 6459 / 2500000, 34449 / 10000000, 45933 / 10000000, 12249 / 2000000, 81661 / 10000000],
        B' := 61933 / 100,
        cert := { m := 1238, r := 33 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (149000) { m := 1240, r := 0, t := 1 } 621 4 21 100),
        ((5, 10), .pdd (67200) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((5, 11), .pdd (37900) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (809000) { m := 1240, r := 1 / 5, t := 2 } 621 8 107 1000),
        ((6, 9), .pdd (289000) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((6, 10), .pdd (131000) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((6, 11), .pdd (73800) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((7, 7), .pdd (7810000) { m := 1240, r := 1 / 5, t := 2 } 621 8 107 1000),
        ((7, 8), .pdd (1970000) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((7, 9), .pdd (705000) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((7, 10), .pdd (319000) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((9, 6), .pdd (186000000) { m := 1240, r := 1 / 5, t := 2 } 621 16 53 1000),
        ((9, 7), .pdd (26800000) { m := 1240, r := 0, t := 1 } 621 0 0 1),
        ((9, 8), .pdd (6770000) { m := 1240, r := 0, t := 1 } 621 0 0 1)
      ]
    },
    {
      lamPrev := 16853000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 17 / 1000, 49 / 2000, 9 / 250, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000, 157 / 2000, 7 / 80],
        ds := [809 / 10000000, 4029 / 10000000, 6719 / 10000000, 5463 / 5000000, 1821 / 1250000, 777 / 400000, 259 / 100000, 17267 / 5000000, 23023 / 5000000, 12279 / 2000000, 4093 / 500000],
        B' := 61827 / 100,
        cert := { m := 1236, r := 27 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (136000) { m := 1238, r := 0, t := 1 } 620 1 6 10),
        ((5, 10), .pdd (61800) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((5, 11), .pdd (35100) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (718000) { m := 1238, r := 3 / 5, t := 4 } 620 8 837 10000),
        ((6, 9), .pdd (259000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((6, 10), .pdd (118000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((6, 11), .pdd (67000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((7, 7), .pdd (6840000) { m := 1238, r := 3 / 5, t := 2 } 620 4 167 1000),
        ((7, 8), .pdd (1750000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((7, 9), .pdd (631000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((7, 10), .pdd (287000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((9, 6), .pdd (164000000) { m := 1238, r := 0, t := 1 } 620 1 6 10),
        ((9, 7), .pdd (24100000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((9, 8), .pdd (6150000) { m := 1238, r := 0, t := 1 } 620 0 0 1),
        ((11, 5), .pdd (17900000000) { m := 1238, r := 3 / 5, t := 2 } 620 4 167 1000),
        ((11, 6), .pdd (985000000) { m := 1238, r := 0, t := 1 } 620 0 0 1)
      ]
    },
    {
      lamPrev := 14877000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 7 / 400, 49 / 2000, 37 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 9 / 100],
        ds := [809 / 10000000, 4029 / 10000000, 7409 / 10000000, 5779 / 5000000, 15411 / 10000000, 20549 / 10000000, 27399 / 10000000, 36533 / 10000000, 48711 / 10000000, 64949 / 10000000, 86599 / 10000000],
        B' := 61361 / 100,
        cert := { m := 1227, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (119000) { m := 1236, r := 0, t := 1 } 619 1 73 100),
        ((5, 10), .pdd (54600) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (31200) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (637000) { m := 1236, r := 0, t := 1 } 619 1 7 10),
        ((6, 9), .pdd (233000) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (107000) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (61200) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((7, 7), .pdd (5710000) { m := 1236, r := 1 / 2, t := 2 } 619 8 9 100),
        ((7, 8), .pdd (1480000) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (542000) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (249000) { m := 1236, r := 0, t := 1 } 619 0 0 1),
        ((11, 5), .pdd (13520000000) { m := 1236, r := 27 / 50, t := 4 } 619 32 228 10000),
        ((11, 6), .pdd (770000000) { m := 1236, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 8601300000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 23 / 2000, 39 / 2000, 51 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 1 / 16, 157 / 2000, 157 / 2000, 1 / 10],
        ds := [809 / 10000000, 4479 / 10000000, 4439 / 5000000, 5919 / 5000000, 15909 / 10000000, 21213 / 10000000, 7071 / 2500000, 37713 / 10000000, 10057 / 2000000, 67047 / 10000000, 76747 / 5000000],
        B' := 15112 / 25,
        cert := { m := 1208, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 10), .pdd (19200) { m := 1227, r := 0, t := 1 } 614 1 39 100),
        ((4, 11), .pdd (11400) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (74200) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((5, 10), .pdd (35600) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((5, 11), .pdd (21000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((7, 7), .pdd (2800000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((7, 8), .pdd (781000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((7, 9), .pdd (302000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((7, 10), .pdd (145000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((8, 6), .pdd (50400000) { m := 1227, r := 1 / 5, t := 2 } 614 2 195 1000),
        ((8, 7), .pdd (8360000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((8, 8), .pdd (2330000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((8, 9), .pdd (901000) { m := 1227, r := 0, t := 1 } 614 0 0 1),
        ((11, 5), .pdd (4220000000) { m := 1227, r := 1 / 5, t := 2 } 614 8 487 10000),
        ((11, 6), .pdd (280000000) { m := 1227, r := 0, t := 1 } 614 0 0 1)
      ]
    },
    {
      lamPrev := 2939000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 187 / 2000, 51 / 500],
        ds := [2249 / 10000000, 5553 / 10000000, 1851 / 2500000, 2973 / 2000000, 19821 / 10000000, 26429 / 10000000, 35239 / 10000000, 23493 / 5000000, 62649 / 10000000, 20883 / 2500000, 111377 / 10000000],
        B' := 58509 / 100,
        cert := { m := 1170, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 10), .pdd (7570) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((4, 11), .pdd (4780) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((8, 6), .pdd (8130000) { m := 1208, r := 9 / 10, t := 4 } 605 4 13 100),
        ((8, 7), .pdd (1640000) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((8, 8), .pdd (528000) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((8, 9), .pdd (227000) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((10, 5), .pdd (433000000) { m := 1208, r := 9 / 10, t := 4 } 605 4 13 100),
        ((10, 6), .pdd (38700000) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((10, 7), .pdd (7820000) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((11, 5), .pdd (888000000) { m := 1208, r := 0, t := 1 } 605 0 0 1),
        ((11, 6), .pdd (79200000) { m := 1208, r := 0, t := 1 } 605 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m1_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r5 = true := by
  decide +kernel

def chain_17_G_m1_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 3 / 200, 39 / 2000, 27 / 1000, 73 / 2000, 43 / 1000, 49 / 1000, 123 / 2000, 5 / 72],
        ds := [4271 / 100000000, 197 / 800000, 26397 / 50000000, 8799 / 12500000, 24939 / 20000000, 166261 / 100000000, 110841 / 50000000, 295577 / 100000000, 415077 / 100000000, 553437 / 100000000],
        B' := 6311 / 10,
        cert := { m := 1262, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 10), .pdd (836000) { m := 1295, r := 0, t := 1 } 648 1 4 10),
        ((5, 11), .pdd (385000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 9), .pdd (4660000) { m := 1295, r := 0, t := 1 } 648 1 4 10),
        ((6, 10), .pdd (1750000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((6, 11), .pdd (807000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((7, 8), .pdd (40900000) { m := 1295, r := 0, t := 1 } 648 1 41 100),
        ((7, 9), .pdd (11400000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((7, 10), .pdd (4290000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((8, 8), .pdd (101000000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((8, 9), .pdd (28000000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((9, 7), .pdd (1020000000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((9, 8), .pdd (170000000) { m := 1295, r := 0, t := 1 } 648 0 0 1)
      ]
    },
    {
      lamPrev := 52814000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 3 / 200, 3 / 125, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [809 / 10000000, 3509 / 10000000, 4679 / 10000000, 10267 / 10000000, 1369 / 1000000, 9127 / 5000000, 24339 / 10000000, 8113 / 2500000, 4327 / 1000000, 9519 / 1000000],
        B' := 30617 / 50,
        cert := { m := 1224, r := 17 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 11), .pdd (40800) { m := 1262, r := 1 / 5, t := 2 } 632 16 56 1000),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 10), .pdd (200000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((5, 11), .pdd (103000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 9), .pdd (1060000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((6, 10), .pdd (464000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((6, 11), .pdd (240000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((7, 8), .pdd (6430000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((7, 9), .pdd (2170000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((7, 10), .pdd (947000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((8, 7), .pdd (53500000) { m := 1262, r := 0, t := 1 } 632 1 9 10),
        ((8, 8), .pdd (11500000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((8, 9), .pdd (3880000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((10, 6), .pdd (2060000000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((10, 7), .pdd (237000000) { m := 1262, r := 0, t := 1 } 632 0 0 1)
      ]
    },
    {
      lamPrev := 5810100000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 39 / 2000, 11 / 400, 39 / 1000, 49 / 1000, 123 / 2000, 31 / 500, 157 / 2000, 157 / 2000],
        ds := [1209 / 10000000, 5549 / 10000000, 8449 / 10000000, 5937 / 5000000, 1979 / 1250000, 2111 / 1000000, 28147 / 10000000, 3753 / 1000000, 1251 / 250000, 417 / 62500],
        B' := 59561 / 100,
        cert := { m := 1191, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 10), .pdd (16800) { m := 1224, r := 3 / 5, t := 2 } 613 1 6 10),
        ((4, 11), .pdd (9960) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (66600) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((5, 10), .pdd (34400) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((5, 11), .pdd (20500) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (341000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((6, 9), .pdd (143000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((6, 10), .pdd (74000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((6, 11), .pdd (44000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((7, 7), .pdd (2240000) { m := 1224, r := 0, t := 1 } 613 1 6 10),
        ((7, 8), .pdd (646000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((7, 9), .pdd (271000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((7, 10), .pdd (140000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((8, 6), .pdd (39700000) { m := 1224, r := 3 / 5, t := 2 } 613 2 33 100),
        ((8, 7), .pdd (6860000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((8, 8), .pdd (1970000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((8, 9), .pdd (827000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((9, 6), .pdd (60100000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((9, 7), .pdd (10400000) { m := 1224, r := 0, t := 1 } 613 0 0 1),
        ((9, 8), .pdd (2990000) { m := 1224, r := 0, t := 1 } 613 0 0 1)
      ]
    },
    {
      lamPrev := 811980000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 11 / 500, 63 / 2000, 47 / 1000, 23 / 400, 63 / 1000, 157 / 2000, 83 / 1000, 51 / 500],
        ds := [2249 / 10000000, 6749 / 10000000, 5179 / 5000000, 18487 / 10000000, 493 / 200000, 32867 / 10000000, 43823 / 10000000, 58431 / 10000000, 77909 / 10000000, 28117 / 2000000],
        B' := 55803 / 100,
        cert := { m := 1116, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 11), .pdd (1170) { m := 1191, r := 1 / 5, t := 2 } 596 16 243 10000),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 9), .pdd (6880) { m := 1191, r := 1 / 5, t := 2 } 596 2 19 100),
        ((4, 10), .pdd (4140) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((4, 11), .pdd (2770) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 8), .pdd (24200) { m := 1191, r := 1 / 5, t := 2 } 596 4 975 10000),
        ((5, 9), .pdd (12300) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((5, 10), .pdd (7420) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((5, 11), .pdd (4970) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 7), .pdd (138000) { m := 1191, r := 0, t := 1 } 596 1 3 10),
        ((6, 8), .pdd (51600) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((6, 9), .pdd (26300) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((6, 10), .pdd (15800) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((6, 11), .pdd (10600) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((7, 6), .pdd (1390000) { m := 1191, r := 0, t := 1 } 596 1 39 100),
        ((7, 7), .pdd (345000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((7, 8), .pdd (129000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((7, 9), .pdd (65500) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((7, 10), .pdd (39400) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((8, 6), .pdd (2330000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((8, 7), .pdd (578000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((8, 8), .pdd (215000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((8, 9), .pdd (110000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((9, 5), .pdd (47200000) { m := 1191, r := 1 / 5, t := 2 } 596 2 195 1000),
        ((9, 6), .pdd (5730000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((9, 7), .pdd (1420000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((9, 8), .pdd (530000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((10, 5), .pdd (67300000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((10, 6), .pdd (8160000) { m := 1191, r := 0, t := 1 } 596 0 0 1),
        ((10, 7), .pdd (2030000) { m := 1191, r := 0, t := 1 } 596 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m1_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r6 = true := by
  decide +kernel

def chain_17_G_m1_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000],
        ds := [809 / 10000000, 3509 / 10000000, 4679 / 10000000, 10267 / 10000000, 1369 / 1000000, 9127 / 5000000, 24339 / 10000000, 8113 / 2500000, 4327 / 1000000],
        B' := 5979 / 10,
        cert := { m := 1195, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 11), .pdd (40200) { m := 1260, r := 0, t := 1 } 631 1 5 10),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 10), .pdd (203000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((5, 11), .pdd (105000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 9), .pdd (1080000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((6, 10), .pdd (471000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((6, 11), .pdd (244000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((7, 8), .pdd (6470000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((7, 9), .pdd (2210000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((7, 10), .pdd (962000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((8, 7), .pdd (49300000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((8, 8), .pdd (11600000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((8, 9), .pdd (3950000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((9, 7), .pdd (157000000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((9, 8), .pdd (37000000) { m := 1260, r := 0, t := 1 } 631 0 0 1)
      ]
    },
    {
      lamPrev := 829600000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 43 / 2000, 31 / 1000, 91 / 2000, 11 / 200, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [2249 / 10000000, 6749 / 10000000, 9489 / 10000000, 4113 / 2500000, 21937 / 10000000, 117 / 40000, 39 / 10000, 13 / 2500, 34667 / 5000000],
        B' := 55359 / 100,
        cert := { m := 1107, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 11), .pdd (1470) { m := 1195, r := 4 / 5, t := 4 } 598 8 125 10000),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 10), .pdd (5310) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((4, 11), .pdd (3480) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 8), .pdd (33800) { m := 1195, r := 4 / 5, t := 2 } 598 1 1 10),
        ((5, 9), .pdd (16800) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((5, 10), .pdd (9860) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((5, 11), .pdd (6460) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 7), .pdd (192000) { m := 1195, r := 4 / 5, t := 2 } 598 1 1 10),
        ((6, 8), .pdd (74700) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((6, 9), .pdd (37200) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((6, 10), .pdd (21800) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((6, 11), .pdd (14300) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((7, 7), .pdd (463000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((7, 8), .pdd (180000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((7, 9), .pdd (89700) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((7, 10), .pdd (52500) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((8, 6), .pdd (2850000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((8, 7), .pdd (730000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((8, 8), .pdd (284000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((8, 9), .pdd (142000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((9, 6), .pdd (8360000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((9, 7), .pdd (2140000) { m := 1195, r := 0, t := 1 } 598 0 0 1),
        ((9, 8), .pdd (834000) { m := 1195, r := 0, t := 1 } 598 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m1_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r7 = true := by
  decide +kernel

def chain_17_G_m1_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 27 / 2000, 39 / 2000, 7 / 250, 39 / 1000, 49 / 1000, 61 / 1000, 123 / 2000],
        ds := [1209 / 10000000, 5999 / 10000000, 7999 / 10000000, 14111 / 10000000, 3763 / 2000000, 25087 / 10000000, 669 / 200000, 223 / 50000],
        B' := 5561 / 10,
        cert := { m := 1112, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 10), .pdd (22300) { m := 1229, r := 4 / 5, t := 2 } 615 0 0 1),
        ((4, 11), .pdd (12900) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 9), .pdd (94400) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (47100) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (27100) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 8), .pdd (501000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (203000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (101000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (58300) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (3270000) { m := 1229, r := 4 / 5, t := 4 } 615 1 6 100),
        ((7, 8), .pdd (968000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (392000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (195000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (10000000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (2960000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (1200000) { m := 1229, r := 0, t := 1 } 615 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m1_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r8 = true := by
  decide +kernel

def chain_17_G_m1_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [2889 / 10000000, 6109 / 10000000, 469 / 312500, 101 / 40000, 33667 / 10000000, 4489 / 1000000, 29927 / 5000000],
        B' := 50367 / 100,
        cert := { m := 1007, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 11), .pdd (954) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 9), .pdd (4780) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 10), .pdd (2920) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 11), .pdd (1980) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 8), .pdd (20600) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 9), .pdd (10800) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 10), .pdd (6630) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 11), .pdd (4500) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((6, 7), .pdd (106000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 8), .pdd (44300) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 9), .pdd (23300) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 10), .pdd (14300) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 11), .pdd (9660) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 6), .pdd (736000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 7), .pdd (215000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 8), .pdd (90100) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 9), .pdd (47400) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 10), .pdd (29000) { m := 1183, r := 0, t := 1 } 592 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m1_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r9 = true := by
  decide +kernel

def chain_17_G_m1_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := []
}

theorem chain_17_G_m1_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r10 = true := by
  decide +kernel

def chain_17_G_m1_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 7 / 400, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [3609 / 10000000, 8639 / 10000000, 937 / 500000, 24987 / 10000000, 8329 / 2500000],
        B' := 26321 / 50,
        cert := { m := 1052, r := 21 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 10), .pdd (4750) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 11), .pdd (2800) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 9), .pdd (22300) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 10), .pdd (11500) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 11), .pdd (6750) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 12), .dmax { m := 1180, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1180, r := 0, t := 1 }),
        ((5, 8), .pdd (120000) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 9), .pdd (50600) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 10), .pdd (26000) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 11), .pdd (15300) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 12), .dmax { m := 1180, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m1_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid1_seventeen_W_G (some B_mid0_seventeen_W_G) caps_17_w17_2 chain_17_G_m1_i0_r11 = true := by
  decide +kernel

private def Wlo_17_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_G_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_G_m1 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_G_m1_i0_r5
  | _, 1 => chain_17_G_m1_i0_r6
  | _, 2 => chain_17_G_m1_i0_r7
  | _, 3 => chain_17_G_m1_i0_r8
  | _, 4 => chain_17_G_m1_i0_r9
  | _, 5 => chain_17_G_m1_i0_r10
  | _, _ => chain_17_G_m1_i0_r11

private def ivList_17_G_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_G_m1
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid1_seventeen_W_G) (B_prior := (some B_mid0_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m0 hprev hgenum hprime_divs v hv hprim)
    ivList_17_G_m1 Wlo_17_G_m1 Whi_17_G_m1 capsOf_17_G_m1 (fun _ => Fin 7) chainOf_17_G_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_G_m1], by norm_num [Wlo_17_G_m1]; linarith, by norm_num [Whi_17_G_m1]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G_m1 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m1 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G_m1 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_G_m1 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_m1_i0_r5 from rfl]; dsimp only [chain_17_G_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_m1_i0_r6 from rfl]; dsimp only [chain_17_G_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_m1_i0_r7 from rfl]; dsimp only [chain_17_G_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_m1_i0_r8 from rfl]; dsimp only [chain_17_G_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_m1_i0_r9 from rfl]; dsimp only [chain_17_G_m1_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_m1_i0_r10 from rfl]; dsimp only [chain_17_G_m1_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m1 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_m1_i0_r11 from rfl]; dsimp only [chain_17_G_m1_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G_m1, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G_m1, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_m1_i0_r5_ok
      · exact chain_17_G_m1_i0_r6_ok
      · exact chain_17_G_m1_i0_r7_ok
      · exact chain_17_G_m1_i0_r8_ok
      · exact chain_17_G_m1_i0_r9_ok
      · exact chain_17_G_m1_i0_r10_ok
      · exact chain_17_G_m1_i0_r11_ok

def B_mid2_seventeen_W_G : ℚ := 577

def chain_17_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16364 / 25,
    cert := { m := 1309, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 1 / 80, 39 / 2000, 51 / 2000, 37 / 1000, 91 / 2000, 49 / 1000, 123 / 2000, 5 / 72, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 25000000, 21169 / 25000000, 56451 / 50000000, 6813 / 4000000, 227101 / 100000000, 151401 / 50000000, 415077 / 100000000, 553437 / 100000000, 559751 / 50000000],
        B' := 16041 / 25,
        cert := { m := 1283, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 12), .pdd (409) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 10), .pdd (1420) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1220) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 9), .pdd (3430) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (2620) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (2260) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (10830) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (7530) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (5740) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (30600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (21300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (85900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (51700) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 232560000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 3471 / 6250000, 74049 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 31777 / 50,
        cert := { m := 1271, r := 2 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 10), .pdd (1590) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1310) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 9), .pdd (5080) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (3680) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3050) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (15900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (10400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (7520) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (51300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (28500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (18600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (534000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (227000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 113500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 9 / 400, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 131 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 63013 / 100,
        cert := { m := 1260, r := 13 / 50, t := 4 }
      },
      closures := [
        ((4, 11), .pdd (686) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((9, 6), .pdd (451000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (182000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (97400) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 60054000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 3 / 200, 49 / 2000, 31 / 1000, 21 / 500, 49 / 1000, 123 / 2000, 29 / 400, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1989 / 6250000, 26947 / 50000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 6273 / 10,
        cert := { m := 1254, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 11), .pdd (724) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (6800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4710) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3760) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (449000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (173000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (89700) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 43073000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 3 / 200, 49 / 2000, 33 / 1000, 89 / 2000, 103 / 2000, 123 / 2000, 153 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 62689 / 100,
        cert := { m := 1253, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (3420) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2350) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1850) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (6720) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4610) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3640) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (51900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (26400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (16000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (447000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (169000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (85700) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 41055000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 3 / 200, 49 / 2000, 33 / 1000, 9 / 200, 13 / 250, 123 / 2000, 77 / 1000, 157 / 2000, 7 / 80],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 55109 / 50000000, 73479 / 50000000, 39189 / 20000000, 261261 / 100000000, 87087 / 25000000, 29029 / 6250000, 309643 / 50000000, 165143 / 20000000],
        B' := 31329 / 50,
        cert := { m := 1253, r := 4 / 25, t := 2 }
      },
      closures := [
        ((6, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (6670) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4570) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3610) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (51700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (26200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (15900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (10900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (448000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (169000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (85400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 5), .pdd (11500000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 6), .pdd (2530000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 39547000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 67 / 2000, 91 / 2000, 21 / 400, 123 / 2000, 31 / 400, 157 / 2000, 11 / 125],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 111519 / 100000000, 148693 / 100000000, 99129 / 50000000, 52869 / 20000000, 352461 / 100000000, 117487 / 25000000, 313299 / 50000000, 167093 / 20000000],
        B' := 31289 / 50,
        cert := { m := 1251, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (3430) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2340) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1850) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (10900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (6600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4510) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3560) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (51300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (26000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (15700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (10800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (447000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (168000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (84900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 5), .pdd (11500000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 6), .pdd (2520000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 36003000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 17 / 500, 23 / 500, 107 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 89 / 1000],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 22829 / 20000000, 76097 / 50000000, 101463 / 50000000, 33821 / 12500000, 180379 / 50000000, 481011 / 100000000, 641349 / 100000000, 213783 / 25000000],
        B' := 3121 / 5,
        cert := { m := 1248, r := 2 / 5, t := 4 }
      },
      closures := [
        ((5, 9), .pdd (3450) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2350) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1850) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (6650) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4530) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3570) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (51000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (25700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (15500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (10600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (450000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (168000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (84400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 5), .pdd (11700000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 6), .pdd (2530000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 29887000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 71 / 2000, 19 / 400, 11 / 200, 123 / 2000, 157 / 2000, 157 / 2000, 183 / 2000],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 60419 / 50000000, 80559 / 50000000, 26853 / 12500000, 286433 / 100000000, 381911 / 100000000, 101843 / 20000000, 339477 / 50000000, 905273 / 100000000],
        B' := 15508 / 25,
        cert := { m := 1240, r := 16 / 25, t := 4 }
      },
      closures := [
        ((5, 9), .pdd (3400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (6610) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4480) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3510) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (51600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (25700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (15400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (10400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 5), .pdd (11700000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 6), .pdd (2490000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 18946000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 119 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 197 / 2000],
        ds := [4899 / 100000000, 36467 / 100000000, 48623 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 707929 / 50000000],
        B' := 30747 / 50,
        cert := { m := 1229, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (3430) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2290) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1770) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (12200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (7200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (4810) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (3720) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (51600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (25100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (14800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (9860) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 5), .pdd (11600000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 6), .pdd (2350000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 10061000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 67 / 1000, 157 / 2000, 163 / 2000, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 6049 / 10000000, 13081 / 10000000, 8721 / 5000000, 2907 / 1250000, 31009 / 10000000, 20673 / 5000000, 6891 / 1250000, 14701 / 2000000, 75227 / 5000000],
        B' := 60327 / 100,
        cert := { m := 1206, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 12), .pdd (379) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 10), .pdd (1380) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1050) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (4130) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (2050) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((7, 7), .pdd (62300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (29300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (16800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 6), .pdd (450000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (153000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (72100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (41300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 5), .pdd (11600000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (2220000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (757000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 5), .pdd (14700000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((11, 6), .pdd (2810000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 2549800000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 31 / 1000, 41 / 1000, 21 / 400, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 2973 / 2000000, 19821 / 10000000, 26429 / 10000000, 35239 / 10000000, 23493 / 5000000, 62649 / 10000000, 20883 / 2500000, 111377 / 10000000],
        B' := 14841 / 25,
        cert := { m := 1187, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (447) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 10), .pdd (1670) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1220) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 9), .pdd (5960) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (3720) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (2720) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 7), .pdd (51100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 8), .pdd (22300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (12100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (7550) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (5530) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 6), .pdd (570000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (176000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (77000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (41700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 5), .pdd (12000000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (2000000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (618000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 821000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 3 / 200, 9 / 400, 17 / 500, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 93 / 1000, 51 / 500, 51 / 500],
        ds := [1959 / 10000000, 7039 / 10000000, 1377 / 1250000, 459 / 312500, 153 / 78125, 204 / 78125, 34817 / 10000000, 46423 / 10000000, 30949 / 5000000, 82531 / 10000000, 55021 / 5000000],
        B' := 14542 / 25,
        cert := { m := 1163, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 11), .pdd (670) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (3420) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 10), .pdd (2060) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1460) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (13100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 9), .pdd (6760) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (4070) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (2890) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 7), .pdd (68300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 8), .pdd (28100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (14500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (8740) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (6210) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 6), .pdd (487000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (139000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (57100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (29500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (17800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 5), .pdd (11500000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (1720000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (491000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (202000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 201130000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 63 / 500],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 20133 / 10000000, 6711 / 2500000, 35793 / 10000000, 1909 / 400000, 31817 / 5000000, 42423 / 5000000, 14141 / 1250000, 109429 / 5000000],
        B' := 55363 / 100,
        cert := { m := 1107, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 11), .pdd (400) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (1750) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((4, 10), .pdd (1120) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((4, 11), .pdd (832) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((8, 5), .pdd (2070000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((8, 6), .pdd (387000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((8, 7), .pdd (128000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((8, 8), .pdd (58700) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((8, 9), .pdd (32800) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((9, 5), .pdd (3690000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((9, 6), .pdd (692000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((9, 7), .pdd (229000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((9, 8), .pdd (105000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((11, 4), .pdd (164000000) { m := 1163, r := 3 / 10, t := 2 } 582 2 16 100),
        ((11, 5), .pdd (9680000) { m := 1163, r := 0, t := 1 } 582 0 0 1),
        ((11, 6), .pdd (1810000) { m := 1163, r := 0, t := 1 } 582 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r5 = true := by
  decide +kernel

def chain_17_G_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 39 / 2000, 61 / 2000, 39 / 1000, 49 / 1000, 107 / 2000, 123 / 2000, 29 / 400],
        ds := [4271 / 100000000, 9113 / 50000000, 3471 / 6250000, 74049 / 100000000, 140747 / 100000000, 187663 / 100000000, 125109 / 50000000, 2669 / 800000, 222417 / 50000000, 74139 / 12500000],
        B' := 1255 / 2,
        cert := { m := 1255, r := 0, t := 1 }
      },
      closures := [
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 10), .pdd (1410) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1180) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 9), .pdd (4010) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (3170) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (2660) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (11400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (8190) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (6490) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (51700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (30100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (21700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (112000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (65200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (452000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (205000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 34590000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 13 / 400, 43 / 1000, 99 / 2000, 123 / 2000, 147 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000],
        B' := 30551 / 50,
        cert := { m := 1222, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 11), .pdd (831) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (3470) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2540) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (2000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (10900) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (7130) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (5220) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (4110) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (52100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (26800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (17400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (12800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (95600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (49100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (32000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (454000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (174000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (89500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (1100000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (424000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 4974100000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 61 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000, 171 / 2000],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 14231 / 10000000, 759 / 400000, 25301 / 10000000, 6747 / 2000000, 44981 / 10000000, 2399 / 400000, 79967 / 10000000],
        B' := 58923 / 100,
        cert := { m := 1178, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 12), .pdd (375) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 10), .pdd (1380) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1030) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (4790) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (3290) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (2450) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (17100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (10300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (7070) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (5280) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (69700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (32300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (19500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (13400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 6), .pdd (454000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (152000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (70300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (42300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (966000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (323000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (150000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 5), .pdd (11500000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (2140000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (716000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 383370000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 20133 / 10000000, 6711 / 2500000, 35793 / 10000000, 1909 / 400000, 31817 / 5000000, 42423 / 5000000, 14141 / 1250000],
        B' := 55237 / 100,
        cert := { m := 1104, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 11), .pdd (690) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (3210) { m := 1178, r := 0, t := 1 } 590 1 7 10),
        ((4, 10), .pdd (2050) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1440) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (13300) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((5, 9), .pdd (7280) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (4640) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (3260) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 7), .pdd (69300) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((6, 8), .pdd (28500) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (15600) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (9970) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (7000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((7, 6), .pdd (494000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (141000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (58000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (31800) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (20300) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((8, 6), .pdd (1020000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (290000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (119000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (65300) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((9, 5), .pdd (11200000) { m := 1178, r := 0, t := 1 } 590 1 7 10),
        ((9, 6), .pdd (1670000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (477000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (196000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((10, 5), .pdd (23900000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((10, 6), .pdd (3560000) { m := 1178, r := 0, t := 1 } 590 0 0 1),
        ((10, 7), .pdd (1020000) { m := 1178, r := 0, t := 1 } 590 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r6 = true := by
  decide +kernel

def chain_17_G_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 3 / 200, 49 / 2000, 4 / 125, 83 / 2000, 49 / 1000, 123 / 2000, 27 / 400],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 125023 / 100000000, 83349 / 50000000, 27783 / 12500000, 9261 / 3125000, 3087 / 781250, 526849 / 100000000],
        B' := 59251 / 100,
        cert := { m := 1185, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 11), .pdd (800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (3400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (2500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (1980) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (11000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (7330) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (5390) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (4260) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (25700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (17100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (12600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (81200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (46000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (30600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (454000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (194000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (110000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    },
    {
      lamPrev := 439950000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 73 / 2000, 189 / 4000, 23 / 400, 67 / 1000, 157 / 2000, 177 / 2000],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 10437 / 5000000, 27833 / 10000000, 37111 / 10000000, 24741 / 5000000, 8247 / 1250000, 87969 / 10000000],
        B' := 10751 / 20,
        cert := { m := 1075, r := 1 / 10, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 11), .pdd (709) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (3450) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 10), .pdd (2190) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1530) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (13600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 9), .pdd (7520) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (4780) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (3340) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 7), .pdd (65500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 8), .pdd (29300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (16200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (10300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (7180) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 6), .pdd (453000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (141000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (62800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (34700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (22000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 6), .pdd (882000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (274000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (122000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (67600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 5), .pdd (11600000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 6), .pdd (1770000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 7), .pdd (550000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((9, 8), .pdd (246000) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r7 = true := by
  decide +kernel

def chain_17_G_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 3 / 100, 39 / 1000, 49 / 1000, 123 / 2000, 129 / 2000],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 15679 / 10000000, 10453 / 5000000, 223 / 80000, 37167 / 10000000, 12389 / 2500000],
        B' := 55621 / 100,
        cert := { m := 1112, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 12), .pdd (371) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 10), .pdd (1400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1050) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 9), .pdd (4720) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (3250) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (2430) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 8), .pdd (16600) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (10100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (6980) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (5220) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (61800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (31400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (19200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (13200) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 6), .pdd (449000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 7), .pdd (169000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 8), .pdd (86000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((8, 9), .pdd (52500) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r8 = true := by
  decide +kernel

def chain_17_G_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 101 / 40000, 33667 / 10000000, 4489 / 1000000, 29927 / 5000000],
        B' := 12624 / 25,
        cert := { m := 1009, r := 23 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 11), .pdd (820) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (3970) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 10), .pdd (2470) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (1710) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (16700) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 9), .pdd (9000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (5610) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (3870) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 7), .pdd (82500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 8), .pdd (35800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 9), .pdd (19300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 10), .pdd (12100) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((6, 11), .pdd (8310) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 6), .pdd (549000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 7), .pdd (168000) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 8), .pdd (72800) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 9), .pdd (39300) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((7, 10), .pdd (24500) { m := 1180, r := 0, t := 1 } 590 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r9 = true := by
  decide +kernel

def chain_17_G_m2_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 50307 / 100,
        cert := { m := 1006, r := 7 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 12), .pdd (327) { m := 1176, r := 0, t := 1 } 589 1 5 10),
        ((2, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 10), .pdd (1840) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 11), .pdd (1190) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (7650) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 10), .pdd (4430) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 11), .pdd (2880) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (35100) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 9), .pdd (17300) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 10), .pdd (10100) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 11), .pdd (6520) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((6, 7), .pdd (194000) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 8), .pdd (75400) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 9), .pdd (37300) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 10), .pdd (21600) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 11), .pdd (14000) { m := 1176, r := 0, t := 1 } 589 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r10 = true := by
  decide +kernel

def chain_17_G_m2_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [3239 / 10000000, 5759 / 10000000, 1953 / 1000000, 651 / 250000, 34721 / 10000000],
        B' := 52973 / 100,
        cert := { m := 1059, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 10), .pdd (1650) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 11), .pdd (1090) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((3, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 9), .pdd (6780) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 10), .pdd (3990) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 11), .pdd (2630) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((4, 12), .dmax { m := 1154, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1154, r := 0, t := 1 }),
        ((5, 8), .pdd (30500) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 9), .pdd (15400) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 10), .pdd (9060) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 11), .pdd (5950) { m := 1180, r := 0, t := 1 } 590 0 0 1),
        ((5, 12), .dmax { m := 1154, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m2_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid2_seventeen_W_G (some B_mid1_seventeen_W_G) caps_17_w17_2 chain_17_G_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_17_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_G_m2 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_G_m2_i0_r5
  | _, 1 => chain_17_G_m2_i0_r6
  | _, 2 => chain_17_G_m2_i0_r7
  | _, 3 => chain_17_G_m2_i0_r8
  | _, 4 => chain_17_G_m2_i0_r9
  | _, 5 => chain_17_G_m2_i0_r10
  | _, _ => chain_17_G_m2_i0_r11

private def ivList_17_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_G_m2
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid2_seventeen_W_G) (B_prior := (some B_mid1_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_17_G_m2 Wlo_17_G_m2 Whi_17_G_m2 capsOf_17_G_m2 (fun _ => Fin 7) chainOf_17_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_G_m2], by norm_num [Wlo_17_G_m2]; linarith, by norm_num [Whi_17_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G_m2 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m2 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G_m2 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_G_m2 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_m2_i0_r5 from rfl]; dsimp only [chain_17_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_m2_i0_r6 from rfl]; dsimp only [chain_17_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_m2_i0_r7 from rfl]; dsimp only [chain_17_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_m2_i0_r8 from rfl]; dsimp only [chain_17_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_m2_i0_r9 from rfl]; dsimp only [chain_17_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_m2_i0_r10 from rfl]; dsimp only [chain_17_G_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_m2_i0_r11 from rfl]; dsimp only [chain_17_G_m2_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G_m2, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G_m2, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_m2_i0_r5_ok
      · exact chain_17_G_m2_i0_r6_ok
      · exact chain_17_G_m2_i0_r7_ok
      · exact chain_17_G_m2_i0_r8_ok
      · exact chain_17_G_m2_i0_r9_ok
      · exact chain_17_G_m2_i0_r10_ok
      · exact chain_17_G_m2_i0_r11_ok

def B_mid3_seventeen_W_G : ℚ := 570

def chain_17_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16364 / 25,
    cert := { m := 1309, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 1000, 1 / 90, 39 / 2000, 53 / 2000, 19 / 500, 47 / 1000, 101 / 2000, 123 / 2000, 139 / 2000, 11 / 126],
        ds := [4271 / 100000000, 7663 / 50000000, 29779 / 100000000, 12083 / 12500000, 64443 / 50000000, 171849 / 100000000, 229133 / 100000000, 305511 / 100000000, 101837 / 25000000, 543131 / 100000000, 223283 / 20000000],
        B' := 16087 / 25,
        cert := { m := 1286, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 12), .pdd (130) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 10), .pdd (329) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (325) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 9), .pdd (681) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (614) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (606) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (1694) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (1460) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (1320) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (5960) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (4760) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (4100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (11000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (8760) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (33300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (23300) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 288950000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 27 / 2000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 25197 / 50000000, 9899 / 12500000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63579 / 100,
        cert := { m := 1271, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 10), .pdd (369) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (351) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 9), .pdd (991) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (856) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (816) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (2480) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (2030) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (1750) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (5970) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (4450) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (3630) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (41400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (26400) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 116950000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 47 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 137 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 63013 / 100,
        cert := { m := 1260, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 11), .pdd (182) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .pdd (173) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((9, 6), .pdd (33300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (19900) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (14200) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 60054000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 4 / 125, 11 / 250, 51 / 1000, 123 / 2000, 19 / 250, 157 / 2000, 7 / 80],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 55109 / 50000000, 73479 / 50000000, 39189 / 20000000, 261261 / 100000000, 87087 / 25000000, 29029 / 6250000, 309643 / 50000000, 165143 / 20000000],
        B' := 62981 / 100,
        cert := { m := 1259, r := 31 / 50, t := 4 }
      },
      closures := [
        ((4, 11), .pdd (206) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (679) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (557) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (508) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (1692) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (1290) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1060) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (969) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (5890) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (4040) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3090) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2530) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (33400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (19100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (13100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (447000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (181000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 57848000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 13 / 400, 11 / 250, 103 / 2000, 123 / 2000, 153 / 2000, 157 / 2000, 11 / 125],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 111519 / 100000000, 148693 / 100000000, 99129 / 50000000, 52869 / 20000000, 352461 / 100000000, 117487 / 25000000, 313299 / 50000000, 167093 / 20000000],
        B' := 62901 / 100,
        cert := { m := 1258, r := 1 / 50, t := 2 }
      },
      closures := [
        ((5, 9), .pdd (669) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (548) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((7, 7), .pdd (5840) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (4000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3050) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (33400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (19000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (13000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (447000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (180000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 52664000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 33 / 1000, 9 / 200, 13 / 250, 123 / 2000, 31 / 400, 157 / 2000, 89 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 22829 / 20000000, 76097 / 50000000, 101463 / 50000000, 33821 / 12500000, 180379 / 50000000, 481011 / 100000000, 641349 / 100000000, 213783 / 25000000],
        B' := 62743 / 100,
        cert := { m := 1254, r := 43 / 50, t := 4 }
      },
      closures := [
        ((5, 9), .pdd (672) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (548) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (499) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (1695) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (1290) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1050) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (957) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (5940) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (4040) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3070) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2510) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (33600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (19000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (12900) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (453000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (181000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 43718000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 125, 3 / 200, 49 / 2000, 17 / 500, 93 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 183 / 2000],
        ds := [4271 / 100000000, 10663 / 50000000, 64393 / 100000000, 60419 / 50000000, 80559 / 50000000, 26853 / 12500000, 286433 / 100000000, 381911 / 100000000, 101843 / 20000000, 339477 / 50000000, 905273 / 100000000],
        B' := 31131 / 50,
        cert := { m := 1245, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (678) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (550) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (498) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (1700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (1280) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1040) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (940) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (5860) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (3950) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (2980) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2420) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (35300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (19700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (13300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (454000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (178000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 24826000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 3 / 200, 49 / 2000, 19 / 500, 49 / 1000, 119 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 1 / 10],
        ds := [4271 / 100000000, 1989 / 6250000, 26947 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 767473 / 50000000],
        B' := 6157 / 10,
        cert := { m := 1231, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (673) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (536) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (478) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (1870) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (1380) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (981) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (5880) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (3850) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (2830) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2260) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (452000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (168000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 11005000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 17 / 1000, 27 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 139 / 2000, 157 / 2000, 171 / 2000, 51 / 500],
        ds := [4271 / 100000000, 44123 / 100000000, 67193 / 100000000, 72099 / 50000000, 24033 / 12500000, 256353 / 100000000, 85451 / 25000000, 455739 / 100000000, 151913 / 25000000, 810203 / 100000000, 9667 / 781250],
        B' := 6029 / 10,
        cert := { m := 1205, r := 4 / 5, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 12), .pdd (114) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 10), .pdd (326) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (284) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (841) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (652) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (569) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((7, 7), .pdd (7660) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (4800) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3420) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2650) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (33600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (17000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (10700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (7590) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 5), .pdd (454000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (155000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (78600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (680000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (233000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 2441500000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 31 / 1000, 87 / 2000, 111 / 2000, 123 / 2000, 157 / 2000, 81 / 1000, 51 / 500, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 2973 / 2000000, 19821 / 10000000, 26429 / 10000000, 35239 / 10000000, 23493 / 5000000, 62649 / 10000000, 20883 / 2500000, 111377 / 10000000],
        B' := 14841 / 25,
        cert := { m := 1187, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 12), .pdd (143) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 10), .pdd (420) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (352) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (1710) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (1140) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (843) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (706) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 7), .pdd (5910) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 8), .pdd (3420) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (2290) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1690) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (1410) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (50400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (22900) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (13300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (8880) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 5), .pdd (454000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (134000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (60900) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (35200) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 5), .pdd (599000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (177000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (80400) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 821000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 23 / 2000, 23 / 1000, 71 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [809 / 10000000, 4479 / 10000000, 2223 / 2000000, 14821 / 10000000, 9881 / 5000000, 527 / 200000, 17567 / 5000000, 23423 / 5000000, 31231 / 5000000, 83283 / 10000000, 22209 / 2000000],
        B' := 11847 / 20,
        cert := { m := 1184, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 11), .pdd (186) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .pdd (158) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (675) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (480) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (391) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (2210) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (1420) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (1010) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (820) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 7), .pdd (8720) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 8), .pdd (4760) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (3050) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (2170) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (1760) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 6), .pdd (42100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (17700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (9670) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (6190) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (4410) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 5), .pdd (539000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (143000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (60100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (32800) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 705520000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 250, 3 / 125, 37 / 1000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 41 / 400],
        ds := [809 / 10000000, 4949 / 10000000, 5607 / 5000000, 1869 / 1250000, 19937 / 10000000, 26583 / 10000000, 8861 / 2500000, 47259 / 10000000, 15753 / 2500000, 84017 / 10000000, 112023 / 10000000],
        B' := 59083 / 100,
        cert := { m := 1181, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 11), .pdd (185) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .pdd (157) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (670) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (474) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (384) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((11, 4), .pdd (34400000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (3420000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (892000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 589920000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 1 / 80, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 53 / 500],
        ds := [999 / 10000000, 5249 / 10000000, 11991 / 10000000, 3997 / 2500000, 10659 / 5000000, 3553 / 1250000, 37899 / 10000000, 12633 / 2500000, 4211 / 625000, 17967 / 2000000, 5989 / 500000],
        B' := 58341 / 100,
        cert := { m := 1166, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 11), .pdd (190) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .pdd (160) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (698) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (491) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (396) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((11, 4), .pdd (34500000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (3340000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (856000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 246530000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 251 / 2000],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 20133 / 10000000, 6711 / 2500000, 35793 / 10000000, 1909 / 400000, 31817 / 5000000, 42423 / 5000000, 14141 / 1250000, 53457 / 2500000],
        B' := 55383 / 100,
        cert := { m := 1107, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((8, 5), .pdd (618000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (145000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (56100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (28700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (17500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 4), .pdd (34400000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 5), .pdd (2930000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((11, 6), .pdd (689000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r5 = true := by
  decide +kernel

def chain_17_G_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 13 / 1000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 111 / 2000, 123 / 2000, 19 / 250],
        ds := [4271 / 100000000, 9113 / 50000000, 9019 / 20000000, 84491 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 39871 / 5000000],
        B' := 15638 / 25,
        cert := { m := 1251, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 12), .pdd (167) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 10), .pdd (339) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (325) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 9), .pdd (841) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (787) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (756) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (1930) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (1720) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (1610) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (5960) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (4600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (4100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (14300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (11000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (33100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (22200) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 27407000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 9 / 1000, 3 / 200, 49 / 2000, 71 / 2000, 93 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9 / 32000, 28797 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000],
        B' := 61191 / 100,
        cert := { m := 1223, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 11), .pdd (251) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (673) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (579) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (518) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (1710) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (1370) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1180) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (1050) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (5930) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (3990) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3190) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (2750) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (13500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (9070) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (7260) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (35800) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (20000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (13400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (107000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (59700) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 5525500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 179 / 2000],
        ds := [639 / 10000000, 4199 / 10000000, 81 / 78125, 15669 / 10000000, 5223 / 2500000, 27857 / 10000000, 37143 / 10000000, 12381 / 2500000, 66033 / 10000000, 22011 / 2500000],
        B' := 14629 / 25,
        cert := { m := 1170, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 12), .pdd (116) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 10), .pdd (325) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (279) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (970) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (791) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (678) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (2780) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (2080) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (1460) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (8510) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (5270) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3940) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (3220) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (33100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (16500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (10200) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (7630) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 5), .pdd (449000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (150000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (74500) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 237440000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 20133 / 10000000, 6711 / 2500000, 35793 / 10000000, 1909 / 400000, 31817 / 5000000, 42423 / 5000000, 14141 / 1250000],
        B' := 55237 / 100,
        cert := { m := 1104, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 11), .pdd (241) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (865) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (636) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (2980) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (1960) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (1440) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (1130) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 7), .pdd (12300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 8), .pdd (6410) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (4220) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (3100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (2440) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 6), .pdd (62600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (24900) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (13000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (8570) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (6300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 5), .pdd (486000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (119000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (47300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (24700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (16300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 5), .pdd (868000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (212000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (84400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (44200) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 5), .pdd (1850000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 6), .pdd (451000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((10, 7), .pdd (180000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r6 = true := by
  decide +kernel

def chain_17_G_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 125, 3 / 200, 49 / 2000, 33 / 1000, 87 / 2000, 49 / 1000, 123 / 2000, 71 / 1000],
        ds := [4271 / 100000000, 10663 / 50000000, 64393 / 100000000, 5371 / 4000000, 89517 / 50000000, 238713 / 100000000, 63657 / 20000000, 226263 / 50000000, 75421 / 12500000],
        B' := 59007 / 100,
        cert := { m := 1180, r := 7 / 50, t := 2 }
      },
      closures := [
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 11), .pdd (227) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (676) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (588) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (532) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (1693) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (1390) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1210) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (1100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (4350) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (3580) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (3120) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (10400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (7790) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (6410) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (33500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (21100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (15800) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    },
    {
      lamPrev := 330340000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000],
        ds := [1959 / 10000000, 7039 / 10000000, 469 / 312500, 23071 / 10000000, 15381 / 5000000, 5127 / 1250000, 1709 / 312500, 36459 / 5000000, 108821 / 10000000],
        B' := 53231 / 100,
        cert := { m := 1064, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 11), .pdd (218) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (765) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (569) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (453) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (2570) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (1740) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (1290) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (1030) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 7), .pdd (9450) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 8), .pdd (5520) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (3730) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (2780) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (2210) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 6), .pdd (42700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (19200) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (11200) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (7580) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (5640) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (87800) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (39500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (23000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (15600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 5), .pdd (549000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 6), .pdd (145000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 7), .pdd (65100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((9, 8), .pdd (38000) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r7 = true := by
  decide +kernel

def chain_17_G_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 17 / 250],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 8801 / 5000000, 2347 / 1000000, 15647 / 5000000, 20863 / 5000000, 11127 / 2000000],
        B' := 55129 / 100,
        cert := { m := 1102, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 12), .pdd (118) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 10), .pdd (331) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (284) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 9), .pdd (990) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (806) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (689) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 8), .pdd (2810) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (2130) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (1730) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (1480) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (7890) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (5320) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (4030) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (3280) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 6), .pdd (33500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 7), .pdd (18600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 8), .pdd (12600) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((8, 9), .pdd (9500) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r8 = true := by
  decide +kernel

def chain_17_G_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 101 / 40000, 33667 / 10000000, 4489 / 1000000, 29927 / 5000000],
        B' := 12624 / 25,
        cert := { m := 1009, r := 23 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 11), .pdd (233) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (832) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (614) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (485) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (2820) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (1890) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (1390) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (1100) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 7), .pdd (10500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 8), .pdd (6070) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (4060) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (2990) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (2360) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 6), .pdd (47500) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 7), .pdd (21400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 8), .pdd (12300) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 9), .pdd (8250) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((7, 10), .pdd (6080) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r9 = true := by
  decide +kernel

def chain_17_G_m3_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 50307 / 100,
        cert := { m := 1006, r := 7 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 12), .pdd (124) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 10), .pdd (556) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 11), .pdd (408) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (1990) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (1340) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (986) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (7530) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (4510) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (3050) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (2230) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((6, 7), .pdd (32400) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 8), .pdd (16200) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 9), .pdd (9700) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 10), .pdd (6550) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((6, 11), .pdd (4800) { m := 1154, r := 0, t := 1 } 577 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r10 = true := by
  decide +kernel

def chain_17_G_m3_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [2249 / 10000000, 6749 / 10000000, 1953 / 1000000, 651 / 250000, 34721 / 10000000],
        B' := 13287 / 25,
        cert := { m := 1062, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 10), .pdd (414) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 11), .pdd (312) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((3, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 9), .pdd (1430) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 10), .pdd (1000) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 11), .pdd (754) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((4, 12), .dmax { m := 1140, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1140, r := 0, t := 1 }),
        ((5, 8), .pdd (5190) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 9), .pdd (3240) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 10), .pdd (2270) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 11), .pdd (1710) { m := 1154, r := 0, t := 1 } 577 0 0 1),
        ((5, 12), .dmax { m := 1140, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m3_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid3_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_17_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_G_m3 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_G_m3_i0_r5
  | _, 1 => chain_17_G_m3_i0_r6
  | _, 2 => chain_17_G_m3_i0_r7
  | _, 3 => chain_17_G_m3_i0_r8
  | _, 4 => chain_17_G_m3_i0_r9
  | _, 5 => chain_17_G_m3_i0_r10
  | _, _ => chain_17_G_m3_i0_r11

private def ivList_17_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_G_m3
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid3_seventeen_W_G) (B_prior := (some B_mid2_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_17_G_m3 Wlo_17_G_m3 Whi_17_G_m3 capsOf_17_G_m3 (fun _ => Fin 7) chainOf_17_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_G_m3], by norm_num [Wlo_17_G_m3]; linarith, by norm_num [Whi_17_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G_m3 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m3 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G_m3 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_G_m3 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_m3_i0_r5 from rfl]; dsimp only [chain_17_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_m3_i0_r6 from rfl]; dsimp only [chain_17_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_m3_i0_r7 from rfl]; dsimp only [chain_17_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_m3_i0_r8 from rfl]; dsimp only [chain_17_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_m3_i0_r9 from rfl]; dsimp only [chain_17_G_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_m3_i0_r10 from rfl]; dsimp only [chain_17_G_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_m3_i0_r11 from rfl]; dsimp only [chain_17_G_m3_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G_m3, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G_m3, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_m3_i0_r5_ok
      · exact chain_17_G_m3_i0_r6_ok
      · exact chain_17_G_m3_i0_r7_ok
      · exact chain_17_G_m3_i0_r8_ok
      · exact chain_17_G_m3_i0_r9_ok
      · exact chain_17_G_m3_i0_r10_ok
      · exact chain_17_G_m3_i0_r11_ok

def B_mid4_seventeen_W_G : ℚ := 556

def chain_17_G_m4_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16364 / 25,
    cert := { m := 1309, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 27 / 1000, 77 / 2000, 19 / 400, 103 / 2000, 123 / 2000, 71 / 1000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 100993 / 100000000, 67329 / 50000000, 22443 / 12500000, 7481 / 3125000, 31919 / 10000000, 425587 / 100000000, 11349 / 2000000, 1032123 / 100000000],
        B' := 64163 / 100,
        cert := { m := 1283, r := 13 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (70) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 10), .pdd (150) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (160) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 9), .pdd (286) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (282) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (299) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (635) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (613) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (605) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (1860) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (1730) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (1670) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (3620) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (3370) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (8260) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (7130) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 232340000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 1000, 3 / 250, 41 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 63 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 7663 / 50000000, 9499 / 25000000, 110409 / 100000000, 147213 / 100000000, 49071 / 25000000, 261713 / 100000000, 348951 / 100000000, 465269 / 100000000, 626091 / 100000000, 834789 / 100000000],
        B' := 63589 / 100,
        cert := { m := 1271, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .pdd (214 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 11), .pdd (929 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (476 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 10), .pdd (186) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (189) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 9), .pdd (460) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (431) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (439) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1040) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (939) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (882) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (2160) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (1850) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (1680) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (8260) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (6400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (5490) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (12400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (9580) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 118330000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 27 / 2000, 47 / 2000, 31 / 1000, 79 / 2000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 25197 / 50000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 31611 / 50,
        cert := { m := 1264, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .pdd (441 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 11), .pdd (921 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (929 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (634) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (559) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (513) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (513) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (8280) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (6120) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (5060) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 76806000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 31 / 1000, 43 / 1000, 1 / 20, 123 / 2000, 3 / 40, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 63013 / 100,
        cert := { m := 1260, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (218 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 11), .pdd (977 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (488 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (623) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (540) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (489) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (483) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (1840) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1490) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1290) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1170) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (8260) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (5920) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (4790) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 60054000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 13 / 400, 89 / 2000, 13 / 250, 123 / 2000, 39 / 500, 157 / 2000, 9 / 100],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 116799 / 100000000, 155733 / 100000000, 41529 / 20000000, 276861 / 100000000, 369149 / 100000000, 492199 / 100000000, 328133 / 50000000, 437511 / 50000000],
        B' := 31293 / 50,
        cert := { m := 1251, r := 18 / 25, t := 8 }
      },
      closures := [
        ((5, 9), .pdd (285) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (256) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (251) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (635) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (545) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (489) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (480) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (1850) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1480) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1270) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1140) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (8240) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (5810) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (4640) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 5), .pdd (78800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 6), .pdd (43500) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 36374000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 9 / 250, 49 / 1000, 57 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 6197 / 10,
        cert := { m := 1239, r := 2 / 5, t := 4 }
      },
      closures := [
        ((5, 9), .pdd (281) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (248) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (240) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (625) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (525) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (464) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (449) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (1830) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1420) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1200) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1060) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (10400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (7040) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (5470) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 5), .pdd (78000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 6), .pdd (40900) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 17609000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 31 / 2000, 49 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 33 / 500, 157 / 2000, 41 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 9199 / 12500000, 133159 / 100000000, 88773 / 50000000, 29591 / 12500000, 157819 / 50000000, 420851 / 100000000, 112227 / 20000000, 37409 / 5000000, 367963 / 25000000],
        B' := 61291 / 100,
        cert := { m := 1225, r := 41 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (603 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 9), .pdd (311) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (268) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (254) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((7, 7), .pdd (2070) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1550) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1260) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1090) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (8230) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (5310) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (3970) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (3240) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 5), .pdd (78000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (38100) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (24600) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 5), .pdd (101000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 6), .pdd (49300) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 7922700000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 125, 37 / 2000, 59 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 19 / 250, 157 / 2000, 47 / 500, 51 / 500],
        ds := [4271 / 100000000, 10663 / 50000000, 13911 / 12500000, 74617 / 50000000, 198979 / 100000000, 132653 / 50000000, 176871 / 50000000, 58957 / 12500000, 5031 / 800000, 1677 / 200000, 559 / 50000],
        B' := 30181 / 50,
        cert := { m := 1207, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 12), .pdd (61) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (150) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (139) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (132) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((8, 6), .pdd (8230) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (5020) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (3600) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (2840) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 5), .pdd (77800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (35100) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (21400) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 2654500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 31 / 1000, 11 / 250, 7 / 125, 123 / 2000, 157 / 2000, 83 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 44123 / 100000000, 103689 / 100000000, 14867 / 10000000, 198227 / 100000000, 264303 / 100000000, 70481 / 20000000, 234937 / 50000000, 626499 / 100000000, 835333 / 100000000, 556889 / 50000000],
        B' := 59829 / 100,
        cert := { m := 1196, r := 29 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 12), .pdd (757 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (193) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (175) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (623) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (470) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (381) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (344) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (1850) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 8), .pdd (1250) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (943) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (763) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (689) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (12900) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (7300) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (4940) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (3730) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 5), .pdd (78600) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (31800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (18000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (12200) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 5), .pdd (112000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (45400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (25600) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 1419400000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 11 / 1000, 41 / 2000, 4 / 125, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 187 / 2000, 51 / 500, 51 / 500],
        ds := [4899 / 100000000, 8699 / 20000000, 111291 / 100000000, 37097 / 25000000, 197851 / 100000000, 131901 / 50000000, 351737 / 100000000, 468983 / 100000000, 625311 / 100000000, 833749 / 100000000, 555833 / 50000000],
        B' := 29839 / 50,
        cert := { m := 1193, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (919 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (839 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (281) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (223) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (198) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (694) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (510) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (405) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (359) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (2280) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 8), .pdd (1490) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (1100) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (870) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (772) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 6), .pdd (8580) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (4640) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (3030) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (2230) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1770) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 5), .pdd (78400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (29800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (16100) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (10500) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 1187500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 43 / 2000, 67 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [639 / 10000000, 4199 / 10000000, 1391 / 1250000, 7419 / 5000000, 2473 / 1250000, 26379 / 10000000, 8793 / 2500000, 46897 / 10000000, 6253 / 1000000, 41687 / 5000000, 55583 / 5000000],
        B' := 29741 / 50,
        cert := { m := 1189, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (917 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (417 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (280) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (220) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (195) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((9, 5), .pdd (85000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (31800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (16900) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (11000) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 943330000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 23 / 1000, 7 / 200, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 1391 / 1250000, 7419 / 5000000, 2473 / 1250000, 26379 / 10000000, 8793 / 2500000, 46897 / 10000000, 6253 / 1000000, 41687 / 5000000, 55583 / 5000000],
        B' := 59317 / 100,
        cert := { m := 1186, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (909 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (823 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (284) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (222) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (195) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 776540000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 3 / 125, 37 / 1000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 53 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 3007 / 2500000, 8019 / 5000000, 4277 / 2000000, 14257 / 5000000, 38019 / 10000000, 12673 / 2500000, 6759 / 1000000, 2253 / 250000, 120161 / 10000000],
        B' := 29361 / 50,
        cert := { m := 1174, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (458 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (413 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (280) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (218) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (190) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((11, 4), .pdd (3340000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 5), .pdd (558000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 6), .pdd (200000) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 385520000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 243 / 2000],
        ds := [809 / 10000000, 4029 / 10000000, 61 / 40000, 10167 / 5000000, 3389 / 1250000, 723 / 200000, 48201 / 10000000, 64269 / 10000000, 85693 / 10000000, 57129 / 5000000, 21789 / 1250000],
        B' := 14198 / 25,
        cert := { m := 1135, r := 21 / 25, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (108) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (961 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (346) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (263) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (225) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((8, 5), .pdd (93000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (31100) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (15300) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (9350) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (6510) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 4), .pdd (3330000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 5), .pdd (500000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((11, 6), .pdd (167000) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 39809000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [2249 / 10000000, 9999 / 10000000, 3411 / 2000000, 1137 / 500000, 30321 / 10000000, 10107 / 2500000, 10781 / 2000000, 35937 / 5000000, 11979 / 1250000, 3993 / 312500, 170369 / 10000000],
        B' := 54409 / 100,
        cert := { m := 1088, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (50) { m := 1135, r := 4 / 5, t := 2 } 568 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (171) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((3, 11), .pdd (141) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((3, 12), .pdd (121) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((10, 4), .pdd (5310000) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((10, 5), .pdd (661000) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((10, 6), .pdd (194000) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((10, 7), .pdd (86400) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((11, 4), .pdd (8130000) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((11, 5), .pdd (1010000) { m := 1135, r := 0, t := 1 } 568 0 0 1),
        ((11, 6), .pdd (296000) { m := 1135, r := 0, t := 1 } 568 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r5 = true := by
  decide +kernel

def chain_17_G_m4_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 57 / 1000, 123 / 2000, 31 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 889511 / 100000000],
        B' := 31401 / 50,
        cert := { m := 1256, r := 1 / 25, t := 2 }
      },
      closures := [
        ((4, 12), .pdd (451 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 10), .pdd (160) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (165) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 9), .pdd (363) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (372) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (384) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (741) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (741) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (760) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (1830) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (1640) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (1640) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (4710) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (4240) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (8280) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (6840) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 36767000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 17 / 500, 9 / 200, 21 / 400, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000],
        B' := 2457 / 4,
        cert := { m := 1228, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 11), .pdd (118) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (116) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 9), .pdd (284) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (270) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (262) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (632) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (575) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (546) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (530) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (1850) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1470) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1340) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1270) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (3930) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (3130) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (2840) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (8290) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (5810) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (4630) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (24800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (17400) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 7276000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 19 / 1000, 59 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 143 / 2000, 157 / 2000, 177 / 2000],
        ds := [4271 / 100000000, 197 / 800000, 23019 / 20000000, 7673 / 5000000, 102307 / 50000000, 272819 / 100000000, 363759 / 100000000, 121253 / 25000000, 646683 / 100000000, 215561 / 25000000],
        B' := 59347 / 100,
        cert := { m := 1186, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 12), .pdd (60) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (152) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (141) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (134) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 9), .pdd (382) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (344) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (319) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (966) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (821) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (740) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (687) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (2500) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1830) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1550) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (8190) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (5130) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (3740) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (3180) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 5), .pdd (77800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (36400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (22800) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 631450000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 49 / 2000, 73 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 61 / 40000, 10167 / 5000000, 3389 / 1250000, 723 / 200000, 48201 / 10000000, 64269 / 10000000, 85693 / 10000000, 57129 / 5000000],
        B' := 14118 / 25,
        cert := { m := 1129, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (469 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (421 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (280) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (233) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (203) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (797) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (612) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (509) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (442) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (2670) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 8), .pdd (1710) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (1320) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (1090) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (951) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 6), .pdd (10300) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (5430) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (3480) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (2680) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (2220) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (21200) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (11200) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (7150) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (5500) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 5), .pdd (95300) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (35000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (18400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (11800) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 5), .pdd (203000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 6), .pdd (74400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((10, 7), .pdd (39100) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 21439000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 8583 / 5000000, 22889 / 10000000, 30519 / 10000000, 10173 / 2500000, 3391 / 625000, 36171 / 5000000, 12057 / 1250000, 128609 / 10000000],
        B' := 53857 / 100,
        cert := { m := 1077, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (41) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (144) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((3, 11), .pdd (121) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((3, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (438) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((4, 10), .pdd (348) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((4, 11), .pdd (292) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((8, 5), .pdd (117000) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((8, 6), .pdd (38800) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((8, 7), .pdd (18800) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((8, 8), .pdd (11300) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((8, 9), .pdd (8240) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((10, 4), .pdd (2290000) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((10, 5), .pdd (350000) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((10, 6), .pdd (116000) { m := 1129, r := 0, t := 1 } 565 0 0 1),
        ((10, 7), .pdd (56200) { m := 1129, r := 0, t := 1 } 565 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r6 = true := by
  decide +kernel

def chain_17_G_m4_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 67 / 2000, 11 / 250, 1 / 20, 123 / 2000, 73 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 28077 / 20000000, 9359 / 5000000, 124787 / 50000000, 166383 / 50000000, 242461 / 50000000, 646563 / 100000000],
        B' := 14708 / 25,
        cert := { m := 1176, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .pdd (501 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 11), .pdd (115) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (114) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 9), .pdd (284) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (271) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (263) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (635) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (586) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (559) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (543) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (1820) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (1590) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1470) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (3420) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (3000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (2770) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (8210) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (6370) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (5580) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    },
    {
      lamPrev := 268790000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 250, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000],
        ds := [809 / 10000000, 4949 / 10000000, 1737 / 1000000, 23161 / 10000000, 15441 / 5000000, 41177 / 10000000, 54903 / 10000000, 14641 / 2000000, 108821 / 10000000],
        B' := 54141 / 100,
        cert := { m := 1082, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 13), .pdd (216 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (117) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (103) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (353) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (286) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (243) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (1070) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (801) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (648) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (551) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (3410) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 8), .pdd (2290) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (1720) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (1390) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (1180) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 6), .pdd (12700) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (6920) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (4650) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (3500) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (2830) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (26000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (14200) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (9560) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (7190) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 5), .pdd (122000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 6), .pdd (42900) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 7), .pdd (23500) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((9, 8), .pdd (15800) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r7 = true := by
  decide +kernel

def chain_17_G_m4_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 7 / 100],
        ds := [4271 / 100000000, 1989 / 6250000, 28997 / 25000000, 187483 / 100000000, 124989 / 50000000, 66661 / 20000000, 444407 / 100000000, 592543 / 100000000],
        B' := 5551 / 10,
        cert := { m := 1110, r := 1 / 5, t := 2 }
      },
      closures := [
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 12), .pdd (127 / 2) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (157) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (144) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .pdd (136) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 9), .pdd (427) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (380) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (350) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 8), .pdd (1080) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (918) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (818) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (752) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (2610) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (2050) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (1740) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (1550) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 6), .pdd (8250) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 7), .pdd (5670) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 8), .pdd (4450) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((8, 9), .pdd (3780) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r8 = true := by
  decide +kernel

def chain_17_G_m4_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 250, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [809 / 10000000, 4949 / 10000000, 2281 / 1250000, 101 / 40000, 33667 / 10000000, 4489 / 1000000, 29927 / 5000000],
        B' := 25731 / 50,
        cert := { m := 1029, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 13), .pdd (437 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (118) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (104) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (359) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (290) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (246) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (1080) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (814) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (657) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (558) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (3480) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 8), .pdd (2330) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (1750) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (1410) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (1200) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 6), .pdd (12700) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 7), .pdd (7060) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 8), .pdd (4740) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 9), .pdd (3560) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((7, 10), .pdd (2870) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r9 = true := by
  decide +kernel

def chain_17_G_m4_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 12652 / 25,
        cert := { m := 1012, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (673 / 10) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (263) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 11), .pdd (208) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (860) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (636) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (503) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (2900) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (1950) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (1440) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (1140) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (10700) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 8), .pdd (6230) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 9), .pdd (4190) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 10), .pdd (3100) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((6, 11), .pdd (2450) { m := 1140, r := 0, t := 1 } 570 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r10 = true := by
  decide +kernel

def chain_17_G_m4_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 31 / 2000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [2249 / 10000000, 7359 / 10000000, 9691 / 5000000, 25843 / 10000000, 17229 / 5000000],
        B' := 26547 / 50,
        cert := { m := 1061, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (303 / 5) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (196) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 11), .pdd (159) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 12), .pdd (135) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (617) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 10), .pdd (472) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 11), .pdd (383) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (2000) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 9), .pdd (1400) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 10), .pdd (1070) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 11), .pdd (869) { m := 1140, r := 0, t := 1 } 570 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m4_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid4_seventeen_W_G (some B_mid3_seventeen_W_G) caps_17_w17_2 chain_17_G_m4_i0_r11 = true := by
  decide +kernel

private def Wlo_17_G_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_G_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_G_m4 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_G_m4 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_G_m4_i0_r5
  | _, 1 => chain_17_G_m4_i0_r6
  | _, 2 => chain_17_G_m4_i0_r7
  | _, 3 => chain_17_G_m4_i0_r8
  | _, 4 => chain_17_G_m4_i0_r9
  | _, 5 => chain_17_G_m4_i0_r10
  | _, _ => chain_17_G_m4_i0_r11

private def ivList_17_G_m4 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_G_m4
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid4_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid4_seventeen_W_G) (B_prior := (some B_mid3_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    ivList_17_G_m4 Wlo_17_G_m4 Whi_17_G_m4 capsOf_17_G_m4 (fun _ => Fin 7) chainOf_17_G_m4
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_G_m4], by norm_num [Wlo_17_G_m4]; linarith, by norm_num [Whi_17_G_m4]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G_m4 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m4 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G_m4 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_G_m4 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_m4_i0_r5 from rfl]; dsimp only [chain_17_G_m4_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_m4_i0_r6 from rfl]; dsimp only [chain_17_G_m4_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_m4_i0_r7 from rfl]; dsimp only [chain_17_G_m4_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_m4_i0_r8 from rfl]; dsimp only [chain_17_G_m4_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_m4_i0_r9 from rfl]; dsimp only [chain_17_G_m4_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_m4_i0_r10 from rfl]; dsimp only [chain_17_G_m4_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m4 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_m4_i0_r11 from rfl]; dsimp only [chain_17_G_m4_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G_m4, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G_m4, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G_m4] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_m4_i0_r5_ok
      · exact chain_17_G_m4_i0_r6_ok
      · exact chain_17_G_m4_i0_r7_ok
      · exact chain_17_G_m4_i0_r8_ok
      · exact chain_17_G_m4_i0_r9_ok
      · exact chain_17_G_m4_i0_r10_ok
      · exact chain_17_G_m4_i0_r11_ok

def B_mid5_seventeen_W_G : ℚ := 549

def chain_17_G_m5_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16364 / 25,
    cert := { m := 1309, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 7 / 250, 39 / 1000, 49 / 1000, 27 / 500, 123 / 2000, 149 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63961 / 100,
        cert := { m := 1279, r := 11 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (102 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 10), .pdd (63 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (193 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (231 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (517 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (306 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (751 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (869 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (106) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (125) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (178) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (224) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (272) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (394) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (497) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (500) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (657) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 13 / 1000, 9 / 400, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 69 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 9661 / 20000000, 22107 / 20000000, 7369 / 5000000, 196507 / 100000000, 26201 / 10000000, 349347 / 100000000, 465797 / 100000000, 621063 / 100000000, 207021 / 25000000],
        B' := 6341 / 10,
        cert := { m := 1268, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (133 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 11), .pdd (112 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (129 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 10), .pdd (222 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (52) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((8, 7), .pdd (261) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (299) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (338) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (499) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (579) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (665) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (995) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (1150) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 95881000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 1000, 3 / 200, 49 / 2000, 31 / 1000, 43 / 1000, 101 / 2000, 123 / 2000, 153 / 2000, 157 / 2000, 179 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 8799 / 12500000, 28867 / 25000000, 76979 / 50000000, 102639 / 50000000, 54741 / 20000000, 364941 / 100000000, 486589 / 100000000, 324393 / 50000000, 865049 / 100000000],
        B' := 15694 / 25,
        cert := { m := 1255, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 13), .pdd (133 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 11), .pdd (237 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (134 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 8), .pdd (847 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (933 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (102) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (117) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (178) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (197) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (217) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (237) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (498) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (551) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (612) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (2350) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (2520) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 45458000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 9 / 250, 49 / 1000, 23 / 400, 123 / 2000, 157 / 2000, 157 / 2000, 201 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 787521 / 50000000],
        B' := 61831 / 100,
        cert := { m := 1236, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 9), .pdd (243 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (259 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (292 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 8), .pdd (85) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (454 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (967 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (109) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (178) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (190) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (202) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (216) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (664) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (698) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (744) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (2340) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (2340) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 14953000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 9 / 125, 157 / 2000, 181 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 86391 / 100000000, 587 / 390625, 200363 / 100000000, 267151 / 100000000, 178101 / 50000000, 59367 / 12500000, 633249 / 100000000, 844333 / 100000000, 562889 / 50000000],
        B' := 60663 / 100,
        cert := { m := 1213, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (171 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (92 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 10), .pdd (321 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (351 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (381 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 9), .pdd (61) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (313 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (137 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((7, 7), .pdd (242) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (243) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (248) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (255) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (501) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (486) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (489) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (498) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (2350) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (2100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (2040) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (4290) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (3830) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 3785300000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 125, 39 / 2000, 31 / 1000, 17 / 400, 111 / 2000, 123 / 2000, 157 / 2000, 21 / 250, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 10663 / 50000000, 27977 / 25000000, 149211 / 100000000, 49737 / 25000000, 53053 / 20000000, 353687 / 100000000, 471583 / 100000000, 314389 / 50000000, 838371 / 100000000, 279457 / 25000000],
        B' := 30179 / 50,
        cert := { m := 1207, r := 4 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 12), .pdd (201 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 10), .pdd (194 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (409 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (43) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (857 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (413 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (811 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (171 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (353 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (165) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (159) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (156) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (164) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (777) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (684) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (639) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (616) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (2360) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (1840) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (1620) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (1520) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (3500) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (2720) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (2400) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 2643100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 9 / 1000, 39 / 2000, 31 / 1000, 23 / 500, 23 / 400, 131 / 2000, 157 / 2000, 9 / 100, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9 / 32000, 111723 / 100000000, 29793 / 20000000, 198621 / 100000000, 264829 / 100000000, 176553 / 50000000, 58851 / 12500000, 19617 / 3125000, 6539 / 781250, 111599 / 10000000],
        B' := 12027 / 20,
        cert := { m := 1202, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (853 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (81) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (393 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (82) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (191) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (175) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (166) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (161) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (168) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (504) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (433) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (397) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (377) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (366) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (2360) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (1770) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (1520) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (1390) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 2034100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 1989 / 6250000, 13953 / 12500000, 4651 / 3125000, 198443 / 100000000, 264591 / 100000000, 88197 / 25000000, 94077 / 20000000, 627181 / 100000000, 418121 / 50000000, 111499 / 10000000],
        B' := 60037 / 100,
        cert := { m := 1200, r := 37 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (897 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (843 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (811 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (84) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((7, 6), .pdd (514) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (434) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (392) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (368) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (354) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (2380) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (1740) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (1470) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (1330) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 1812200000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 100, 1 / 50, 63 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 8931 / 25000000, 55759 / 50000000, 148691 / 100000000, 39651 / 20000000, 264341 / 100000000, 70491 / 20000000, 469941 / 100000000, 626589 / 100000000, 208863 / 25000000, 69621 / 6250000],
        B' := 29973 / 50,
        cert := { m := 1198, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 11), .pdd (114 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (118 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (493 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (236 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (244 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (101 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 1628200000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 41 / 2000, 13 / 400, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 2489 / 6250000, 111407 / 100000000, 148543 / 100000000, 99029 / 50000000, 132039 / 50000000, 44013 / 12500000, 469473 / 100000000, 125193 / 20000000, 834621 / 100000000, 278207 / 25000000],
        B' := 59861 / 100,
        cert := { m := 1197, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 11), .pdd (114 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (118 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (489 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (467 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (481 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (248 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 1473700000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 43 / 2000, 67 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 13 / 125],
        ds := [4271 / 100000000, 44123 / 100000000, 115749 / 100000000, 154333 / 100000000, 102889 / 50000000, 274371 / 100000000, 365829 / 100000000, 487773 / 100000000, 130073 / 20000000, 433577 / 50000000, 578103 / 50000000],
        B' := 29741 / 50,
        cert := { m := 1189, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 11), .pdd (223 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (23) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (242 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (461 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (473 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (244 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((11, 4), .pdd (31600) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (15800) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (11200) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 942790000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 125, 37 / 1000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 227 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 138113 / 100000000, 184151 / 100000000, 49107 / 20000000, 16369 / 5000000, 436507 / 100000000, 58201 / 10000000, 388007 / 50000000, 517343 / 50000000, 689791 / 50000000],
        B' := 5813 / 10,
        cert := { m := 1162, r := 3 / 5, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (112 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (229 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (244 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (229 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (93 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (237 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((11, 4), .pdd (31500) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (14700) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (9990) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 192310000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 53 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [809 / 10000000, 7599 / 10000000, 17159 / 10000000, 22879 / 10000000, 15253 / 5000000, 1627 / 400000, 27117 / 5000000, 9039 / 1250000, 3013 / 312500, 25711 / 2000000, 171407 / 10000000],
        B' := 11093 / 20,
        cert := { m := 1109, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 13), .pdd (67 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (319 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (311 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (153 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (811 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (721 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (701 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((8, 5), .pdd (5430) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (3140) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (2240) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (1790) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (1520) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 4), .pdd (43900) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (16200) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (9390) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (6700) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 4), .pdd (67100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (24800) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (14400) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 8356300000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 54267 / 100,
        cert := { m := 1085, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 12), .pdd (43 / 2) { m := 1109, r := 0, t := 1 } 555 0 0 1),
        ((2, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (657 / 10) { m := 1109, r := 0, t := 1 } 555 0 0 1),
        ((3, 11), .pdd (119 / 2) { m := 1109, r := 0, t := 1 } 555 0 0 1),
        ((3, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r5 = true := by
  decide +kernel

def chain_17_G_m5_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 119 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 29747 / 3125000],
        B' := 15686 / 25,
        cert := { m := 1254, r := 22 / 25, t := 6 }
      },
      closures := [
        ((4, 12), .pdd (131 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 10), .pdd (357 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (213 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (249 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (337 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (829 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (99) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (109) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (138) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (169) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (882 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (215) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (271) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (514) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (627) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (567) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (712) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 34357000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 9 / 250, 19 / 400, 7 / 125, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000],
        B' := 2457 / 4,
        cert := { m := 1228, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 13), .pdd (167 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 11), .pdd (31) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (343 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 9), .pdd (489 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (278 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (623 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 8), .pdd (171 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (488 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (111) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (124) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (177) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (191) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (218) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (247) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (440) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (474) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (540) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (614) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (652) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (701) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 7276000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 151 / 2000, 157 / 2000, 19 / 200],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 228997 / 20000000],
        B' := 14713 / 25,
        cert := { m := 1177, r := 1 / 25, t := 2 }
      },
      closures := [
        ((3, 12), .pdd (17) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (181 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 10), .pdd (158 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (339 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (181 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 9), .pdd (71) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (767 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (412 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 8), .pdd (143) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (153) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (165) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (177) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (272) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (270) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (289) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (312) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (504) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (480) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (475) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (508) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (2340) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (2030) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (1930) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 352490000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 23 / 2000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500],
        ds := [809 / 10000000, 4479 / 10000000, 7617 / 5000000, 2539 / 1250000, 27083 / 10000000, 36111 / 10000000, 48149 / 10000000, 64199 / 10000000, 85599 / 10000000, 114133 / 10000000],
        B' := 56389 / 100,
        cert := { m := 1127, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 13), .pdd (68 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (283 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (609 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (119 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (589 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (146) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (138) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (135) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (133) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (373) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (314) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (297) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (290) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (287) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (986) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (758) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (639) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (603) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (589) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 5), .pdd (2910) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (1870) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (1440) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (1210) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (1150) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (5200) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (3340) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (2570) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (2160) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (11100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (7110) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (5460) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 19453000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 8583 / 5000000, 22889 / 10000000, 30519 / 10000000, 10173 / 2500000, 3391 / 625000, 36171 / 5000000, 12057 / 1250000, 128609 / 10000000],
        B' := 53857 / 100,
        cert := { m := 1077, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 12), .pdd (39 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (37 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (583 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (267 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (499 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((10, 4), .pdd (174000) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (48800) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (23500) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (14700) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r6 = true := by
  decide +kernel

def chain_17_G_m5_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 7 / 200, 23 / 500, 13 / 250, 123 / 2000, 77 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 429307 / 50000000],
        B' := 29227 / 50,
        cert := { m := 1169, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 13), .pdd (161 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 11), .pdd (297 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (33) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 9), .pdd (489 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (559 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (314 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 8), .pdd (171 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (993 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (113) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (128) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (180) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (214) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (248) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (283) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (373) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (442) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (514) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (497) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (587) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (696) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 172430000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 27 / 1000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000],
        ds := [809 / 10000000, 7599 / 10000000, 17811 / 10000000, 5937 / 2500000, 1979 / 625000, 42219 / 10000000, 56293 / 10000000, 37529 / 5000000, 50039 / 5000000],
        B' := 2686 / 5,
        cert := { m := 1074, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 13), .pdd (27 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (158 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (307 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (151 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (761 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (727 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (353 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (186) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (173) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (165) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (160) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (448) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (399) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (371) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (354) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (344) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (1130) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (911) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (811) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (754) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (720) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 5), .pdd (3430) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (2150) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (1730) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (1540) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (1430) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (6130) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (3830) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (3090) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (2750) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r7 = true := by
  decide +kernel

def chain_17_G_m5_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 149 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 539817 / 100000000, 179939 / 25000000],
        B' := 55441 / 100,
        cert := { m := 1108, r := 41 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 12), .pdd (92 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (39 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 10), .pdd (349 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (371 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (197 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 9), .pdd (397 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (424 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (451 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 8), .pdd (160) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (171) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (182) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (194) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (284) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (302) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (323) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (345) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (496) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (519) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (552) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (590) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 3862600000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 2967 / 1250000, 31649 / 10000000, 42199 / 10000000, 28133 / 5000000, 37511 / 5000000],
        B' := 10321 / 20,
        cert := { m := 1032, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 12), .pdd (247 / 10) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((2, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (388 / 5) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((3, 11), .pdd (346 / 5) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((3, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (218) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((4, 10), .pdd (187) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((4, 11), .pdd (167) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (604) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((5, 9), .pdd (494) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((5, 10), .pdd (425) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((5, 11), .pdd (379) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (1720) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((6, 8), .pdd (1300) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((6, 9), .pdd (1060) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((6, 10), .pdd (913) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((6, 11), .pdd (815) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((7, 6), .pdd (5280) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((7, 7), .pdd (3500) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((7, 8), .pdd (2640) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((7, 9), .pdd (2160) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((7, 10), .pdd (1860) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((8, 5), .pdd (19200) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((8, 6), .pdd (10000) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((8, 7), .pdd (6640) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((8, 8), .pdd (5010) { m := 1108, r := 0, t := 1 } 555 0 0 1),
        ((8, 9), .pdd (4090) { m := 1108, r := 0, t := 1 } 555 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r8 = true := by
  decide +kernel

def chain_17_G_m5_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 1 / 80, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [809 / 10000000, 5439 / 10000000, 8879 / 5000000, 101 / 40000, 33667 / 10000000, 4489 / 1000000, 29927 / 5000000],
        B' := 10281 / 20,
        cert := { m := 1028, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 13), .pdd (68 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 11), .pdd (61 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (303 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (334 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (323 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (127 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (160) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (151) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (147) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (144) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (379) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (344) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (326) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (315) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (309) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (909) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (770) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (700) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (662) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (640) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r9 = true := by
  decide +kernel

def chain_17_G_m5_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 12652 / 25,
        cert := { m := 1012, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 12), .pdd (98 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (93 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (294 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (537 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (251 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (160) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (142) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (130) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (428) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (363) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (322) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (294) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((6, 7), .pdd (1170) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (920) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (780) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (692) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (632) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r10 = true := by
  decide +kernel

def chain_17_G_m5_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 33 / 2000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [999 / 10000000, 9889 / 10000000, 19071 / 10000000, 6357 / 2500000, 2119 / 625000],
        B' := 26787 / 50,
        cert := { m := 1071, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 12), .pdd (169 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (163 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 10), .pdd (218 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (41) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (196 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 9), .pdd (115) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (105) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (989 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1098, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1098, r := 0, t := 1 }),
        ((5, 8), .pdd (295) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (260) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (239) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (224) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1098, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m5_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid5_seventeen_W_G (some B_mid4_seventeen_W_G) caps_17_w17_2 chain_17_G_m5_i0_r11 = true := by
  decide +kernel

private def Wlo_17_G_m5 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_G_m5 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_G_m5 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_G_m5 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_G_m5_i0_r5
  | _, 1 => chain_17_G_m5_i0_r6
  | _, 2 => chain_17_G_m5_i0_r7
  | _, 3 => chain_17_G_m5_i0_r8
  | _, 4 => chain_17_G_m5_i0_r9
  | _, 5 => chain_17_G_m5_i0_r10
  | _, _ => chain_17_G_m5_i0_r11

private def ivList_17_G_m5 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_G_m5
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid5_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid5_seventeen_W_G) (B_prior := (some B_mid4_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m4 hprev hgenum hprime_divs v hv hprim)
    ivList_17_G_m5 Wlo_17_G_m5 Whi_17_G_m5 capsOf_17_G_m5 (fun _ => Fin 7) chainOf_17_G_m5
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_G_m5], by norm_num [Wlo_17_G_m5]; linarith, by norm_num [Whi_17_G_m5]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G_m5 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m5 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G_m5 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_G_m5 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_m5_i0_r5 from rfl]; dsimp only [chain_17_G_m5_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_m5_i0_r6 from rfl]; dsimp only [chain_17_G_m5_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_m5_i0_r7 from rfl]; dsimp only [chain_17_G_m5_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_m5_i0_r8 from rfl]; dsimp only [chain_17_G_m5_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_m5_i0_r9 from rfl]; dsimp only [chain_17_G_m5_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_m5_i0_r10 from rfl]; dsimp only [chain_17_G_m5_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m5 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_m5_i0_r11 from rfl]; dsimp only [chain_17_G_m5_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G_m5, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G_m5, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G_m5] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_m5_i0_r5_ok
      · exact chain_17_G_m5_i0_r6_ok
      · exact chain_17_G_m5_i0_r7_ok
      · exact chain_17_G_m5_i0_r8_ok
      · exact chain_17_G_m5_i0_r9_ok
      · exact chain_17_G_m5_i0_r10_ok
      · exact chain_17_G_m5_i0_r11_ok

def B_mid6_seventeen_W_G : ℚ := 540

def chain_17_G_m6_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16364 / 25,
    cert := { m := 1309, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 7 / 250, 39 / 1000, 49 / 1000, 11 / 200, 123 / 2000, 19 / 250, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63961 / 100,
        cert := { m := 1279, r := 11 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (11) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .pdd (27 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (149 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (98 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .pdd (249 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (223 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (289 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (381 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (167 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (228 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (59) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (557 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (409 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (112) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (130) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (191) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (125) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (202) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 13 / 1000, 9 / 400, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 141 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 9661 / 20000000, 22107 / 20000000, 7369 / 5000000, 196507 / 100000000, 26201 / 10000000, 349347 / 100000000, 465797 / 100000000, 621063 / 100000000, 207021 / 25000000],
        B' := 6341 / 10,
        cert := { m := 1268, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (189 / 25) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 11), .pdd (57 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (139 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 10), .pdd (21) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (132 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .pdd (161 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (86) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (115) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (146) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (125) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (179) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (239) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (266) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (381) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 95881000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 63 / 2000, 11 / 250, 103 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 37 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 14961 / 1562500],
        B' := 62379 / 100,
        cert := { m := 1247, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (377 / 50) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 11), .pdd (12) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (29 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 9), .pdd (207 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (247 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (153 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 8), .pdd (31) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (383 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (459 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (567 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (56) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (723 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (447 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (107) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (123) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (168) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (217) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 5), .pdd (2033 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 6), .pdd (594) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 28499000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 33 / 500, 157 / 2000, 21 / 250, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 14029 / 10000000, 93527 / 50000000, 124703 / 50000000, 166271 / 50000000, 44339 / 10000000, 591187 / 100000000, 3153 / 400000, 669533 / 50000000],
        B' := 30567 / 50,
        cert := { m := 1222, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 9), .pdd (106 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (122 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (146 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .pdd (171 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (389 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (457 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (105 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (314 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (607 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (147 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (432 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (993 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (124) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (156) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (189) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (222) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (408) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (529) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (663) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 5), .pdd (574) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 6), .pdd (744) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 6590300000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 51 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 30243 / 50,
        cert := { m := 1209, r := 18 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (947 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .pdd (53 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 10), .pdd (31 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (179 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (101 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (55) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (308 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (681 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (373 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (429 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (158) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (178) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (200) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (221) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (494) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (554) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (626) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 23 / 500, 23 / 400, 33 / 500, 157 / 2000, 91 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 30121 / 50,
        cert := { m := 1204, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 50) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (31) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (166 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (71 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (40) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (591 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (318 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (341 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (364 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (82) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 6), .pdd (123) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (132) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (142) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (152) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (162) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 5), .pdd (409) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (424) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (455) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (489) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 9 / 1000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9 / 32000, 111723 / 100000000, 29793 / 20000000, 198621 / 100000000, 264829 / 100000000, 176553 / 50000000, 58851 / 12500000, 19617 / 3125000, 6539 / 781250, 111599 / 10000000],
        B' := 12027 / 20,
        cert := { m := 1202, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (651 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (329 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (349 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (369 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (206 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((7, 6), .pdd (129) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (136) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (144) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (152) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (161) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 5), .pdd (434) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (438) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (460) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (487) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 2034100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 207 / 2000],
        ds := [4271 / 100000000, 1989 / 6250000, 1437 / 1250000, 479 / 312500, 102187 / 50000000, 272499 / 100000000, 363333 / 100000000, 121111 / 25000000, 322963 / 50000000, 172247 / 20000000, 574157 / 50000000],
        B' := 14953 / 25,
        cert := { m := 1196, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (161 / 25) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 11), .pdd (56 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (123 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .pdd (27 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (41 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (43 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (24) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (53 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((11, 4), .pdd (3013) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 5), .pdd (2610) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 6), .pdd (2600) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 1390300000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 11 / 500, 69 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 111 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 66077 / 50000000, 88103 / 50000000, 117471 / 50000000, 313257 / 100000000, 417677 / 100000000, 556903 / 100000000, 371269 / 50000000, 990051 / 100000000, 1320069 / 100000000],
        B' := 11711 / 20,
        cert := { m := 1171, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (651 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 11), .pdd (56 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (123 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .pdd (133 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (102 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (106 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (117 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (128 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((11, 4), .pdd (3050) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 5), .pdd (2500) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 6), .pdd (2400) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 316870000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 80, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [4271 / 100000000, 29111 / 50000000, 172183 / 100000000, 114789 / 50000000, 61221 / 20000000, 408141 / 100000000, 544189 / 100000000, 362793 / 50000000, 967449 / 100000000, 1289933 / 100000000, 1719911 / 100000000],
        B' := 14052 / 25,
        cert := { m := 1124, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (15 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 11), .pdd (15) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (79 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (148 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (293 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (311 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (329 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((8, 5), .pdd (792) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (657) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (599) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (571) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (557) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 4), .pdd (3600) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (2360) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (1960) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (1790) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 4), .pdd (5510) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 5), .pdd (3620) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((11, 6), .pdd (3000) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 20034000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [999 / 10000000, 319 / 250000, 8507 / 5000000, 11343 / 5000000, 3781 / 1250000, 40331 / 10000000, 2151 / 400000, 71701 / 10000000, 47801 / 5000000, 12747 / 1000000, 4249 / 250000],
        B' := 5491 / 10,
        cert := { m := 1098, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 12), .pdd (21 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 13), .pdd (21 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 10), .pdd (138 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 11), .pdd (136 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (27) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 4349800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 54267 / 100,
        cert := { m := 1085, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 2042400000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 54029 / 100,
        cert := { m := 1080, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (391 / 100) { m := 1085, r := 3 / 10, t := 2 } 543 2 165 1000),
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 1543500000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 26983 / 50,
        cert := { m := 1079, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (341 / 100) { m := 1080, r := 0, t := 1 } 541 1 7 10),
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r5 = true := by
  decide +kernel

def chain_17_G_m6_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 121 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 29747 / 3125000],
        B' := 15686 / 25,
        cert := { m := 1254, r := 22 / 25, t := 6 }
      },
      closures := [
        ((4, 12), .pdd (141 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 10), .pdd (84 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (108 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .pdd (134 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (291 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (391 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (503 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (421 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (297 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (799 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (278 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (789 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (111) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (170) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (241) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (152) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (235) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 34357000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 1000, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 57 / 1000, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 8799 / 12500000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000],
        B' := 61537 / 100,
        cert := { m := 1230, r := 37 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 13), .pdd (189 / 20) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 11), .pdd (157 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 9), .pdd (103 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (128 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (309 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .pdd (363 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (63 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (403 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (501 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (302 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (56) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (701 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (449 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (112) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (145) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (182) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (233) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (164) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (215) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (270) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 8296400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 19 / 1000, 61 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 19 / 250, 157 / 2000, 12 / 125],
        ds := [4271 / 100000000, 9113 / 50000000, 121887 / 100000000, 33491 / 20000000, 111637 / 50000000, 297699 / 100000000, 396933 / 100000000, 132311 / 25000000, 705659 / 100000000, 1221377 / 100000000],
        B' := 58813 / 100,
        cert := { m := 1176, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 12), .pdd (91 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .pdd (51 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 10), .pdd (147 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (17) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (193 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 9), .pdd (293 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (174 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (202 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 8), .pdd (261 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (631 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (374 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (434 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (851 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (494 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (119) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (142) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (124) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (147) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (171) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (206) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (410) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (491) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (582) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 336890000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 250, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 103 / 1000],
        ds := [4271 / 100000000, 26661 / 50000000, 77607 / 50000000, 206953 / 100000000, 137969 / 50000000, 183959 / 50000000, 245279 / 50000000, 327039 / 50000000, 174421 / 20000000, 1162807 / 100000000],
        B' := 56657 / 100,
        cert := { m := 1133, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (377 / 50) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 11), .pdd (73 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (77 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (267 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (57 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (303 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (32) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (286 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (121 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (129 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (343 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (125) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (123) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (130) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (139) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (147) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 6), .pdd (270) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (255) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (250) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (264) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (282) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 5), .pdd (588) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (512) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (484) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (474) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (502) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 5), .pdd (1050) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (914) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (864) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (846) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 4), .pdd (3050) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (2160) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (1880) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (1780) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 26657000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [809 / 10000000, 6447 / 5000000, 17193 / 10000000, 917 / 400000, 30567 / 10000000, 10189 / 2500000, 27171 / 5000000, 9057 / 1250000, 96609 / 10000000, 128813 / 10000000],
        B' := 13667 / 25,
        cert := { m := 1093, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 12), .pdd (971 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 13), .pdd (977 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 10), .pdd (251 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 11), .pdd (249 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (249 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((10, 4), .pdd (16400) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (7940) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 6), .pdd (5380) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((10, 7), .pdd (4250) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 2566700000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 8583 / 5000000, 22889 / 10000000, 30519 / 10000000, 10173 / 2500000, 3391 / 625000, 36171 / 5000000, 12057 / 1250000, 128609 / 10000000],
        B' := 53857 / 100,
        cert := { m := 1077, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r6 = true := by
  decide +kernel

def chain_17_G_m6_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 71 / 2000, 47 / 1000, 107 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 14623 / 25,
        cert := { m := 1169, r := 21 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (913 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 11), .pdd (151 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (89 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 9), .pdd (103 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (257 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (311 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 8), .pdd (157 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (41) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (256 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (619 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (277 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (153 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (999 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (125) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (123) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (170) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (222) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (125) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (182) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (252) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 29 / 2000, 27 / 1000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000],
        ds := [639 / 10000000, 7769 / 10000000, 17811 / 10000000, 5937 / 2500000, 1979 / 625000, 42219 / 10000000, 56293 / 10000000, 37529 / 5000000, 50039 / 5000000],
        B' := 26951 / 50,
        cert := { m := 1078, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 13), .pdd (151 / 20) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 10), .pdd (147 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 11), .pdd (77 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (161 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (162 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (339 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (177 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (351 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (367 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (384 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (402 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (145) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (151) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (158) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (165) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (173) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 6), .pdd (296) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (295) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (307) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (320) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (336) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 5), .pdd (657) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (562) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (560) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (582) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (609) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 5), .pdd (1170) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 6), .pdd (1000) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 7), .pdd (1000) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((9, 8), .pdd (1040) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r7 = true := by
  decide +kernel

def chain_17_G_m6_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 153 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 827917 / 100000000],
        B' := 27651 / 50,
        cert := { m := 1106, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 12), .pdd (497 / 50) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .pdd (111 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 10), .pdd (33 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (189 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (106 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 9), .pdd (343 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (40) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (229 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 8), .pdd (307 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (368 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (86) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (197 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (937 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (116) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (139) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (163) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (123) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (159) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (197) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (236) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    },
    {
      lamPrev := 3281200000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 2967 / 1250000, 31649 / 10000000, 42199 / 10000000, 28133 / 5000000, 37511 / 5000000],
        B' := 10321 / 20,
        cert := { m := 1032, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 12), .pdd (16) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 10), .pdd (228 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 11), .pdd (429 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (120) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (110) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (104) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (307) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (272) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (250) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (235) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (783) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (659) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (585) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (537) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (505) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 6), .pdd (2070) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (1590) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (1340) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (1190) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (1090) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 5), .pdd (6030) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 6), .pdd (3930) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 7), .pdd (3020) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (2540) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((8, 9), .pdd (2260) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r8 = true := by
  decide +kernel

def chain_17_G_m6_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 14789 / 25,
    cert := { m := 1183, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 13 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [4271 / 100000000, 63321 / 100000000, 86241 / 50000000, 63127 / 25000000, 168339 / 50000000, 89781 / 20000000, 598541 / 100000000],
        B' := 12961 / 25,
        cert := { m := 1036, r := 22 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (188 / 25) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 11), .pdd (31 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (163 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (144 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (61 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (161 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .pdd (34) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (308 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (653 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (346 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (731 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (125) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (132) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (140) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (149) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (157) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 6), .pdd (243) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 7), .pdd (254) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 8), .pdd (269) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 9), .pdd (285) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((7, 10), .pdd (302) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r9 = true := by
  decide +kernel

def chain_17_G_m6_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 58843 / 100,
    cert := { m := 1176, r := 43 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 25609 / 50,
        cert := { m := 1024, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 12), .pdd (53 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 13), .pdd (53 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 11), .pdd (273 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (271 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (69) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (67) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (659 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (165) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (157) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (152) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (149) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((6, 7), .pdd (385) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 8), .pdd (354) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 9), .pdd (336) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 10), .pdd (327) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((6, 11), .pdd (321) { m := 1098, r := 0, t := 1 } 549 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r10 = true := by
  decide +kernel

def chain_17_G_m6_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 17 / 1000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [809 / 10000000, 2687 / 2500000, 4727 / 2500000, 25211 / 10000000, 6723 / 2000000],
        B' := 13426 / 25,
        cert := { m := 1074, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 12), .pdd (891 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 13), .pdd (907 / 100) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((2, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 10), .pdd (103 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 11), .pdd (104 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 12), .pdd (211 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((3, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 9), .pdd (99 / 2) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 10), .pdd (497 / 10) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 11), .pdd (251 / 5) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((4, 12), .dmax { m := 1080, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1080, r := 0, t := 1 }),
        ((5, 8), .pdd (113) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 9), .pdd (112) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 10), .pdd (113) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 11), .pdd (114) { m := 1098, r := 0, t := 1 } 549 0 0 1),
        ((5, 12), .dmax { m := 1080, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_m6_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_mid6_seventeen_W_G (some B_mid5_seventeen_W_G) caps_17_w17_2 chain_17_G_m6_i0_r11 = true := by
  decide +kernel

private def Wlo_17_G_m6 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_G_m6 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_G_m6 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_G_m6 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_G_m6_i0_r5
  | _, 1 => chain_17_G_m6_i0_r6
  | _, 2 => chain_17_G_m6_i0_r7
  | _, 3 => chain_17_G_m6_i0_r8
  | _, 4 => chain_17_G_m6_i0_r9
  | _, 5 => chain_17_G_m6_i0_r10
  | _, _ => chain_17_G_m6_i0_r11

private def ivList_17_G_m6 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_G_m6
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid6_seventeen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid6_seventeen_W_G) (B_prior := (some B_mid5_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m5 hprev hgenum hprime_divs v hv hprim)
    ivList_17_G_m6 Wlo_17_G_m6 Whi_17_G_m6 capsOf_17_G_m6 (fun _ => Fin 7) chainOf_17_G_m6
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_G_m6], by norm_num [Wlo_17_G_m6]; linarith, by norm_num [Whi_17_G_m6]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G_m6 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_17_G_m6 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G_m6 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_G_m6 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_m6_i0_r5 from rfl]; dsimp only [chain_17_G_m6_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_m6_i0_r6 from rfl]; dsimp only [chain_17_G_m6_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_m6_i0_r7 from rfl]; dsimp only [chain_17_G_m6_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_m6_i0_r8 from rfl]; dsimp only [chain_17_G_m6_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_m6_i0_r9 from rfl]; dsimp only [chain_17_G_m6_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_m6_i0_r10 from rfl]; dsimp only [chain_17_G_m6_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G_m6 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_m6_i0_r11 from rfl]; dsimp only [chain_17_G_m6_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G_m6, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G_m6, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G_m6] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_m6_i0_r5_ok
      · exact chain_17_G_m6_i0_r6_ok
      · exact chain_17_G_m6_i0_r7_ok
      · exact chain_17_G_m6_i0_r8_ok
      · exact chain_17_G_m6_i0_r9_ok
      · exact chain_17_G_m6_i0_r10_ok
      · exact chain_17_G_m6_i0_r11_ok

def caps_17_w29_16_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (19, 500), (197, 4000), (49, 800), (37, 500), (353, 4000), (83, 800), (121, 1000), (141, 1000), (131, 800), (383, 2000), (181, 800), (1093, 4000), (0, 1)]
def caps_17_w29_16 : List ℚ := ratCapsToList caps_17_w29_16_pairs
theorem caps_17_w29_16_ok : checkRatCapsNatDyadic 17 2048 29 16 caps_17_w29_16_pairs = true := by
  decide +kernel

def chain_17_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 130911 / 200,
    cert := { m := 1309, r := 11 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63961 / 100,
        cert := { m := 1279, r := 11 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 31667 / 50,
        cert := { m := 1266, r := 17 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 12419 / 20,
        cert := { m := 1241, r := 9 / 10, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 121699 / 200,
        cert := { m := 1216, r := 99 / 100, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 120971 / 200,
        cert := { m := 1209, r := 71 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 19 / 400, 49 / 800, 69 / 1000, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 120483 / 200,
        cert := { m := 1204, r := 83 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (857 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (163 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (301 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (2023 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (231 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 49 / 1000, 49 / 800, 73 / 1000, 157 / 2000, 101 / 1000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 4733 / 8,
        cert := { m := 1183, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (903 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (111 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (66 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (81 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (36) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (221 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (105 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (647 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (889 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (115) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 19 / 500, 49 / 1000, 49 / 800, 37 / 500, 353 / 4000, 51 / 500, 53 / 500, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 1506449 / 50000000],
        B' := 4501 / 8,
        cert := { m := 1125, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (779 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (887 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((7, 6), .pdd (369 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (463 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (279 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (651 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (741 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (249 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (66) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (829 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (499 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (116) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (444 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (148) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (178) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (155) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (287) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 21370000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000, 83 / 800, 121 / 1000, 141 / 1000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 12917 / 5000000, 37863 / 10000000, 10097 / 2000000, 33657 / 5000000, 89753 / 10000000, 119671 / 10000000, 79781 / 5000000, 851 / 40000],
        B' := 21427 / 40,
        cert := { m := 1071, r := 7 / 20, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (254 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (51) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (517 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (263 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (569 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 4), .pdd (764) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (641) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (606) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (598) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (600) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (1210) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1020) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (959) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (946) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 3), .pdd (2500) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (1760) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (1470) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (1390) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 897260000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000, 83 / 800, 121 / 1000, 141 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 12917 / 5000000, 37863 / 10000000, 10097 / 2000000, 33657 / 5000000, 89753 / 10000000, 119671 / 10000000, 79781 / 5000000, 851 / 40000],
        B' := 13122 / 25,
        cert := { m := 1049, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (27 / 10) { m := 1071, r := 0, t := 1 } 536 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r5 = true := by
  decide +kernel

def chain_17_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 15662 / 25,
        cert := { m := 1252, r := 24 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 122479 / 200,
        cert := { m := 1224, r := 79 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 23407 / 40,
        cert := { m := 1170, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000, 51 / 500, 239 / 2000],
        ds := [4271 / 100000000, 1853 / 2500000, 202479 / 100000000, 278857 / 100000000, 37181 / 10000000, 495747 / 100000000, 165249 / 25000000, 55083 / 6250000, 235021 / 20000000, 1566807 / 100000000],
        B' := 108753 / 200,
        cert := { m := 1087, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (249 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (59 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (137 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (151 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (177 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (107 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (127 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (293 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (153 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (179 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (513 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (297 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (487 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (294 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (344 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (416 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (493 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (348 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (436 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (105) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (124) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (156) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (220) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (195) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (244) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (294) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1822900000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000, 83 / 800, 121 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 12917 / 5000000, 38093 / 10000000, 50791 / 10000000, 33861 / 5000000, 11287 / 1250000, 24079 / 2000000, 160527 / 10000000],
        B' := 104613 / 200,
        cert := { m := 1046, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 15), .pdd (327 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (853 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (106 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (43 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (219 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 4), .pdd (3440) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (2130) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (1650) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (1410) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (1270) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (5440) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (3380) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (2610) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (2230) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r6 = true := by
  decide +kernel

def chain_17_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 116983 / 200,
        cert := { m := 1169, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000, 51 / 500],
        ds := [4271 / 100000000, 85719 / 100000000, 4179 / 2000000, 1393 / 500000, 37167 / 10000000, 12389 / 2500000, 660747 / 100000000, 880997 / 100000000, 1174663 / 100000000],
        B' := 13302 / 25,
        cert := { m := 1064, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (54 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (127 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (82 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (151 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (191 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (231 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (136 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (153 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (193 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (234 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (551 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (587 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (90) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (106) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (316 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (402 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (105) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (133) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (113) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (144) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (237) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 359980000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000, 83 / 800],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 12917 / 5000000, 38659 / 10000000, 25773 / 5000000, 68729 / 10000000, 91639 / 10000000, 61093 / 5000000],
        B' := 12811 / 25,
        cert := { m := 1024, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (123 / 50) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (627 / 100) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 4), .pdd (745) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 5), .pdd (684) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 6), .pdd (667) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 7), .pdd (712) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 8), .pdd (768) { m := 1064, r := 0, t := 1 } 533 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r7 = true := by
  decide +kernel

def chain_17_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 55183 / 100,
        cert := { m := 1103, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500, 353 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 12917 / 5000000, 39147 / 10000000, 52197 / 10000000, 17399 / 2500000, 18559 / 2000000],
        B' := 101619 / 200,
        cert := { m := 1016, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (221 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (439 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (899 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (923 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (949 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (175) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (178) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (182) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (187) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (192) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (337) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (336) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (341) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (349) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (359) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (630) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (603) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (601) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (611) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (625) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r8 = true := by
  decide +kernel

def chain_17_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 19 / 500, 197 / 4000, 49 / 800, 37 / 500],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 297787 / 100000000, 7941 / 2000000, 2647 / 500000, 705867 / 100000000],
        B' := 102289 / 200,
        cert := { m := 1022, r := 89 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (959 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (66 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (151 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (49 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (263 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (339 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (417 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (248 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (288 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (37) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (253 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (651 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (801 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (953 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r9 = true := by
  decide +kernel

def chain_17_G_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 23537 / 40,
    cert := { m := 1176, r := 17 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000, 49 / 800],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 12917 / 5000000, 19629 / 5000000, 26517 / 5000000],
        B' := 102013 / 200,
        cert := { m := 1020, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (251 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (271 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (40) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (224 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (247 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (269 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (581 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (81) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (453 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (999 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (109) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (118) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r10 = true := by
  decide +kernel

def chain_17_G_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 12007 / 20,
    cert := { m := 1200, r := 7 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 19 / 500, 197 / 4000],
        ds := [4899 / 100000000, 29397 / 25000000, 195023 / 100000000, 260031 / 100000000, 78517 / 20000000],
        B' := 107739 / 200,
        cert := { m := 1077, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 7), .pdd (261 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 8), .pdd (154 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (177 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (399 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (443 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 29883000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 19 / 500, 197 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 12917 / 5000000, 19629 / 5000000],
        B' := 104681 / 200,
        cert := { m := 1046, r := 81 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (37 / 2) { m := 1077, r := 0, t := 1 } 539 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w29_16 chain_17_G_i0_r11 = true := by
  decide +kernel

def caps_17_w17_8_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (151, 4000), (39, 800), (121, 2000), (293, 4000), (87, 1000), (41, 400), (239, 2000), (139, 1000), (647, 4000), (189, 1000), (893, 4000), (27, 100), (0, 1)]
def caps_17_w17_8 : List ℚ := ratCapsToList caps_17_w17_8_pairs
theorem caps_17_w17_8_ok : checkRatCapsNatDyadic 17 2048 17 8 caps_17_w17_8_pairs = true := by
  decide +kernel

def chain_17_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 241026000 / 38413,
  Dcell := 2085,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 65453 / 100,
    cert := { m := 1309, r := 3 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63959 / 100,
        cert := { m := 1279, r := 9 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 126663 / 200,
        cert := { m := 1266, r := 63 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 24837 / 40,
        cert := { m := 1241, r := 17 / 20, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 24339 / 40,
        cert := { m := 1216, r := 19 / 20, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 120967 / 200,
        cert := { m := 1209, r := 67 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 19 / 400, 121 / 2000, 69 / 1000, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 120479 / 200,
        cert := { m := 1204, r := 79 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (857 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (249 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (154 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (2023 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (231 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 39 / 800, 121 / 2000, 73 / 1000, 157 / 2000, 101 / 1000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 118321 / 200,
        cert := { m := 1183, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (911 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (163 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (36) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (221 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (105 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (647 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (889 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (115) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 51 / 500, 53 / 500, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 1506449 / 50000000],
        B' := 112521 / 200,
        cert := { m := 1125, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (393 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (179 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((7, 6), .pdd (189 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (95 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (286 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (667 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (76) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (259 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (687 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (863 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (104) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (121) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (444 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (148) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (178) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (155) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (287) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 21370000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 41 / 400, 239 / 2000, 139 / 1000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 25077 / 10000000, 36753 / 10000000, 12251 / 2500000, 65339 / 10000000, 87119 / 10000000, 116159 / 10000000, 154879 / 10000000, 103253 / 5000000],
        B' := 13442 / 25,
        cert := { m := 1075, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 4), .pdd (794) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (666) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (629) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (621) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (624) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (1260) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1060) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1000) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (988) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 3), .pdd (2640) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (1860) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (1560) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (1470) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1138600000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 41 / 400, 239 / 2000, 139 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 36753 / 10000000, 12251 / 2500000, 65339 / 10000000, 87119 / 10000000, 116159 / 10000000, 154879 / 10000000, 103253 / 5000000],
        B' := 13172 / 25,
        cert := { m := 1053, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (299 / 100) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i1_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r5 = true := by
  decide +kernel

def chain_17_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 15662 / 25,
        cert := { m := 1252, r := 24 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 122479 / 200,
        cert := { m := 1224, r := 79 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 23407 / 40,
        cert := { m := 1170, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 51 / 500, 239 / 2000],
        ds := [4271 / 100000000, 1853 / 2500000, 202479 / 100000000, 278857 / 100000000, 37181 / 10000000, 495747 / 100000000, 165249 / 25000000, 55083 / 6250000, 235021 / 20000000, 1566807 / 100000000],
        B' := 108753 / 200,
        cert := { m := 1087, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (119 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (69 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (78 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (109 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (129 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (299 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (157 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (367 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (527 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (499 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (603 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (141 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (853 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (362 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (907 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (110) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (155) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (124) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (156) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (220) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (195) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (244) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (294) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1822900000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 41 / 400, 239 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 18553 / 5000000, 1979 / 400000, 65967 / 10000000, 87957 / 10000000, 29319 / 2500000, 156369 / 10000000],
        B' := 26233 / 50,
        cert := { m := 1049, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 15), .pdd (327 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (853 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (106 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (43 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (219 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 4), .pdd (3570) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (2220) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (1710) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (1470) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (1320) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r6 = true := by
  decide +kernel

def chain_17_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 116983 / 200,
        cert := { m := 1169, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 51 / 500],
        ds := [4271 / 100000000, 85719 / 100000000, 25713 / 12500000, 8571 / 3125000, 46557 / 12500000, 15519 / 3125000, 5173 / 781250, 882859 / 100000000, 588573 / 50000000],
        B' := 26613 / 50,
        cert := { m := 1064, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (109 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (83 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (97 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (277 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (159 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (157 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (481 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (65) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (461 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (301 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (761 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (461 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (108) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (329 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (837 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (109) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (138) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (168) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (113) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (144) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (237) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 367530000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000, 41 / 400],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 37669 / 10000000, 25113 / 5000000, 8371 / 1250000, 89291 / 10000000, 23811 / 2000000],
        B' := 102759 / 200,
        cert := { m := 1027, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (62 / 25) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (317 / 50) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 4), .pdd (805) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 5), .pdd (732) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 6), .pdd (710) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 7), .pdd (754) { m := 1064, r := 0, t := 1 } 533 0 0 1),
        ((9, 8), .pdd (811) { m := 1064, r := 0, t := 1 } 533 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r7 = true := by
  decide +kernel

def chain_17_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 55183 / 100,
        cert := { m := 1103, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000, 87 / 1000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 25077 / 10000000, 4739 / 1250000, 1011 / 200000, 67401 / 10000000, 22467 / 2500000],
        B' := 12736 / 25,
        cert := { m := 1018, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (211 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (223 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (447 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (183 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (483 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (180) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (182) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (187) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (192) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (197) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (345) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (345) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (350) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (358) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (368) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (656) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (627) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (626) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (636) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (651) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r8 = true := by
  decide +kernel

def chain_17_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 151 / 4000, 39 / 800, 121 / 2000, 293 / 4000],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 72743 / 25000000, 387963 / 100000000, 129321 / 25000000, 689713 / 100000000],
        B' := 102447 / 200,
        cert := { m := 1024, r := 47 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (242 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (23 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (29) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (27) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (174 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (214 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (509 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (591 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (379 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (667 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (821 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (977 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r9 = true := by
  decide +kernel

def chain_17_G_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 1904012015661200 / 4289,
  Dcell := 16470692177,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 115767 / 200,
    cert := { m := 1157, r := 67 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800, 121 / 2000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 25077 / 10000000, 4757 / 1250000, 25671 / 5000000],
        B' := 50127 / 100,
        cert := { m := 1002, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (116 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (273 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (228 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (503 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (274 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (296 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (831 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (93) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (103) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (112) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (121) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r10 = true := by
  decide +kernel

def chain_17_G_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 1980915606581187400 / 1383,
  Dcell := 34271896307633,
  W_lo := 29 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 14769 / 25,
    cert := { m := 1181, r := 13 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 151 / 4000, 39 / 800],
        ds := [4899 / 100000000, 29397 / 25000000, 5993 / 3125000, 127851 / 50000000, 380561 / 100000000],
        B' := 105931 / 200,
        cert := { m := 1059, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (83 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (94 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (114 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (157 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (203 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (451 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 31880000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 39 / 800],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 4757 / 1250000],
        B' := 102867 / 200,
        cert := { m := 1028, r := 67 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (218 / 25) { m := 1059, r := 0, t := 1 } 530 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i1_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_8 chain_17_G_i1_r11 = true := by
  decide +kernel

def caps_17_w5_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (6, 125), (239, 4000), (289, 4000), (43, 500), (101, 1000), (59, 500), (137, 1000), (319, 2000), (149, 800), (881, 4000), (1067, 4000), (0, 1)]
def caps_17_w5_2 : List ℚ := ratCapsToList caps_17_w5_2_pairs
theorem caps_17_w5_2_ok : checkRatCapsNatDyadic 17 2048 5 2 caps_17_w5_2_pairs = true := by
  decide +kernel

def chain_17_G_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 120513000 / 22897,
  Dcell := 2085,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16326 / 25,
    cert := { m := 1306, r := 2 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 127619 / 200,
        cert := { m := 1276, r := 19 / 100, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 25273 / 40,
        cert := { m := 1263, r := 13 / 20, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 123887 / 200,
        cert := { m := 1238, r := 87 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 30349 / 50,
        cert := { m := 1213, r := 24 / 25, t := 8 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 30167 / 50,
        cert := { m := 1206, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 19 / 400, 239 / 4000, 69 / 1000, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 6009 / 10,
        cert := { m := 1201, r := 4 / 5, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (857 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (131 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (86 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (213 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (128 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (2023 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (231 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 6 / 125, 239 / 4000, 289 / 4000, 157 / 2000, 101 / 1000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 59011 / 100,
        cert := { m := 1180, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (234 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (23 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (137 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (143 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (369 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (453 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (269 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (647 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (889 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (115) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 53 / 500, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 1506449 / 50000000],
        B' := 56111 / 100,
        cert := { m := 1122, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (226 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((8, 5), .pdd (107 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (709 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (891 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (107) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (125) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (155) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (287) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 21370000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500, 137 / 1000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 17829 / 5000000, 5943 / 1250000, 1981 / 312500, 84523 / 10000000, 56349 / 5000000, 30053 / 2000000, 100177 / 5000000],
        B' := 107649 / 200,
        cert := { m := 1076, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((10, 4), .pdd (1320) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1110) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1050) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (1030) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1450600000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500, 137 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17829 / 5000000, 5943 / 1250000, 1981 / 312500, 84523 / 10000000, 56349 / 5000000, 30053 / 2000000, 100177 / 5000000],
        B' := 105489 / 200,
        cert := { m := 1054, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (74 / 25) { m := 1076, r := 0, t := 1 } 539 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r5 = true := by
  decide +kernel

def chain_17_G_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64759 / 100,
    cert := { m := 1295, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 15662 / 25,
        cert := { m := 1252, r := 24 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 122479 / 200,
        cert := { m := 1224, r := 79 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 23407 / 40,
        cert := { m := 1170, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500],
        ds := [4271 / 100000000, 1853 / 2500000, 202479 / 100000000, 13577 / 5000000, 181027 / 50000000, 482739 / 100000000, 643653 / 100000000, 171641 / 20000000, 572137 / 50000000, 1525699 / 100000000],
        B' := 10907 / 20,
        cert := { m := 1090, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (37 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (112 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (53 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (307 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (323 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (377 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (228 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (541 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (125 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (517 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (312 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (729 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (441 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (105) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (374 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (937 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (113) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (132) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (160) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (160) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (194) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (226) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (159) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (203) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (255) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (308) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2195800000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500],
        ds := [2889 / 10000000, 2887 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 241 / 50000, 64267 / 10000000, 8569 / 1000000, 57127 / 5000000, 152339 / 10000000],
        B' := 10553 / 20,
        cert := { m := 1055, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 15), .pdd (327 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (163 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (833 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (201 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 273740000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 241 / 50000, 64267 / 10000000, 8569 / 1000000, 57127 / 5000000, 152339 / 10000000],
        B' := 105261 / 200,
        cert := { m := 1052, r := 61 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (189 / 100) { m := 1055, r := 0, t := 1 } 528 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r6 = true := by
  decide +kernel

def chain_17_G_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 116983 / 200,
        cert := { m := 1169, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000],
        ds := [4271 / 100000000, 85719 / 100000000, 10113 / 5000000, 3371 / 1250000, 179787 / 50000000, 121827 / 25000000, 40609 / 6250000, 433163 / 50000000, 577551 / 50000000],
        B' := 106697 / 200,
        cert := { m := 1066, r := 97 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (121 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (57 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (161 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (407 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (58) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (667 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (477 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (623 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (787 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (477 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (112) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (679 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (113) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (143) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (173) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (116) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (148) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (193) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (244) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 424710000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 4873 / 1000000, 32487 / 5000000, 10829 / 1250000, 11551 / 1000000],
        B' := 51549 / 100,
        cert := { m := 1030, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (66 / 25) { m := 1066, r := 0, t := 1 } 534 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (341 / 50) { m := 1066, r := 0, t := 1 } 534 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r7 = true := by
  decide +kernel

def chain_17_G_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 55183 / 100,
        cert := { m := 1103, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 24769 / 5000000, 66051 / 10000000, 88069 / 10000000],
        B' := 20427 / 40,
        cert := { m := 1021, r := 7 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (213 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (219 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (919 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (94) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (193 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (993 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (184) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (187) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (192) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (197) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (202) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (357) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (356) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (362) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (370) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (380) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (677) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (648) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (647) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (657) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (672) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r8 = true := by
  decide +kernel

def chain_17_G_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 140997 / 50000000, 46999 / 12500000, 501323 / 100000000, 668431 / 100000000],
        B' := 5133 / 10,
        cert := { m := 1026, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (27 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (35 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (108 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (128 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (297 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (277 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (357 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (523 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (303 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (196 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (69) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (849 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r9 = true := by
  decide +kernel

def chain_17_G_i2_r10 : WIntervalChainRat := {
  r := 10,
  X := 1904012015661200 / 5113,
  Dcell := 16470692177,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 115469 / 200,
    cert := { m := 1154, r := 69 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 17953 / 5000000, 50637 / 10000000],
        B' := 100129 / 200,
        cert := { m := 1001, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (138 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (234 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (258 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (563 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (304 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (427 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (477 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (105) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (115) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (124) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r10 = true := by
  decide +kernel

def chain_17_G_i2_r11 : WIntervalChainRat := {
  r := 11,
  X := 116524447445952200 / 97,
  Dcell := 34271896307633,
  W_lo := 17 / 8,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 29463 / 50,
    cert := { m := 1178, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 3 / 80, 6 / 125],
        ds := [4899 / 100000000, 29397 / 25000000, 23569 / 12500000, 251403 / 100000000, 44883 / 12500000],
        B' := 26447 / 50,
        cert := { m := 1057, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (161 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (463 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 34954000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000],
        B' := 51359 / 100,
        cert := { m := 1027, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (803 / 100) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w5_2 chain_17_G_i2_r11 = true := by
  decide +kernel

def caps_17_w11_4_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (191, 4000), (237, 4000), (287, 4000), (341, 4000), (401, 4000), (117, 1000), (17, 125), (633, 4000), (739, 4000), (7, 32), (53, 200), (0, 1)]
def caps_17_w11_4 : List ℚ := ratCapsToList caps_17_w11_4_pairs
theorem caps_17_w11_4_ok : checkRatCapsNatDyadic 17 2048 11 4 caps_17_w11_4_pairs = true := by
  decide +kernel

def chain_17_G_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 241026000 / 54977,
  Dcell := 2085,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 130297 / 200,
    cert := { m := 1302, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 31827 / 50,
        cert := { m := 1273, r := 2 / 25, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 63027 / 100,
        cert := { m := 1260, r := 27 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 15447 / 25,
        cert := { m := 1235, r := 19 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 60543 / 100,
        cert := { m := 1210, r := 43 / 50, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 120357 / 200,
        cert := { m := 1203, r := 57 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 19 / 400, 237 / 4000, 69 / 1000, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 119869 / 200,
        cert := { m := 1198, r := 69 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (857 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (35 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (217 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (26) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (161 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (2023 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (231 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 191 / 4000, 237 / 4000, 287 / 4000, 157 / 2000, 401 / 4000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 117711 / 200,
        cert := { m := 1177, r := 11 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (189 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (69 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (169 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (106 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (291 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (461 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (274 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (441 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (911 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (117) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 53 / 500, 17 / 125],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 2903709 / 100000000],
        B' := 55987 / 100,
        cert := { m := 1119, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (226 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((8, 5), .pdd (549 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (727 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (913 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (110) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (160) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (222) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (295) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 22174000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000, 17 / 125],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 34949 / 10000000, 46807 / 10000000, 6241 / 1000000, 41607 / 5000000, 13869 / 1250000, 4623 / 312500, 197249 / 10000000],
        B' := 26883 / 50,
        cert := { m := 1075, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (116 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (527 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (51 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (111 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (119 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((10, 4), .pdd (1320) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1060) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (1050) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1625400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000, 17 / 125],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 46807 / 10000000, 6241 / 1000000, 41607 / 5000000, 13869 / 1250000, 4623 / 312500, 197249 / 10000000],
        B' := 26343 / 50,
        cert := { m := 1053, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (277 / 100) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((1, 15), .pdd (143 / 50) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i3_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r5 = true := by
  decide +kernel

def chain_17_G_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 219014400 / 1043,
  Dcell := 64416,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64619 / 100,
    cert := { m := 1292, r := 19 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 25003 / 40,
        cert := { m := 1250, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 61099 / 100,
        cert := { m := 1221, r := 49 / 50, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 58377 / 100,
        cert := { m := 1167, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000],
        ds := [4271 / 100000000, 1853 / 2500000, 100063 / 50000000, 53367 / 20000000, 17789 / 5000000, 237187 / 50000000, 632499 / 100000000, 843333 / 100000000, 224889 / 20000000, 74963 / 5000000],
        B' := 109017 / 200,
        cert := { m := 1090, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (187 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (134 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (192 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (232 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (55) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (637 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (105 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (127 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (897 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (106) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (383 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (96) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (116) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (164) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (164) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (198) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (232) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (164) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (210) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (263) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (317) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2510800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 1893 / 400000, 631 / 100000, 42067 / 5000000, 112179 / 10000000, 37393 / 2500000],
        B' := 21157 / 40,
        cert := { m := 1057, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (333 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (202 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (197 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 375140000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 1893 / 400000, 631 / 100000, 42067 / 5000000, 112179 / 10000000, 37393 / 2500000],
        B' := 52591 / 100,
        cert := { m := 1051, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (39 / 20) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i3_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r6 = true := by
  decide +kernel

def chain_17_G_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 63047 / 100,
    cert := { m := 1260, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 116983 / 200,
        cert := { m := 1169, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 199931 / 100000000, 10663 / 4000000, 177717 / 50000000, 479471 / 100000000, 127859 / 20000000, 426197 / 50000000, 568263 / 50000000],
        B' := 106867 / 200,
        cert := { m := 1068, r := 67 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (201 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (122 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (287 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (33) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (207 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (251 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (591 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (679 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (97 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (317 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (80) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (97) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (114) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (348 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (443 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (116) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (146) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (177) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (119) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (198) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (250) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 469180000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 23973 / 5000000, 63929 / 10000000, 85239 / 10000000, 28413 / 2500000],
        B' := 51627 / 100,
        cert := { m := 1032, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (69 / 25) { m := 1068, r := 0, t := 1 } 535 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (717 / 100) { m := 1068, r := 0, t := 1 } 535 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i3_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r7 = true := by
  decide +kernel

def chain_17_G_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 55183 / 100,
        cert := { m := 1103, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 48521 / 10000000, 12939 / 2000000, 86261 / 10000000],
        B' := 102287 / 200,
        cert := { m := 1022, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (213 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (219 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (927 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (949 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (487 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (191) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (195) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (200) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (363) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (363) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (368) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (377) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (387) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (694) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (664) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (663) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (673) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (689) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i3_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r8 = true := by
  decide +kernel

def chain_17_G_i3_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 277551 / 100000000, 92517 / 25000000, 30839 / 6250000, 657899 / 100000000],
        B' := 12846 / 25,
        cert := { m := 1027, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (27 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (177 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (217 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (259 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (30) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (141 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (363 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (447 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (266 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (617 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (399 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (273 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (351 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (432 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (103) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i3_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r9 = true := by
  decide +kernel

def chain_17_G_i3_r10 : WIntervalChainRat := {
  r := 10,
  X := 1904012015661200 / 6139,
  Dcell := 16470692177,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 57579 / 100,
    cert := { m := 1151, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 34949 / 10000000, 9843 / 2000000],
        B' := 99913 / 200,
        cert := { m := 999, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (138 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (473 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (521 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (284 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (307 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (869 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (971 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (107) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (117) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (126) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i3_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r10 = true := by
  decide +kernel

def chain_17_G_i3_r11 : WIntervalChainRat := {
  r := 11,
  X := 3961831213162374800 / 3959,
  Dcell := 34271896307633,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 58771 / 100,
    cert := { m := 1175, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 3 / 80, 191 / 4000],
        ds := [4899 / 100000000, 29397 / 25000000, 23569 / 12500000, 251403 / 100000000, 34949 / 10000000],
        B' := 105523 / 200,
        cert := { m := 1055, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (187 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (421 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (234 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 35912000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000],
        B' := 102453 / 200,
        cert := { m := 1024, r := 53 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (178 / 25) { m := 1055, r := 0, t := 1 } 528 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i3_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w11_4 chain_17_G_i3_r11 = true := by
  decide +kernel

def caps_17_w3_1_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (19, 400), (47, 800), (57, 800), (169, 2000), (199, 2000), (29, 250), (27, 200), (157, 1000), (367, 2000), (869, 4000), (527, 2000), (0, 1)]
def caps_17_w3_1 : List ℚ := ratCapsToList caps_17_w3_1_pairs
theorem caps_17_w3_1_ok : checkRatCapsNatDyadic 17 2048 3 1 caps_17_w3_1_pairs = true := by
  decide +kernel

def chain_17_G_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 80342000 / 20419,
  Dcell := 2085,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 130113 / 200,
    cert := { m := 1301, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 5085 / 8,
        cert := { m := 1271, r := 1 / 4, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 12587 / 20,
        cert := { m := 1258, r := 7 / 10, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 15424 / 25,
        cert := { m := 1233, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 60451 / 100,
        cert := { m := 1209, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 120173 / 200,
        cert := { m := 1201, r := 73 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 19 / 400, 47 / 800, 69 / 1000, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 23937 / 40,
        cert := { m := 1196, r := 17 / 20, t := 8 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (857 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (68 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (89 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (53 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (2023 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (231 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 19 / 400, 47 / 800, 57 / 800, 157 / 2000, 199 / 2000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 117527 / 200,
        cert := { m := 1175, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((7, 6), .pdd (108 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (191 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (469 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (557 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (451 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (339 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (466 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 53 / 500, 27 / 200],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 69883 / 2500000],
        B' := 22371 / 40,
        cert := { m := 1118, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (226 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((8, 5), .pdd (281 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (468 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (113) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (164) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (229) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (303) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 23033000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250, 27 / 200],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 8499 / 2500000, 46093 / 10000000, 30729 / 5000000, 16389 / 2000000, 5463 / 500000, 145681 / 10000000, 97121 / 5000000],
        B' := 13444 / 25,
        cert := { m := 1075, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (123 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (523 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (59 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((10, 4), .pdd (1330) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1130) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1070) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (1060) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1832400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250, 27 / 200],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 46093 / 10000000, 30729 / 5000000, 16389 / 2000000, 5463 / 500000, 145681 / 10000000, 97121 / 5000000],
        B' := 13174 / 25,
        cert := { m := 1053, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (68 / 25) { m := 1075, r := 0, t := 1 } 538 1 2 10),
        ((1, 15), .pdd (141 / 50) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i4_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r5 = true := by
  decide +kernel

def chain_17_G_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 2482163200 / 13171,
  Dcell := 64416,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 64527 / 100,
    cert := { m := 1290, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 124831 / 200,
        cert := { m := 1248, r := 31 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 61007 / 100,
        cert := { m := 1220, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 11657 / 20,
        cert := { m := 1165, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250],
        ds := [4271 / 100000000, 1853 / 2500000, 19667 / 10000000, 262227 / 100000000, 87409 / 25000000, 233091 / 50000000, 621577 / 100000000, 82877 / 10000000, 1105027 / 100000000, 147337 / 10000000],
        B' := 10907 / 20,
        cert := { m := 1090, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (94 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (114 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (27) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (167 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (473 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (56) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (324 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (107 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (129 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (151 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (913 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (108) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (393 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (492 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (119) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (139) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (168) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (134) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (168) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (203) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (237) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (169) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (216) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (271) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (327) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2886300000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 5807 / 1250000, 30971 / 5000000, 8259 / 1000000, 110121 / 10000000, 146829 / 10000000],
        B' := 21161 / 40,
        cert := { m := 1058, r := 1 / 20, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (81 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (381 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (783 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (37 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 423080000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 5807 / 1250000, 30971 / 5000000, 8259 / 1000000, 110121 / 10000000, 146829 / 10000000],
        B' := 52601 / 100,
        cert := { m := 1052, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (191 / 100) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i4_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r6 = true := by
  decide +kernel

def chain_17_G_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 10154304000 / 2317,
  Dcell := 966240,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 62977 / 100,
    cert := { m := 1259, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 116843 / 200,
        cert := { m := 1168, r := 43 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000],
        ds := [4271 / 100000000, 85719 / 100000000, 39523 / 20000000, 263487 / 100000000, 87829 / 25000000, 29481 / 6250000, 628929 / 100000000, 209643 / 25000000, 69881 / 6250000],
        B' := 106897 / 200,
        cert := { m := 1068, r := 97 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (29) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (333 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (167 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (211 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (511 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (601 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (691 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (493 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (322 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (407 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (987 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (116) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (713 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (454 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (119) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (150) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (182) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (122) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (155) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (203) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (256) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 518710000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 47169 / 10000000, 15723 / 2500000, 5241 / 625000, 111809 / 10000000],
        B' := 12909 / 25,
        cert := { m := 1032, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (273 / 100) { m := 1068, r := 0, t := 1 } 535 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (709 / 100) { m := 1068, r := 0, t := 1 } 535 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i4_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r7 = true := by
  decide +kernel

def chain_17_G_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 55183 / 100,
        cert := { m := 1103, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 23757 / 5000000, 63353 / 10000000, 84471 / 10000000],
        B' := 102441 / 200,
        cert := { m := 1024, r := 41 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (213 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (219 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (468 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (957 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (983 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (191) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (194) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (199) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (204) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (210) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (370) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (369) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (375) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (383) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (394) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (711) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (681) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (679) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (690) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (706) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i4_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r8 = true := by
  decide +kernel

def chain_17_G_i4_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 3 / 80, 19 / 400, 47 / 800, 57 / 800],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 68133 / 25000000, 22711 / 6250000, 242251 / 50000000, 129987 / 20000000],
        B' := 51441 / 100,
        cert := { m := 1028, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (27 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (89 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (219 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (261 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (303 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (287 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (37) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (91 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (271 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (314 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (203 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (111 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (357 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (879 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (105) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i4_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r9 = true := by
  decide +kernel

def chain_17_G_i4_r10 : WIntervalChainRat := {
  r := 10,
  X := 47600300391530 / 171,
  Dcell := 16470692177,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 57487 / 100,
    cert := { m := 1149, r := 37 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 8499 / 2500000, 47807 / 10000000],
        B' := 3993 / 8,
        cert := { m := 998, r := 1 / 4, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (138 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (477 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (263 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (573 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (619 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (442 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (989 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (109) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (119) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i4_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r10 = true := by
  decide +kernel

def chain_17_G_i4_r11 : WIntervalChainRat := {
  r := 11,
  X := 990457803290593700 / 1103,
  Dcell := 34271896307633,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 58679 / 100,
    cert := { m := 1173, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 3 / 80, 19 / 400],
        ds := [4899 / 100000000, 29397 / 25000000, 23569 / 12500000, 251403 / 100000000, 169983 / 50000000],
        B' := 52693 / 100,
        cert := { m := 1053, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (377 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (85 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i4_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w3_1 chain_17_G_i4_r11 = true := by
  decide +kernel

def caps_17_w7_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (189, 4000), (29, 500), (281, 4000), (167, 2000), (393, 4000), (229, 2000), (533, 4000), (31, 200), (29, 160), (859, 4000), (1043, 4000), (0, 1)]
def caps_17_w7_2 : List ℚ := ratCapsToList caps_17_w7_2_pairs
theorem caps_17_w7_2_ok : checkRatCapsNatDyadic 17 2048 7 2 caps_17_w7_2_pairs = true := by
  decide +kernel

def chain_17_G_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 40171000 / 12057,
  Dcell := 2085,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 12983 / 20,
    cert := { m := 1298, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63421 / 100,
        cert := { m := 1268, r := 21 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 125587 / 200,
        cert := { m := 1255, r := 87 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 123109 / 200,
        cert := { m := 1231, r := 9 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 120619 / 200,
        cert := { m := 1206, r := 19 / 100, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 119891 / 200,
        cert := { m := 1198, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 189 / 4000, 29 / 500, 69 / 1000, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 119403 / 200,
        cert := { m := 1194, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (173 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (54 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (14) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (136 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (337 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (2023 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (371 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (231 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 189 / 4000, 29 / 500, 281 / 4000, 157 / 2000, 393 / 4000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 23449 / 40,
        cert := { m := 1172, r := 9 / 20, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((7, 6), .pdd (223 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (307 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (79 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (243 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (577 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (47) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (353 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (97) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (125) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 53 / 500, 533 / 4000],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 651891 / 25000000],
        B' := 111691 / 200,
        cert := { m := 1116, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (226 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((8, 5), .pdd (581 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (77) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (484 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (117) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (173) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (241) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (319) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 24692000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 33049 / 10000000, 44807 / 10000000, 59743 / 10000000, 39829 / 5000000, 106211 / 10000000, 28323 / 2000000, 9441 / 500000],
        B' := 53803 / 100,
        cert := { m := 1076, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (103 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (989 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((10, 4), .pdd (1320) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1130) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1080) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (1080) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2233800000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000],
        ds := [2889 / 10000000, 2887 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 44807 / 10000000, 59743 / 10000000, 39829 / 5000000, 106211 / 10000000, 28323 / 2000000, 9441 / 500000],
        B' := 21143 / 40,
        cert := { m := 1057, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (277 / 100) { m := 1076, r := 0, t := 1 } 539 2 485 1000),
        ((1, 15), .pdd (287 / 100) { m := 1076, r := 0, t := 1 } 539 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 734370000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 44807 / 10000000, 59743 / 10000000, 39829 / 5000000, 106211 / 10000000, 28323 / 2000000, 9441 / 500000],
        B' := 52723 / 100,
        cert := { m := 1054, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (83 / 50) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i5_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r5 = true := by
  decide +kernel

def chain_17_G_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 7446489600 / 43627,
  Dcell := 64416,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 25777 / 40,
    cert := { m := 1288, r := 17 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 62331 / 100,
        cert := { m := 1246, r := 31 / 50, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 60923 / 100,
        cert := { m := 1218, r := 23 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 116401 / 200,
        cert := { m := 1164, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000],
        ds := [4271 / 100000000, 1853 / 2500000, 95771 / 50000000, 25539 / 10000000, 8513 / 2500000, 454027 / 100000000, 60537 / 10000000, 20179 / 2500000, 538107 / 50000000, 1434953 / 100000000],
        B' := 109261 / 200,
        cert := { m := 1092, r := 61 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (273 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (63 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (343 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (401 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (243 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (288 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (333 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (553 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (334 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (781 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (189 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (112) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (406 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (102) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (144) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (140) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (175) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (211) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (247) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (176) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (226) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (283) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (342) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3565500000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 45121 / 10000000, 30081 / 5000000, 10027 / 1250000, 21391 / 2000000, 142607 / 10000000],
        B' := 105933 / 200,
        cert := { m := 1059, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (311 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (723 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (373 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (87 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (179 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (37 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 503520000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 45121 / 10000000, 30081 / 5000000, 10027 / 1250000, 21391 / 2000000, 142607 / 10000000],
        B' := 10533 / 20,
        cert := { m := 1053, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (193 / 100) { m := 1059, r := 0, t := 1 } 530 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i5_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r6 = true := by
  decide +kernel

def chain_17_G_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 111697344000 / 28141,
  Dcell := 966240,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 25157 / 40,
    cert := { m := 1257, r := 17 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 4667 / 8,
        cert := { m := 1166, r := 3 / 4, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 193627 / 100000000, 25817 / 10000000, 344227 / 100000000, 45897 / 10000000, 611961 / 100000000, 815949 / 100000000, 1087933 / 100000000],
        B' := 107019 / 200,
        cert := { m := 1070, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (249 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (293 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (343 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (105 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (309 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (71) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (511 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (667 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (843 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (102) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (369 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (155) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (127) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (162) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (211) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (267) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 615170000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 11313 / 2500000, 478 / 78125, 81579 / 10000000, 27193 / 2500000],
        B' := 103363 / 200,
        cert := { m := 1033, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (69 / 25) { m := 1070, r := 0, t := 1 } 536 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (717 / 100) { m := 1070, r := 0, t := 1 } 536 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i5_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r7 = true := by
  decide +kernel

def chain_17_G_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 30747 / 50,
    cert := { m := 1229, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 55183 / 100,
        cert := { m := 1103, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 11313 / 2500000, 61849 / 10000000, 41233 / 5000000],
        B' := 51327 / 100,
        cert := { m := 1026, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (213 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (219 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (472 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (483 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (496 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (102) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (196) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (199) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (204) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (209) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (215) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (383) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (382) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (388) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (397) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (407) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (736) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (704) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (702) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (713) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (730) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i5_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r8 = true := by
  decide +kernel

def chain_17_G_i5_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 264013 / 100000000, 176009 / 50000000, 234679 / 50000000, 314181 / 50000000],
        B' := 103101 / 200,
        cert := { m := 1031, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (27 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (132 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (153 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (59 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (38) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (234 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (278 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (129 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (42) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (115 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (739 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (91) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (108) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i5_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r9 = true := by
  decide +kernel

def chain_17_G_i5_r10 : WIntervalChainRat := {
  r := 10,
  X := 119000750978825 / 472,
  Dcell := 16470692177,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 22961 / 40,
    cert := { m := 1148, r := 1 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 33049 / 10000000, 11313 / 2500000],
        B' := 49899 / 100,
        cert := { m := 997, r := 49 / 50, t := 8 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (138 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (481 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (579 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (125 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (909 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (102) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (112) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (122) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (132) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i5_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r10 = true := by
  decide +kernel

def chain_17_G_i5_r11 : WIntervalChainRat := {
  r := 11,
  X := 3961831213162374800 / 4871,
  Dcell := 34271896307633,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 11719 / 20,
    cert := { m := 1171, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [4899 / 100000000, 29397 / 25000000, 37481 / 20000000, 124937 / 50000000, 166583 / 50000000],
        B' := 105273 / 200,
        cert := { m := 1052, r := 73 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (331 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (381 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (429 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (238 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i5_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w7_2 chain_17_G_i5_r11 = true := by
  decide +kernel

def caps_17_w9_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (189, 4000), (23, 400), (11, 160), (327, 4000), (12, 125), (449, 4000), (261, 2000), (19, 125), (89, 500), (169, 800), (257, 1000), (0, 1)]
def caps_17_w9_2 : List ℚ := ratCapsToList caps_17_w9_2_pairs
theorem caps_17_w9_2_ok : checkRatCapsNatDyadic 17 2048 9 2 caps_17_w9_2_pairs = true := by
  decide +kernel

def chain_17_G_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 16068400 / 7271,
  Dcell := 2085,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 32283 / 50,
    cert := { m := 1291, r := 8 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 15768 / 25,
        cert := { m := 1261, r := 11 / 25, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 124889 / 200,
        cert := { m := 1248, r := 89 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 122411 / 200,
        cert := { m := 1224, r := 11 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 119921 / 200,
        cert := { m := 1199, r := 21 / 100, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 119193 / 200,
        cert := { m := 1191, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 11 / 160, 157 / 2000, 191 / 2000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 23741 / 40,
        cert := { m := 1187, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (173 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (54 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (71 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (231 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (277 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (343 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (143 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (233 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (279 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (433 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (939 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (123) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 189 / 4000, 23 / 400, 11 / 160, 157 / 2000, 12 / 125, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 116547 / 200,
        cert := { m := 1165, r := 47 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((9, 5), .pdd (101 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (759 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (104) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (134) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 53 / 500, 261 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 579367 / 25000000],
        B' := 111193 / 200,
        cert := { m := 1111, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (226 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((8, 5), .pdd (617 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (817 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (103) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (124) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (144) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (187) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (261) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (345) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 27783000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 12037 / 5000000, 32099 / 10000000, 42799 / 10000000, 28533 / 5000000, 76089 / 10000000, 101453 / 10000000, 135271 / 10000000, 90181 / 5000000],
        B' := 107443 / 200,
        cert := { m := 1074, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (439 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (471 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (503 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (191 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (52 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((10, 4), .pdd (1290) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1130) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1090) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (1100) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3059500000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 12037 / 5000000, 32099 / 10000000, 42799 / 10000000, 28533 / 5000000, 76089 / 10000000, 101453 / 10000000, 135271 / 10000000, 90181 / 5000000],
        B' := 52943 / 100,
        cert := { m := 1058, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 50) { m := 1074, r := 0, t := 1 } 538 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 1224300000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 12037 / 5000000, 32099 / 10000000, 42799 / 10000000, 28533 / 5000000, 76089 / 10000000, 101453 / 10000000, 135271 / 10000000, 90181 / 5000000],
        B' := 105283 / 200,
        cert := { m := 1052, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (159 / 100) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i6_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r5 = true := by
  decide +kernel

def chain_17_G_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 438028800 / 3211,
  Dcell := 64416,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 16063 / 25,
    cert := { m := 1285, r := 1 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 124281 / 200,
        cert := { m := 1242, r := 81 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 24293 / 40,
        cert := { m := 1214, r := 13 / 20, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 5801 / 10,
        cert := { m := 1160, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000],
        ds := [4271 / 100000000, 1853 / 2500000, 7359 / 4000000, 2453 / 1000000, 327067 / 100000000, 43609 / 10000000, 290727 / 50000000, 775273 / 100000000, 516849 / 50000000, 172283 / 12500000],
        B' := 27357 / 50,
        cert := { m := 1094, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (273 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (63 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (35) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (409 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (293 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (339 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (583 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (412 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (498 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (118) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (431 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (108) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (130) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (184) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (150) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (188) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (227) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (266) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (189) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (242) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (304) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (367) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4922300000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000],
        ds := [1959 / 10000000, 6239 / 5000000, 437 / 250000, 24237 / 10000000, 8079 / 2500000, 43089 / 10000000, 57453 / 10000000, 19151 / 2500000, 102139 / 10000000, 68093 / 5000000],
        B' := 53091 / 100,
        cert := { m := 1061, r := 41 / 50, t := 8 }
      },
      closures := [
        ((1, 15), .pdd (299 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (667 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (82 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (171 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 729670000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 24237 / 10000000, 8079 / 2500000, 43089 / 10000000, 57453 / 10000000, 19151 / 2500000, 102139 / 10000000, 68093 / 5000000],
        B' := 21077 / 40,
        cert := { m := 1053, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (49 / 25) { m := 1061, r := 0, t := 1 } 531 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i6_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r6 = true := by
  decide +kernel

def chain_17_G_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 22339468800 / 6707,
  Dcell := 966240,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 125487 / 200,
    cert := { m := 1254, r := 87 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 116377 / 200,
        cert := { m := 1163, r := 77 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125],
        ds := [4271 / 100000000, 85719 / 100000000, 184651 / 100000000, 123101 / 50000000, 32827 / 10000000, 218847 / 50000000, 583593 / 100000000, 194531 / 25000000, 1037499 / 100000000],
        B' := 21457 / 40,
        cert := { m := 1072, r := 17 / 20, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (249 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (293 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (349 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (441 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (107 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (629 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (723 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (269 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (703 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (444 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (108) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (127) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (783 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (997 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (130) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (164) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (199) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (227) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (287) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 857610000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 24241 / 10000000, 16161 / 5000000, 5387 / 1250000, 28731 / 5000000, 76953 / 10000000, 20521 / 2000000],
        B' := 103497 / 200,
        cert := { m := 1034, r := 97 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (71 / 25) { m := 1072, r := 0, t := 1 } 537 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (743 / 100) { m := 1072, r := 0, t := 1 } 537 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i6_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r7 = true := by
  decide +kernel

def chain_17_G_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 3140073434000 / 21631,
  Dcell := 27163265,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 122697 / 200,
    cert := { m := 1226, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 4403 / 8,
        cert := { m := 1100, r := 3 / 4, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 24241 / 10000000, 16161 / 5000000, 5387 / 1250000, 28731 / 5000000, 19563 / 2500000],
        B' := 102703 / 200,
        cert := { m := 1027, r := 3 / 100, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (213 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (219 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (472 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (483 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (496 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (102) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (200) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (203) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (208) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (213) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (219) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (403) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (403) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (409) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (418) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (430) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (780) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (747) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (745) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (757) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (774) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i6_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r8 = true := by
  decide +kernel

def chain_17_G_i6_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 118311 / 200,
    cert := { m := 1183, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160],
        ds := [4271 / 100000000, 68621 / 100000000, 187181 / 100000000, 251541 / 100000000, 83847 / 25000000, 27949 / 6250000, 298123 / 50000000],
        B' := 103437 / 200,
        cert := { m := 1034, r := 37 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (27 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (132 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (153 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (301 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (387 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (238 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (567 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (657 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (443 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (303 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (78) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (959 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (114) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i6_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r9 = true := by
  decide +kernel

def chain_17_G_i6_r10 : WIntervalChainRat := {
  r := 10,
  X := 9520060078306 / 45,
  Dcell := 16470692177,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 114507 / 200,
    cert := { m := 1145, r := 7 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 19919 / 40,
        cert := { m := 995, r := 19 / 20, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (138 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (481 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (579 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (125 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (185 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (103) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (114) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (124) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (134) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i6_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r10 = true := by
  decide +kernel

def chain_17_G_i6_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 1161,
  Dcell := 34271896307633,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 116891 / 200,
    cert := { m := 1168, r := 91 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [4899 / 100000000, 29397 / 25000000, 37481 / 20000000, 124937 / 50000000, 166583 / 50000000],
        B' := 4199 / 8,
        cert := { m := 1049, r := 3 / 4, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (331 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (381 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (429 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (238 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i6_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w9_2 chain_17_G_i6_r11 = true := by
  decide +kernel

def chain_17_G_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 48205200 / 46837,
  Dcell := 2085,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 127833 / 200,
    cert := { m := 1278, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1063400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 29 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 24969 / 40,
        cert := { m := 1248, r := 9 / 20, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (124 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (133 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (189 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (244 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (313 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (559 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 27 / 2000, 23 / 1000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 55169 / 50000000, 73559 / 50000000, 98079 / 50000000, 32693 / 12500000, 174363 / 50000000, 58121 / 12500000, 309979 / 50000000, 826611 / 100000000],
        B' := 12359 / 20,
        cert := { m := 1235, r := 9 / 10, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (108 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (152 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (799 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (871 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (88 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (207 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (77 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (313 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 87643000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 33 / 1000, 91 / 2000, 27 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 39 / 400],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 668733 / 50000000],
        B' := 15139 / 25,
        cert := { m := 1211, r := 3 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (371 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (669 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (837 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (223 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (437 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (227 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (39 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (118 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (419 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (131 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (216 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (931 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 20403000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 73 / 1000, 157 / 2000, 93 / 1000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 83101 / 100000000, 150513 / 100000000, 40137 / 20000000, 13379 / 5000000, 178387 / 50000000, 475699 / 100000000, 317133 / 50000000, 105711 / 12500000, 35237 / 3125000],
        B' := 59311 / 100,
        cert := { m := 1186, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (199 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (103 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (221 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (144 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (327 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (209 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (471 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (633 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (43) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (401 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (129) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (173 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (161) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 4715400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 43 / 1000, 113 / 2000, 63 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 58947 / 100,
        cert := { m := 1178, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (93 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (11 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (819 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (993 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (203 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (33 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (253 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (198 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (609 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (171 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (331 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (419 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (217 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (70) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (136) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (372 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (120) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (174) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 58703 / 100,
        cert := { m := 1174, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (13 / 4) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (173 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (54 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (16) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (71 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (231 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (277 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (343 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (289 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (47) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (563 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (451 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (349 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (979 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 1 / 50, 63 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 27 / 250],
        ds := [4271 / 100000000, 1989 / 6250000, 123887 / 100000000, 33413 / 20000000, 111377 / 50000000, 148503 / 50000000, 396009 / 100000000, 132003 / 25000000, 704017 / 100000000, 93869 / 10000000, 1251587 / 100000000],
        B' := 14406 / 25,
        cert := { m := 1152, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (319 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (453 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (631 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (333 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (791 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (971 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((11, 4), .pdd (151) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (254) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (381) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 647750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 53 / 500, 507 / 4000],
        ds := [4271 / 100000000, 44123 / 100000000, 20607 / 12500000, 6869 / 3125000, 146539 / 50000000, 390771 / 100000000, 130257 / 25000000, 43419 / 6250000, 926273 / 100000000, 1235031 / 100000000, 1931631 / 100000000],
        B' := 27551 / 50,
        cert := { m := 1102, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (377 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (341 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (226 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (107 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((8, 5), .pdd (319 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (423 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (106) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (152) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (212) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (281) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (353) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 4), .pdd (209) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 5), .pdd (292) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((11, 6), .pdd (387) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 33332000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [809 / 10000000, 3191 / 2500000, 17019 / 10000000, 5673 / 2500000, 30257 / 10000000, 40343 / 10000000, 53791 / 10000000, 35861 / 5000000, 9563 / 1000000, 127507 / 10000000, 17001 / 1000000],
        B' := 21419 / 40,
        cert := { m := 1070, r := 19 / 20, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (21 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (113 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (121 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (991 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (54 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((10, 4), .pdd (1240) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (1110) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (1100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (1120) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5355600000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [1959 / 10000000, 6239 / 5000000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 105651 / 200,
        cert := { m := 1056, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (54 / 25) { m := 1070, r := 0, t := 1 } 536 1 5 10),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 2290300000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 5249 / 10,
        cert := { m := 1049, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (13 / 10) { m := 1056, r := 1 / 2, t := 2 } 529 2 37 100),
        ((1, 15), .pdd (71 / 50) { m := 1056, r := 0, t := 1 } 529 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i7_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r5 = true := by
  decide +kernel

def chain_17_G_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 135390720 / 2131,
  Dcell := 64416,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 25441 / 40,
    cert := { m := 1272, r := 1 / 20, t := 2 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 23 / 2000, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 16803 / 50000000, 52679 / 50000000, 70239 / 50000000, 23413 / 12500000, 249739 / 100000000, 166493 / 50000000, 221991 / 50000000, 29747 / 3125000],
        B' := 61491 / 100,
        cert := { m := 1229, r := 41 / 50, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (7 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (437 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (23 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (321 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (181 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (493 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (61 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (64 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (22) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (361 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (204 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (352 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (113 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 30677000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 3 / 50, 1 / 16, 157 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 64233 / 50000000, 21411 / 12500000, 45677 / 20000000, 152257 / 50000000, 406019 / 100000000, 541359 / 100000000, 180453 / 25000000],
        B' := 60083 / 100,
        cert := { m := 1201, r := 33 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (117 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (661 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (121 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (77 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (939 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (193 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (194 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (351 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (157 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (319 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (411 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (873 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (149) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 5851100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 99 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 125401 / 100000000, 83601 / 50000000, 27867 / 12500000, 9289 / 3125000, 396331 / 100000000, 264221 / 50000000, 70459 / 10000000, 169653 / 10000000],
        B' := 114721 / 200,
        cert := { m := 1147, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (109 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (519 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (121 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (191 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (233 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (56 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (113 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 7), .pdd (123 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (17) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (47 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (31) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (391 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (237 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (329 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (227 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (247 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (75 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (717 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (252 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (867 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (131) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 237900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 7 / 500, 53 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [4271 / 100000000, 1853 / 2500000, 174119 / 100000000, 232159 / 100000000, 154773 / 50000000, 51591 / 12500000, 110061 / 20000000, 36687 / 5000000, 978321 / 100000000, 1304429 / 100000000],
        B' := 108877 / 200,
        cert := { m := 1088, r := 77 / 100, t := 8 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (154 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (699 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (391 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (101 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (12) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (19) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (273 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (63 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (35) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (409 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (99 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (293 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (339 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (589 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (711 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (831 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (101) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (119) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (446 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (112) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (135) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (158) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (191) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (159) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (199) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (241) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (282) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 4), .pdd (208) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 5), .pdd (266) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 6), .pdd (334) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((10, 7), .pdd (403) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 7646500000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [1209 / 10000000, 12883 / 10000000, 8589 / 5000000, 4581 / 2000000, 30541 / 10000000, 20361 / 5000000, 54297 / 10000000, 18099 / 2500000, 6033 / 625000, 2011 / 156250],
        B' := 13294 / 25,
        cert := { m := 1063, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (149 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (299 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (139 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (73 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 1730700000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 8583 / 5000000, 22889 / 10000000, 30519 / 10000000, 10173 / 2500000, 3391 / 625000, 36171 / 5000000, 12057 / 1250000, 128609 / 10000000],
        B' := 52399 / 100,
        cert := { m := 1047, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (87 / 50) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((1, 15), .pdd (93 / 50) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i7_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r6 = true := by
  decide +kernel

def chain_17_G_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 6205408000 / 3259,
  Dcell := 966240,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000],
    B' := 124537 / 200,
    cert := { m := 1245, r := 37 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 38308000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 57713 / 100,
        cert := { m := 1154, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (22 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .pdd (53 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (158 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (133 / 20) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (933 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (62 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (79 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (13) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (183 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (25 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (317 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (222 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (497 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (376 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (737 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 180210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 177813 / 100000000, 47417 / 20000000, 158057 / 50000000, 210743 / 50000000, 280991 / 50000000, 74931 / 10000000, 24977 / 2500000],
        B' := 13348 / 25,
        cert := { m := 1067, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (89 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (98 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (267 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (307 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (193 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (167 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (41 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (249 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (293 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (168 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (349 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (441 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (107 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (629 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (723 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (543 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (71) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (448 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (109) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (128) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (81) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (103) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (135) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (170) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (206) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 5), .pdd (145) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 6), .pdd (184) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 7), .pdd (241) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((9, 8), .pdd (304) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 1116900000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 23337 / 10000000, 7779 / 2500000, 2593 / 625000, 27659 / 5000000, 36879 / 5000000, 19669 / 2000000],
        B' := 102949 / 200,
        cert := { m := 1029, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (223 / 100) { m := 1067, r := 0, t := 1 } 534 0 0 1),
        ((1, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (279 / 50) { m := 1067, r := 0, t := 1 } 534 0 0 1),
        ((2, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i7_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r7 = true := by
  decide +kernel

def chain_17_G_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 184710202000 / 1727,
  Dcell := 27163265,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000],
    B' := 122177 / 200,
    cert := { m := 1221, r := 77 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 4785900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 29747 / 3125000],
        B' := 21911 / 40,
        cert := { m := 1095, r := 11 / 20, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 12), .pdd (449 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (533 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 10), .pdd (627 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (789 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (48 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 9), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .pdd (233 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (164 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (206 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (45 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (34) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (236 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (62) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (211 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (178 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (268 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (149 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    },
    {
      lamPrev := 2853800000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 2967 / 1250000, 31649 / 10000000, 42199 / 10000000, 28133 / 5000000, 37511 / 5000000],
        B' := 51199 / 100,
        cert := { m := 1023, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (16 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (187 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (771 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (181 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (93 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (213 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (219 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (45) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (472 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (483 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (496 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (102) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (200) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (203) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (208) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (213) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (219) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (407) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (406) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (413) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (422) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (433) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 5), .pdd (808) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 6), .pdd (773) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 7), .pdd (771) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 8), .pdd (783) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((8, 9), .pdd (802) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i7_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r8 = true := by
  decide +kernel

def chain_17_G_i7_r9 : WIntervalChainRat := {
  r := 9,
  X := 5931249768400 / 2051,
  Dcell := 461775501,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000],
    B' := 2357 / 4,
    cert := { m := 1178, r := 1 / 2, t := 6 }
  },
  steps := [
    {
      lamPrev := 236060000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 27 / 2000, 51 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [4271 / 100000000, 68621 / 100000000, 187079 / 100000000, 249439 / 100000000, 166293 / 50000000, 55431 / 12500000, 18477 / 3125000],
        B' := 51517 / 100,
        cert := { m := 1030, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (353 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (391 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (134 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (311 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (177 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .pdd (793 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (58 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (27 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (153 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (18) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (111 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (132 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (153 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (301 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (387 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (238 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (567 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (657 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 6), .pdd (447 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 7), .pdd (611 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 8), .pdd (787 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 9), .pdd (484 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((7, 10), .pdd (115) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i7_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r9 = true := by
  decide +kernel

def chain_17_G_i7_r10 : WIntervalChainRat := {
  r := 10,
  X := 952006007830600 / 5953,
  Dcell := 16470692177,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 14254 / 25,
    cert := { m := 1140, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 2478 / 5,
        cert := { m := 991, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (509 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (541 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (53 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (57 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (51 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (138 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (481 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (531 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (579 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (125 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 }),
        ((6, 7), .pdd (185 / 2) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 8), .pdd (103) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 9), .pdd (114) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 10), .pdd (124) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((6, 11), .pdd (134) { m := 1080, r := 0, t := 1 } 540 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i7_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r10 = true := by
  decide +kernel

def chain_17_G_i7_r11 : WIntervalChainRat := {
  r := 11,
  X := 49522890164529685 / 96,
  Dcell := 34271896307633,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 23283 / 40,
    cert := { m := 1164, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 7 / 400, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [4899 / 100000000, 29397 / 25000000, 37481 / 20000000, 124937 / 50000000, 166583 / 50000000],
        B' := 104499 / 200,
        cert := { m := 1044, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1055, r := 0, t := 1 }),
        ((2, 12), .pdd (197 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 13), .pdd (429 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 14), .pdd (463 / 100) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((2, 15), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 10), .pdd (196 / 25) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 11), .pdd (87 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 12), .pdd (477 / 50) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((3, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1055, r := 0, t := 1 }),
        ((4, 9), .pdd (84 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 10), .pdd (189 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 11), .pdd (21) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 12), .pdd (23) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((4, 13), .dmax { m := 1055, r := 0, t := 1 }),
        ((5, 8), .pdd (331 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 9), .pdd (381 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 10), .pdd (429 / 10) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 11), .pdd (238 / 5) { m := 1080, r := 0, t := 1 } 540 0 0 1),
        ((5, 12), .dmax { m := 1055, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i7_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid6_seventeen_W_G) caps_17_w17_2 chain_17_G_i7_r11 = true := by
  decide +kernel

private def Wlo_17_G (iv : Fin 8) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 29 / 16
  | 2 => 17 / 8
  | 3 => 5 / 2
  | 4 => 11 / 4
  | 5 => 3
  | 6 => 7 / 2
  | _ => 9 / 2

private def Whi_17_G (iv : Fin 8) : ℚ :=
  match iv.1 with
  | 0 => 29 / 16
  | 1 => 17 / 8
  | 2 => 5 / 2
  | 3 => 11 / 4
  | 4 => 3
  | 5 => 7 / 2
  | 6 => 9 / 2
  | _ => 17 / 2

private def capsOf_17_G (iv : Fin 8) : List ℚ :=
  match iv.1 with
  | 0 => caps_17_w29_16
  | 1 => caps_17_w17_8
  | 2 => caps_17_w5_2
  | 3 => caps_17_w11_4
  | 4 => caps_17_w3_1
  | 5 => caps_17_w7_2
  | 6 => caps_17_w9_2
  | _ => caps_17_w17_2

private def chainOf_17_G (iv : Fin 8) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_17_G_i0_r5
  | 0, 1 => chain_17_G_i0_r6
  | 0, 2 => chain_17_G_i0_r7
  | 0, 3 => chain_17_G_i0_r8
  | 0, 4 => chain_17_G_i0_r9
  | 0, 5 => chain_17_G_i0_r10
  | 0, _ => chain_17_G_i0_r11
  | 1, 0 => chain_17_G_i1_r5
  | 1, 1 => chain_17_G_i1_r6
  | 1, 2 => chain_17_G_i1_r7
  | 1, 3 => chain_17_G_i1_r8
  | 1, 4 => chain_17_G_i1_r9
  | 1, 5 => chain_17_G_i1_r10
  | 1, _ => chain_17_G_i1_r11
  | 2, 0 => chain_17_G_i2_r5
  | 2, 1 => chain_17_G_i2_r6
  | 2, 2 => chain_17_G_i2_r7
  | 2, 3 => chain_17_G_i2_r8
  | 2, 4 => chain_17_G_i2_r9
  | 2, 5 => chain_17_G_i2_r10
  | 2, _ => chain_17_G_i2_r11
  | 3, 0 => chain_17_G_i3_r5
  | 3, 1 => chain_17_G_i3_r6
  | 3, 2 => chain_17_G_i3_r7
  | 3, 3 => chain_17_G_i3_r8
  | 3, 4 => chain_17_G_i3_r9
  | 3, 5 => chain_17_G_i3_r10
  | 3, _ => chain_17_G_i3_r11
  | 4, 0 => chain_17_G_i4_r5
  | 4, 1 => chain_17_G_i4_r6
  | 4, 2 => chain_17_G_i4_r7
  | 4, 3 => chain_17_G_i4_r8
  | 4, 4 => chain_17_G_i4_r9
  | 4, 5 => chain_17_G_i4_r10
  | 4, _ => chain_17_G_i4_r11
  | 5, 0 => chain_17_G_i5_r5
  | 5, 1 => chain_17_G_i5_r6
  | 5, 2 => chain_17_G_i5_r7
  | 5, 3 => chain_17_G_i5_r8
  | 5, 4 => chain_17_G_i5_r9
  | 5, 5 => chain_17_G_i5_r10
  | 5, _ => chain_17_G_i5_r11
  | 6, 0 => chain_17_G_i6_r5
  | 6, 1 => chain_17_G_i6_r6
  | 6, 2 => chain_17_G_i6_r7
  | 6, 3 => chain_17_G_i6_r8
  | 6, 4 => chain_17_G_i6_r9
  | 6, 5 => chain_17_G_i6_r10
  | 6, _ => chain_17_G_i6_r11
  | _, 0 => chain_17_G_i7_r5
  | _, 1 => chain_17_G_i7_r6
  | _, 2 => chain_17_G_i7_r7
  | _, 3 => chain_17_G_i7_r8
  | _, 4 => chain_17_G_i7_r9
  | _, 5 => chain_17_G_i7_r10
  | _, _ => chain_17_G_i7_r11

private def ivList_17_G : List (Fin 8) := List.finRange 8

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 17` (`k = 18`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_seventeen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
    528 0 0 1 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hlog_ge : (B_tgt_seventeen_W_G : ℝ) ≤ Real.log ((12252240 * NQ_seventeen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      12252240 * NQ_seventeen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_tgt := B_tgt_seventeen_W_G) (B_prior := (some B_mid6_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m6 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    ivList_17_G Wlo_17_G Whi_17_G capsOf_17_G (fun _ => Fin 7) chainOf_17_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (29 / 16 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (17 / 8 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (5 / 2 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (11 / 4 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (3 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (7 / 2 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (9 / 2 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
                · push Not at h6
                  exact ⟨⟨7, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_17 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_17_zero_4 a hra ha_le; omega
      · have hrow : effCapG_17 5 a ≤ 2085 := effCapG_17_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨0, by omega⟩).Dcell = 2085 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 6 a ≤ 64416 := effCapG_17_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨1, by omega⟩).Dcell = 64416 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 7 a ≤ 966240 := effCapG_17_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨2, by omega⟩).Dcell = 966240 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 8 a ≤ 27163265 := effCapG_17_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 9 a ≤ 461775501 := effCapG_17_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 10 a ≤ 16470692177 := effCapG_17_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_17 11 a ≤ 34271896307633 := effCapG_17_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_17_G iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_17_G iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_17_G iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_17_G iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 17) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 17) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_G_i0_r5 from rfl]; dsimp only [chain_17_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_G_i0_r6 from rfl]; dsimp only [chain_17_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_G_i0_r7 from rfl]; dsimp only [chain_17_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_G_i0_r8 from rfl]; dsimp only [chain_17_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_G_i0_r9 from rfl]; dsimp only [chain_17_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_G_i0_r10 from rfl]; dsimp only [chain_17_G_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_G_i0_r11 from rfl]; dsimp only [chain_17_G_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_17_G_i1_r5 from rfl]; dsimp only [chain_17_G_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (38413 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_17_G_i1_r6 from rfl]; dsimp only [chain_17_G_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_17_G_i1_r7 from rfl]; dsimp only [chain_17_G_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_17_G_i1_r8 from rfl]; dsimp only [chain_17_G_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_17_G_i1_r9 from rfl]; dsimp only [chain_17_G_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_17_G_i1_r10 from rfl]; dsimp only [chain_17_G_i1_r10]
        exact MultiRankShapeCert.schurW (by omega) (4289 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨6, hck⟩ = chain_17_G_i1_r11 from rfl]; dsimp only [chain_17_G_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (1383 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨0, hck⟩ = chain_17_G_i2_r5 from rfl]; dsimp only [chain_17_G_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (22897 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_17_G_i2_r6 from rfl]; dsimp only [chain_17_G_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_17_G_i2_r7 from rfl]; dsimp only [chain_17_G_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_17_G_i2_r8 from rfl]; dsimp only [chain_17_G_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨4, hck⟩ = chain_17_G_i2_r9 from rfl]; dsimp only [chain_17_G_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨5, hck⟩ = chain_17_G_i2_r10 from rfl]; dsimp only [chain_17_G_i2_r10]
        exact MultiRankShapeCert.schurW (by omega) (5113 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨6, hck⟩ = chain_17_G_i2_r11 from rfl]; dsimp only [chain_17_G_i2_r11]
        exact MultiRankShapeCert.schurW (by omega) (1649 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨0, hck⟩ = chain_17_G_i3_r5 from rfl]; dsimp only [chain_17_G_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (54977 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨1, hck⟩ = chain_17_G_i3_r6 from rfl]; dsimp only [chain_17_G_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (17731 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨2, hck⟩ = chain_17_G_i3_r7 from rfl]; dsimp only [chain_17_G_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨3, hck⟩ = chain_17_G_i3_r8 from rfl]; dsimp only [chain_17_G_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨4, hck⟩ = chain_17_G_i3_r9 from rfl]; dsimp only [chain_17_G_i3_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨5, hck⟩ = chain_17_G_i3_r10 from rfl]; dsimp only [chain_17_G_i3_r10]
        exact MultiRankShapeCert.schurW (by omega) (6139 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨3, hiv⟩ ⟨6, hck⟩ = chain_17_G_i3_r11 from rfl]; dsimp only [chain_17_G_i3_r11]
        exact MultiRankShapeCert.schurW (by omega) (3959 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨0, hck⟩ = chain_17_G_i4_r5 from rfl]; dsimp only [chain_17_G_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (61257 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨1, hck⟩ = chain_17_G_i4_r6 from rfl]; dsimp only [chain_17_G_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (39513 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨2, hck⟩ = chain_17_G_i4_r7 from rfl]; dsimp only [chain_17_G_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (25487 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r7_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨3, hck⟩ = chain_17_G_i4_r8 from rfl]; dsimp only [chain_17_G_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨4, hck⟩ = chain_17_G_i4_r9 from rfl]; dsimp only [chain_17_G_i4_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨5, hck⟩ = chain_17_G_i4_r10 from rfl]; dsimp only [chain_17_G_i4_r10]
        exact MultiRankShapeCert.schurW (by omega) (342 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨4, hiv⟩ ⟨6, hck⟩ = chain_17_G_i4_r11 from rfl]; dsimp only [chain_17_G_i4_r11]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨0, hck⟩ = chain_17_G_i5_r5 from rfl]; dsimp only [chain_17_G_i5_r5]
        exact MultiRankShapeCert.directW (by omega) (36171 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨1, hck⟩ = chain_17_G_i5_r6 from rfl]; dsimp only [chain_17_G_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (43627 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨2, hck⟩ = chain_17_G_i5_r7 from rfl]; dsimp only [chain_17_G_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (28141 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r7_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨3, hck⟩ = chain_17_G_i5_r8 from rfl]; dsimp only [chain_17_G_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨4, hck⟩ = chain_17_G_i5_r9 from rfl]; dsimp only [chain_17_G_i5_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨5, hck⟩ = chain_17_G_i5_r10 from rfl]; dsimp only [chain_17_G_i5_r10]
        exact MultiRankShapeCert.schurW (by omega) (1888 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨5, hiv⟩ ⟨6, hck⟩ = chain_17_G_i5_r11 from rfl]; dsimp only [chain_17_G_i5_r11]
        exact MultiRankShapeCert.schurW (by omega) (4871 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨0, hck⟩ = chain_17_G_i6_r5 from rfl]; dsimp only [chain_17_G_i6_r5]
        exact MultiRankShapeCert.directW (by omega) (21813 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨1, hck⟩ = chain_17_G_i6_r6 from rfl]; dsimp only [chain_17_G_i6_r6]
        exact MultiRankShapeCert.directW (by omega) (54587 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r6_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨2, hck⟩ = chain_17_G_i6_r7 from rfl]; dsimp only [chain_17_G_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (6707 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r7_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨3, hck⟩ = chain_17_G_i6_r8 from rfl]; dsimp only [chain_17_G_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (21631 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r8_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨4, hck⟩ = chain_17_G_i6_r9 from rfl]; dsimp only [chain_17_G_i6_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨5, hck⟩ = chain_17_G_i6_r10 from rfl]; dsimp only [chain_17_G_i6_r10]
        exact MultiRankShapeCert.schurW (by omega) (90) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨6, hiv⟩ ⟨6, hck⟩ = chain_17_G_i6_r11 from rfl]; dsimp only [chain_17_G_i6_r11]
        exact MultiRankShapeCert.schurW (by omega) (1161 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨0, hck⟩ = chain_17_G_i7_r5 from rfl]; dsimp only [chain_17_G_i7_r5]
        exact MultiRankShapeCert.directW (by omega) (46837 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨1, hck⟩ = chain_17_G_i7_r6 from rfl]; dsimp only [chain_17_G_i7_r6]
        exact MultiRankShapeCert.directW (by omega) (23441 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r6_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨2, hck⟩ = chain_17_G_i7_r7 from rfl]; dsimp only [chain_17_G_i7_r7]
        exact MultiRankShapeCert.directW (by omega) (29331 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r7_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨3, hck⟩ = chain_17_G_i7_r8 from rfl]; dsimp only [chain_17_G_i7_r8]
        exact MultiRankShapeCert.directW (by omega) (29359 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r8_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨4, hck⟩ = chain_17_G_i7_r9 from rfl]; dsimp only [chain_17_G_i7_r9]
        exact MultiRankShapeCert.schurW (by omega) (18459 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r9_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨5, hck⟩ = chain_17_G_i7_r10 from rfl]; dsimp only [chain_17_G_i7_r10]
        exact MultiRankShapeCert.schurW (by omega) (5953 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨7, hiv⟩ ⟨6, hck⟩ = chain_17_G_i7_r11 from rfl]; dsimp only [chain_17_G_i7_r11]
        exact MultiRankShapeCert.schurW (by omega) (384 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w29_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w29_16] using hRle) (by simpa [capsOf_17_G, caps_17_w29_16] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w17_8] using hRle) (by simpa [capsOf_17_G, caps_17_w17_8] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w5_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w5_2] using hRle) (by simpa [capsOf_17_G, caps_17_w5_2] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w11_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w11_4] using hRle) (by simpa [capsOf_17_G, caps_17_w11_4] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w3_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w3_1] using hRle) (by simpa [capsOf_17_G, caps_17_w3_1] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w7_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w7_2] using hRle) (by simpa [capsOf_17_G, caps_17_w7_2] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w9_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w9_2] using hRle) (by simpa [capsOf_17_G, caps_17_w9_2] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w17_2] using hRle) (by simpa [capsOf_17_G, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_G_i0_r5_ok
      · exact chain_17_G_i0_r6_ok
      · exact chain_17_G_i0_r7_ok
      · exact chain_17_G_i0_r8_ok
      · exact chain_17_G_i0_r9_ok
      · exact chain_17_G_i0_r10_ok
      · exact chain_17_G_i0_r11_ok
    · interval_cases ck
      · exact chain_17_G_i1_r5_ok
      · exact chain_17_G_i1_r6_ok
      · exact chain_17_G_i1_r7_ok
      · exact chain_17_G_i1_r8_ok
      · exact chain_17_G_i1_r9_ok
      · exact chain_17_G_i1_r10_ok
      · exact chain_17_G_i1_r11_ok
    · interval_cases ck
      · exact chain_17_G_i2_r5_ok
      · exact chain_17_G_i2_r6_ok
      · exact chain_17_G_i2_r7_ok
      · exact chain_17_G_i2_r8_ok
      · exact chain_17_G_i2_r9_ok
      · exact chain_17_G_i2_r10_ok
      · exact chain_17_G_i2_r11_ok
    · interval_cases ck
      · exact chain_17_G_i3_r5_ok
      · exact chain_17_G_i3_r6_ok
      · exact chain_17_G_i3_r7_ok
      · exact chain_17_G_i3_r8_ok
      · exact chain_17_G_i3_r9_ok
      · exact chain_17_G_i3_r10_ok
      · exact chain_17_G_i3_r11_ok
    · interval_cases ck
      · exact chain_17_G_i4_r5_ok
      · exact chain_17_G_i4_r6_ok
      · exact chain_17_G_i4_r7_ok
      · exact chain_17_G_i4_r8_ok
      · exact chain_17_G_i4_r9_ok
      · exact chain_17_G_i4_r10_ok
      · exact chain_17_G_i4_r11_ok
    · interval_cases ck
      · exact chain_17_G_i5_r5_ok
      · exact chain_17_G_i5_r6_ok
      · exact chain_17_G_i5_r7_ok
      · exact chain_17_G_i5_r8_ok
      · exact chain_17_G_i5_r9_ok
      · exact chain_17_G_i5_r10_ok
      · exact chain_17_G_i5_r11_ok
    · interval_cases ck
      · exact chain_17_G_i6_r5_ok
      · exact chain_17_G_i6_r6_ok
      · exact chain_17_G_i6_r7_ok
      · exact chain_17_G_i6_r8_ok
      · exact chain_17_G_i6_r9_ok
      · exact chain_17_G_i6_r10_ok
      · exact chain_17_G_i6_r11_ok
    · interval_cases ck
      · exact chain_17_G_i7_r5_ok
      · exact chain_17_G_i7_r6_ok
      · exact chain_17_G_i7_r7_ok
      · exact chain_17_G_i7_r8_ok
      · exact chain_17_G_i7_r9_ok
      · exact chain_17_G_i7_r10_ok
      · exact chain_17_G_i7_r11_ok

end LonelyRunner.EighteenWCerts.TrackG
